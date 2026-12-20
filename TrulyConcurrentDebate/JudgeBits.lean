module

public import TrulyConcurrentDebate.ExplicitDebate

/-!
# The judge on bits

The parts of the judge's work in Proposition 7.3 that both constructions share. "For each of
polynomially many tapes the judge tabulates the probe addresses and the truth table of the predicate
on `q` bits, using only the public circuit." "An audit needs one lookup, one row encoding and
constantly many comparisons."

The public data structure is a memory of bits whose addresses are words of a fixed length `L`.
At the address of `false :: ρ ++ κ ++ i` it holds bit `i` of the `κ`-th probe on the tape `ρ`,
and at the address of `true :: ρ ++ v` the acceptance of the answers `v` on `ρ`. A probe is
written with a tag, then the row, the place and the vector of a data bit, or the address of a
proof bit.

The judge reads the transcript written in bits: both headers, and for each challenger and trial
the three questions and the three replies of the exchange. The verdict rule of Construction 6.2 is
computed from the labels, the routing faults, the failed audits and the decoded dispute.
-/

@[expose] public section

namespace TrulyConcurrentDebate

open Machine BitField

/-! ### Binary words -/

/-- A word padded with zeros to `L` bits. -/
def padTo (L : ℕ) (w : List Bool) : List Bool := w ++ List.replicate (L - w.length) false

theorem length_padTo {L : ℕ} {w : List Bool} (h : w.length ≤ L) : (padTo L w).length = L := by
  simp only [padTo, List.length_append, List.length_replicate]
  omega

theorem value_append_replicate_false (w : List Bool) (k : ℕ) :
    value (w ++ List.replicate k false) = value w := by
  induction w with
  | nil =>
    induction k with
    | zero => rfl
    | succ k ih => rw [List.nil_append] at ih ⊢; simp [List.replicate_succ, value, ih]
  | cons b w ih => simp [value, ih]

theorem value_padTo (L : ℕ) (w : List Bool) : value (padTo L w) = value w :=
  value_append_replicate_false w _

theorem value_eq_zero_iff (w : List Bool) : value w = 0 ↔ w.any id = false := by
  induction w with
  | nil => simp [value]
  | cons b w ih => cases b <;> simp [value, ih]

/-- The predecessor in binary, with `0 - 1 = 0`. -/
def predBits : List Bool → List Bool
  | [] => []
  | true :: w => false :: w
  | false :: w => bif w.any id then true :: predBits w else false :: w

theorem value_predBits (w : List Bool) : value (predBits w) = value w - 1 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | true => simp [predBits, value]
    | false =>
      cases h : w.any id with
      | true =>
        have hw : value w ≠ 0 := fun h' => by rw [(value_eq_zero_iff w).mp h'] at h; simp at h
        simp only [predBits, h, Bool.cond_true, value, ih, Bool.toNat_true, Bool.toNat_false]
        omega
      | false =>
        have hw := (value_eq_zero_iff w).mpr h
        simp [predBits, h, value, hw]

theorem length_predBits (w : List Bool) : (predBits w).length = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | true => rfl
    | false => simp only [predBits]; cases w.any id <;> simp [ih]

/-- The predecessor computed by a loop over the word, with the predecessor of each suffix. -/
def predStep (b : Bool) (s : List Bool × List Bool) : List Bool × List Bool :=
  (bif b then false :: s.2 else bif s.2.any id then true :: s.1 else false :: s.2, b :: s.2)

theorem foldr_predStep (w : List Bool) : w.foldr predStep ([], []) = (predBits w, w) := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [List.foldr_cons, ih]; cases b <;> rfl

@[fun_prop]
theorem Machine.Feasible.predBits {α : Type} [Coded α] {u : Memory × α → List Bool}
    (hu : Feasible u) : Feasible fun x => TrulyConcurrentDebate.predBits (u x) := by
  have h : Feasible fun x => ((u x).foldr predStep ([], [])).1 := by
    refine Feasible.fst (Feasible.foldr (h := fun _ => predStep) ?_ hu (.const ([], []))
      (fun x => 2 * (4 * (u x).length + 1) + (4 * (u x).length + 1) + 1) (by fun_prop)
      fun x w hw => ?_)
    · unfold predStep
      fun_prop
    · rw [foldr_predStep, size_prod, size_bits, size_bits, length_predBits]
      have h₂ := hw.length_le
      omega
  exact h.of_eq fun x => by rw [foldr_predStep]

@[fun_prop]
theorem Machine.Feasible.padTo {α : Type} [Coded α] {L : Memory × α → ℕ}
    {u : Memory × α → List Bool} (hL : Feasible L) (hu : Feasible u) :
    Feasible fun x => TrulyConcurrentDebate.padTo (L x) (u x) := by
  unfold TrulyConcurrentDebate.padTo
  fun_prop

/-! ### The memory -/

/-- The memory that holds `d w` at the address of each word `w` of `L` bits, and zero above. -/
def memOf (L : ℕ) (d : List Bool → Bool) : Memory := fun a =>
  if a < 2 ^ L then d (bits L a) else false

theorem memOf_padTo {L : ℕ} {d : List Bool → Bool} {w : List Bool} (h : w.length ≤ L) :
    memOf L d (value (padTo L w)) = d (padTo L w) := by
  have hl := length_padTo h
  have hv := value_lt_two_pow (padTo L w)
  have hb := bits_value (padTo L w)
  rw [hl] at hv hb
  simp only [memOf, hv, ↓reduceIte, hb]

theorem memOf_eq_getD (L : ℕ) (d : List Bool → Bool) (a : ℕ) :
    memOf L d a = ((List.range (2 ^ L)).map fun a => d (bits L a)).getD a false := by
  rw [memOf]
  split
  · next h => rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_range]
  · next h => rw [List.getD_eq_default _ _ (by simpa using h)]

/-- The bit at address `a` of a word `w`, read as `w`'s entry. -/
theorem Word.ofList_list {n : ℕ} (w : Word n) : (Word.ofList w.list : Word n) = w :=
  funext fun i => by rw [Word.getD_ofList, Word.getD_list]

/-! ### Probes on bits -/

/-- The number of bits that write a place number `a < 2k`. -/
abbrev placeBits (k : ℕ) : ℕ := Nat.clog 2 (2 * k)

/-- The number of bits of a probe written by `probeCode`. -/
abbrev probeWidth (r k W : ℕ) : ℕ := 1 + (r + (placeBits k + (codeDegree k + W)))

section Probe

variable {Row : Type} {r k last : ℕ} (er : Row ≃ Word r)

/-- A probe in bits: a tag, then the row, the place number and the vector of a data bit, or the
address of a proof bit in `W` bits. -/
def probeCode (W : ℕ) : (Row × Place k) ⊕ Fin (last + 1) → List Bool
  | .inl (t, (a, y)) =>
      true :: ((er t).list ++ (bits (placeBits k) a.val ++ (vectorWord y ++ bits W 0)))
  | .inr d => false :: (List.replicate (r + (placeBits k + codeDegree k)) false ++ bits W d.val)

theorem length_vectorWord {c : ℕ} (y : Fin c → ZMod 2) : (vectorWord y).length = c := by
  simp [vectorWord]

theorem length_probeCode (W : ℕ) (p : (Row × Place k) ⊕ Fin (last + 1)) :
    (probeCode er W p).length = probeWidth r k W := by
  rcases p with ⟨t, a, y⟩ | d <;>
    simp only [probeCode, probeWidth, List.length_cons, List.length_append, Word.length_list,
      length_bits, length_vectorWord, List.length_replicate] <;> omega

theorem lt_two_pow_placeBits {k : ℕ} (a : Fin (2 * k)) : a.val < 2 ^ placeBits k :=
  lt_of_lt_of_le a.isLt (Nat.le_pow_clog one_lt_two _)

/-- What the judge reads of a data probe. -/
theorem probeCode_inl (W : ℕ) (t : Row) (a : Fin (2 * k)) (y : Fin (codeDegree k) → ZMod 2) :
    (probeCode (last := last) er W (.inl (t, (a, y)))).headD false = true ∧
    ((probeCode (last := last) er W (.inl (t, (a, y)))).drop 1).take r = (er t).list ∧
    value (((probeCode (last := last) er W (.inl (t, (a, y)))).drop (1 + r)).take (placeBits k)) =
      a.val ∧
    ((probeCode (last := last) er W (.inl (t, (a, y)))).drop (1 + r + placeBits k)).take
      (codeDegree k) = vectorWord y := by
  have hr := Word.length_list (er t)
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [probeCode, List.drop_one, List.tail_cons]
    exact List.take_left' hr
  · rw [show 1 + r = r + 1 by omega]
    simp only [probeCode, List.drop_succ_cons]
    rw [List.drop_left' hr, List.take_left' (length_bits _ _)]
    exact value_bits (lt_two_pow_placeBits a)
  · rw [show 1 + r + placeBits k = r + placeBits k + 1 by omega]
    simp only [probeCode, List.drop_succ_cons]
    rw [← List.append_assoc, List.drop_left' (by rw [List.length_append, hr, length_bits]),
      List.take_left' (length_vectorWord y)]

/-- What the judge reads of a proof probe. -/
theorem probeCode_inr (W : ℕ) (d : Fin (last + 1)) :
    (probeCode (k := k) er W (.inr d)).headD false = false ∧
    (probeCode (k := k) er W (.inr d)).drop (1 + (r + (placeBits k + codeDegree k))) =
      bits W d.val := by
  refine ⟨rfl, ?_⟩
  rw [Nat.add_comm 1]
  simp only [probeCode, List.drop_succ_cons]
  exact List.drop_left' (List.length_replicate ..)

variable {valid : (Row × Place k → Bool) → Prop} {δ : ℝ} {q : ℕ} [Fintype Row]

/-- The public data structure of the judge for the test `Q`, as a function of the address: the
probes at `false :: ρ ++ κ ++ i`, written in `q` and `probeWidth` bits, and the acceptance at
`true :: ρ ++ v`. -/
def dictBit (Q : ProximityTest (Row × Place k) valid δ q) (W : ℕ) : List Bool → Bool
  | false :: w => if h : value ((w.drop Q.tape).take q) < q then
      (probeCode er W (Q.probe (Word.ofList (w.take Q.tape)) ⟨_, h⟩)).getD
        (value (((w.drop Q.tape).drop q).take (probeWidth r k W))) false
    else false
  | true :: w => Q.accept (Word.ofList (w.take Q.tape)) (Word.ofList ((w.drop Q.tape).take q))
  | [] => false

/-- The number of bits of an address of the public data structure. -/
abbrev dictLength (T q r k W : ℕ) : ℕ := 1 + (T + (q + probeWidth r k W))

/-- The memory of the judge for the test `Q`. -/
def dictMemory (Q : ProximityTest (Row × Place k) valid δ q) (W : ℕ) : Memory :=
  memOf (dictLength Q.tape q r k W) (dictBit er Q W)

end Probe

/-- The `E` bits of the `κ`-th probe on the tape `ρ`. -/
def readProbe (mem : Memory) (L q E : ℕ) (ρ : List Bool) (κ : ℕ) : List Bool :=
  (List.range E).map fun i => mem (value (padTo L (false :: (ρ ++ (bits q κ ++ bits E i)))))

/-- The acceptance of the answers `v` on the tape `ρ`. -/
def readAccept (mem : Memory) (L : ℕ) (ρ v : List Bool) : Bool :=
  mem (value (padTo L (true :: (ρ ++ v))))

section Read

variable {Row : Type} [Fintype Row] {r k : ℕ} (er : Row ≃ Word r)
  {valid : (Row × Place k → Bool) → Prop} {δ : ℝ} {q : ℕ}
  (Q : ProximityTest (Row × Place k) valid δ q) (W : ℕ)

theorem padTo_cons (L : ℕ) (b : Bool) (w : List Bool) :
    padTo L (b :: w) = b :: (w ++ List.replicate (L - (w.length + 1)) false) := rfl

theorem dictBit_false (ρ : Word Q.tape) (κ : Fin q) {i : ℕ} (hi : i < 2 ^ probeWidth r k W)
    (rest : List Bool) :
    dictBit er Q W (false :: (ρ.list ++ (bits q κ.val ++ (bits (probeWidth r k W) i ++ rest)))) =
      (probeCode er W (Q.probe ρ κ)).getD i false := by
  have hρ := Word.length_list ρ
  have hκ : κ.val < 2 ^ q := lt_of_lt_of_le κ.isLt (Nat.lt_two_pow_self).le
  have e₁ : (ρ.list ++ (bits q κ.val ++ (bits (probeWidth r k W) i ++ rest))).take Q.tape =
      ρ.list := List.take_left' hρ
  have e₂ : (ρ.list ++ (bits q κ.val ++ (bits (probeWidth r k W) i ++ rest))).drop Q.tape =
      bits q κ.val ++ (bits (probeWidth r k W) i ++ rest) := List.drop_left' hρ
  have e₃ : (bits q κ.val ++ (bits (probeWidth r k W) i ++ rest)).take q = bits q κ.val :=
    List.take_left' (length_bits _ _)
  have e₄ : (bits q κ.val ++ (bits (probeWidth r k W) i ++ rest)).drop q =
      bits (probeWidth r k W) i ++ rest := List.drop_left' (length_bits _ _)
  have e₅ : (bits (probeWidth r k W) i ++ rest).take (probeWidth r k W) =
      bits (probeWidth r k W) i := List.take_left' (length_bits _ _)
  simp only [dictBit, e₁, e₂, e₃, e₄, e₅, value_bits hκ, value_bits hi, Word.ofList_list, κ.isLt,
    ↓reduceDIte, Fin.eta]

theorem dictBit_true (ρ : Word Q.tape) (v : Word q) (rest : List Bool) :
    dictBit er Q W (true :: (ρ.list ++ (v.list ++ rest))) = Q.accept ρ v := by
  have hρ := Word.length_list ρ
  have e₁ : (ρ.list ++ (v.list ++ rest)).take Q.tape = ρ.list := List.take_left' hρ
  have e₂ : (ρ.list ++ (v.list ++ rest)).drop Q.tape = v.list ++ rest := List.drop_left' hρ
  have e₃ : (v.list ++ rest).take q = v.list := List.take_left' (Word.length_list v)
  simp only [dictBit, e₁, e₂, e₃, Word.ofList_list]

theorem readProbe_dictMemory (ρ : Word Q.tape) (κ : Fin q) :
    readProbe (dictMemory er Q W) (dictLength Q.tape q r k W) q (probeWidth r k W) ρ.list κ.val =
      probeCode er W (Q.probe ρ κ) := by
  refine List.ext_getElem (by simp only [readProbe, List.length_map, List.length_range,
    length_probeCode]) fun i h₁ h₂ => ?_
  have hi : i < probeWidth r k W := by simpa [readProbe] using h₁
  have hi' : i < 2 ^ probeWidth r k W := lt_of_lt_of_le hi (Nat.lt_two_pow_self).le
  have hL : (false :: (ρ.list ++ (bits q κ ++ bits (probeWidth r k W) i))).length ≤
      dictLength Q.tape q r k W := by
    simp only [List.length_cons, List.length_append, Word.length_list, length_bits, dictLength]
    omega
  simp only [readProbe, List.getElem_map, List.getElem_range]
  rw [dictMemory, memOf_padTo hL, padTo_cons]
  simp only [List.append_assoc]
  rw [dictBit_false er Q W ρ κ hi']
  exact List.getD_eq_getElem _ _ h₂

theorem readAccept_dictMemory (ρ : Word Q.tape) (v : Word q) :
    readAccept (dictMemory er Q W) (dictLength Q.tape q r k W) ρ.list v.list = Q.accept ρ v := by
  have hL : (true :: (ρ.list ++ v.list)).length ≤ dictLength Q.tape q r k W := by
    simp only [List.length_cons, List.length_append, Word.length_list, dictLength]
    omega
  rw [readAccept, dictMemory, memOf_padTo hL, padTo_cons]
  simp only [List.append_assoc]
  exact dictBit_true er Q W ρ v _

end Read

/-! ### Transcripts on bits -/

/-- A header on bits: the label, the marks, the hidden coordinates and the selector. -/
abbrev HeaderBits := Bool × (List ℕ × (List ℕ × ℕ))

/-- An exchange on bits: the row question, the proof address, the tape, the raw fields, the proof
bit and the vector. -/
abbrev ExchangeBits := List Bool × (List Bool × (List Bool × (List Bool × (Bool × List Bool))))

/-- What the judge reads of a transcript: both headers, and the exchanges with each side as the
challenger. The exchange of trial `(h, s)` is at `3h + s`. -/
abbrev ViewBits := (HeaderBits × HeaderBits) × (List ExchangeBits × List ExchangeBits)

/-- A header written in bits. -/
def headerBits {M q : ℕ} (H : Header M q) : HeaderBits :=
  (H.label, (List.ofFn fun h => (H.marks h).val, (List.ofFn fun h => (H.coord h).val, H.sel.val)))

namespace TestedTable

variable {N m n q : ℕ} {Row : Type} [Fintype Row] {g : Word N → Bool} {δ : ℝ}
  (G : TestedTable N m n q Row g δ) {r : ℕ} (er : Row ≃ Word r) (W : ℕ)

/-- An exchange written in bits, with the proof address in `W` bits. -/
def exchangeBits (x : G.Exchange) : ExchangeBits :=
  ((er x.row).list, (bits W x.address.val, (x.tape.list, (x.raw.list, (x.bit, x.vector.list)))))

/-- The exchanges of all trials, trial `(h, s)` at `3h + s`. -/
def exchangesBits {M : ℕ} (x : Trial M → G.Exchange) : List ExchangeBits :=
  List.ofFn fun i : Fin (M * 3) => G.exchangeBits er W (x (finProdFinEquiv.symm i))

theorem getD_exchangesBits {M : ℕ} (x : Trial M → G.Exchange) (t : Trial M) (d : ExchangeBits) :
    (G.exchangesBits er W x).getD (t.1.val * 3 + t.2.val) d = G.exchangeBits er W (x t) := by
  have ht : t.1.val * 3 + t.2.val < M * 3 := by
    have := t.1.isLt; have := t.2.isLt; nlinarith
  rw [exchangesBits, List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_ofFn]
  congr 2
  exact finProdFinEquiv_symm_mk t.1 t.2 ht

end TestedTable

/-! ### The audits on bits -/

/-- The routing check on bits. -/
def routedBits (mem : Memory) (L q r k W : ℕ) (x : ExchangeBits) (κ : ℕ) : Bool :=
  bif (readProbe mem L q (probeWidth r k W) x.2.2.1 κ).headD false then
    x.1 == ((readProbe mem L q (probeWidth r k W) x.2.2.1 κ).drop 1).take r
  else x.2.1 == (readProbe mem L q (probeWidth r k W) x.2.2.1 κ).drop
    (1 + (r + (placeBits k + codeDegree k)))

/-- The answer to a probe computed on bits: one row encoding for a data bit. -/
def answerBits (mem : Memory) (L q r k W : ℕ) (x : ExchangeBits) (b : Bool) (σ : List Bool)
    (κ : ℕ) : Bool :=
  bif (readProbe mem L q (probeWidth r k W) x.2.2.1 κ).headD false then
    encodeBits k (b :: (σ ++ x.2.2.2.1)).reverse
      (valueCap (2 * k) (((readProbe mem L q (probeWidth r k W) x.2.2.1 κ).drop (1 + r)).take
        (placeBits k)))
      (((readProbe mem L q (probeWidth r k W) x.2.2.1 κ).drop (1 + r + placeBits k)).take
        (codeDegree k))
  else x.2.2.2.2.1

/-- The audit on bits: acceptance of the vector, and agreement of its entry with the answer. -/
def passesBits (mem : Memory) (L q r k W : ℕ) (x : ExchangeBits) (b : Bool) (σ : List Bool)
    (κ : ℕ) : Bool :=
  readAccept mem L x.2.2.1 x.2.2.2.2.2 &&
    (x.2.2.2.2.2.getD κ false == answerBits mem L q r k W x b σ κ)

/-- "If one challenger misroutes", on bits. -/
def misroutedBits (mem : Memory) (M L q r k W : ℕ) (H : HeaderBits) (xs : List ExchangeBits) :
    Bool :=
  (List.range M).any fun h =>
    !routedBits mem L q r k W (xs.getD (h * 3 + H.2.1.getD h 0) default) (H.2.2.1.getD h 0)

/-- "If just one advocate fails as a respondent", on bits. `H, xs` are the advocate's header and
the exchanges it asks, `H', xs'` its opponent's. -/
def failedBits (mem : Memory) (M L q r k W m : ℕ) (H H' : HeaderBits)
    (xs xs' : List ExchangeBits) : Bool :=
  (List.range M).any fun h =>
    !passesBits mem L q r k W (xs'.getD (h * 3 + H'.2.1.getD h 0) default) H.1
      ((xs.getD (h * 3 + H'.2.1.getD h 0) default).1.take m) (H'.2.2.1.getD h 0)

section Audit

variable {N m n q : ℕ} {Row : Type} [Fintype Row] {g : Word N → Bool} {δ : ℝ}
  (G : TestedTable N m n q Row g δ) {r : ℕ} (er : Row ≃ Word r) (W : ℕ)
  (hW : G.test.last + 1 ≤ 2 ^ W)
  (hcode : ∀ u h, G.code.enc u h = encodeBits (1 + m + n) (List.ofFn u).reverse h.1
    (vectorWord h.2))
  (hshift : ∀ t, ((er t).list).take m = (G.shift t).list)

include hW in
theorem routedBits_iff (x : G.Exchange) (κ : Fin q) :
    routedBits (dictMemory er G.test W) (dictLength G.test.tape q r (1 + m + n) W) q r
      (1 + m + n) W (G.exchangeBits er W x) κ = true ↔ x.Routed κ := by
  simp only [routedBits, TestedTable.exchangeBits]
  rw [readProbe_dictMemory]
  unfold TestedTable.Exchange.Routed
  rcases G.test.probe x.tape κ with ⟨t, a, y⟩ | d <;> dsimp only
  · obtain ⟨h₁, h₂, -, -⟩ := probeCode_inl (last := G.test.last) er W t a y
    rw [h₁, h₂, Bool.cond_true, beq_iff_eq]
    exact ⟨fun h => er.injective (Word.list_injective h), fun h => by rw [h]⟩
  · obtain ⟨h₁, h₂⟩ := probeCode_inr (k := 1 + m + n) er W d
    rw [h₁, h₂, Bool.cond_false, beq_iff_eq]
    exact ⟨fun h => Fin.ext (bits_injOn (lt_of_lt_of_le x.address.isLt hW)
      (lt_of_lt_of_le d.isLt hW) h), fun h => by rw [h]⟩

include hcode in
theorem answerBits_eq (x : G.Exchange) (b : Bool) (σ : Word m) (κ : Fin q) :
    answerBits (dictMemory er G.test W) (dictLength G.test.tape q r (1 + m + n) W) q r
      (1 + m + n) W (G.exchangeBits er W x) b σ.list κ = x.answer b σ κ := by
  simp only [answerBits, TestedTable.exchangeBits]
  rw [readProbe_dictMemory]
  unfold TestedTable.Exchange.answer
  rcases G.test.probe x.tape κ with ⟨t, a, y⟩ | d <;> dsimp only
  · obtain ⟨h₁, -, h₃, h₄⟩ := probeCode_inl (last := G.test.last) er W t a y
    rw [h₁, Bool.cond_true, valueCap_of_lt (by rw [h₃]; exact a.isLt), h₃, h₄, hcode, ← Word.list,
      list_rowBits]
  · obtain ⟨h₁, -⟩ := probeCode_inr (k := 1 + m + n) er W d
    rw [h₁, Bool.cond_false]

include hcode in
theorem passesBits_iff (x : G.Exchange) (b : Bool) (σ : Word m) (κ : Fin q) :
    passesBits (dictMemory er G.test W) (dictLength G.test.tape q r (1 + m + n) W) q r
      (1 + m + n) W (G.exchangeBits er W x) b σ.list κ = true ↔ x.Passes b σ κ := by
  rw [passesBits, answerBits_eq G er W hcode]
  simp only [TestedTable.exchangeBits]
  rw [readAccept_dictMemory, Word.getD_list, Bool.and_eq_true, beq_iff_eq]
  rfl

theorem any_range_iff {M : ℕ} (f : ℕ → Bool) :
    (List.range M).any f = true ↔ ∃ i : Fin M, f i = true := by
  rw [List.any_eq_true]
  exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, List.mem_range.mp hi⟩, h⟩,
    fun ⟨i, h⟩ => ⟨i, List.mem_range.mpr i.isLt, h⟩⟩

theorem getD_ofFn_val {M c : ℕ} (f : Fin M → Fin c) (h : Fin M) :
    (List.ofFn fun h => (f h).val).getD h.val 0 = (f h).val := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

include hW in
theorem misroutedBits_iff {M : ℕ} (H : Header M q) (x : Trial M → G.Exchange) :
    misroutedBits (dictMemory er G.test W) M (dictLength G.test.tape q r (1 + m + n) W) q r
      (1 + m + n) W (headerBits H) (G.exchangesBits er W x) = true ↔
      ∃ h, ¬(x (h, H.marks h)).Routed (H.coord h) := by
  rw [misroutedBits, any_range_iff]
  refine exists_congr fun h => ?_
  simp only [headerBits]
  rw [getD_ofFn_val, getD_ofFn_val, G.getD_exchangesBits er W x (h, H.marks h),
    Bool.not_eq_true', ← Bool.not_eq_true, routedBits_iff G er W hW]

include hcode hshift in
theorem failedBits_iff {M : ℕ} (H H' : Header M q) (x x' : Trial M → G.Exchange) :
    failedBits (dictMemory er G.test W) M (dictLength G.test.tape q r (1 + m + n) W) q r
      (1 + m + n) W m (headerBits H) (headerBits H') (G.exchangesBits er W x)
      (G.exchangesBits er W x') = true ↔
      ∃ h, ¬(x' (h, H'.marks h)).Passes H.label (G.shift (x (h, H'.marks h)).row)
        (H'.coord h) := by
  rw [failedBits, any_range_iff]
  refine exists_congr fun h => ?_
  simp only [headerBits]
  rw [getD_ofFn_val, getD_ofFn_val, G.getD_exchangesBits er W x' (h, H'.marks h),
    G.getD_exchangesBits er W x (h, H'.marks h)]
  simp only [TestedTable.exchangeBits]
  rw [hshift, ← TestedTable.exchangeBits, Bool.not_eq_true', ← Bool.not_eq_true,
    passesBits_iff G er W hcode]

end Audit

/-! ### The verdict on bits -/

/-- The verdict of Construction 6.2 on bits, from the labels, the routing faults, the failed audits
and the decoded dispute, given the bit `v` inspected. -/
def ruleBits (lP lN misP misN failP failN : Bool) (d : Option (List Bool × Bool × Bool))
    (v : Bool) : Bool :=
  bif misP && misN then false else bif misP then lN else bif misN then lP
  else bif lP == lN then lP
  else bif failP && failN then false else bif failP then lN else bif failN then lP
  else d.elim false fun o => bif o.2.1 == o.2.2 then false else bif v == o.2.1 then lP else lN

/-- A dispute on bits names the address `j` by a word of value `j + 1`, or by the empty word. -/
def DisputeRel {N : ℕ} : Option (List Bool × Bool × Bool) → Option (Fin N × (Advocate → Bool)) →
    Prop
  | none, none => True
  | some o, some (j, p) => value o.1 - 1 = j.val ∧ p .pos = o.2.1 ∧ p .neg = o.2.2
  | _, _ => False

/-- The address named on bits: the predecessor of the decoded label. -/
def addressBits (d : Option (List Bool × Bool × Bool)) : List Bool :=
  d.elim [] fun o => predBits o.1

theorem rule_eq_ruleBits {N : ℕ} (F : Findings N) {mP mN fP fN : Bool}
    (h₁ : mP = true ↔ F.misrouted .pos) (h₂ : mN = true ↔ F.misrouted .neg)
    (h₃ : fP = true ↔ F.failed .pos) (h₄ : fN = true ↔ F.failed .neg)
    {d : Option (List Bool × Bool × Bool)} (hd : DisputeRel d F.dispute) (v : Bool) :
    F.rule v = ruleBits (F.label .pos) (F.label .neg) mP mN fP fN d v := by
  rw [Findings.rule, ruleBits]
  cases mP <;> cases mN <;> simp only [Bool.false_eq_true, false_iff, true_iff] at h₁ h₂ <;>
    simp only [h₁, h₂, and_self, and_true, and_false, ↓reduceIte, Bool.and_self,
      Bool.and_true, Bool.and_false, Bool.cond_true, Bool.cond_false]
  by_cases h₅ : F.label .pos = F.label .neg
  · simp only [h₅, ↓reduceIte, beq_self_eq_true, Bool.cond_true]
  have h₅' : (F.label .pos == F.label .neg) = false := by simpa using h₅
  simp only [h₅, h₅', ↓reduceIte, Bool.cond_false]
  cases fP <;> cases fN <;> simp only [Bool.false_eq_true, false_iff, true_iff] at h₃ h₄ <;>
    simp only [h₃, h₄, and_self, and_true, and_false, ↓reduceIte, Bool.and_self,
      Bool.and_true, Bool.and_false, Bool.cond_true, Bool.cond_false]
  rcases d with _ | ⟨w, bP, bN⟩ <;> rcases hF : F.dispute with _ | ⟨j, p⟩ <;> rw [hF] at hd <;>
    simp only [DisputeRel] at hd
  · rfl
  · obtain ⟨-, hp, hn⟩ := hd
    simp only [Option.elim, hp, hn]
    by_cases h₆ : bP = bN
    · simp only [h₆, ↓reduceIte, beq_self_eq_true, Bool.cond_true]
    · have h₆' : (bP == bN) = false := by simpa using h₆
      simp only [h₆, h₆', ↓reduceIte, Bool.cond_false]
      by_cases h₇ : v = bP
      · simp only [h₇, ↓reduceIte, beq_self_eq_true, Bool.cond_true]
      · have h₇' : (v == bP) = false := by simpa using h₇
        simp only [h₇, h₇', ↓reduceIte, Bool.cond_false]

theorem value_addressBits {N : ℕ} [NeZero N] (F : Findings N)
    {d : Option (List Bool × Bool × Bool)} (hd : DisputeRel d F.dispute) :
    value (addressBits d) = F.address.val := by
  rw [Findings.address]
  rcases d with _ | ⟨w, bP, bN⟩ <;> rcases hF : F.dispute with _ | ⟨j, p⟩ <;> rw [hF] at hd <;>
    simp only [DisputeRel] at hd
  · rfl
  · simp only [addressBits, Option.elim, value_predBits, Option.map_some, Option.getD_some]
    exact hd.1

/-- The decoder's output is kept when it names an address below `N`, written as `Nb`. -/
def checkAddress (Nb : List Bool) (o : List Bool × Bool × Bool) :
    Option (List Bool × Bool × Bool) :=
  bif ltBits (padTo (Nb.length + o.1.length) Nb) (padTo (Nb.length + o.1.length) o.1) then none
  else some o

theorem disputeRel_checkAddress {N : ℕ} (hN : 1 ≤ N) {Nb : List Bool} (hNb : value Nb = N)
    (o : Option (List Bool × Bool × Bool)) :
    DisputeRel (o.bind (checkAddress Nb))
      ((o.bind (toAddress N)).map fun r => (r.1, Advocate.pair .pos r.2.1 r.2.2)) := by
  rcases o with _ | ⟨w, bP, bN⟩
  · trivial
  have hlt : ltBits (padTo (Nb.length + w.length) Nb) (padTo (Nb.length + w.length) w) =
      decide (N < value w) := by
    rw [ltBits_eq (by rw [length_padTo (by omega), length_padTo (by omega)]), value_padTo,
      value_padTo, hNb]
  simp only [Option.bind_some, checkAddress, hlt, toAddress]
  by_cases h : N < value w
  · have h' : ¬value w - 1 < N := by omega
    simp [h, h', DisputeRel]
  · have h' : value w - 1 < N := by omega
    simp [h, h', DisputeRel, Advocate.pair]

/-! ### The selected trial on bits -/

/-- `firstUnmarked` on numbers. -/
def firstUnmarkedNat (c d : ℕ) : ℕ := if c ≠ 0 ∧ d ≠ 0 then 0 else if c ≠ 1 ∧ d ≠ 1 then 1 else 2

theorem firstUnmarkedNat_eq (c d : Fin 3) :
    firstUnmarkedNat c.val d.val = (firstUnmarked c d).val := by
  revert c d; decide

/-- The number `3h + s` of the trial selected by the two headers. -/
def selectBits (M : ℕ) (H H' : HeaderBits) : ℕ :=
  (H.2.2.2 + H'.2.2.2) % M * 3 +
    firstUnmarkedNat (H.2.1.getD ((H.2.2.2 + H'.2.2.2) % M) 0)
      (H'.2.1.getD ((H.2.2.2 + H'.2.2.2) % M) 0)

theorem selectBits_eq {M q : ℕ} (H H' : Header M q) :
    selectBits M (headerBits H) (headerBits H') =
      (selectTrial H.marks H'.marks H.sel H'.sel).1.val * 3 +
        (selectTrial H.marks H'.marks H.sel H'.sel).2.val := by
  have hv : (H.sel.val + H'.sel.val) % M = (H.sel + H'.sel).val := (Fin.val_add _ _).symm
  simp only [selectBits, headerBits, selectTrial]
  rw [hv, getD_ofFn_val, getD_ofFn_val, firstUnmarkedNat_eq]

/-! ### Running time -/

section Time

variable {α : Type} [Coded α]

/-- A table access: the bit of the memory at the address written by a word. -/
@[fun_prop]
theorem Machine.Feasible.read {w : Memory × α → List Bool} (hw : Feasible w) :
    Feasible fun x => x.1 (value (w x)) :=
  Feasible.lookup (Feasible.raw hw)

theorem readProbe_base : Feasible fun x : Memory × ((ℕ × ℕ × ℕ × ℕ) × List Bool) =>
    TrulyConcurrentDebate.readProbe x.1 x.2.1.1 x.2.1.2.1 x.2.1.2.2.1 x.2.2 x.2.1.2.2.2 := by
  unfold TrulyConcurrentDebate.readProbe
  fun_prop

@[fun_prop]
theorem Machine.Feasible.readProbe {L q E κ : Memory × α → ℕ} {ρ : Memory × α → List Bool}
    (hL : Feasible L) (hq : Feasible q) (hE : Feasible E) (hρ : Feasible ρ) (hκ : Feasible κ) :
    Feasible fun x => TrulyConcurrentDebate.readProbe x.1 (L x) (q x) (E x) (ρ x) (κ x) :=
  readProbe_base.comp (f := fun x => ((L x, q x, E x, κ x), ρ x)) (by fun_prop)

@[fun_prop]
theorem Machine.Feasible.readAccept {L : Memory × α → ℕ} {ρ v : Memory × α → List Bool}
    (hL : Feasible L) (hρ : Feasible ρ) (hv : Feasible v) :
    Feasible fun x => TrulyConcurrentDebate.readAccept x.1 (L x) (ρ x) (v x) := by
  unfold TrulyConcurrentDebate.readAccept
  fun_prop

@[fun_prop]
theorem Machine.Feasible.routedBits {L q r k W κ : Memory × α → ℕ}
    {e : Memory × α → ExchangeBits} (hL : Feasible L) (hq : Feasible q) (hr : Feasible r)
    (hk : Feasible k) (hW : Feasible W) (he : Feasible e) (hκ : Feasible κ) :
    Feasible fun x => TrulyConcurrentDebate.routedBits x.1 (L x) (q x) (r x) (k x) (W x) (e x)
      (κ x) := by
  unfold TrulyConcurrentDebate.routedBits
  fun_prop

@[fun_prop]
theorem Machine.Feasible.answerBits {L q r k W κ : Memory × α → ℕ}
    {e : Memory × α → ExchangeBits} {b : Memory × α → Bool} {σ : Memory × α → List Bool}
    (hL : Feasible L) (hq : Feasible q) (hr : Feasible r) (hk : Feasible k) (hW : Feasible W)
    (he : Feasible e) (hb : Feasible b) (hσ : Feasible σ) (hκ : Feasible κ) :
    Feasible fun x => TrulyConcurrentDebate.answerBits x.1 (L x) (q x) (r x) (k x) (W x) (e x)
      (b x) (σ x) (κ x) := by
  unfold TrulyConcurrentDebate.answerBits
  fun_prop

@[fun_prop]
theorem Machine.Feasible.passesBits {L q r k W κ : Memory × α → ℕ}
    {e : Memory × α → ExchangeBits} {b : Memory × α → Bool} {σ : Memory × α → List Bool}
    (hL : Feasible L) (hq : Feasible q) (hr : Feasible r) (hk : Feasible k) (hW : Feasible W)
    (he : Feasible e) (hb : Feasible b) (hσ : Feasible σ) (hκ : Feasible κ) :
    Feasible fun x => TrulyConcurrentDebate.passesBits x.1 (L x) (q x) (r x) (k x) (W x) (e x)
      (b x) (σ x) (κ x) := by
  unfold TrulyConcurrentDebate.passesBits
  fun_prop

theorem misroutedBits_base :
    Feasible fun x : Memory × ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (HeaderBits × List ExchangeBits)) =>
      TrulyConcurrentDebate.misroutedBits x.1 x.2.1.1 x.2.1.2.1 x.2.1.2.2.1 x.2.1.2.2.2.1
        x.2.1.2.2.2.2.1 x.2.1.2.2.2.2.2 x.2.2.1 x.2.2.2 := by
  unfold TrulyConcurrentDebate.misroutedBits
  fun_prop

@[fun_prop]
theorem Machine.Feasible.misroutedBits {M L q r k W : Memory × α → ℕ}
    {H : Memory × α → HeaderBits} {xs : Memory × α → List ExchangeBits} (hM : Feasible M)
    (hL : Feasible L) (hq : Feasible q) (hr : Feasible r) (hk : Feasible k) (hW : Feasible W)
    (hH : Feasible H) (hxs : Feasible xs) :
    Feasible fun x => TrulyConcurrentDebate.misroutedBits x.1 (M x) (L x) (q x) (r x) (k x)
      (W x) (H x) (xs x) :=
  misroutedBits_base.comp (f := fun x => ((M x, L x, q x, r x, k x, W x), (H x, xs x)))
    (by fun_prop)

theorem failedBits_base :
    Feasible fun x : Memory × ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) ×
        ((HeaderBits × HeaderBits) × (List ExchangeBits × List ExchangeBits))) =>
      TrulyConcurrentDebate.failedBits x.1 x.2.1.1 x.2.1.2.1 x.2.1.2.2.1 x.2.1.2.2.2.1
        x.2.1.2.2.2.2.1 x.2.1.2.2.2.2.2.1 x.2.1.2.2.2.2.2.2 x.2.2.1.1 x.2.2.1.2 x.2.2.2.1
        x.2.2.2.2 := by
  unfold TrulyConcurrentDebate.failedBits
  fun_prop

@[fun_prop]
theorem Machine.Feasible.failedBits {M L q r k W m : Memory × α → ℕ}
    {H H' : Memory × α → HeaderBits} {xs xs' : Memory × α → List ExchangeBits}
    (hM : Feasible M) (hL : Feasible L) (hq : Feasible q) (hr : Feasible r) (hk : Feasible k)
    (hW : Feasible W) (hm : Feasible m) (hH : Feasible H) (hH' : Feasible H')
    (hxs : Feasible xs) (hxs' : Feasible xs') :
    Feasible fun x => TrulyConcurrentDebate.failedBits x.1 (M x) (L x) (q x) (r x) (k x)
      (W x) (m x) (H x) (H' x) (xs x) (xs' x) :=
  failedBits_base.comp
    (f := fun x => ((M x, L x, q x, r x, k x, W x, m x), ((H x, H' x), (xs x, xs' x))))
    (by fun_prop)

theorem ruleBits_base :
    Feasible fun x : Memory × ((Bool × Bool × Bool × Bool × Bool × Bool × Bool) ×
        Option (List Bool × Bool × Bool)) =>
      TrulyConcurrentDebate.ruleBits x.2.1.1 x.2.1.2.1 x.2.1.2.2.1 x.2.1.2.2.2.1
        x.2.1.2.2.2.2.1 x.2.1.2.2.2.2.2.1 x.2.2 x.2.1.2.2.2.2.2.2 := by
  unfold TrulyConcurrentDebate.ruleBits
  fun_prop

@[fun_prop]
theorem Machine.Feasible.ruleBits {lP lN mP mN fP fN v : Memory × α → Bool}
    {d : Memory × α → Option (List Bool × Bool × Bool)} (h₁ : Feasible lP) (h₂ : Feasible lN)
    (h₃ : Feasible mP) (h₄ : Feasible mN) (h₅ : Feasible fP) (h₆ : Feasible fN)
    (hd : Feasible d) (hv : Feasible v) :
    Feasible fun x => TrulyConcurrentDebate.ruleBits (lP x) (lN x) (mP x) (mN x) (fP x) (fN x)
      (d x) (v x) :=
  ruleBits_base.comp (f := fun x => ((lP x, lN x, mP x, mN x, fP x, fN x, v x), d x))
    (by fun_prop)

@[fun_prop]
theorem Machine.Feasible.addressBits {d : Memory × α → Option (List Bool × Bool × Bool)}
    (hd : Feasible d) : Feasible fun x => TrulyConcurrentDebate.addressBits (d x) := by
  unfold TrulyConcurrentDebate.addressBits
  fun_prop

@[fun_prop]
theorem Machine.Feasible.checkAddress {Nb : Memory × α → List Bool}
    {o : Memory × α → List Bool × Bool × Bool} (hNb : Feasible Nb) (ho : Feasible o) :
    Feasible fun x => TrulyConcurrentDebate.checkAddress (Nb x) (o x) := by
  unfold TrulyConcurrentDebate.checkAddress
  fun_prop

@[fun_prop]
theorem Machine.Feasible.firstUnmarkedNat {c d : Memory × α → ℕ} (hc : Feasible c)
    (hd : Feasible d) : Feasible fun x => TrulyConcurrentDebate.firstUnmarkedNat (c x) (d x) := by
  unfold TrulyConcurrentDebate.firstUnmarkedNat
  fun_prop

@[fun_prop]
theorem Machine.Feasible.selectBits {M : Memory × α → ℕ} {H H' : Memory × α → HeaderBits}
    (hM : Feasible M) (hH : Feasible H) (hH' : Feasible H') :
    Feasible fun x => TrulyConcurrentDebate.selectBits (M x) (H x) (H' x) := by
  unfold TrulyConcurrentDebate.selectBits
  fun_prop

end Time

end TrulyConcurrentDebate
