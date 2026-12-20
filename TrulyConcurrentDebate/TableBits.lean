module

public import TrulyConcurrentDebate.BinarySketch
public import TrulyConcurrentDebate.CircuitTest
public import TrulyConcurrentDebate.Table

/-!
# Valid tables on bits

The tables of Construction 5.1 written as lists of bits, and a decision procedure for the valid
tables that runs in polynomial time. With Proposition 5.3 this gives the tested tables used by the
explicit constructions of §6 and §7.

A table lists its rows in the order of their addresses, and in each row the encoded bits in the
order of the points and the vectors. The rows are encoded with `revCode`, in which the last raw bit
is the constant coefficient. So the bit at the point zero and the vector `(0, …, 0, 1)` is the last
raw bit of the row.

The proof of Lemma 5.2 decides validity by decoding: "To check an encoded row, read the basis
entries, interpolate, check binary coefficients and re-encode. To recover the candidate word `x`,
decode `b, σ` from the first row. For address `j` choose a seed `v` whose first coarse map has
`A = 1` and `B = ι(j)` … Read the corresponding parity in row `s = v ⊕ σ` … Recover all of `x` this
way, check `f(x) = b`, recompute all rows, and reject on any discrepancy". Here the label and the
shift are not decoded but tried in turn, which is polynomial since the shift has `O(log N)` bits,
and the bit `x_j` is read directly from the table as the last raw bit of a row whose maps all have
`A = 1` and `B = ι(j)`.
-/

@[expose] public section

namespace TrulyConcurrentDebate

open Machine BitField

/-! ### The field elements zero and one -/

namespace BitField

theorem add_zero_left {u : List Bool} {d : ℕ} (hu : u.length = d) : add (zero d) u = u := by
  subst hu
  induction u with
  | nil => rfl
  | cons b u ih =>
    simp only [add, zero, List.length_cons, List.replicate_succ, List.zipWith_cons_cons,
      Bool.false_xor] at ih ⊢
    rw [ih]

theorem add_zero_right {u : List Bool} {d : ℕ} (hu : u.length = d) : add u (zero d) = u := by
  rw [add, List.zipWith_comm]
  simp only [Bool.xor_comm]
  exact add_zero_left hu

theorem shift_zero {p : List Bool} (hp : 1 ≤ p.length) :
    shift p (zero p.length) = zero p.length := by
  obtain ⟨d, hd⟩ : ∃ d, p.length = d + 1 := ⟨p.length - 1, by omega⟩
  rw [hd, shift, zero, List.replicate_succ]
  simp only [List.headD_cons, Bool.false_eq_true, ite_false, List.tail_cons]
  exact (List.replicate_succ' ..).symm

theorem mul_zero {p : List Bool} (hp : 1 ≤ p.length) (u : List Bool) :
    mul p u (zero p.length) = zero p.length := by
  rw [mul]
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [List.foldl_cons]
    convert ih using 2
    split <;> simp only [shift_zero hp, add_zero_left (length_zero _)]

theorem foldl_replicate_false {p v : List Bool} (hp : 1 ≤ p.length) (n : ℕ) :
    (List.replicate n false).foldl (fun a b => if b then add (shift p a) v else shift p a)
      (zero p.length) = zero p.length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons]
    simp only [Bool.false_eq_true, ite_false, shift_zero hp]
    exact ih

theorem mul_one_left {p v : List Bool} (hp : 1 ≤ p.length) (hv : v.length = p.length) :
    mul p (one p.length) v = v := by
  rw [mul, one, List.foldl_append, foldl_replicate_false hp]
  simp only [List.foldl_cons, List.foldl_nil, ite_true, shift_zero hp]
  exact add_zero_left hv

theorem pow_one_left {p : List Bool} (hp : 1 ≤ p.length) (e : List Bool) :
    pow p (one p.length) e = one p.length := by
  rw [pow]
  induction e with
  | nil => rfl
  | cons b e ih =>
    rw [List.foldr_cons, ih]
    have h := mul_one_left hp (length_one hp)
    split <;> simp only [h]

theorem eval_zero_cons {p : List Bool} (hp : 1 ≤ p.length) (c : Bool) (u : List Bool) :
    eval p (zero p.length) (c :: u) = if c then one p.length else zero p.length := by
  rw [eval, List.foldr_cons]
  simp only [mul_zero hp, add_zero_left (length_one hp)]

theorem foldr_xor_replicate (n : ℕ) (a : Bool) :
    (List.replicate n false).foldr xor a = a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.foldr_cons, ih, Bool.false_xor]

theorem inner_one {d : ℕ} (hd : 1 ≤ d) (c : Bool) :
    inner (one d) (if c then one d else zero d) = c := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hz : zero (e + 1) = List.replicate e false ++ [false] := List.replicate_succ' ..
  cases c
  · simp only [Bool.false_eq_true, ite_false, inner, one, Nat.add_sub_cancel, hz]
    rw [List.zipWith_append (by simp), List.foldr_append]
    simp [foldr_xor_replicate]
  · simp only [ite_true, inner, one, Nat.add_sub_cancel]
    rw [List.zipWith_append (by simp), List.foldr_append]
    simp [foldr_xor_replicate]

theorem bits_zero (d : ℕ) : bits d 0 = zero d := by
  have h : Nat.testBit 0 = fun _ => false := funext Nat.zero_testBit
  rw [bits, zero, h, List.map_const', List.length_range]

end BitField

/-! ### The last raw bit of an encoded row -/

/-- The vector `(0, …, 0, 1)`. -/
def lastVector (c : ℕ) : Fin c → ZMod 2 := fun i => if i.val + 1 = c then 1 else 0

theorem vectorWord_lastVector {c : ℕ} (hc : 1 ≤ c) : vectorWord (lastVector c) = one c := by
  obtain ⟨e, rfl⟩ : ∃ e, c = e + 1 := ⟨c - 1, by omega⟩
  rw [vectorWord, List.ofFn_succ', one, Nat.add_sub_cancel, List.concat_eq_append]
  congr 1
  · rw [← List.ofFn_const]
    refine congrArg List.ofFn (funext fun i => ?_)
    have : i.val ≠ e := i.isLt.ne
    simp [lastVector, this]
  · simp [lastVector]

/-- The constant coefficient is the value at zero. The encoded bit at the point zero and the
vector `(0, …, 0, 1)` is the first coefficient. -/
theorem encodeBits_zero {k : ℕ} (hk : 1 ≤ k) (c : Bool) (u : List Bool) :
    encodeBits k (c :: u) 0 (one (codeDegree k)) = c := by
  obtain ⟨hlen, -⟩ := codeModulus_spec hk
  have hp : 1 ≤ (codeModulus k).length := hlen ▸ codeDegree_pos hk
  rw [encodeBits, bits_zero, ← hlen, eval_zero_cons hp]
  exact inner_one hp c

/-- The place at the point zero and the vector `(0, …, 0, 1)`. -/
def lastPlace (k : ℕ) (hk : 1 ≤ k) : Place k := (⟨0, by omega⟩, lastVector _)

/-- In the reversed code the bit at `lastPlace` is the last raw bit. -/
theorem enc_revCode_lastPlace {k : ℕ} (hk : 1 ≤ k) (u : Fin k → Bool) :
    (revCode k hk).enc u (lastPlace k hk) = u ⟨k - 1, by omega⟩ := by
  rw [enc_revCode, lastPlace, vectorWord_lastVector (codeDegree_pos hk)]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append]
  exact encodeBits_zero hk _ _

/-- The bit of a table at `lastPlace` is the last raw field of the row. -/
theorem table_lastPlace {m n : ℕ} {T : Type} (hk : 1 ≤ 1 + m + n) (hn : 1 ≤ n) (b : Bool)
    (σ : Word m) (R : T → Word n) (t : T) :
    table (revCode (1 + m + n) hk) b σ R (t, lastPlace _ hk) = R t ⟨n - 1, by omega⟩ := by
  rw [table, enc_revCode_lastPlace]
  have h : (⟨1 + m + n - 1, by omega⟩ : Fin (1 + m + n)) = Fin.natAdd (1 + m) ⟨n - 1, by omega⟩ :=
    Fin.ext (by simp; omega)
  rw [h, rowBits_field]

/-! ### Numbers below a bound -/

/-- The number written by `w`, or `B` if it is larger. The bound keeps the computation polynomial,
since numbers are written in unary. -/
def valueCap (B : ℕ) (w : List Bool) : ℕ :=
  w.foldr (fun b acc => min B ((bif b then 1 else 0) + 2 * acc)) 0

theorem valueCap_eq (B : ℕ) (w : List Bool) : valueCap B w = min B (value w) := by
  induction w with
  | nil => simp [valueCap, value]
  | cons b w ih =>
    rw [valueCap, List.foldr_cons, ← valueCap, ih, value]
    cases b <;> simp only [Bool.cond_false, Bool.cond_true, Bool.toNat_false, Bool.toNat_true] <;>
      omega

theorem valueCap_of_lt {B : ℕ} {w : List Bool} (h : value w < B) : valueCap B w = value w := by
  rw [valueCap_eq]; omega

theorem valueCap_of_length {r : ℕ} {w : List Bool} (h : w.length = r) :
    valueCap (2 ^ r) w = value w :=
  valueCap_of_lt (h ▸ value_lt_two_pow w)

section Time

variable {α : Type} [Coded α]

@[fun_prop]
theorem Machine.Feasible.valueCap {B : Memory × α → ℕ} {w : Memory × α → List Bool}
    (hB : Feasible B) (hw : Feasible w) :
    Feasible fun x => TrulyConcurrentDebate.valueCap (B x) (w x) := by
  unfold TrulyConcurrentDebate.valueCap
  have hB' : Feasible fun y : Memory × (α × (Bool × ℕ)) => B (y.1, y.2.1) :=
    hB.comp (f := fun y : Memory × (α × (Bool × ℕ)) => y.2.1) (by fun_prop)
  have h₂ : Feasible fun y : Memory × (α × (Bool × ℕ)) =>
      (bif y.2.2.1 then 1 else 0) + 2 * y.2.2.2 := by fun_prop
  refine Feasible.foldr
    (h := fun x (b : Bool) (acc : ℕ) => Min.min (B x) ((bif b then 1 else 0) + 2 * acc))
    (hB'.min h₂) hw (.const 0) (fun x => B x + 1) (by fun_prop) fun x v _ => ?_
  rw [size_nat]
  cases v with
  | nil => simp
  | cons b v => rw [List.foldr_cons]; omega

end Time

/-! ### Tables as lists -/

theorem list_rowBits {m n : ℕ} (b : Bool) (σ : Word m) (u : Word n) :
    (rowBits b σ u).list = b :: (σ.list ++ u.list) := by
  simp only [rowBits, Word.list, List.ofFn_fin_append, List.append_assoc]
  rfl

/-- The encoded bits of a raw row `u`, point after point and vector after vector. Here `Q` is the
number `2^c` of vectors. -/
def encRow (k Q : ℕ) (u : List Bool) : List Bool :=
  (List.range (2 * k)).flatMap fun a => (List.range Q).map fun y =>
    encodeBits k u.reverse a (bits (codeDegree k) y)

theorem length_encRow (k Q : ℕ) (u : List Bool) : (encRow k Q u).length = 2 * k * Q :=
  length_flatMap_range (fun a => by simp) _

theorem getD_encRow {k Q a y : ℕ} (u : List Bool) (ha : a < 2 * k) (hy : y < Q) :
    (encRow k Q u).getD (a * Q + y) false = encodeBits k u.reverse a (bits (codeDegree k) y) := by
  rw [encRow, getD_flatMap (fun a => by simp) ha hy, List.getD_eq_getElem _ _ (by simpa using hy),
    List.getElem_map, List.getElem_range]

/-- A table with `P = 2^r` rows. The row with address `s` encodes the label `b`, the shift `σ` and
the raw fields `raw s`. -/
def tableList (k Q P r : ℕ) (b : Bool) (σ : List Bool) (raw : List Bool → List Bool) : List Bool :=
  (List.range P).flatMap fun s => encRow k Q (b :: (σ ++ raw (bits r s)))

theorem length_tableList (k Q P r : ℕ) (b : Bool) (σ : List Bool) (raw : List Bool → List Bool) :
    (tableList k Q P r b σ raw).length = P * (2 * k * Q) :=
  length_flatMap_range (fun _ => length_encRow _ _ _) _

/-! ### The order of the bits of a table -/

/-- A word as the number that it writes. -/
noncomputable def wordEquiv (r : ℕ) : Word r ≃ Fin (2 ^ r) :=
  Equiv.ofBijective (fun t => ⟨value t.list, by simpa using value_lt_two_pow t.list⟩) (by
    refine Function.Injective.bijective_of_nat_card_le (fun t t' h => ?_) ?_
    · exact Word.list_injective (value_injective (by simp) (Fin.mk.inj_iff.mp h))
    · simp [Nat.card_eq_fintype_card])

theorem zmod_two_eq_of_decide {a b : ZMod 2} (h : decide (a = 1) = decide (b = 1)) : a = b := by
  revert a b; decide

/-- A vector over `𝔽₂` as the number that its bits write. -/
noncomputable def vectorEquiv (c : ℕ) : (Fin c → ZMod 2) ≃ Fin (2 ^ c) :=
  Equiv.ofBijective (fun y => ⟨value (vectorWord y), by
      simpa [vectorWord] using value_lt_two_pow (vectorWord y)⟩) (by
    refine Function.Injective.bijective_of_nat_card_le (fun y y' h => ?_) ?_
    · have h' := value_injective (by simp [vectorWord]) (Fin.mk.inj_iff.mp h)
      exact funext fun i => zmod_two_eq_of_decide (congrFun (List.ofFn_injective h') i)
    · simp [Nat.card_eq_fintype_card])

/-- The number of a place, the point first. -/
noncomputable def placeEquiv (k : ℕ) : Place k ≃ Fin (2 * k * 2 ^ codeDegree k) :=
  ((Equiv.refl _).prodCongr (vectorEquiv _)).trans finProdFinEquiv

/-- The position of a bit in a table: rows in the order of their addresses, then the places. -/
noncomputable def tableEquiv {Row : Type} {r : ℕ} (er : Row ≃ Word r) (k : ℕ) :
    Row × Place k ≃ Fin (2 ^ r * (2 * k * 2 ^ codeDegree k)) :=
  ((er.trans (wordEquiv r)).prodCongr (placeEquiv k)).trans finProdFinEquiv

theorem tableEquiv_apply {Row : Type} {r : ℕ} (er : Row ≃ Word r) (k : ℕ) (t : Row)
    (a : Fin (2 * k)) (y : Fin (codeDegree k) → ZMod 2) :
    (tableEquiv er k (t, (a, y))).val = value (er t).list * (2 * k * 2 ^ codeDegree k) +
      (a.val * 2 ^ codeDegree k + value (vectorWord y)) := by
  simp only [tableEquiv, placeEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
    finProdFinEquiv_apply_val, Equiv.refl_apply, wordEquiv, vectorEquiv, Equiv.ofBijective_apply]
  ring

section Tables

variable {Row : Type} {r m n : ℕ} (er : Row ≃ Word r) (hk : 1 ≤ 1 + m + n)

/-- The table on bits agrees with the table of Construction 5.1. -/
theorem getD_tableList (b : Bool) (σ : Word m) (R : Row → Word n) (raw : List Bool → List Bool)
    (hR : ∀ t, (R t).list = raw (er t).list) (i : Row × Place (1 + m + n)) :
    (tableList (1 + m + n) (2 ^ codeDegree (1 + m + n)) (2 ^ r) r b σ.list raw).getD
      (tableEquiv er _ i) false = table (revCode _ hk) b σ R i := by
  obtain ⟨t, a, y⟩ := i
  have hy : value (vectorWord y) < 2 ^ codeDegree (1 + m + n) := by
    simpa [vectorWord] using value_lt_two_pow (vectorWord y)
  have hs : value (er t).list < 2 ^ r := by simpa using value_lt_two_pow (er t).list
  have ha : a.val * 2 ^ codeDegree (1 + m + n) + value (vectorWord y) <
      2 * (1 + m + n) * 2 ^ codeDegree (1 + m + n) := by
    refine lt_of_lt_of_le (Nat.add_lt_add_left hy _) ?_
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ a.isLt
  have hbits : bits r (value (er t).list) = (er t).list := by
    simpa using bits_value (er t).list
  have hvec : bits (codeDegree (1 + m + n)) (value (vectorWord y)) = vectorWord y := by
    simpa [vectorWord] using bits_value (vectorWord y)
  rw [tableEquiv_apply, tableList, getD_flatMap (fun _ => length_encRow _ _ _) hs ha,
    getD_encRow _ a.isLt hy, hbits, hvec, ← hR]
  change _ = (revCode _ hk).enc (rowBits b σ (R t)) (a, y)
  rw [enc_revCode]
  exact congrArg (fun l => encodeBits _ (List.reverse l) _ _) (list_rowBits b σ (R t)).symm

/-- A word is the table on bits exactly when its bits, in the order of `tableEquiv`, are the
table of Construction 5.1. -/
theorem list_eq_tableList_iff (b : Bool) (σ : Word m) (R : Row → Word n)
    (raw : List Bool → List Bool) (hR : ∀ t, (R t).list = raw (er t).list)
    (W : Word (2 ^ r * (2 * (1 + m + n) * 2 ^ codeDegree (1 + m + n)))) :
    W.list = tableList (1 + m + n) (2 ^ codeDegree (1 + m + n)) (2 ^ r) r b σ.list raw ↔
      W ∘ tableEquiv er _ = table (revCode _ hk) b σ R := by
  constructor
  · intro h
    funext i
    rw [Function.comp_apply, ← getD_tableList er hk b σ R raw hR i, ← h, Word.getD_list]
  · intro h
    refine List.ext_getElem (by rw [Word.length_list, length_tableList]) fun i h₁ h₂ => ?_
    rw [← List.getD_eq_getElem _ false h₁, ← List.getD_eq_getElem _ false h₂]
    obtain ⟨x, hx⟩ := (tableEquiv er _).surjective ⟨i, by simpa using h₁⟩
    have hi : i = (tableEquiv er _ x).val := by rw [hx]
    rw [hi, Word.getD_list, getD_tableList er hk b σ R raw hR x, ← congrFun h x]
    rfl

end Tables

/-! ### Reading the word from a table -/

/-- The bits read from a table, for each `j < N` the bit at the place `lastPlace` of the row with
address `rowOf j`. Here `Q = 2^c` and `P` bounds the row addresses. -/
def readList (N k Q P : ℕ) (rowOf : ℕ → List Bool) (y : List Bool) : List Bool :=
  (List.range N).map fun j =>
    y.getD (valueCap P (rowOf j) * (2 * k * Q) + valueCap Q (one (codeDegree k))) false

/-- **The decision of Lemma 5.2 on bits.** Try every label `b` and shift `σ`, read the candidate
word `x` from the table, "check `f(x) = b`, recompute all rows, and reject on any discrepancy". -/
def validList (N k Q P r m Pm : ℕ) (rowOf : List Bool → ℕ → List Bool)
    (raw : List Bool → List Bool → List Bool → List Bool) (g : List Bool → Bool) (y : List Bool) :
    Bool :=
  [false, true].any fun b => ((List.range Pm).map (bits m)).any fun σ =>
    g (readList N k Q P (rowOf σ) y) == b &&
      y == tableList k Q P r b σ fun s => raw s σ (readList N k Q P (rowOf σ) y)

theorem length_of_validList {N k Q P r m Pm : ℕ} {rowOf : List Bool → ℕ → List Bool}
    {raw : List Bool → List Bool → List Bool → List Bool} {g : List Bool → Bool} {y : List Bool}
    (h : validList N k Q P r m Pm rowOf raw g y = true) : y.length = P * (2 * k * Q) := by
  simp only [validList, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨b, -, σ, -, -, h⟩ := h
  rw [h]
  exact length_tableList _ _ _ _ _ _ _

section Decide

variable {Row : Type} {N r m n : ℕ} (er : Row ≃ Word r) (hk : 1 ≤ 1 + m + n) (hn : 1 ≤ n)
  {rawW : Word m → Row → Word N → Word n} {raw : List Bool → List Bool → List Bool → List Bool}
  (hraw : ∀ σ t x, (rawW σ t x).list = raw (er t).list σ.list x.list)
  {rowOf : List Bool → ℕ → List Bool} (hrow : ∀ σ : Word m, ∀ j < N, (rowOf σ.list j).length = r)
  (hlast : ∀ (σ : Word m) (x : Word N), ∀ j < N,
    (raw (rowOf σ.list j) σ.list x.list).getD (n - 1) false = x.list.getD j false)

include hraw hrow hlast hn in
/-- The bits read from a table for `x` and `σ` are those of `x`. -/
theorem readList_eq (b : Bool) (σ : Word m) (x : Word N)
    (W : Word (2 ^ r * (2 * (1 + m + n) * 2 ^ codeDegree (1 + m + n))))
    (hW : W ∘ tableEquiv er _ = table (revCode _ hk) b σ fun t => rawW σ t x) :
    readList N (1 + m + n) (2 ^ codeDegree (1 + m + n)) (2 ^ r) (rowOf σ.list) W.list = x.list := by
  refine List.ext_getElem (by simp [readList]) fun j h₁ h₂ => ?_
  have hj : j < N := by simpa [readList] using h₁
  simp only [readList, List.getElem_map, List.getElem_range]
  let t := er.symm (Word.ofList (rowOf σ.list j))
  have ht : (er t).list = rowOf σ.list j := by
    rw [Equiv.apply_symm_apply, Word.list_ofList (hrow σ j hj)]
  have hc := codeDegree_pos hk
  have hpos : valueCap (2 ^ r) (rowOf σ.list j) *
      (2 * (1 + m + n) * 2 ^ codeDegree (1 + m + n)) +
        valueCap (2 ^ codeDegree (1 + m + n)) (one (codeDegree (1 + m + n))) =
          (tableEquiv er _ (t, lastPlace _ hk)).val := by
    rw [tableEquiv_apply, lastPlace, vectorWord_lastVector hc, ht,
      valueCap_of_length (hrow σ j hj), valueCap_of_length (length_one hc)]
    simp
  rw [hpos, Word.getD_list, ← Function.comp_apply (f := W), hW, table_lastPlace hk hn,
    ← Word.getD_list (rawW σ t x) _ false, hraw, ht, hlast σ x j hj,
    List.getD_eq_getElem _ _ (by simpa using hj)]

include hraw hrow hlast hn in
/-- **Lemma 5.2**, the decision on bits. A word passes `validList` exactly when, read in the order
of `tableEquiv`, it is a valid table. -/
theorem validList_iff {g : List Bool → Bool} {g' : Word N → Bool} (hg : ∀ x, g x.list = g' x)
    (W : Word (2 ^ r * (2 * (1 + m + n) * 2 ^ codeDegree (1 + m + n)))) :
    validList N (1 + m + n) (2 ^ codeDegree (1 + m + n)) (2 ^ r) r m (2 ^ m) rowOf raw g W.list =
      true ↔ ValidTable (revCode _ hk) rawW g' (W ∘ tableEquiv er _) := by
  constructor
  · intro h
    simp only [validList, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨b, -, σl, hσl, hb, hW⟩ := h
    obtain ⟨s₀, -, rfl⟩ := List.mem_map.mp hσl
    set x' := readList N (1 + m + n) (2 ^ codeDegree (1 + m + n)) (2 ^ r) (rowOf (bits m s₀))
      W.list
    have hσ : (Word.ofList (bits m s₀) : Word m).list = bits m s₀ :=
      Word.list_ofList (by simp [bits])
    have hx : (Word.ofList x' : Word N).list = x' := Word.list_ofList (by simp [x', readList])
    refine ⟨Word.ofList x', Word.ofList (bits m s₀), ?_⟩
    rw [← hg, hx, hb]
    refine (list_eq_tableList_iff er hk b _ _ (fun row => raw row (bits m s₀) x') ?_ W).mp ?_
    · intro t
      rw [hraw, hσ, hx]
    · rw [hσ]
      exact hW
  · rintro ⟨x, σ, hW⟩
    have hW' := (list_eq_tableList_iff er hk (g' x) σ _ (fun s => raw s σ.list x.list)
      (fun t => hraw σ t x) W).mpr hW
    have hread := readList_eq er hk hn hraw hrow hlast (g' x) σ x W hW
    simp only [validList, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    refine ⟨g' x, by cases g' x <;> simp, σ.list, List.mem_map.mpr ⟨value σ.list, ?_, ?_⟩, ?_, ?_⟩
    · exact List.mem_range.mpr (by simpa using value_lt_two_pow σ.list)
    · simpa using bits_value σ.list
    · rw [hread, hg]
    · rw [hread]
      exact hW'

end Decide

/-! ### The fields of the two formats as lists -/

theorem list_shiftSeed {m : ℕ} (s σ : Word m) :
    (shiftSeed s σ).list = List.zipWith xor s.list σ.list :=
  List.ext_getElem (by simp) fun i h₁ h₂ => by simp [Word.list, shiftSeed]

theorem finProdFinEquiv_symm_mk {ℓ f : ℕ} (i : Fin ℓ) (j : Fin f)
    (h : i.val * f + j.val < ℓ * f) : finProdFinEquiv.symm ⟨i.val * f + j.val, h⟩ = (i, j) := by
  rw [Equiv.symm_apply_eq]
  exact Fin.ext (by simp only [finProdFinEquiv_apply_val]; ring)

theorem list_allFields {c ℓ f : ℕ} (C : Word c) (H : Fin ℓ → Word f) {H' : ℕ → List Bool}
    (hH : ∀ a, (H a).list = H' a) :
    (allFields C H).list = C.list ++ (List.range ℓ).flatMap H' := by
  rw [allFields, Word.list, List.ofFn_fin_append]
  congr 1
  rw [List.ofFn_mul]
  simp only [finProdFinEquiv_symm_mk]
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map, List.flatMap_def, List.ofFn_eq_map]
  exact congrArg List.flatten (List.map_congr_left fun a _ => hH a)

theorem list_twoFields {c f : ℕ} (C : Word c) (H H' : Word f) :
    (twoFields C H H').list = C.list ++ H.list ++ H'.list := by
  simp only [twoFields, Word.list, List.ofFn_fin_append]

/-- The masked sum `⨁_{a : w_a = 1} H_a` of blocks on bits. -/
def maskList (H : ℕ → List Bool) (ℓ f : ℕ) (w : List Bool) : List Bool :=
  (List.range f).map fun i => ((List.range ℓ).filter fun a => w.getD a false).foldr
    (fun a acc => xor ((H a).getD i false) acc) false

theorem list_maskedSum {ℓ f : ℕ} (H : Fin ℓ → Word f) {H' : ℕ → List Bool}
    (hH : ∀ a, (H a).list = H' a) (w : Word ℓ) :
    (maskedSum H w).list = maskList H' ℓ f w.list := by
  refine List.ext_getElem (by simp [maskList]) fun i h₁ h₂ => ?_
  have hi : i < f := by simpa using h₁
  rw [show (maskedSum H w).list[i] = maskedSum H w ⟨i, hi⟩ from List.getElem_ofFn ..]
  simp only [maskList, List.getElem_map, List.getElem_range, maskedSum, Finset.fold, Fin.univ_def,
    Finset.filter_val, Multiset.filter_coe, Multiset.map_coe, Multiset.coe_fold_r, List.foldr_map]
  rw [← List.map_coe_finRange_eq_range, List.filter_map, List.foldr_map]
  congr 1
  · funext a acc
    rw [← hH a]
    exact congrArg (xor · acc) (Word.getD_list (H a) ⟨i, hi⟩ false).symm
  · refine List.filter_congr fun a _ => ?_
    simp only [Function.comp_apply, Word.getD_list]
    cases w a <;> rfl

/-! ### The raw rows of the explicit sketch on bits -/

/-- The raw fields of `W^all` at the row `s` and the shift `σ`, from the seed `s ⊕ σ`. -/
def rawAll (pF pK : List Bool) (R R' k : ℕ) (s σ x : List Bool) : List Bool :=
  SketchBits.coarseList pF R (List.zipWith xor s σ) x ++
    (List.range pF.length).flatMap fun a =>
      SketchBits.fineList pF pK R R' k (List.zipWith xor s σ) a x

/-- The masked sum of the fine blocks at the seed `v` and the mask `w`. -/
def fineMask (pF pK : List Bool) (R R' k : ℕ) (v x w : List Bool) : List Bool :=
  maskList (fun a => SketchBits.fineList pF pK R R' k v a x) pF.length
    (R' * (k + pF.length + pK.length)) w

/-- The raw fields of `W^mask` at the row `(s, w)`, written `s ++ w`, and the shift `σ`. -/
def rawMask (pF pK : List Bool) (R R' k m : ℕ) (row σ x : List Bool) : List Bool :=
  SketchBits.coarseList pF R (List.zipWith xor (row.take m) σ) x ++
    fineMask pF pK R R' k (List.zipWith xor (row.take m) σ) x (row.drop m) ++
    fineMask pF pK R R' k (List.zipWith xor (row.take m) σ) x (row.drop m)

theorem length_coarseList (pF : List Bool) (R : ℕ) (v x : List Bool) :
    (SketchBits.coarseList pF R v x).length = R * pF.length :=
  length_flatMap_range (fun _ => by simp) R

theorem length_fineList {pF pK : List Bool} (hb : 1 ≤ pK.length) {R R' k : ℕ} {v : List Bool}
    (hu : (SketchBits.point pF.length R v).length = pK.length) (a : ℕ) (x : List Bool) :
    (SketchBits.fineList pF pK R R' k v a x).length = R' * (k + pF.length + pK.length) :=
  length_flatMap_range (fun _ => length_triple hb hu _ _) R'

section Agreement

variable {N ℓ b R R' k : ℕ} [NeZero ℓ] {pF pK : List Bool}

theorem list_coarse_binarySketch (hF : pF.length = ℓ) (v : Word (2 * ℓ * R + b)) (x : Word N) :
    ((binarySketch N ℓ b R R' k pF pK).coarse v x).list =
      SketchBits.coarseList pF R v.list x.list :=
  Word.list_ofList (by rw [length_coarseList, hF])

theorem list_fine_binarySketch (hF : pF.length = ℓ) (hK : pK.length = b) (hb : 1 ≤ b)
    (v : Word (2 * ℓ * R + b)) (a : Fin ℓ) (x : Word N) :
    ((binarySketch N ℓ b R R' k pF pK).fine v a x).list =
      SketchBits.fineList pF pK R R' k v.list a.val x.list := by
  subst hF hK
  exact Word.list_ofList (length_fineList hb (length_point (Word.length_list v)) _ _)

theorem list_allRaw_binarySketch (hF : pF.length = ℓ) (hK : pK.length = b) (hb : 1 ≤ b)
    (σ t : Word (2 * ℓ * R + b)) (x : Word N) :
    (allRaw (binarySketch N ℓ b R R' k pF pK) σ t x).list =
      rawAll pF pK R R' k t.list σ.list x.list := by
  rw [allRaw, list_allFields _ _ (H' := fun a => SketchBits.fineList pF pK R R' k
      (shiftSeed t σ).list a x.list) fun a => list_fine_binarySketch hF hK hb _ a x,
    list_coarse_binarySketch hF, rawAll, list_shiftSeed, hF]

theorem list_maskRaw_binarySketch (hF : pF.length = ℓ) (hK : pK.length = b) (hb : 1 ≤ b)
    (σ s : Word (2 * ℓ * R + b)) (w : Word ℓ) (x : Word N) :
    (maskRaw (binarySketch N ℓ b R R' k pF pK) σ (s, w) x).list =
      rawMask pF pK R R' k (2 * ℓ * R + b) (s.list ++ w.list) σ.list x.list := by
  have hm := List.take_left' (l₂ := w.list) (Word.length_list s)
  have hd := List.drop_left' (l₂ := w.list) (Word.length_list s)
  rw [maskRaw, list_twoFields, list_coarse_binarySketch hF,
    list_maskedSum _ (H' := fun a => SketchBits.fineList pF pK R R' k
      (shiftSeed s σ).list a x.list) fun a => list_fine_binarySketch hF hK hb _ a x,
    rawMask, hm, hd, fineMask,
    list_shiftSeed, hF, hK]

end Agreement

/-! ### The seed that reads one bit of the word -/

/-- The seed whose `R` maps all have `A = 1` and `B = ι(j)`, with the point `u = 1`. At the top
level every map retains the address `j` alone, and the fingerprint of `{j}` is `1`. -/
def seedFor (ℓ R b j : ℕ) : List Bool :=
  ((List.range R).flatMap fun _ => one ℓ ++ SketchBits.labelBits ℓ j) ++ one b

section Seed

variable {ℓ R b : ℕ} (hℓ : 1 ≤ ℓ) (hb : 1 ≤ b) (j : ℕ)

include hℓ in
theorem length_maps (j : ℕ) :
    ((List.range R).flatMap fun _ => one ℓ ++ SketchBits.labelBits ℓ j).length = R * (2 * ℓ) :=
  length_flatMap_range
    (fun _ => by rw [List.length_append, length_one hℓ, length_labelBits]; ring) R

include hℓ hb in
theorem length_seedFor : (seedFor ℓ R b j).length = 2 * ℓ * R + b := by
  rw [seedFor, List.length_append, length_maps hℓ, length_one hb]
  ring

include hℓ hb in
theorem maps_seedFor {i : ℕ} (hi : i < R) :
    SketchBits.mapA ℓ (seedFor ℓ R b j) i = one ℓ ∧
      SketchBits.mapB ℓ (seedFor ℓ R b j) i = SketchBits.labelBits ℓ j := by
  have hle := Nat.mul_le_mul_left (2 * ℓ) hi
  rw [Nat.mul_succ] at hle
  have hL : ((List.range R).flatMap fun _ => one ℓ ++ SketchBits.labelBits ℓ j).length =
      2 * ℓ * R := by rw [length_maps hℓ]; ring
  have h : ((seedFor ℓ R b j).drop (2 * ℓ * i)).take (2 * ℓ) =
      one ℓ ++ SketchBits.labelBits ℓ j := by
    rw [seedFor, List.drop_append_of_le_length (by rw [hL]; omega),
      List.take_append_of_le_length (by rw [List.length_drop, hL]; omega), mul_comm (2 * ℓ) i,
      take_drop_flatMap (fun _ => by rw [List.length_append, length_one hℓ, length_labelBits]; ring)
        hi]
  rw [mapA_append_mapB] at h
  exact List.append_inj h (by rw [length_one hℓ]; exact length_mapA (length_seedFor hℓ hb j) hi)

include hℓ in
theorem point_seedFor : SketchBits.point ℓ R (seedFor ℓ R b j) = one b := by
  rw [SketchBits.point, seedFor, List.drop_left' (by rw [length_maps hℓ]; ring)]

end Seed

theorem filter_range_eq_single {N j : ℕ} (hj : j < N) (p : ℕ → Bool) (c : Bool)
    (hp : ∀ i < N, p i = (decide (i = j) && c)) :
    (List.range N).filter p = if c then [j] else [] := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [List.range_succ, List.filter_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · rw [ih h fun i hi => hp i (by omega)]
      have : N ≠ j := by omega
      simp [hp N (by omega), this]
    · subst h
      rw [List.filter_eq_nil_iff.mpr fun a ha => by
        have := List.mem_range.mp ha
        simp [hp a (by omega), show a ≠ j by omega]]
      rw [List.nil_append, List.filter_singleton, hp j (by omega)]
      cases c <;> simp

theorem all_not_add {u v : List Bool} (h : u.length = v.length) :
    (add u v).all (!·) = (u == v) := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [add]
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons c v =>
      simp only [add, List.zipWith_cons_cons, List.all_cons, List.cons_beq_cons] at ih ⊢
      rw [ih (by simpa using h)]
      cases a <;> cases c <;> simp

theorem retainsBits_one {pF : List Bool} (hp : 1 ≤ pF.length) {j i : ℕ}
    (hj : j + 1 < 2 ^ pF.length) (hi : i + 1 < 2 ^ pF.length) :
    SketchBits.retainsBits pF (one pF.length) (SketchBits.labelBits pF.length j) pF.length i =
      decide (i = j) := by
  have hlen : (add (SketchBits.labelBits pF.length i) (SketchBits.labelBits pF.length j)).length =
      pF.length := length_add (length_labelBits _ _) (length_labelBits _ _)
  rw [SketchBits.retainsBits, mul_one_left hp (length_labelBits _ _),
    List.take_of_length_le hlen.le, all_not_add (by simp)]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have := bits_injOn hi hj h
    omega
  · rintro rfl
    rfl

theorem retainedList_one {pF : List Bool} (hp : 1 ≤ pF.length) {N j : ℕ}
    (hN : N < 2 ^ pF.length) {x : List Bool} (hx : x.length = N) (hj : j < N) :
    SketchBits.retainedList pF (one pF.length) (SketchBits.labelBits pF.length j) pF.length x =
      if x.getD j false then [j] else [] := by
  rw [SketchBits.retainedList, hx]
  refine filter_range_eq_single hj _ _ fun i hi => ?_
  rw [retainsBits_one hp (by omega) (by omega)]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem printSum_one {pK : List Bool} (hb : 1 ≤ pK.length) (ℓ j : ℕ) (c : Bool) :
    SketchBits.printSum pK ℓ (one pK.length) (if c then [j] else []) =
      if c then one pK.length else zero pK.length := by
  cases c
  · rfl
  · simp only [ite_true, SketchBits.printSum, List.foldr_cons, List.foldr_nil]
    rw [pow_one_left hb, add_zero_right (length_one hb)]

theorem getD_ite_one (b : ℕ) (c : Bool) :
    (if c then one b else zero b).getD (b - 1) false = c := by
  cases c
  · simp [zero]
  · simp only [ite_true, one]
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp

/-- The last bit of the fine block at the top level of the seed `seedFor j` is `x_j`. -/
theorem fineList_seedFor {pF pK : List Bool} {N ℓ b R R' k j : ℕ} (hF : pF.length = ℓ)
    (hK : pK.length = b) (hℓ : 1 ≤ ℓ) (hb : 1 ≤ b) (hR' : 1 ≤ R') (hR : R' ≤ R)
    (hN : N < 2 ^ ℓ) {x : List Bool} (hx : x.length = N) (hj : j < N) :
    (SketchBits.fineList pF pK R R' k (seedFor ℓ R b j) (ℓ - 1) x).getD
      (R' * (k + ℓ + b) - 1) false = x.getD j false := by
  subst hF hK
  obtain ⟨r, rfl⟩ : ∃ r, R' = r + 1 := ⟨R' - 1, by omega⟩
  have hu : (SketchBits.point pF.length R (seedFor pF.length R pK.length j)).length =
      pK.length := by rw [point_seedFor hℓ]; exact length_one hb
  have hpos : (r + 1) * (k + pF.length + pK.length) - 1 =
      r * (k + pF.length + pK.length) + (k + pF.length + (pK.length - 1)) := by
    rw [Nat.succ_mul, Nat.add_sub_assoc (by omega)]
    omega
  obtain ⟨hA, hB⟩ := maps_seedFor (b := pK.length) hℓ hb j (show r < R by omega)
  rw [hpos, SketchBits.fineList, getD_flatMap (fun i => length_triple hb hu _ _) (by omega)
    (by omega), hA, hB, point_seedFor hℓ, Nat.sub_add_cancel hℓ, retainedList_one hℓ hN hx hj,
    SketchBits.triple, List.getD_append_right _ _ _ _ (by simp [length_labelSum]),
    printSum_one hb]
  simp only [List.length_append, length_bits, length_labelSum]
  rw [show k + pF.length + (pK.length - 1) - (k + pF.length) = pK.length - 1 by omega]
  exact getD_ite_one _ _

theorem zipWith_xor_xor {a σ : List Bool} (h : a.length = σ.length) :
    List.zipWith xor (List.zipWith xor a σ) σ = a := by
  induction a generalizing σ with
  | nil => rfl
  | cons c a ih =>
    cases σ with
    | nil => simp at h
    | cons d σ =>
      simp only [List.zipWith_cons_cons, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      rw [ih (by simpa using h)]

theorem getD_one {ℓ a : ℕ} (hℓ : 1 ≤ ℓ) (ha : a < ℓ) :
    (one ℓ).getD a false = decide (a = ℓ - 1) := by
  rw [one]
  by_cases h : a < ℓ - 1
  · rw [List.getD_append _ _ _ _ (by simpa using h)]
    simp [List.getD_eq_getElem?_getD, h, show a ≠ ℓ - 1 by omega]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp [show a = ℓ - 1 by omega]

/-- The masked sum with the mask `e_{ℓ-1}` is the top block. -/
theorem getD_maskList_one {H : ℕ → List Bool} {ℓ f i : ℕ} (hℓ : 1 ≤ ℓ) (hi : i < f) :
    (maskList H ℓ f (one ℓ)).getD i false = (H (ℓ - 1)).getD i false := by
  rw [maskList, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
    List.getElem_range, filter_range_eq_single (j := ℓ - 1) (by omega) _ true
      fun a ha => by rw [getD_one hℓ ha, Bool.and_true]]
  simp

/-! ### The last raw bit at the reading seed -/

section Last

variable {pF pK : List Bool} {N ℓ b R R' k : ℕ} (hF : pF.length = ℓ) (hK : pK.length = b)
  (hℓ : 1 ≤ ℓ) (hb : 1 ≤ b) (hR' : 1 ≤ R') (hR : R' ≤ R) (hN : N < 2 ^ ℓ)

include hF hK hℓ hb hR' hR hN in
theorem rawAll_last {σ x : List Bool} (hσ : σ.length = 2 * ℓ * R + b) (hx : x.length = N)
    {j : ℕ} (hj : j < N) :
    (rawAll pF pK R R' k (List.zipWith xor (seedFor ℓ R b j) σ) σ x).getD
      (R * ℓ + ℓ * (R' * (k + ℓ + b)) - 1) false = x.getD j false := by
  have hv := zipWith_xor_xor ((length_seedFor hℓ hb j).trans hσ.symm)
  have hu : (SketchBits.point pF.length R (seedFor ℓ R b j)).length = pK.length := by
    rw [hF, point_seedFor hℓ, length_one hb, hK]
  have hfine := fineList_seedFor (k := k) hF hK hℓ hb hR' hR hN hx hj
  have hlen (a : ℕ) : (SketchBits.fineList pF pK R R' k (seedFor ℓ R b j) a x).length =
      R' * (k + ℓ + b) := by rw [length_fineList (hK ▸ hb) hu, hF, hK]
  have hf : 1 ≤ R' * (k + ℓ + b) := Nat.mul_pos hR' (by omega)
  obtain ⟨l, rfl⟩ : ∃ l, ℓ = l + 1 := ⟨ℓ - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hfine
  generalize R' * (k + (l + 1) + b) = f at hfine hlen hf
  have hpos : R * (l + 1) + (l + 1) * f - 1 = R * (l + 1) + (l * f + (f - 1)) := by
    rw [Nat.succ_mul]; omega
  rw [rawAll, hv, hpos, List.getD_append_right _ _ _ _ (by rw [length_coarseList, hF]; omega),
    length_coarseList, hF, Nat.add_sub_cancel_left, getD_flatMap hlen (by omega) (by omega)]
  exact hfine

include hF hK hℓ hb hR' hR hN in
theorem rawMask_last {σ x : List Bool} (hσ : σ.length = 2 * ℓ * R + b) (hx : x.length = N)
    {j : ℕ} (hj : j < N) :
    (rawMask pF pK R R' k (2 * ℓ * R + b) (List.zipWith xor (seedFor ℓ R b j) σ ++ one ℓ) σ
      x).getD (R * ℓ + R' * (k + ℓ + b) + R' * (k + ℓ + b) - 1) false = x.getD j false := by
  have hs : (List.zipWith xor (seedFor ℓ R b j) σ).length = 2 * ℓ * R + b := by
    rw [List.length_zipWith, length_seedFor hℓ hb, hσ, min_self]
  have hv := zipWith_xor_xor ((length_seedFor hℓ hb j).trans hσ.symm)
  have hfine := fineList_seedFor (k := k) hF hK hℓ hb hR' hR hN hx hj
  have hf : 1 ≤ R' * (k + ℓ + b) := Nat.mul_pos hR' (by omega)
  have hmask : (fineMask pF pK R R' k (seedFor ℓ R b j) x (one ℓ)).length = R' * (k + ℓ + b) := by
    simp [fineMask, maskList, hF, hK]
  have hcl : (SketchBits.coarseList pF R (seedFor ℓ R b j) x ++
      fineMask pF pK R R' k (seedFor ℓ R b j) x (one ℓ)).length = R * ℓ + R' * (k + ℓ + b) := by
    rw [List.length_append, length_coarseList, hmask, hF]
  rw [rawMask, List.take_left' hs, List.drop_left' hs, hv,
    List.getD_append_right _ _ _ _ (by rw [hcl]; omega), hcl]
  rw [show R * ℓ + R' * (k + ℓ + b) + R' * (k + ℓ + b) - 1 - (R * ℓ + R' * (k + ℓ + b)) =
    R' * (k + ℓ + b) - 1 by omega, fineMask, hF, hK, getD_maskList_one hℓ (by omega)]
  exact hfine

end Last

/-! ### The explicit table formats -/

/-- The number `m = 2ℓR + b` of bits of a seed. -/
abbrev seedBits (R D N : ℕ) : ℕ := 2 * Nat.clog 2 (2 * N) * R + printDegree D N

/-- The number `f = R'(⌈log(N+1)⌉ + ℓ + b)` of bits of a fine block. -/
abbrev blockBits (R' D N : ℕ) : ℕ :=
  R' * (Nat.clog 2 (N + 1) + Nat.clog 2 (2 * N) + printDegree D N)

/-- The raw fields `c + ℓf` of `W^all`. -/
abbrev allBits (R R' D N : ℕ) : ℕ := R * Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N) * blockBits R' D N

/-- The raw fields `c + f + f` of `W^mask`. -/
abbrev maskBits (R R' D N : ℕ) : ℕ := R * Nat.clog 2 (2 * N) + blockBits R' D N + blockBits R' D N

/-- The number of bits of a table `W^all`. -/
def allLength (R R' D N : ℕ) : ℕ :=
  2 ^ seedBits R D N * (2 * (1 + seedBits R D N + allBits R R' D N) *
    2 ^ codeDegree (1 + seedBits R D N + allBits R R' D N))

/-- The number of bits of a table `W^mask`, whose rows are addressed by `s ++ w`. -/
def maskLength (R R' D N : ℕ) : ℕ :=
  2 ^ (seedBits R D N + Nat.clog 2 (2 * N)) * (2 * (1 + seedBits R D N + maskBits R R' D N) *
    2 ^ codeDegree (1 + seedBits R D N + maskBits R R' D N))

/-- **Lemma 5.2 for `W^all`, decided on bits.** The input is the listing `L` of the public circuit
on `N = L.1` bits. -/
def allValid (R R' D : ℕ) (L : Listing) (y : List Bool) : Bool :=
  validList L.1 (1 + seedBits R D L.1 + allBits R R' D L.1)
    (2 ^ codeDegree (1 + seedBits R D L.1 + allBits R R' D L.1)) (2 ^ seedBits R D L.1)
    (seedBits R D L.1) (seedBits R D L.1) (2 ^ seedBits R D L.1)
    (fun σ j => List.zipWith xor (seedFor (Nat.clog 2 (2 * L.1)) R (printDegree D L.1) j) σ)
    (rawAll (modulus (Nat.clog 2 (2 * L.1))) (modulus (printDegree D L.1)) R R'
      (Nat.clog 2 (L.1 + 1)))
    (Circuit.evalListing L) y

/-- **Lemma 5.2 for `W^mask`, decided on bits.** -/
def maskValid (R R' D : ℕ) (L : Listing) (y : List Bool) : Bool :=
  validList L.1 (1 + seedBits R D L.1 + maskBits R R' D L.1)
    (2 ^ codeDegree (1 + seedBits R D L.1 + maskBits R R' D L.1))
    (2 ^ (seedBits R D L.1 + Nat.clog 2 (2 * L.1))) (seedBits R D L.1 + Nat.clog 2 (2 * L.1))
    (seedBits R D L.1) (2 ^ seedBits R D L.1)
    (fun σ j => List.zipWith xor (seedFor (Nat.clog 2 (2 * L.1)) R (printDegree D L.1) j) σ ++
      one (Nat.clog 2 (2 * L.1)))
    (rawMask (modulus (Nat.clog 2 (2 * L.1))) (modulus (printDegree D L.1)) R R'
      (Nat.clog 2 (L.1 + 1)) (seedBits R D L.1))
    (Circuit.evalListing L) y

section Valid

variable {R R' D : ℕ} (hR' : 1 ≤ R') (hR : R' ≤ R) (hD : 2 ≤ D) {N : ℕ} [NeZero N]

omit [NeZero N] in
theorem allValid_eq (C : Circuit N) (y : List Bool) : allValid R R' D C.listing y =
    validList N (1 + seedBits R D N + allBits R R' D N)
      (2 ^ codeDegree (1 + seedBits R D N + allBits R R' D N)) (2 ^ seedBits R D N)
      (seedBits R D N) (seedBits R D N) (2 ^ seedBits R D N)
      (fun σ j => List.zipWith xor (seedFor (Nat.clog 2 (2 * N)) R (printDegree D N) j) σ)
      (rawAll (modulus (Nat.clog 2 (2 * N))) (modulus (printDegree D N)) R R'
        (Nat.clog 2 (N + 1)))
      (Circuit.evalListing C.listing) y := rfl

omit [NeZero N] in
theorem maskValid_eq (C : Circuit N) (y : List Bool) : maskValid R R' D C.listing y =
    validList N (1 + seedBits R D N + maskBits R R' D N)
      (2 ^ codeDegree (1 + seedBits R D N + maskBits R R' D N))
      (2 ^ (seedBits R D N + Nat.clog 2 (2 * N))) (seedBits R D N + Nat.clog 2 (2 * N))
      (seedBits R D N) (2 ^ seedBits R D N)
      (fun σ j => List.zipWith xor (seedFor (Nat.clog 2 (2 * N)) R (printDegree D N) j) σ ++
        one (Nat.clog 2 (2 * N)))
      (rawMask (modulus (Nat.clog 2 (2 * N))) (modulus (printDegree D N)) R R'
        (Nat.clog 2 (N + 1)) (seedBits R D N))
      (Circuit.evalListing C.listing) y := rfl

omit [NeZero N] in
theorem one_le_printDegree (hD : 2 ≤ D) (hN : 1 ≤ N) : 1 ≤ printDegree D N :=
  Nat.clog_pos one_lt_two (by nlinarith)

include hD in
theorem explicit_lengths :
    (modulus (Nat.clog 2 (2 * N))).length = Nat.clog 2 (2 * N) ∧
      (modulus (printDegree D N)).length = printDegree D N ∧ 1 ≤ Nat.clog 2 (2 * N) ∧
        1 ≤ printDegree D N ∧ N < 2 ^ Nat.clog 2 (2 * N) := by
  have hN : 1 ≤ N := NeZero.one_le
  have hℓ : 1 ≤ Nat.clog 2 (2 * N) := NeZero.one_le
  have hb := one_le_printDegree hD hN
  have h2 : 2 * N ≤ 2 ^ Nat.clog 2 (2 * N) := Nat.le_pow_clog one_lt_two _
  exact ⟨(modulus_spec hℓ).1, (modulus_spec hb).1, hℓ, hb, by omega⟩

/-- The rows of `W^mask`, a seed question followed by a mask. -/
def maskRowEquiv (m ℓ : ℕ) : Word m × Word ℓ ≃ Word (m + ℓ) := Fin.appendEquiv m ℓ

theorem list_maskRowEquiv {m ℓ : ℕ} (t : Word m × Word ℓ) :
    (maskRowEquiv m ℓ t).list = t.1.list ++ t.2.list := by
  simp only [maskRowEquiv, Word.list]
  rw [show (Fin.appendEquiv m ℓ t) = Fin.append t.1 t.2 from funext (Fin.appendEquiv_apply m ℓ t),
    List.ofFn_fin_append]

include hR' hR hD in
/-- The explicit decision recognises the valid tables `W^all`. -/
theorem allValid_iff (C : Circuit N)
    (W : Word (2 ^ seedBits R D N * (2 * (1 + seedBits R D N + allBits R R' D N) *
      2 ^ codeDegree (1 + seedBits R D N + allBits R R' D N)))) :
    allValid R R' D C.listing W.list = true ↔
      ValidTable (revCode _ (by omega)) (allRaw (explicitSketch R R' D N)) C.eval
        (W ∘ tableEquiv (Equiv.refl _) _) := by
  obtain ⟨hF, hK, hℓ, hb, hN⟩ := explicit_lengths (N := N) hD
  have hn : 1 ≤ allBits R R' D N :=
    le_trans (Nat.mul_pos hℓ (Nat.mul_pos hR' (by omega))) (Nat.le_add_left _ _)
  rw [allValid_eq]
  exact validList_iff (Row := Word (seedBits R D N)) (r := seedBits R D N) (m := seedBits R D N)
    (n := allBits R R' D N) (N := N) (Equiv.refl _) (by omega) hn
    (rawW := allRaw (explicitSketch R R' D N))
    (raw := rawAll (modulus (Nat.clog 2 (2 * N))) (modulus (printDegree D N)) R R'
      (Nat.clog 2 (N + 1)))
    (rowOf := fun σ j => List.zipWith xor (seedFor (Nat.clog 2 (2 * N)) R (printDegree D N) j) σ)
    (g := Circuit.evalListing C.listing)
    (fun σ t x => list_allRaw_binarySketch hF hK hb σ t x)
    (fun σ j _ => by rw [List.length_zipWith, length_seedFor hℓ hb, Word.length_list, min_self])
    (fun σ x j hj => rawAll_last hF hK hℓ hb hR' hR hN (Word.length_list σ) (Word.length_list x) hj)
    (g' := C.eval) (fun x => Circuit.evalListing_listing C x) W


include hR' hR hD in
/-- The explicit decision recognises the valid tables `W^mask`. -/
theorem maskValid_iff (C : Circuit N)
    (W : Word (2 ^ (seedBits R D N + Nat.clog 2 (2 * N)) *
      (2 * (1 + seedBits R D N + maskBits R R' D N) *
        2 ^ codeDegree (1 + seedBits R D N + maskBits R R' D N)))) :
    maskValid R R' D C.listing W.list = true ↔
      ValidTable (revCode _ (by omega)) (maskRaw (explicitSketch R R' D N)) C.eval
        (W ∘ tableEquiv (maskRowEquiv _ _) _) := by
  obtain ⟨hF, hK, hℓ, hb, hN⟩ := explicit_lengths (N := N) hD
  have hn : 1 ≤ maskBits R R' D N := le_trans (Nat.mul_pos hR' (by omega)) (Nat.le_add_left _ _)
  rw [maskValid_eq]
  exact validList_iff (Row := Word (seedBits R D N) × Word (Nat.clog 2 (2 * N)))
    (r := seedBits R D N + Nat.clog 2 (2 * N)) (m := seedBits R D N)
    (n := maskBits R R' D N) (N := N) (maskRowEquiv _ _) (by omega) hn
    (rawW := maskRaw (explicitSketch R R' D N))
    (raw := rawMask (modulus (Nat.clog 2 (2 * N))) (modulus (printDegree D N)) R R'
      (Nat.clog 2 (N + 1)) (seedBits R D N))
    (rowOf := fun σ j => List.zipWith xor (seedFor (Nat.clog 2 (2 * N)) R (printDegree D N) j) σ ++
      one (Nat.clog 2 (2 * N)))
    (g := Circuit.evalListing C.listing)
    (fun σ t x => by
      rw [list_maskRowEquiv]
      exact list_maskRaw_binarySketch hF hK hb σ t.1 t.2 x)
    (fun σ j _ => by
      rw [List.length_append, List.length_zipWith, length_seedFor hℓ hb, Word.length_list,
        min_self, length_one hℓ])
    (fun σ x j hj => rawMask_last hF hK hℓ hb hR' hR hN (Word.length_list σ) (Word.length_list x)
      hj)
    (g' := C.eval) (fun x => Circuit.evalListing_listing C x) W


end Valid

/-! ### Running time -/

theorem pow_clog_le (n : ℕ) : 2 ^ Nat.clog 2 n ≤ 2 * n + 1 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h₁ := Nat.pow_pred_clog_lt_self 2 (x := n) (by omega)
    have hpos : 1 ≤ Nat.clog 2 n := Nat.clog_pos one_lt_two (by omega)
    have h₂ : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n).pred := by
      rw [← pow_succ', Nat.pred_eq_sub_one]
      exact congrArg (2 ^ ·) (Nat.sub_add_cancel hpos).symm
    omega

theorem two_pow_seedBits_le (R D N : ℕ) :
    2 ^ seedBits R D N ≤ (4 * N + 1) ^ (2 * R) * (2 * (D * N) + 1) := by
  rw [seedBits, pow_add, show 2 * Nat.clog 2 (2 * N) * R = Nat.clog 2 (2 * N) * (2 * R) by ring,
    pow_mul]
  have h := pow_clog_le (2 * N)
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (pow_clog_le _)

theorem two_pow_maskRows_le (R D N : ℕ) :
    2 ^ (seedBits R D N + Nat.clog 2 (2 * N)) ≤
      (4 * N + 1) ^ (2 * R) * (2 * (D * N) + 1) * (4 * N + 1) := by
  rw [pow_add]
  have h := pow_clog_le (2 * N)
  exact Nat.mul_le_mul (two_pow_seedBits_le R D N) (by omega)

theorem maskList_eq (H : ℕ → List Bool) (ℓ f : ℕ) (w : List Bool) :
    maskList H ℓ f w = (List.range f).map fun i =>
      (((List.range ℓ).filter fun a => w.getD a false).map fun a => (H a).getD i false).foldr
        xor false := by
  simp only [maskList, List.foldr_map]

section Time

variable {α : Type} [Coded α]

open Machine.Feasible

@[fun_prop]
theorem Machine.Feasible.printDegree {D n : Memory × α → ℕ} (hD : Feasible D) (hn : Feasible n) :
    Feasible fun x => TrulyConcurrentDebate.printDegree (D x) (n x) := by
  unfold TrulyConcurrentDebate.printDegree
  fun_prop

theorem seedFor_base : Feasible fun y : Memory × (ℕ × (ℕ × (ℕ × ℕ))) =>
    seedFor y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2 := by
  unfold seedFor
  fun_prop

@[fun_prop]
theorem Machine.Feasible.seedFor {ℓ R b j : Memory × α → ℕ} (hℓ : Feasible ℓ) (hR : Feasible R)
    (hb : Feasible b) (hj : Feasible j) :
    Feasible fun x => TrulyConcurrentDebate.seedFor (ℓ x) (R x) (b x) (j x) := by
  have h := seedFor_base.comp (hℓ.pair (hR.pair (hb.pair hj)))
  exact h

set_option maxHeartbeats 2000000 in
-- `fun_prop` works through the nested projections of many arguments.
theorem rawAll_base : Feasible fun y : Memory × ((List Bool × List Bool) × ((ℕ × (ℕ × ℕ)) ×
    (List Bool × (List Bool × List Bool)))) =>
    rawAll y.2.1.1 y.2.1.2 y.2.2.1.1 y.2.2.1.2.1 y.2.2.1.2.2 y.2.2.2.1 y.2.2.2.2.1
      y.2.2.2.2.2 := by
  unfold rawAll
  fun_prop

@[fun_prop]
theorem Machine.Feasible.rawAll {pF pK s σ x : Memory × α → List Bool} {R R' k : Memory × α → ℕ}
    (hF : Feasible pF) (hK : Feasible pK) (hR : Feasible R) (hR' : Feasible R') (hk : Feasible k)
    (hs : Feasible s) (hσ : Feasible σ) (hx : Feasible x) :
    Feasible fun y => TrulyConcurrentDebate.rawAll (pF y) (pK y) (R y) (R' y) (k y) (s y) (σ y)
      (x y) := by
  have h := rawAll_base.comp ((hF.pair hK).pair ((hR.pair (hR'.pair hk)).pair
    (hs.pair (hσ.pair hx))))
  exact h

set_option maxHeartbeats 2000000 in
-- `fun_prop` works through the nested projections of many arguments.
theorem fineMask_base : Feasible fun y : Memory × ((List Bool × List Bool) × ((ℕ × (ℕ × ℕ)) ×
    (List Bool × (List Bool × List Bool)))) =>
    fineMask y.2.1.1 y.2.1.2 y.2.2.1.1 y.2.2.1.2.1 y.2.2.1.2.2 y.2.2.2.1 y.2.2.2.2.1
      y.2.2.2.2.2 := by
  unfold fineMask
  simp only [maskList_eq]
  fun_prop

@[fun_prop]
theorem Machine.Feasible.fineMask {pF pK v x w : Memory × α → List Bool} {R R' k : Memory × α → ℕ}
    (hF : Feasible pF) (hK : Feasible pK) (hR : Feasible R) (hR' : Feasible R') (hk : Feasible k)
    (hv : Feasible v) (hx : Feasible x) (hw : Feasible w) :
    Feasible fun y => TrulyConcurrentDebate.fineMask (pF y) (pK y) (R y) (R' y) (k y) (v y) (x y)
      (w y) := by
  have h := fineMask_base.comp ((hF.pair hK).pair ((hR.pair (hR'.pair hk)).pair
    (hv.pair (hx.pair hw))))
  exact h

@[fun_prop]
theorem Machine.Feasible.rawMask {pF pK row σ x : Memory × α → List Bool}
    {R R' k m : Memory × α → ℕ} (hF : Feasible pF) (hK : Feasible pK) (hR : Feasible R)
    (hR' : Feasible R') (hk : Feasible k) (hm : Feasible m) (hrow : Feasible row)
    (hσ : Feasible σ) (hx : Feasible x) :
    Feasible fun y => TrulyConcurrentDebate.rawMask (pF y) (pK y) (R y) (R' y) (k y) (m y) (row y)
      (σ y) (x y) := by
  unfold TrulyConcurrentDebate.rawMask
  fun_prop

/-- The parameters of a decision: `N, k, Q, P`, then `m, ℓ, b, ⌈log(N+1)⌉`, the moduli, the number
`2^m` of shifts, the listing and the word. -/
abbrev DecisionInput :=
  ((ℕ × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × (ℕ × ℕ)))) ×
    ((List Bool × List Bool) × (ℕ × (Listing × List Bool)))

set_option maxHeartbeats 4000000 in
-- `fun_prop` works through the nested projections of many arguments.
theorem allValid_base (R R' : ℕ) : Feasible fun y : Memory × DecisionInput =>
    validList y.2.1.1.1 y.2.1.1.2.1 y.2.1.1.2.2.1 y.2.1.1.2.2.2 y.2.1.2.1 y.2.1.2.1 y.2.2.2.1
      (fun σ j => List.zipWith xor (seedFor y.2.1.2.2.1 R y.2.1.2.2.2.1 j) σ)
      (TrulyConcurrentDebate.rawAll y.2.2.1.1 y.2.2.1.2 R R' y.2.1.2.2.2.2)
      (Circuit.evalListing y.2.2.2.2.1) y.2.2.2.2.2 := by
  unfold validList readList tableList encRow
  fun_prop

set_option maxHeartbeats 4000000 in
-- `fun_prop` works through the nested projections of many arguments.
theorem maskValid_base (R R' : ℕ) : Feasible fun y : Memory × DecisionInput =>
    validList y.2.1.1.1 y.2.1.1.2.1 y.2.1.1.2.2.1 y.2.1.1.2.2.2
      (y.2.1.2.1 + y.2.1.2.2.1) y.2.1.2.1 y.2.2.2.1
      (fun σ j => List.zipWith xor (seedFor y.2.1.2.2.1 R y.2.1.2.2.2.1 j) σ ++ one y.2.1.2.2.1)
      (TrulyConcurrentDebate.rawMask y.2.2.1.1 y.2.2.1.2 R R' y.2.1.2.2.2.2 y.2.1.2.1)
      (Circuit.evalListing y.2.2.2.2.1) y.2.2.2.2.2 := by
  unfold validList readList tableList encRow
  fun_prop

variable {N : Memory × α → ℕ} (hN : Feasible N) (R R' D : ℕ)

include hN in
theorem feasible_pow_seedBits : Feasible fun x => 2 ^ seedBits R D (N x) :=
  two_pow (by fun_prop) (m := fun x => (4 * N x + 1) ^ (2 * R) * (2 * (D * N x) + 1))
    (by fun_prop) fun x => two_pow_seedBits_le R D (N x)

include hN in
theorem feasible_modulus_field : Feasible fun x => modulus (Nat.clog 2 (2 * N x)) :=
  fieldModulus (by fun_prop) (m := fun x => 2 * (2 * N x) + 1) (by fun_prop)
    fun x => pow_clog_le _

include hN in
theorem feasible_modulus_print : Feasible fun x => modulus (printDegree D (N x)) :=
  fieldModulus (by fun_prop) (m := fun x => 2 * (D * N x) + 1) (by fun_prop)
    fun x => pow_clog_le _

include hN in
theorem feasible_pow_codeDegree {n : Memory × α → ℕ} (hn : Feasible n) :
    Feasible fun x => 2 ^ codeDegree (1 + seedBits R D (N x) + n x) :=
  two_pow (by fun_prop) (m := fun x => 4 * (1 + seedBits R D (N x) + n x) + 1) (by fun_prop)
    fun x => two_pow_codeDegree_le _

end Time

/-- The decision for `W^all` runs in polynomial time. -/
theorem feasible_allValid (R R' D : ℕ) :
    Feasible fun x : Memory × (Listing × List Bool) => allValid R R' D x.2.1 x.2.2 := by
  have hN : Feasible fun x : Memory × (Listing × List Bool) => x.2.1.1 := by fun_prop
  have hP := feasible_pow_seedBits hN R D
  have hQ := feasible_pow_codeDegree hN R D (n := fun x => allBits R R' D x.2.1.1) (by fun_prop)
  have hK : Feasible fun x : Memory × (Listing × List Bool) =>
      1 + seedBits R D x.2.1.1 + allBits R R' D x.2.1.1 := by fun_prop
  have h₁ := hN.pair (hK.pair (hQ.pair hP))
  have h₂ : Feasible fun x : Memory × (Listing × List Bool) => (seedBits R D x.2.1.1,
      Nat.clog 2 (2 * x.2.1.1), printDegree D x.2.1.1, Nat.clog 2 (x.2.1.1 + 1)) := by fun_prop
  have hmod := (feasible_modulus_field hN).pair (feasible_modulus_print hN D)
  have h₃ := (h₁.pair h₂).pair (hmod.pair
    (hP.pair (Feasible.arg.snd (α := Listing × List Bool) |>.pair Feasible.arg).snd))
  have h := (allValid_base R R').comp h₃
  exact h

/-- The decision for `W^mask` runs in polynomial time. -/
theorem feasible_maskValid (R R' D : ℕ) :
    Feasible fun x : Memory × (Listing × List Bool) => maskValid R R' D x.2.1 x.2.2 := by
  have hN : Feasible fun x : Memory × (Listing × List Bool) => x.2.1.1 := by fun_prop
  have hP : Feasible fun x : Memory × (Listing × List Bool) =>
      2 ^ (seedBits R D x.2.1.1 + Nat.clog 2 (2 * x.2.1.1)) :=
    Feasible.two_pow (by fun_prop) (m := fun x => (4 * x.2.1.1 + 1) ^ (2 * R) *
      (2 * (D * x.2.1.1) + 1) * (4 * x.2.1.1 + 1)) (by fun_prop)
        fun x => two_pow_maskRows_le R D x.2.1.1
  have hQ := feasible_pow_codeDegree hN R D (n := fun x => maskBits R R' D x.2.1.1) (by fun_prop)
  have hK : Feasible fun x : Memory × (Listing × List Bool) =>
      1 + seedBits R D x.2.1.1 + maskBits R R' D x.2.1.1 := by fun_prop
  have h₁ := hN.pair (hK.pair (hQ.pair hP))
  have h₂ : Feasible fun x : Memory × (Listing × List Bool) => (seedBits R D x.2.1.1,
      Nat.clog 2 (2 * x.2.1.1), printDegree D x.2.1.1, Nat.clog 2 (x.2.1.1 + 1)) := by fun_prop
  have hmod := (feasible_modulus_field hN).pair (feasible_modulus_print hN D)
  have h₃ := (h₁.pair h₂).pair (hmod.pair
    ((feasible_pow_seedBits hN R D).pair
      (Feasible.arg.snd (α := Listing × List Bool) |>.pair Feasible.arg).snd))
  have h := (maskValid_base R R').comp h₃
  exact h

theorem length_of_allValid {R R' D : ℕ} {L : Listing} {y : List Bool}
    (h : allValid R R' D L y = true) : y.length = allLength R R' D L.1 := by
  unfold allValid at h
  rw [length_of_validList h, allLength]

theorem length_of_maskValid {R R' D : ℕ} {L : Listing} {y : List Bool}
    (h : maskValid R R' D L y = true) : y.length = maskLength R R' D L.1 := by
  unfold maskValid at h
  rw [length_of_validList h, maskLength]

end TrulyConcurrentDebate
