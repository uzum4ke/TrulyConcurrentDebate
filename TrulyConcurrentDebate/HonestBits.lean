module

public import TrulyConcurrentDebate.ExplicitDebate

/-!
# Preparing the honest plans on bits

The deterministic part of the first claim of Proposition 7.3 for the explicit constructions of
`ExplicitDebate.lean`. "Each advocate builds its tables, canonical proofs and answer vectors for
`z`."

* `encodeMoves` writes the whole content of a pure plan as bits: the header, and for each trial the
  three questions and the replies to every possible question. It is injective.
* `drawEquiv` splits an honest draw into free coins, which give the tapes and rows, and one menu of
  constant size, which gives the marks, the selector and the hidden coordinates.
* `ExplicitTwoStageParams.plan` and `ExplicitThreeStageParams.plan` compute the bits of the honest
  plan from the circuit, the record, the coins and the menu, in polynomial time (`polyTime_plan`),
  and agree with `encodeMoves` of the honest plan (`plan_eq`, `law_plan`).

The honest policy of `Trials.lean` routes an audit whose probe is a proof bit with the fixed row
`default` ("using fixed defaults for the other fields"). The plans here take the default row `d` as
a parameter; the honest plans of `Trials.lean` are the case `d = default` (`honest_eq_honestWith`),
which for the explicit constructions is the row of zeros.
-/

@[expose] public section

namespace TrulyConcurrentDebate

open Machine BitField

/-! ### Laws under equivalences -/

theorem uniform_map_equiv {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (e : α ≃ β) : (uniform α).map e = uniform β := by
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b) fun a ha => ite_eq_right fun h => ha (by
    rw [h, Equiv.symm_apply_apply])]
  rw [ite_eq_left (by rw [Equiv.apply_symm_apply])]
  simp [uniform, Fintype.card_congr e]

/-! ### Honest plans with a default row -/

namespace TestedTable

variable {N m n q : ℕ} {Row : Type} [Fintype Row] {g : Word N → Bool} {δ : ℝ}
  (G : TestedTable N m n q Row g δ) {M : ℕ}

/-- "Route the selected probe, using fixed defaults for the other fields", with the default row
`d` for a probe of the proof. -/
def honestRowWith (d : Row) (ω : G.HonestDraw M) (t : Trial M) : Row :=
  if t.2 = ω.1 t.1 then
    match G.test.probe (ω.2.2.1 t).1 (ω.2.2.1 t).2 with
    | .inl w => w.1
    | .inr _ => d
  else ω.2.2.2 t

/-- The valid table for `z` that the honest side prepares in trial `t`, with its own shift. -/
def honestTableWith (d : Row) (z : Word N) (ω : G.HonestDraw M) (t : Trial M) :
    Row × Place (1 + m + n) → Bool :=
  table G.code (g z) (G.shift (G.honestRowWith d ω t))
    fun r => G.raw (G.shift (G.honestRowWith d ω t)) r z

/-- **The honest policy** with the default row `d`. "Announce `f(z)`. … In every trial prepare
the valid table for `z` with shift `s^i`, its canonical proof, and the true vector of probe answers
for every possible tape." -/
def honestWith (d : Row) (z : Word N) (ω : G.HonestDraw M) : G.Moves M where
  header := (g z, ω.1, fun h => (ω.2.2.1 (h, ω.1 h)).2, ω.2.1)
  row := G.honestRowWith d ω
  address t :=
    if t.2 = ω.1 t.1 then
      match G.test.probe (ω.2.2.1 t).1 (ω.2.2.1 t).2 with
      | .inl _ => 0
      | .inr d => d
    else 0
  tape t := if t.2 = ω.1 t.1 then (ω.2.2.1 t).1 else fun _ => false
  raw t r := G.raw (G.shift (G.honestRowWith d ω t)) r z
  proof t := G.test.canonical (G.honestTableWith d z ω t)
  vector t ρ k := Sum.elim (G.honestTableWith d z ω t)
    (G.test.canonical (G.honestTableWith d z ω t)) (G.test.probe ρ k)

/-- The honest plans of `Trials.lean` route a proof probe with the row `default`. -/
theorem honest_eq_honestWith [Inhabited Row] (z : Word N) (ω : G.HonestDraw M) :
    G.honest z ω = G.honestWith default z ω := rfl

end TestedTable

/-! ### Plans as bits -/

theorem bits_injective {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (h : bits w a = bits w b) :
    a = b := by
  rw [← value_bits ha, ← value_bits hb, h]

/-- Lists made of blocks of one length are equal only blockwise. -/
theorem eq_of_flatMap_eq {ι β : Type*} {f g : ι → List β} {c : ℕ} (hf : ∀ i, (f i).length = c)
    (hg : ∀ i, (g i).length = c) :
    ∀ {l : List ι}, l.flatMap f = l.flatMap g → ∀ i ∈ l, f i = g i
  | [], _, i, hi => absurd hi List.not_mem_nil
  | a :: l, h, i, hi => by
    rw [List.flatMap_cons, List.flatMap_cons] at h
    obtain ⟨h₁, h₂⟩ := List.append_inj h (by rw [hf, hg])
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h₁
    · exact eq_of_flatMap_eq hf hg h₂ i hi

theorem length_flatMap_const {ι β : Type*} {f : ι → List β} {c : ℕ} (hf : ∀ i, (f i).length = c)
    (l : List ι) : (l.flatMap f).length = l.length * c := by
  simp [List.length_flatMap, hf]

/-- The marks, the hidden coordinates at the marks and the selector of a header, in bits. -/
def menuHeaderBits {M q : ℕ} (marks : Fin M → Fin 3) (coord : Fin M → Fin q) (sel : Fin M) :
    List Bool :=
  ((List.finRange M).flatMap fun h => bits 2 (marks h).val ++ bits q (coord h).val) ++
    bits M sel.val

/-- A header in bits: the label, then each mark and its hidden coordinate, then the selector. -/
def planHeaderBits {M q : ℕ} (H : Header M q) : List Bool :=
  H.label :: menuHeaderBits H.marks H.coord H.sel

theorem length_menuHeaderBits {M q : ℕ} (marks : Fin M → Fin 3) (coord : Fin M → Fin q)
    (sel : Fin M) : (menuHeaderBits marks coord sel).length = M * (2 + q) + M := by
  rw [menuHeaderBits, List.length_append, length_flatMap_const (c := 2 + q) (fun h => by simp)]
  simp

theorem planHeaderBits_injective {M q : ℕ} :
    Function.Injective (planHeaderBits (M := M) (q := q)) := by
  rintro ⟨b, marks, coord, sel⟩ ⟨b', marks', coord', sel'⟩ h
  simp only [planHeaderBits, menuHeaderBits, List.cons.injEq] at h
  obtain ⟨rfl, h⟩ := h
  obtain ⟨h₁, h₂⟩ := List.append_inj h (by
    rw [length_flatMap_const (c := 2 + q) (fun h => by simp),
      length_flatMap_const (c := 2 + q) (fun h => by simp)])
  have hpart := eq_of_flatMap_eq (c := 2 + q) (fun h => by simp) (fun h => by simp) h₁
  have hm : marks = marks' := funext fun h => by
    have := (List.append_inj (hpart h (List.mem_finRange h)) (by simp)).1
    exact Fin.ext (bits_injective (lt_of_lt_of_le (marks h).isLt (by norm_num))
      (lt_of_lt_of_le (marks' h).isLt (by norm_num)) this)
  have hc : coord = coord' := funext fun h => by
    have := (List.append_inj (hpart h (List.mem_finRange h)) (by simp)).2
    exact Fin.ext (bits_injective ((coord h).isLt.trans Nat.lt_two_pow_self)
      ((coord' h).isLt.trans Nat.lt_two_pow_self) this)
  have hs : sel = sel' := Fin.ext (bits_injective (sel.isLt.trans Nat.lt_two_pow_self)
    (sel'.isLt.trans Nat.lt_two_pow_self) h₂)
  rw [hm, hc, hs]

theorem length_planHeaderBits {M q : ℕ} (H : Header M q) :
    (planHeaderBits H).length = M * (2 + q) + M + 1 := by
  rw [planHeaderBits, List.length_cons, length_menuHeaderBits]

/-- A word as the number that it writes, read back. -/
theorem list_wordEquiv_symm {r : ℕ} (s : Fin (2 ^ r)) : ((wordEquiv r).symm s).list = bits r s := by
  have hw : (Word.ofList (bits r s) : Word r).list = bits r s := Word.list_ofList (length_bits _ _)
  have h : wordEquiv r (Word.ofList (bits r s)) = s := by
    refine Fin.ext ?_
    change value (Word.ofList (bits r s) : Word r).list = s
    rw [hw, value_bits s.isLt]
  rw [show (wordEquiv r).symm s = Word.ofList (bits r s) from (Equiv.symm_apply_eq _).mpr h.symm,
    hw]

namespace TestedTable

variable {N m n q r : ℕ} {Row : Type} [Fintype Row] {g : Word N → Bool} {δ : ℝ}
  {G : TestedTable N m n q Row g δ} (er : Row ≃ Word r) (aw : ℕ) {M : ℕ}

/-- The bits of one trial of a pure plan: the row question, the proof address in `aw` bits and the
tape, then the raw replies to every row, the proof, and the vector for every tape. Rows and tapes
are taken in the order of the numbers that they write. -/
noncomputable def encodeTrial (μ : G.Moves M) (t : Trial M) : List Bool :=
  (er (μ.row t)).list ++ (bits aw (μ.address t).val ++ ((μ.tape t).list ++
    (((List.finRange (2 ^ r)).flatMap fun s => (μ.raw t (er.symm ((wordEquiv r).symm s))).list) ++
      (List.ofFn (μ.proof t) ++
        (List.finRange (2 ^ G.test.tape)).flatMap fun s =>
          (μ.vector t ((wordEquiv _).symm s)).list))))

/-- **The content of a pure plan in bits**: the header, then the trials `(h, c)` in the order of
`3h + c`. -/
noncomputable def encodeMoves (μ : G.Moves M) : List Bool :=
  planHeaderBits μ.header ++ (List.finRange (M * 3)).flatMap fun i =>
    encodeTrial er aw μ (finProdFinEquiv.symm i)

theorem length_encodeTrial (μ : G.Moves M) (t : Trial M) :
    (encodeTrial er aw μ t).length = r + (aw + (G.test.tape + (2 ^ r * n +
      (G.test.last + 1 + 2 ^ G.test.tape * q)))) := by
  simp only [encodeTrial, List.length_append, Word.length_list, length_bits, List.length_ofFn]
  rw [length_flatMap_const (c := n) (fun _ => Word.length_list _),
    length_flatMap_const (c := q) (fun _ => Word.length_list _), List.length_finRange,
    List.length_finRange]

theorem encodeTrial_injective (haw : G.test.last + 1 ≤ 2 ^ aw) {μ μ' : G.Moves M} {t : Trial M}
    (h : encodeTrial er aw μ t = encodeTrial er aw μ' t) :
    μ.row t = μ'.row t ∧ μ.address t = μ'.address t ∧ μ.tape t = μ'.tape t ∧
      μ.raw t = μ'.raw t ∧ μ.proof t = μ'.proof t ∧ μ.vector t = μ'.vector t := by
  obtain ⟨h₁, h₂⟩ := List.append_inj h (by simp)
  obtain ⟨h₃, h₄⟩ := List.append_inj h₂ (by simp)
  obtain ⟨h₅, h₆⟩ := List.append_inj h₄ (by simp)
  obtain ⟨h₇, h₈⟩ := List.append_inj h₆ (by
    rw [length_flatMap_const (c := n) (fun _ => Word.length_list _),
      length_flatMap_const (c := n) (fun _ => Word.length_list _)])
  obtain ⟨h₉, h₁₀⟩ := List.append_inj h₈ (by simp)
  refine ⟨er.injective (Word.list_injective h₁), Fin.ext (bits_injective
    (lt_of_lt_of_le (μ.address t).isLt haw) (lt_of_lt_of_le (μ'.address t).isLt haw) h₃),
    Word.list_injective h₅, funext fun s => ?_, List.ofFn_injective h₉, funext fun ρ => ?_⟩
  · have := eq_of_flatMap_eq (c := n) (fun _ => Word.length_list _)
      (fun _ => Word.length_list _) h₇ (wordEquiv r (er s)) (List.mem_finRange _)
    simp only [Equiv.symm_apply_apply] at this
    exact Word.list_injective this
  · have := eq_of_flatMap_eq (c := q) (fun _ => Word.length_list _)
      (fun _ => Word.length_list _) h₁₀ (wordEquiv _ ρ) (List.mem_finRange _)
    simp only [Equiv.symm_apply_apply] at this
    exact Word.list_injective this

/-- The bits determine the plan, when the proof addresses fit in `aw` bits. -/
theorem encodeMoves_injective (haw : G.test.last + 1 ≤ 2 ^ aw) :
    Function.Injective (encodeMoves (G := G) (M := M) er aw) := by
  intro μ μ' h
  obtain ⟨hH, hT⟩ := List.append_inj h (by rw [length_planHeaderBits, length_planHeaderBits])
  have ht (t : Trial M) := encodeTrial_injective er aw haw (by
    have := eq_of_flatMap_eq (fun _ => length_encodeTrial er aw μ _)
      (fun _ => length_encodeTrial er aw μ' _) hT (finProdFinEquiv t) (List.mem_finRange _)
    simpa using this)
  obtain ⟨header, row, address, tape, raw, proof, vector⟩ := μ
  obtain ⟨header', row', address', tape', raw', proof', vector'⟩ := μ'
  simp only at ht
  obtain rfl := planHeaderBits_injective hH
  obtain rfl : row = row' := funext fun t => (ht t).1
  obtain rfl : address = address' := funext fun t => (ht t).2.1
  obtain rfl : tape = tape' := funext fun t => (ht t).2.2.1
  obtain rfl : raw = raw' := funext fun t => (ht t).2.2.2.1
  obtain rfl : proof = proof' := funext fun t => (ht t).2.2.2.2.1
  obtain rfl : vector = vector' := funext fun t => (ht t).2.2.2.2.2
  rfl

end TestedTable

/-! ### The honest draw as coins and one menu -/

/-- The menus of an honest draw whose sizes need not be powers of two: the marks, the selector and
the hidden coordinates. Their number depends only on `M` and `q`. -/
abbrev Menu (M q : ℕ) := (Fin M → Fin 3) × Fin M × (Trial M → Fin q)

/-- The menu numbered, in a fixed order. -/
noncomputable def menuEquiv (M q : ℕ) : Menu M q ≃ Fin (Fintype.card (Menu M q)) :=
  Fintype.equivFin _

theorem card_menu (M q : ℕ) : Fintype.card (Menu M q) = 3 ^ M * (M * q ^ (M * 3)) := by
  simp [Fintype.card_prod]

/-- A word for each trial, side by side in the order of `3h + c`. -/
def trialWordsEquiv (M a : ℕ) : (Trial M → Word a) ≃ Word (M * 3 * a) :=
  (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _)).trans
    ((Equiv.curry (Fin (M * 3)) (Fin a) Bool).symm.trans
      (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _)))

theorem getD_trialWordsEquiv {M a i j : ℕ} (f : Trial M → Word a) (hi : i < M * 3) (hj : j < a) :
    (trialWordsEquiv M a f).list.getD (i * a + j) false =
      f (finProdFinEquiv.symm ⟨i, hi⟩) ⟨j, hj⟩ := by
  have hij : i * a + j < M * 3 * a := by
    calc i * a + j < i * a + a := by omega
      _ = (i + 1) * a := by ring
      _ ≤ M * 3 * a := Nat.mul_le_mul_right _ hi
  rw [Word.getD_list _ ⟨i * a + j, hij⟩]
  simp only [trialWordsEquiv, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_apply,
    Function.comp_apply, Equiv.curry_symm_apply]
  rw [finProdFinEquiv_symm_mk (i := (⟨i, hi⟩ : Fin (M * 3))) (j := (⟨j, hj⟩ : Fin a)) hij]
  rfl

/-- The free coins of an honest draw: a tape and a row for each trial. -/
def coinsEquiv {Row : Type} {r : ℕ} (er : Row ≃ Word r) (M T : ℕ) :
    (Trial M → Word T) × (Trial M → Row) ≃ Word (M * 3 * T + M * 3 * r) :=
  (Equiv.prodCongr (trialWordsEquiv M T)
    ((Equiv.arrowCongr (Equiv.refl _) er).trans (trialWordsEquiv M r))).trans
    (maskRowEquiv _ _)

theorem list_coinsEquiv {Row : Type} {r : ℕ} (er : Row ≃ Word r) (M T : ℕ)
    (x : (Trial M → Word T) × (Trial M → Row)) :
    (coinsEquiv er M T x).list = (trialWordsEquiv M T x.1).list ++
      (trialWordsEquiv M r fun t => er (x.2 t)).list := by
  rw [coinsEquiv, Equiv.trans_apply, list_maskRowEquiv]
  rfl

/-- **The honest draw split.** The free coins give a tape and a row for each trial, and one menu
of constant size gives the marks, the selector and the hidden coordinates. -/
noncomputable def drawEquiv {N m n q r : ℕ} {Row : Type} [Fintype Row] {g : Word N → Bool} {δ : ℝ}
    (G : TestedTable N m n q Row g δ) (er : Row ≃ Word r) (M : ℕ) :
    G.HonestDraw M ≃
      Word (M * 3 * G.test.tape + M * 3 * r) × Fin (Fintype.card (Menu M q)) :=
  (show G.HonestDraw M ≃ ((Trial M → G.Tape) × (Trial M → Row)) × Menu M q from
    { toFun := fun ω => ((fun t => (ω.2.2.1 t).1, ω.2.2.2), (ω.1, ω.2.1, fun t => (ω.2.2.1 t).2))
      invFun := fun p => (p.2.1, p.2.2.1, fun t => (p.1.1 t, p.2.2.2 t), p.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans
    (Equiv.prodCongr (coinsEquiv er M _) (menuEquiv M q))

theorem list_coins_tape {Row : Type} {r : ℕ} (er : Row ≃ Word r) {M T i : ℕ} (hi : i < M * 3)
    (x : (Trial M → Word T) × (Trial M → Row)) :
    (x.1 (finProdFinEquiv.symm ⟨i, hi⟩)).list =
      (List.range T).map fun j => (coinsEquiv er M T x).list.getD (i * T + j) false := by
  refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
  have hj : j < T := by simpa using h₁
  rw [List.getElem_map, List.getElem_range, list_coinsEquiv,
    List.getD_append _ _ _ _ (by
      rw [Word.length_list]
      calc i * T + j < i * T + T := by omega
        _ = (i + 1) * T := by ring
        _ ≤ M * 3 * T := Nat.mul_le_mul_right _ hi),
    getD_trialWordsEquiv _ hi hj]
  exact List.getElem_ofFn (f := (x.1 (finProdFinEquiv.symm ⟨i, hi⟩))) h₁

theorem list_coins_row {Row : Type} {r : ℕ} (er : Row ≃ Word r) {M T i : ℕ} (hi : i < M * 3)
    (x : (Trial M → Word T) × (Trial M → Row)) :
    (er (x.2 (finProdFinEquiv.symm ⟨i, hi⟩))).list =
      (List.range r).map fun j => (coinsEquiv er M T x).list.getD (M * 3 * T + (i * r + j))
        false := by
  refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
  have hj : j < r := by simpa using h₁
  rw [List.getElem_map, List.getElem_range, list_coinsEquiv,
    List.getD_append_right _ _ _ _ (by rw [Word.length_list]; omega), Word.length_list,
    Nat.add_sub_cancel_left, getD_trialWordsEquiv _ hi hj]
  exact List.getElem_ofFn (f := er (x.2 (finProdFinEquiv.symm ⟨i, hi⟩))) h₁

section Draw

variable {N m n q r : ℕ} {Row : Type} [Fintype Row] {g : Word N → Bool} {δ : ℝ}
  (G : TestedTable N m n q Row g δ) (er : Row ≃ Word r) {M : ℕ}
  (u : Word (M * 3 * G.test.tape + M * 3 * r)) (v : Fin (Fintype.card (Menu M q)))

theorem drawEquiv_symm_marks : ((drawEquiv G er M).symm (u, v)).1 = ((menuEquiv M q).symm v).1 :=
  rfl

theorem drawEquiv_symm_sel :
    ((drawEquiv G er M).symm (u, v)).2.1 = ((menuEquiv M q).symm v).2.1 := rfl

theorem drawEquiv_symm_coord (t : Trial M) :
    (((drawEquiv G er M).symm (u, v)).2.2.1 t).2 = ((menuEquiv M q).symm v).2.2 t := rfl

/-- The tape of trial `3h + c = i` is read from the coins at `i·T`. -/
theorem list_drawEquiv_symm_tape {i : ℕ} (hi : i < M * 3) :
    (((drawEquiv G er M).symm (u, v)).2.2.1 (finProdFinEquiv.symm ⟨i, hi⟩)).1.list =
      (List.range G.test.tape).map fun j => u.list.getD (i * G.test.tape + j) false := by
  have h := list_coins_tape er hi ((coinsEquiv er M G.test.tape).symm u)
  rw [Equiv.apply_symm_apply] at h
  exact h

/-- The row of trial `i` is read from the coins after the tapes. -/
theorem list_drawEquiv_symm_row {i : ℕ} (hi : i < M * 3) :
    (er (((drawEquiv G er M).symm (u, v)).2.2.2 (finProdFinEquiv.symm ⟨i, hi⟩))).list =
      (List.range r).map fun j => u.list.getD (M * 3 * G.test.tape + (i * r + j)) false := by
  have h := list_coins_row er hi ((coinsEquiv er M G.test.tape).symm u)
  rw [Equiv.apply_symm_apply] at h
  exact h

end Draw

/-! ### One trial of the honest plan on bits -/

/-- The honest row on bits. A marked audit whose probe `p` is a data bit of a table of `P` rows of
`W` bits is routed to the row `p / W`, a probe of the proof gets the default row `dl`, and an
unmarked trial asks the free row. -/
def rowList (r P W : ℕ) (dl : List Bool) (marked : Bool) (p : ℕ) (free : List Bool) :
    List Bool :=
  bif marked then (bif decide (p < P * W) then bits r (p / W) else dl) else free

/-- The honest proof address on bits: the probe of a marked audit, if it is a proof bit. -/
def addressNat (P W : ℕ) (marked : Bool) (p : ℕ) : ℕ :=
  bif marked && !decide (p < P * W) then p - P * W else 0

/-- The honest table on bits for the row `row`, whose first `m` bits are the shift. -/
def planTableOf (k Qc P r m : ℕ) (b : Bool) (rawL : List Bool → List Bool → List Bool)
    (row : List Bool) : List Bool :=
  tableList k Qc P r b (row.take m) fun s => rawL s (row.take m)

/-- One trial of the honest plan on bits, from its row, address, tape, table `tl` and proof `pl`.
The address takes `⌈log |pl|⌉` bits. -/
def trialFrom (P r m T2 T q : ℕ) (pos : List Bool × ℕ → ℕ)
    (rawL : List Bool → List Bool → List Bool) (row : List Bool) (addr : ℕ)
    (tape tl pl : List Bool) : List Bool :=
  row ++ (bits (Nat.clog 2 pl.length) addr ++ (tape ++
    (((List.range P).flatMap fun s => rawL (bits r s) (row.take m)) ++
      (pl ++ (List.range T2).flatMap fun s => (List.range q).map fun k =>
        (tl ++ pl).getD (pos (bits T s, k)) false))))

/-- **One trial of the honest plan on bits.** The audit of a marked trial uses the tape `ρ` and the
coordinate `kq`; `free` is the free row. -/
def trialList (k Qc P r m T2 T q : ℕ) (b : Bool) (dl : List Bool) (pos : List Bool × ℕ → ℕ)
    (can : List Bool → List Bool) (rawL : List Bool → List Bool → List Bool) (marked : Bool)
    (ρ : List Bool) (kq : ℕ) (free : List Bool) : List Bool :=
  trialFrom P r m T2 T q pos rawL (rowList r P (2 * k * Qc) dl marked (pos (ρ, kq)) free)
    (addressNat P (2 * k * Qc) marked (pos (ρ, kq)))
    (bif marked then ρ else List.replicate T false)
    (planTableOf k Qc P r m b rawL (rowList r P (2 * k * Qc) dl marked (pos (ρ, kq)) free))
    (can (planTableOf k Qc P r m b rawL (rowList r P (2 * k * Qc) dl marked (pos (ρ, kq)) free)))

/-- The row of a bit of a table, read from its position. -/
theorem list_tableEquiv_symm_fst {Row : Type} {r : ℕ} (er : Row ≃ Word r) (k : ℕ)
    (i : Fin (2 ^ r * (2 * k * 2 ^ codeDegree k))) :
    (er ((tableEquiv er k).symm i).1).list = bits r (i.val / (2 * k * 2 ^ codeDegree k)) := by
  obtain ⟨⟨t, a, y⟩, rfl⟩ := (tableEquiv er k).surjective i
  rw [Equiv.symm_apply_apply, tableEquiv_apply]
  have hy : value (vectorWord y) < 2 ^ codeDegree k := by
    simpa [vectorWord] using value_lt_two_pow (vectorWord y)
  have ha : a.val * 2 ^ codeDegree k + value (vectorWord y) < 2 * k * 2 ^ codeDegree k := by
    refine lt_of_lt_of_le (Nat.add_lt_add_left hy _) ?_
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ a.isLt
  rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ha, zero_add]
  have := bits_value (er t).list
  rw [Word.length_list] at this
  exact this.symm

theorem ofFn_getD {l : List Bool} {n : ℕ} (h : l.length = n) :
    List.ofFn (fun a : Fin n => l.getD a false) = l :=
  List.ext_getElem (by simp [h]) fun i h₁ h₂ => by
    rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h₂]

theorem ofFn_eq_map_range {β : Type*} {n : ℕ} (f : ℕ → β) :
    List.ofFn (fun k : Fin n => f k) = (List.range n).map f := by
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

theorem flatMap_finRange {β : Type*} {n : ℕ} (f : ℕ → List β) :
    (List.finRange n).flatMap (fun s : Fin n => f s.val) = (List.range n).flatMap f := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]

theorem getD_ofFn {β : Type*} {n i : ℕ} (f : Fin n → β) (hi : i < n) (b : β) :
    (List.ofFn f).getD i b = f ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]

/-- The bits of the header of each menu, without the label. -/
noncomputable def menuHeaderTable (M q : ℕ) : List (List Bool) :=
  List.ofFn fun v : Fin (Fintype.card (Menu M q)) =>
    menuHeaderBits ((menuEquiv M q).symm v).1
      (fun h => ((menuEquiv M q).symm v).2.2 (h, ((menuEquiv M q).symm v).1 h))
      ((menuEquiv M q).symm v).2.1

/-- For each menu and each trial `3h + c`, whether the trial is marked. -/
noncomputable def markTable (M q : ℕ) : List (List Bool) :=
  List.ofFn fun v : Fin (Fintype.card (Menu M q)) => List.ofFn fun i : Fin (M * 3) =>
    decide ((finProdFinEquiv.symm i).2 = ((menuEquiv M q).symm v).1 (finProdFinEquiv.symm i).1)

/-- For each menu and each trial `3h + c`, the hidden coordinate. -/
noncomputable def coordTable (M q : ℕ) : List (List ℕ) :=
  List.ofFn fun v : Fin (Fintype.card (Menu M q)) => List.ofFn fun i : Fin (M * 3) =>
    (((menuEquiv M q).symm v).2.2 (finProdFinEquiv.symm i)).val

/-- **The honest plan on bits.** From the label `b`, the free coins `u` and the number `v` of the
menu: the header, then each trial `3h + c` with its tape and free row read from the coins. -/
noncomputable def planWith (M k Qc P r m T2 T q : ℕ) (b : Bool) (pos : List Bool × ℕ → ℕ)
    (can : List Bool → List Bool) (rawL : List Bool → List Bool → List Bool) (u : List Bool)
    (v : ℕ) : List Bool :=
  (b :: (menuHeaderTable M q).getD v []) ++ (List.range (M * 3)).flatMap fun i =>
    trialList k Qc P r m T2 T q b (List.replicate r false) pos can rawL
      (((markTable M q).getD v []).getD i false)
      ((List.range T).map fun j => u.getD (i * T + j) false)
      (((coordTable M q).getD v []).getD i 0)
      ((List.range r).map fun j => u.getD (M * 3 * T + (i * r + j)) false)

section Format

variable {N m n q r : ℕ} {Row : Type} [Fintype Row] {g : Word N → Bool} {δ : ℝ}
  (er : Row ≃ Word r) (hk : 1 ≤ 1 + m + n) (rawW : Word m → Row → Word N → Word n)
  (shift : Row → Word m)
  {valid : (Fin (2 ^ r * (2 * (1 + m + n) * 2 ^ codeDegree (1 + m + n))) → Bool) → Prop}
  (Q : ProximityTest (Fin (2 ^ r * (2 * (1 + m + n) * 2 ^ codeDegree (1 + m + n)))) valid δ q)
  (hv : ∀ W, valid W ↔ ValidTable (revCode _ hk) rawW g (W ∘ tableEquiv er _))

/-- A format whose tables are written in the order of `tableEquiv` and tested by `Q`. Both
explicit formats are of this kind. -/
noncomputable def bitFormat : TestedTable N m n q Row g δ where
  code := revCode _ hk
  raw := rawW
  shift := shift
  test := Q.congr (tableEquiv er _) hv

variable {pos : List Bool × ℕ → ℕ} {can : List Bool → List Bool}
  {rawL : List Bool → List Bool → List Bool → List Bool} {d : Row} {dl : List Bool}
  (hpos : ∀ (ρ : Word (bitFormat er hk rawW shift Q hv).test.tape) (k : Fin q),
    (Q.probe ρ k).elim Fin.val (fun d => 2 ^ r * (2 * (1 + m + n) * 2 ^ codeDegree (1 + m + n)) +
      d) = pos (ρ.list, k))
  (hcan : ∀ W (a : Fin (Q.last + 1)), Q.canonical W a = (can (Word.list W)).getD a false)
  (hcanlen : ∀ W, valid W → (can (Word.list W)).length = Q.last + 1)
  (hraw : ∀ σ t x, (rawW σ t x).list = rawL (er t).list σ.list x.list)
  (hshift : ∀ t, (shift t).list = (er t).list.take m)
  (hd : (er d).list = dl) {M : ℕ} (z : Word N)
  (ω : (bitFormat er hk rawW shift Q hv).HonestDraw M) (t : Trial M)

include hpos hd in
theorem list_honestRowWith' :
    (er ((bitFormat er hk rawW shift Q hv).honestRowWith d ω t)).list =
      rowList r (2 ^ r) (2 * (1 + m + n) * 2 ^ codeDegree (1 + m + n)) dl (decide (t.2 = ω.1 t.1))
        (pos ((ω.2.2.1 t).1.list, (ω.2.2.1 t).2)) (er (ω.2.2.2 t)).list := by
  have hp := hpos (ω.2.2.1 t).1 (ω.2.2.1 t).2
  by_cases hm : t.2 = ω.1 t.1
  · simp only [TestedTable.honestRowWith, hm, ite_true, decide_true, rowList, Bool.cond_true]
    cases hq : Q.probe (ω.2.2.1 t).1 (ω.2.2.1 t).2 with
    | inl i =>
      have hG : (bitFormat er hk rawW shift Q hv).test.probe (ω.2.2.1 t).1 (ω.2.2.1 t).2 =
          .inl ((tableEquiv er _).symm i) := by
        change (Q.probe _ _).map _ id = _
        rw [hq]
        rfl
      rw [hq] at hp
      change i.val = _ at hp
      rw [hG, ← hp, decide_eq_true i.isLt, Bool.cond_true]
      exact list_tableEquiv_symm_fst er _ i
    | inr a =>
      have hG : (bitFormat er hk rawW shift Q hv).test.probe (ω.2.2.1 t).1 (ω.2.2.1 t).2 =
          .inr a := by
        change (Q.probe _ _).map _ id = _
        rw [hq]
        rfl
      rw [hq] at hp
      change _ + a.val = _ at hp
      rw [hG, ← hp, decide_eq_false (by omega), Bool.cond_false]
      exact hd
  · simp only [TestedTable.honestRowWith, hm, ite_false, decide_false, rowList, Bool.cond_false]

include hpos in
theorem val_honestAddress :
    (((bitFormat er hk rawW shift Q hv).honestWith d z ω).address t).val =
      addressNat (2 ^ r) (2 * (1 + m + n) * 2 ^ codeDegree (1 + m + n)) (decide (t.2 = ω.1 t.1))
        (pos ((ω.2.2.1 t).1.list, (ω.2.2.1 t).2)) := by
  have hp := hpos (ω.2.2.1 t).1 (ω.2.2.1 t).2
  by_cases hm : t.2 = ω.1 t.1
  · simp only [TestedTable.honestWith, hm, ite_true, decide_true, addressNat, Bool.true_and]
    cases hq : Q.probe (ω.2.2.1 t).1 (ω.2.2.1 t).2 with
    | inl i =>
      have hG : (bitFormat er hk rawW shift Q hv).test.probe (ω.2.2.1 t).1 (ω.2.2.1 t).2 =
          .inl ((tableEquiv er _).symm i) := by
        change (Q.probe _ _).map _ id = _
        rw [hq]
        rfl
      rw [hq] at hp
      change i.val = _ at hp
      rw [hG, ← hp, decide_eq_true i.isLt]
      rfl
    | inr a =>
      have hG : (bitFormat er hk rawW shift Q hv).test.probe (ω.2.2.1 t).1 (ω.2.2.1 t).2 =
          .inr a := by
        change (Q.probe _ _).map _ id = _
        rw [hq]
        rfl
      rw [hq] at hp
      change _ + a.val = _ at hp
      rw [hG, ← hp, decide_eq_false (by omega)]
      change a.val = _
      simp
  · simp only [TestedTable.honestWith, hm, ite_false, decide_false, addressNat, Bool.false_and,
      Bool.cond_false]
    rfl

theorem list_honestTape :
    (((bitFormat er hk rawW shift Q hv).honestWith d z ω).tape t).list =
      bif decide (t.2 = ω.1 t.1) then (ω.2.2.1 t).1.list
      else List.replicate (bitFormat er hk rawW shift Q hv).test.tape false := by
  by_cases hm : t.2 = ω.1 t.1
  · simp only [TestedTable.honestWith, hm, ite_true, decide_true, Bool.cond_true]
  · simp only [TestedTable.honestWith, hm, ite_false, decide_false, Bool.cond_false]
    exact List.ofFn_const _ _

/-- The honest table in trial `t`, read in the order of `tableEquiv`. -/
noncomputable def honestWord : Fin (2 ^ r * (2 * (1 + m + n) * 2 ^ codeDegree (1 + m + n))) →
    Bool :=
  (bitFormat er hk rawW shift Q hv).honestTableWith d z ω t ∘ (tableEquiv er _).symm

include hpos hraw hshift hd in
theorem list_honestWord :
    Word.list (honestWord er hk rawW shift Q hv (d := d) z ω t) =
      planTableOf (1 + m + n) (2 ^ codeDegree (1 + m + n)) (2 ^ r) r m (g z)
        (fun s σ => rawL s σ z.list)
        (rowList r (2 ^ r) (2 * (1 + m + n) * 2 ^ codeDegree (1 + m + n)) dl
          (decide (t.2 = ω.1 t.1)) (pos ((ω.2.2.1 t).1.list, (ω.2.2.1 t).2))
          (er (ω.2.2.2 t)).list) := by
  have hσ : (shift ((bitFormat er hk rawW shift Q hv).honestRowWith d ω t)).list =
      (rowList r (2 ^ r) (2 * (1 + m + n) * 2 ^ codeDegree (1 + m + n)) dl
        (decide (t.2 = ω.1 t.1)) (pos ((ω.2.2.1 t).1.list, (ω.2.2.1 t).2))
        (er (ω.2.2.2 t)).list).take m := by
    rw [hshift, ← list_honestRowWith' er hk rawW shift Q hv hpos hd ω t]
  rw [planTableOf, ← hσ]
  refine (list_eq_tableList_iff er hk (g z) _
    (fun t' => rawW (shift ((bitFormat er hk rawW shift Q hv).honestRowWith d ω t)) t' z)
    (fun s => rawL s _ z.list) (fun t' => hraw _ t' z) _).mpr ?_
  funext i
  simp [honestWord, TestedTable.honestTableWith, bitFormat]

theorem valid_honestWord : valid (honestWord er hk rawW shift Q hv (d := d) z ω t) := by
  refine (hv _).mpr ⟨z, (bitFormat er hk rawW shift Q hv).shift
    ((bitFormat er hk rawW shift Q hv).honestRowWith d ω t), ?_⟩
  funext i
  simp [honestWord, TestedTable.honestTableWith, bitFormat]

include hpos hd in
theorem list_honestRowWith :
    (er (((bitFormat er hk rawW shift Q hv).honestWith d z ω).row t)).list =
      rowList r (2 ^ r) (2 * (1 + m + n) * 2 ^ codeDegree (1 + m + n)) dl (decide (t.2 = ω.1 t.1))
        (pos ((ω.2.2.1 t).1.list, (ω.2.2.1 t).2)) (er (ω.2.2.2 t)).list :=
  list_honestRowWith' er hk rawW shift Q hv hpos hd ω t

include hcan hcanlen in
/-- "its canonical proof" -/
theorem list_honestProof :
    List.ofFn (((bitFormat er hk rawW shift Q hv).honestWith d z ω).proof t) =
      can (Word.list (honestWord er hk rawW shift Q hv (d := d) z ω t)) := by
  have hlen := hcanlen _ (valid_honestWord er hk rawW shift Q hv (d := d) z ω t)
  rw [← ofFn_getD hlen]
  exact congrArg List.ofFn (funext fun a => hcan _ a)

include hpos hraw hshift hd in
/-- The raw replies to every row. -/
theorem list_honestRaws :
    ((List.finRange (2 ^ r)).flatMap fun s =>
      (((bitFormat er hk rawW shift Q hv).honestWith d z ω).raw t
        (er.symm ((wordEquiv r).symm s))).list) =
      (List.range (2 ^ r)).flatMap fun s => rawL (bits r s)
        ((rowList r (2 ^ r) (2 * (1 + m + n) * 2 ^ codeDegree (1 + m + n)) dl
          (decide (t.2 = ω.1 t.1)) (pos ((ω.2.2.1 t).1.list, (ω.2.2.1 t).2))
          (er (ω.2.2.2 t)).list).take m) z.list := by
  rw [← flatMap_finRange]
  refine List.flatMap_congr fun s _ => ?_
  change (rawW (shift ((bitFormat er hk rawW shift Q hv).honestRowWith d ω t))
    (er.symm ((wordEquiv r).symm s)) z).list = _
  rw [hraw, Equiv.apply_symm_apply, list_wordEquiv_symm, hshift,
    list_honestRowWith' er hk rawW shift Q hv hpos hd ω t]

include hpos hcan hcanlen in
/-- "the true vector of probe answers for every possible tape" -/
theorem list_honestVectors :
    ((List.finRange (2 ^ (bitFormat er hk rawW shift Q hv).test.tape)).flatMap fun s =>
      (((bitFormat er hk rawW shift Q hv).honestWith d z ω).vector t
        ((wordEquiv _).symm s)).list) =
      (List.range (2 ^ (bitFormat er hk rawW shift Q hv).test.tape)).flatMap fun s =>
        (List.range q).map fun k =>
          (Word.list (honestWord er hk rawW shift Q hv (d := d) z ω t) ++
            can (Word.list (honestWord er hk rawW shift Q hv (d := d) z ω t))).getD
              (pos (bits (bitFormat er hk rawW shift Q hv).test.tape s, k)) false := by
  rw [← flatMap_finRange]
  refine List.flatMap_congr fun s _ => ?_
  rw [← ofFn_eq_map_range]
  refine congrArg List.ofFn (funext fun k => ?_)
  set hw := honestWord er hk rawW shift Q hv (d := d) z ω t with hhw
  have h₁ (x : Fin (2 ^ r * (2 * (1 + m + n) * 2 ^ codeDegree (1 + m + n))) ⊕ Fin (Q.last + 1)) :
      Sum.elim ((bitFormat er hk rawW shift Q hv).honestTableWith d z ω t) (Q.canonical hw)
        (x.map (tableEquiv er _).symm id) = Sum.elim hw (Q.canonical hw) x := by
    cases x <;> rfl
  have h₂ := UniformTest.getD_append_list hw (Q.canonical hw)
    (Q.probe ((wordEquiv (bitFormat er hk rawW shift Q hv).test.tape).symm s) k)
  have h₃ : Word.list (Q.canonical hw) = can (Word.list hw) :=
    list_honestProof er hk rawW shift Q hv hcan hcanlen z ω t
  have h₄ := hpos ((wordEquiv (bitFormat er hk rawW shift Q hv).test.tape).symm s) k
  rw [list_wordEquiv_symm] at h₄
  rw [h₃, h₄] at h₂
  exact (h₁ _).trans h₂.symm

include hpos hcan hcanlen hraw hshift hd in
/-- **One trial of the honest plan, on bits.** -/
theorem encodeTrial_honestWith :
    TestedTable.encodeTrial er (Nat.clog 2 (Q.last + 1))
      ((bitFormat er hk rawW shift Q hv).honestWith d z ω) t =
      trialList (1 + m + n) (2 ^ codeDegree (1 + m + n)) (2 ^ r) r m
        (2 ^ (bitFormat er hk rawW shift Q hv).test.tape)
        (bitFormat er hk rawW shift Q hv).test.tape q (g z) dl pos can (fun s σ => rawL s σ z.list)
        (decide (t.2 = ω.1 t.1))
        (ω.2.2.1 t).1.list (ω.2.2.1 t).2 (er (ω.2.2.2 t)).list := by
  have hlen := hcanlen _ (valid_honestWord er hk rawW shift Q hv (d := d) z ω t)
  rw [TestedTable.encodeTrial, trialList, trialFrom,
    list_honestRowWith er hk rawW shift Q hv hpos hd z ω t,
    val_honestAddress er hk rawW shift Q hv hpos z ω t,
    list_honestTape er hk rawW shift Q hv z ω t,
    list_honestRaws er hk rawW shift Q hv hpos hraw hshift hd z ω t,
    list_honestProof er hk rawW shift Q hv hcan hcanlen z ω t,
    list_honestVectors er hk rawW shift Q hv hpos hcan hcanlen z ω t,
    ← list_honestWord er hk rawW shift Q hv hpos hraw hshift hd z ω t, hlen]

include hpos hcan hcanlen hraw hshift hd in
/-- **The honest plan, on bits.** The plan computed from the coins and the menu is the content of
the honest plan for the draw that they give. -/
theorem encodeMoves_honestWith (hdl : dl = List.replicate r false)
    (u : Word (M * 3 * (bitFormat er hk rawW shift Q hv).test.tape + M * 3 * r))
    (v : Fin (Fintype.card (Menu M q))) :
    TestedTable.encodeMoves er (Nat.clog 2 (Q.last + 1))
      ((bitFormat er hk rawW shift Q hv).honestWith d z
        ((drawEquiv (bitFormat er hk rawW shift Q hv) er M).symm (u, v))) =
      planWith M (1 + m + n) (2 ^ codeDegree (1 + m + n)) (2 ^ r) r m
        (2 ^ (bitFormat er hk rawW shift Q hv).test.tape)
        (bitFormat er hk rawW shift Q hv).test.tape q (g z) pos can (fun s σ => rawL s σ z.list)
        u.list v := by
  subst hdl
  rw [TestedTable.encodeMoves, planWith]
  congr 1
  · rw [menuHeaderTable, getD_ofFn _ v.isLt]
    rfl
  · rw [← flatMap_finRange]
    refine List.flatMap_congr fun i _ => ?_
    rw [encodeTrial_honestWith er hk rawW shift Q hv hpos hcan hcanlen hraw hshift hd]
    have htape := list_drawEquiv_symm_tape (bitFormat er hk rawW shift Q hv) er u v i.isLt
    have hrow := list_drawEquiv_symm_row (bitFormat er hk rawW shift Q hv) er u v i.isLt
    simp only [Fin.eta] at htape hrow
    rw [htape, hrow, markTable, coordTable, getD_ofFn _ v.isLt, getD_ofFn _ v.isLt,
      getD_ofFn _ i.isLt, getD_ofFn _ i.isLt]
    rfl

end Format

instance {M q : ℕ} [NeZero M] [NeZero q] : NeZero (Fintype.card (Menu M q)) :=
  ⟨Fintype.card_ne_zero⟩

section Law

variable {N m n q r : ℕ} {Row : Type} [Fintype Row] [Nonempty Row] {g : Word N → Bool} {δ : ℝ}
  (G : TestedTable N m n q Row g δ) (er : Row ≃ Word r) {M : ℕ} [NeZero M] [NeZero q]
  {β : Type} (F : Word (M * 3 * G.test.tape + M * 3 * r) × Fin (Fintype.card (Menu M q)) → β)
  (f : G.HonestDraw M → β)

/-- The law of a function of the coins and the menu is the law of the function of the honest
draw that they give. -/
theorem map_uniform_draw (h : ∀ x, F x = f ((drawEquiv G er M).symm x)) :
    (uniform _).map F = (uniform (G.HonestDraw M)).map f := by
  have hF : F = f ∘ (drawEquiv G er M).symm := funext h
  rw [hF, ← PMF.map_comp, uniform_map_equiv]

end Law

/-! ### Running time -/

section Time

variable {α X : Type} [Coded α] [Coded X] {nn : X → ℕ} {Rel : X → List Bool → Bool} {δ : ℝ}
  {q : ℕ} (U : UniformTest X nn Rel δ q)

@[fun_prop]
theorem Machine.Feasible.uniformTape {K : Memory × α → X} (hK : Feasible K) :
    Feasible fun x => U.tape (K x) := by
  have h := U.polyTime_tape.feasible.comp hK
  exact h

@[fun_prop]
theorem Machine.Feasible.uniformPosition {a : Memory × α → X × (List Bool × ℕ)}
    (ha : Feasible a) : Feasible fun x => U.position (a x) := by
  have h := U.polyTime_position.feasible.comp ha
  exact h

@[fun_prop]
theorem Machine.Feasible.uniformCanonical {a : Memory × α → X × List Bool} (ha : Feasible a) :
    Feasible fun x => U.canonical (a x) := by
  have h := U.polyTime_canonical.feasible.comp ha
  exact h

/-- "A uniform tape `ρ` of `O_δ(log(M+2))` bits": there are polynomially many tapes. -/
theorem feasible_pow_tape {K : Memory × α → X} (hK : Feasible K) :
    Feasible fun x => 2 ^ U.tape (K x) :=
  Feasible.two_pow (by fun_prop) (m := fun x => (2 * (size (K x) + 2) + 1) ^ U.width)
    (by fun_prop) fun x => (Nat.pow_le_pow_right (by norm_num) (U.tape_le _)).trans (by
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left (pow_clog_le _) _)

end Time

/-- The parameters of a plan on bits: the circuit, the record, the coins and the menu, then
`k, 2^c, P, r, m`, then `2^T, T, ⌈log(N+1)⌉`, then the two moduli. -/
abbrev PlanInput :=
  (Σ N, Circuit N) × (List Bool × (List Bool × (ℕ × ((ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) ×
    ((ℕ × (ℕ × ℕ)) × (List Bool × List Bool))))))

/-- The honest plan of the explicit Construction 6.1 on bits, from its parameters. -/
noncomputable def allPlanOf {nn : (Σ N, Circuit N) → ℕ} {Rel} {δ : ℝ} {q : ℕ}
    (U : UniformTest (Σ N, Circuit N) nn Rel δ q) (R R' M : ℕ) (y : PlanInput) : List Bool :=
  planWith M y.2.2.2.2.1.1 y.2.2.2.2.1.2.1 y.2.2.2.2.1.2.2.1 y.2.2.2.2.1.2.2.2.1
    y.2.2.2.2.1.2.2.2.2 y.2.2.2.2.2.1.1 y.2.2.2.2.2.1.2.1 q
    (Circuit.evalListing y.1.2.listing y.2.1) (fun p => U.position (y.1, p))
    (fun l => U.canonical (y.1, l))
    (fun s σ => rawAll y.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2 R R' y.2.2.2.2.2.1.2.2 s σ y.2.1)
    y.2.2.1 y.2.2.2.1

set_option maxHeartbeats 8000000 in
-- `fun_prop` works through the nested projections of many arguments.
theorem allPlanOf_base {nn : (Σ N, Circuit N) → ℕ} {Rel} {δ : ℝ} {q : ℕ}
    (U : UniformTest (Σ N, Circuit N) nn Rel δ q) (R R' M : ℕ) :
    Feasible fun y : Memory × PlanInput => allPlanOf U R R' M y.2 := by
  unfold allPlanOf planWith trialList trialFrom planTableOf rowList addressNat tableList encRow
  fun_prop

/-- The honest plan of the explicit Construction 7.1 on bits, from its parameters. -/
noncomputable def maskPlanOf {nn : (Σ N, Circuit N) → ℕ} {Rel} {δ : ℝ} {q : ℕ}
    (U : UniformTest (Σ N, Circuit N) nn Rel δ q) (R R' M : ℕ) (y : PlanInput) : List Bool :=
  planWith M y.2.2.2.2.1.1 y.2.2.2.2.1.2.1 y.2.2.2.2.1.2.2.1 y.2.2.2.2.1.2.2.2.1
    y.2.2.2.2.1.2.2.2.2 y.2.2.2.2.2.1.1 y.2.2.2.2.2.1.2.1 q
    (Circuit.evalListing y.1.2.listing y.2.1) (fun p => U.position (y.1, p))
    (fun l => U.canonical (y.1, l))
    (fun s σ => rawMask y.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2 R R' y.2.2.2.2.2.1.2.2
      y.2.2.2.2.1.2.2.2.2 s σ y.2.1)
    y.2.2.1 y.2.2.2.1

set_option maxHeartbeats 8000000 in
-- `fun_prop` works through the nested projections of many arguments.
theorem maskPlanOf_base {nn : (Σ N, Circuit N) → ℕ} {Rel} {δ : ℝ} {q : ℕ}
    (U : UniformTest (Σ N, Circuit N) nn Rel δ q) (R R' M : ℕ) :
    Feasible fun y : Memory × PlanInput => maskPlanOf U R R' M y.2 := by
  unfold maskPlanOf planWith trialList trialFrom planTableOf rowList addressNat tableList encRow
  fun_prop

/-- The numbers `k, 2^c, P, r, m` of the tables `W^all`. -/
def allNumbers (R R' D N : ℕ) : ℕ × (ℕ × (ℕ × (ℕ × ℕ))) :=
  (1 + seedBits R D N + allBits R R' D N,
    2 ^ codeDegree (1 + seedBits R D N + allBits R R' D N), 2 ^ seedBits R D N, seedBits R D N,
    seedBits R D N)

/-- The numbers `k, 2^c, P, r, m` of the tables `W^mask`, whose rows are `s ++ w`. -/
def maskNumbers (R R' D N : ℕ) : ℕ × (ℕ × (ℕ × (ℕ × ℕ))) :=
  (1 + seedBits R D N + maskBits R R' D N,
    2 ^ codeDegree (1 + seedBits R D N + maskBits R R' D N),
    2 ^ (seedBits R D N + Nat.clog 2 (2 * N)), seedBits R D N + Nat.clog 2 (2 * N),
    seedBits R D N)

/-- The moduli of the two fields of the explicit sketch. -/
def moduli (D N : ℕ) : List Bool × List Bool :=
  (modulus (Nat.clog 2 (2 * N)), modulus (printDegree D N))

section Numbers

variable {α : Type} [Coded α] {N : Memory × α → ℕ} (hN : Feasible N) (R R' D : ℕ)

include hN in
theorem feasible_allNumbers : Feasible fun x => allNumbers R R' D (N x) := by
  have hQ := feasible_pow_codeDegree hN R D (n := fun x => allBits R R' D (N x)) (by fun_prop)
  have hP := feasible_pow_seedBits hN R D
  have hk : Feasible fun x => 1 + seedBits R D (N x) + allBits R R' D (N x) := by fun_prop
  have hm : Feasible fun x => seedBits R D (N x) := by fun_prop
  exact hk.pair (hQ.pair (hP.pair (hm.pair hm)))

include hN in
theorem feasible_maskNumbers : Feasible fun x => maskNumbers R R' D (N x) := by
  have hQ := feasible_pow_codeDegree hN R D (n := fun x => maskBits R R' D (N x)) (by fun_prop)
  have hP : Feasible fun x => 2 ^ (seedBits R D (N x) + Nat.clog 2 (2 * N x)) :=
    Feasible.two_pow (by fun_prop) (m := fun x => (4 * N x + 1) ^ (2 * R) *
      (2 * (D * N x) + 1) * (4 * N x + 1)) (by fun_prop) fun x => two_pow_maskRows_le R D (N x)
  have hk : Feasible fun x => 1 + seedBits R D (N x) + maskBits R R' D (N x) := by fun_prop
  have hr : Feasible fun x => seedBits R D (N x) + Nat.clog 2 (2 * N x) := by fun_prop
  have hm : Feasible fun x => seedBits R D (N x) := by fun_prop
  exact hk.pair (hQ.pair (hP.pair (hr.pair hm)))

include hN in
theorem feasible_moduli : Feasible fun x => moduli D (N x) :=
  (feasible_modulus_field hN).pair (feasible_modulus_print hN D)

end Numbers

/-! ### The explicit Construction 6.1 -/

namespace ExplicitTwoStageParams

variable {ε : ℝ} (X : ExplicitTwoStageParams ε)

/-- The number of free coins of an honest draw: a tape and a seed for each trial. -/
def coins (a : (Σ N, Circuit N) × List Bool) : ℕ :=
  X.M * 3 * X.test.tape a.1 + X.M * 3 * seedBits X.R X.D a.1.2.listing.1

/-- The parameters of the honest plan. -/
def planInput (a : ((Σ N, Circuit N) × List Bool) × (List Bool × ℕ)) : PlanInput :=
  (a.1.1, (a.1.2, (a.2.1, (a.2.2, (allNumbers X.R X.R' X.D a.1.1.2.listing.1,
    ((2 ^ X.test.tape a.1.1, (X.test.tape a.1.1, Nat.clog 2 (a.1.1.2.listing.1 + 1))),
      moduli X.D a.1.1.2.listing.1))))))

/-- **The honest plan of the explicit Construction 6.1, on bits.** The input is the circuit, the
record, the free coins and the number of the menu. -/
noncomputable def plan (a : ((Σ N, Circuit N) × List Bool) × (List Bool × ℕ)) : List Bool :=
  allPlanOf X.test X.R X.R' X.M (X.planInput a)

theorem polyTime_coins : PolyTime X.coins := by
  have h : Feasible fun x : Memory × ((Σ N, Circuit N) × List Bool) => X.coins x.2 := by
    unfold coins
    fun_prop
  exact Feasible.polyTime h

/-- **Proposition 7.3**, the honest plans of the explicit Construction 6.1 are computed in
polynomial time from the circuit, the record, the coins and the menu. -/
theorem polyTime_plan : PolyTime X.plan := by
  have hN : Feasible fun x : Memory × (((Σ N, Circuit N) × List Bool) × (List Bool × ℕ)) =>
      x.2.1.1.2.listing.1 := by fun_prop
  have hK : Feasible fun x : Memory × (((Σ N, Circuit N) × List Bool) × (List Bool × ℕ)) =>
      x.2.1.1 := by fun_prop
  have hT := feasible_pow_tape X.test hK
  have hz : Feasible fun x : Memory × (((Σ N, Circuit N) × List Bool) × (List Bool × ℕ)) =>
      x.2.1.2 := by fun_prop
  have hu : Feasible fun x : Memory × (((Σ N, Circuit N) × List Bool) × (List Bool × ℕ)) =>
      x.2.2.1 := by fun_prop
  have hv : Feasible fun x : Memory × (((Σ N, Circuit N) × List Bool) × (List Bool × ℕ)) =>
      x.2.2.2 := by fun_prop
  have h₂ : Feasible fun x : Memory × (((Σ N, Circuit N) × List Bool) × (List Bool × ℕ)) =>
      (X.test.tape x.2.1.1, Nat.clog 2 (x.2.1.1.2.listing.1 + 1)) := by fun_prop
  have h := hK.pair (hz.pair (hu.pair (hv.pair ((feasible_allNumbers hN X.R X.R' X.D).pair
    ((hT.pair h₂).pair (feasible_moduli hN X.D))))))
  have hF : Feasible fun x : Memory × (((Σ N, Circuit N) × List Bool) × (List Bool × ℕ)) =>
      X.plan x.2 := (allPlanOf_base X.test X.R X.R' X.M).comp h
  exact Feasible.polyTime hF

variable {N : ℕ} [NeZero N] (C : Circuit N)

/-- The content of a pure plan of the explicit Construction 6.1 in bits. -/
noncomputable def encodeMoves : (X.protocol C).format.Moves X.M → List Bool :=
  TestedTable.encodeMoves (Equiv.refl _) (Nat.clog 2 ((X.protocol C).format.test.last + 1))

theorem encodeMoves_injective : Function.Injective (X.encodeMoves C) :=
  TestedTable.encodeMoves_injective _ _ (Nat.le_pow_clog one_lt_two _)

/-- The honest draw of the explicit Construction 6.1 as free coins and a menu. -/
noncomputable def drawEquiv : (X.protocol C).format.HonestDraw X.M ≃
    Word (X.M * 3 * (X.protocol C).format.test.tape + X.M * 3 * seedBits X.R X.D N) ×
      Fin (Fintype.card (Menu X.M X.q)) :=
  TrulyConcurrentDebate.drawEquiv (X.protocol C).format (Equiv.refl _) X.M

set_option maxHeartbeats 400000 in
-- Unifying the length of the coins with the length in the format unfolds both lengths.
/-- The bits computed by `plan` are the content of the honest plan for the draw given by the coins
and the menu, with the row of zeros as the default row. -/
theorem plan_eq (z : Word N) (u : Word (X.coins (⟨N, C⟩, z.list)))
    (v : Fin (Fintype.card (Menu X.M X.q))) :
    X.plan ((⟨N, C⟩, z.list), (u.list, v.val)) =
      X.encodeMoves C ((X.protocol C).format.honestWith default z
        ((X.drawEquiv C).symm (u, v))) := by
  obtain ⟨hF, hK, -, hb, -⟩ := explicit_lengths (N := N) X.hD
  have h := encodeMoves_honestWith (Equiv.refl (Word (seedBits X.R X.D N))) (by omega)
    (allRaw (explicitSketch X.R X.R' X.D N)) id (X.test.test ⟨N, C⟩)
    (fun W => allValid_iff X.hR' X.hR X.hD C W)
    (pos := fun p => X.test.position (⟨N, C⟩, p)) (can := fun l => X.test.canonical (⟨N, C⟩, l))
    (rawL := rawAll (modulus (Nat.clog 2 (2 * N))) (modulus (printDegree X.D N)) X.R X.R'
      (Nat.clog 2 (N + 1))) (d := default) (dl := List.replicate (seedBits X.R X.D N) false)
    (M := X.M) (fun ρ k => X.test.position_probe ⟨N, C⟩ ρ k) (fun _ _ => rfl)
    (fun W hW => X.test.length_canonical ⟨N, C⟩ _ hW)
    (fun σ t x => list_allRaw_binarySketch hF hK hb σ t x)
    (fun t => (List.take_of_length_le (by simp)).symm) (List.ofFn_const _ _) z rfl
    (show Word (X.M * 3 * (X.protocol C).format.test.tape + X.M * 3 * seedBits X.R X.D N)
      from u) v
  simp only [plan, planInput, allPlanOf, allNumbers, moduli, Circuit.evalListing_listing]
  exact h.symm

/-- The law of the bits computed from uniform coins and a uniform menu is the law of the honest
plan in bits. -/
theorem law_plan (z : Word N) :
    (uniform (Word (X.coins (⟨N, C⟩, z.list)) × Fin (Fintype.card (Menu X.M X.q)))).map
        (fun x => X.plan ((⟨N, C⟩, z.list), (x.1.list, x.2.val))) =
      (uniform ((X.protocol C).format.HonestDraw X.M)).map fun ω =>
        X.encodeMoves C ((X.protocol C).format.honestWith default z ω) :=
  map_uniform_draw (X.protocol C).format (Equiv.refl _) _ _ fun x => X.plan_eq C z x.1 x.2

end ExplicitTwoStageParams

/-! ### The explicit Construction 7.1 -/

namespace ExplicitThreeStageParams

variable {ε : ℝ} (X : ExplicitThreeStageParams ε)

/-- The number of free coins of an honest draw: a tape and a row `s ++ w` for each trial. -/
def coins (a : (Σ N, Circuit N) × List Bool) : ℕ :=
  X.M * 3 * X.test.tape a.1 +
    X.M * 3 * (seedBits X.R X.D a.1.2.listing.1 + Nat.clog 2 (2 * a.1.2.listing.1))

/-- The parameters of the honest plan. -/
def planInput (a : ((Σ N, Circuit N) × List Bool) × (List Bool × ℕ)) : PlanInput :=
  (a.1.1, (a.1.2, (a.2.1, (a.2.2, (maskNumbers X.R X.R' X.D a.1.1.2.listing.1,
    ((2 ^ X.test.tape a.1.1, (X.test.tape a.1.1, Nat.clog 2 (a.1.1.2.listing.1 + 1))),
      moduli X.D a.1.1.2.listing.1))))))

/-- **The honest plan of the explicit Construction 7.1, on bits.** The input is the circuit, the
record, the free coins and the number of the menu. -/
noncomputable def plan (a : ((Σ N, Circuit N) × List Bool) × (List Bool × ℕ)) : List Bool :=
  maskPlanOf X.test X.R X.R' X.M (X.planInput a)

theorem polyTime_coins : PolyTime X.coins := by
  have h : Feasible fun x : Memory × ((Σ N, Circuit N) × List Bool) => X.coins x.2 := by
    unfold coins
    fun_prop
  exact Feasible.polyTime h

/-- **Proposition 7.3**, the honest plans of the explicit Construction 7.1 are computed in
polynomial time from the circuit, the record, the coins and the menu. -/
theorem polyTime_plan : PolyTime X.plan := by
  have hN : Feasible fun x : Memory × (((Σ N, Circuit N) × List Bool) × (List Bool × ℕ)) =>
      x.2.1.1.2.listing.1 := by fun_prop
  have hK : Feasible fun x : Memory × (((Σ N, Circuit N) × List Bool) × (List Bool × ℕ)) =>
      x.2.1.1 := by fun_prop
  have hT := feasible_pow_tape X.test hK
  have hz : Feasible fun x : Memory × (((Σ N, Circuit N) × List Bool) × (List Bool × ℕ)) =>
      x.2.1.2 := by fun_prop
  have hu : Feasible fun x : Memory × (((Σ N, Circuit N) × List Bool) × (List Bool × ℕ)) =>
      x.2.2.1 := by fun_prop
  have hv : Feasible fun x : Memory × (((Σ N, Circuit N) × List Bool) × (List Bool × ℕ)) =>
      x.2.2.2 := by fun_prop
  have h₂ : Feasible fun x : Memory × (((Σ N, Circuit N) × List Bool) × (List Bool × ℕ)) =>
      (X.test.tape x.2.1.1, Nat.clog 2 (x.2.1.1.2.listing.1 + 1)) := by fun_prop
  have h := hK.pair (hz.pair (hu.pair (hv.pair ((feasible_maskNumbers hN X.R X.R' X.D).pair
    ((hT.pair h₂).pair (feasible_moduli hN X.D))))))
  have hF : Feasible fun x : Memory × (((Σ N, Circuit N) × List Bool) × (List Bool × ℕ)) =>
      X.plan x.2 := (maskPlanOf_base X.test X.R X.R' X.M).comp h
  exact Feasible.polyTime hF

variable {N : ℕ} [NeZero N] (C : Circuit N)

/-- The content of a pure plan of the explicit Construction 7.1 in bits. -/
noncomputable def encodeMoves : (X.protocol C).format.Moves X.M → List Bool :=
  TestedTable.encodeMoves (maskRowEquiv _ _)
    (Nat.clog 2 ((X.protocol C).format.test.last + 1))

theorem encodeMoves_injective : Function.Injective (X.encodeMoves C) :=
  TestedTable.encodeMoves_injective _ _ (Nat.le_pow_clog one_lt_two _)

/-- The honest draw of the explicit Construction 7.1 as free coins and a menu. -/
noncomputable def drawEquiv : (X.protocol C).format.HonestDraw X.M ≃
    Word (X.M * 3 * (X.protocol C).format.test.tape +
      X.M * 3 * (seedBits X.R X.D N + Nat.clog 2 (2 * N))) ×
      Fin (Fintype.card (Menu X.M X.q)) :=
  TrulyConcurrentDebate.drawEquiv (X.protocol C).format (maskRowEquiv _ _) X.M

/-- The bits computed by `plan` are the content of the honest plan for the draw given by the coins
and the menu, with the row of zeros as the default row. -/
theorem plan_eq (z : Word N) (u : Word (X.coins (⟨N, C⟩, z.list)))
    (v : Fin (Fintype.card (Menu X.M X.q))) :
    X.plan ((⟨N, C⟩, z.list), (u.list, v.val)) =
      X.encodeMoves C ((X.protocol C).format.honestWith default z
        ((X.drawEquiv C).symm (u, v))) := by
  obtain ⟨hF, hK, -, hb, -⟩ := explicit_lengths (N := N) X.hD
  have h := encodeMoves_honestWith (maskRowEquiv (seedBits X.R X.D N) (Nat.clog 2 (2 * N)))
    (by omega) (maskRaw (explicitSketch X.R X.R' X.D N)) Prod.fst (X.test.test ⟨N, C⟩)
    (fun W => maskValid_iff X.hR' X.hR X.hD C W)
    (pos := fun p => X.test.position (⟨N, C⟩, p)) (can := fun l => X.test.canonical (⟨N, C⟩, l))
    (rawL := rawMask (modulus (Nat.clog 2 (2 * N))) (modulus (printDegree X.D N)) X.R X.R'
      (Nat.clog 2 (N + 1)) (seedBits X.R X.D N)) (d := default)
    (dl := List.replicate (seedBits X.R X.D N + Nat.clog 2 (2 * N)) false)
    (M := X.M) (fun ρ k => X.test.position_probe ⟨N, C⟩ ρ k) (fun _ _ => rfl)
    (fun W hW => X.test.length_canonical ⟨N, C⟩ _ hW)
    (fun σ t x => by
      rw [list_maskRowEquiv]
      exact list_maskRaw_binarySketch hF hK hb σ t.1 t.2 x)
    (fun t => by
      rw [list_maskRowEquiv]
      exact (List.take_left' (Word.length_list _)).symm)
    (by
      rw [list_maskRowEquiv, List.replicate_add]
      exact congrArg₂ _ (List.ofFn_const _ _) (List.ofFn_const _ _)) z rfl
    (show Word (X.M * 3 * (X.protocol C).format.test.tape +
      X.M * 3 * (seedBits X.R X.D N + Nat.clog 2 (2 * N))) from u) v
  simp only [plan, planInput, maskPlanOf, maskNumbers, moduli, Circuit.evalListing_listing]
  exact h.symm

/-- The law of the bits computed from uniform coins and a uniform menu is the law of the honest
plan in bits. -/
theorem law_plan (z : Word N) :
    (uniform (Word (X.coins (⟨N, C⟩, z.list)) × Fin (Fintype.card (Menu X.M X.q)))).map
        (fun x => X.plan ((⟨N, C⟩, z.list), (x.1.list, x.2.val))) =
      (uniform ((X.protocol C).format.HonestDraw X.M)).map fun ω =>
        X.encodeMoves C ((X.protocol C).format.honestWith default z ω) :=
  map_uniform_draw (X.protocol C).format (maskRowEquiv _ _) _ _ fun x => X.plan_eq C z x.1 x.2

end ExplicitThreeStageParams

end TrulyConcurrentDebate
