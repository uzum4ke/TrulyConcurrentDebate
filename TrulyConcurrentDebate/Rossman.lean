module

public import TrulyConcurrentDebate.RossmanFacts
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Rossman's stopping time

Rossman, *The average sensitivity of bounded-depth formulas*, Definition 8 and Lemma 9.

The stopping time `q(Φ)` of a formula is defined by induction: `1` for a literal, and
`p(Φ)/(14·k(Φ))` for a gate, where `p(Φ)` is the least stopping time of an input and `k(Φ)` is the
largest decision-tree depth of an input under the restriction at time `p(Φ)`. "The choice of
definition `q(Φ) = p(Φ)/14·k(Φ)` allows us to apply the Switching Lemma", whose constant there is
`5`, because `5/14 < 1/e`. The switching lemma proved here has the constant `16`, so `stop` uses
`44` in place of `14`: `16/44 < 1/e` as well. The definitions and proofs are otherwise Rossman's.

A gate may have no inputs here. Then `p(Φ) = 1`, the least of the empty family and `1`.
-/

@[expose] public section

open MeasureTheory

namespace TrulyConcurrentDebate

namespace Rossman

open Switching

variable {n : ℕ}

/-! ### Definition 8 -/

/-- `k(Φ)` for a gate with inputs `φ`, as a function of the restriction `R_{p(Φ)}`: "the maximum
decision-tree depth among children `Ψ` of `Φ` upon being hit with the restriction". It is at least
one: "we set `k(Φ) = 1` in the event that `D(Ψ↾R_{p(Φ)}) = 0` for all `Ψ`". -/
noncomputable def kOf {ι : Type} [Fintype ι] (φ : ι → WideFormula n) (ρ : Partial n) : ℕ :=
  max 1 (Finset.univ.sup fun i => treeDepth fun x => (φ i).Eval (fill ρ x))

/-- **Definition 8** (Rossman): the stopping time `q(Φ)`, with `44` in place of `14`. "If `Φ` has
depth 0 …, then `q(Φ) := 1`. If `Φ` is `AND(Ψ_1, …, Ψ_m)` or `OR(Ψ_1, …, Ψ_m)`, then
`q(Φ) := p(Φ)/14·k(Φ)` where `p(Φ) := min_i q(Ψ_i)`". -/
noncomputable def stop (ω : Fin n → Bool × ℝ) : WideFormula n → ℝ
  | .leaf _ => 1
  | @WideFormula.gate _ _ ι _ φ =>
    ((Finset.univ : Finset ι).fold min 1 fun i => stop ω (φ i)) /
      (44 * kOf φ (restr ((Finset.univ : Finset ι).fold min 1 fun i => stop ω (φ i)) ω))

/-- `p(Φ)` for a gate with inputs `φ`: "the most advanced (i.e. minimum) stopping time `q(Ψ)`
among children `Ψ` of `Φ`". -/
noncomputable def pStop (ω : Fin n → Bool × ℝ) {ι : Type} [Fintype ι] (φ : ι → WideFormula n) :
    ℝ :=
  Finset.univ.fold min 1 fun i => stop ω (φ i)

theorem stop_leaf (ω : Fin n → Bool × ℝ) (s : Source n) : stop ω (.leaf s) = 1 := rfl

theorem stop_gate (ω : Fin n → Bool × ℝ) (c : Bool) {ι : Type} [Fintype ι]
    (φ : ι → WideFormula n) :
    stop ω (.gate c ι φ) = pStop ω φ / (44 * kOf φ (restr (pStop ω φ) ω)) := rfl

section Gate

variable {ι : Type} [Fintype ι] (φ : ι → WideFormula n)

theorem one_le_kOf (ρ : Partial n) : 1 ≤ kOf φ ρ := le_max_left _ _

theorem treeDepth_le_kOf (ρ : Partial n) (i : ι) :
    treeDepth (fun x => (φ i).Eval (fill ρ x)) ≤ kOf φ ρ :=
  le_max_of_le_right (Finset.le_sup (f := fun i => treeDepth fun x => (φ i).Eval (fill ρ x))
    (Finset.mem_univ i))

theorem kOf_le (ρ : Partial n) : kOf φ ρ ≤ n + 1 :=
  max_le (by omega) ((Finset.sup_le fun i _ => treeDepth_le_card _).trans (by omega))

/-- If `k(Φ) > 1`, some input has decision-tree depth `k(Φ)`. -/
theorem exists_eq_kOf {ρ : Partial n} (h : 1 < kOf φ ρ) :
    ∃ i, treeDepth (fun x => (φ i).Eval (fill ρ x)) = kOf φ ρ := by
  have hsup : kOf φ ρ = Finset.univ.sup fun i => treeDepth fun x => (φ i).Eval (fill ρ x) := by
    unfold kOf at h ⊢
    omega
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra h'
    rw [Finset.not_nonempty_iff_eq_empty] at h'
    rw [hsup, h', Finset.sup_empty] at h
    exact absurd h (by decide)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ hne
    fun i => treeDepth fun x => (φ i).Eval (fill ρ x)
  exact ⟨i, by rw [hsup, hi]⟩

theorem pStop_le_stop (ω : Fin n → Bool × ℝ) (i : ι) : pStop ω φ ≤ stop ω (φ i) :=
  (Finset.fold_min_le _).mpr (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)

theorem pStop_le_one (ω : Fin n → Bool × ℝ) : pStop ω φ ≤ 1 :=
  (Finset.fold_min_le _).mpr (Or.inl le_rfl)

end Gate

theorem stop_pos (ω : Fin n → Bool × ℝ) (Φ : WideFormula n) : 0 < stop ω Φ := by
  induction Φ with
  | leaf s => exact one_pos
  | gate c ι φ ih =>
    have hp : 0 < pStop ω φ := (Finset.lt_fold_min _).mpr ⟨one_pos, fun i _ => ih i⟩
    rw [stop_gate]
    exact div_pos hp (by have := one_le_kOf φ (restr (pStop ω φ) ω); positivity)

theorem pStop_pos (ω : Fin n → Bool × ℝ) {ι : Type} [Fintype ι] (φ : ι → WideFormula n) :
    0 < pStop ω φ :=
  (Finset.lt_fold_min _).mpr ⟨one_pos, fun i _ => stop_pos ω (φ i)⟩

theorem stop_le_one (ω : Fin n → Bool × ℝ) (Φ : WideFormula n) : stop ω Φ ≤ 1 := by
  cases Φ with
  | leaf s => exact le_rfl
  | gate c ι φ =>
    rw [stop_gate]
    have hk : (1 : ℝ) ≤ kOf φ (restr (pStop ω φ) ω) := by exact_mod_cast one_le_kOf φ _
    exact (div_le_self (pStop_pos ω φ).le (by linarith)).trans (pStop_le_one φ ω)

/-- The stopping time of a gate is at most a 44th of `p(Φ)`. -/
theorem stop_gate_le (ω : Fin n → Bool × ℝ) (c : Bool) {ι : Type} [Fintype ι]
    (φ : ι → WideFormula n) : stop ω (.gate c ι φ) ≤ pStop ω φ / 44 := by
  rw [stop_gate]
  have hk : (1 : ℝ) ≤ kOf φ (restr (pStop ω φ) ω) := by exact_mod_cast one_le_kOf φ _
  exact div_le_div_of_nonneg_left (pStop_pos ω φ).le (by norm_num) (by linarith)

/-- `q(Φ)` is a stopping time. -/
theorem stopping_stop (Φ : WideFormula n) : Stopping fun ω => stop ω Φ := by
  induction Φ with
  | leaf s => exact stopping_const 1
  | gate c ι φ ih =>
    simp only [stop_gate]
    have hp : Stopping fun ω => pStop ω φ := Stopping.fold_min Finset.univ fun i _ => ih i
    have := hp.div_restr (fun ω => (pStop_pos ω φ).le) (fun ρ => 44 * (kOf φ ρ : ℝ))
      fun ρ => by
        have : (1 : ℝ) ≤ kOf φ ρ := by exact_mod_cast one_le_kOf φ ρ
        linarith
    exact this

theorem stopping_pStop {ι : Type} [Fintype ι] (φ : ι → WideFormula n) :
    Stopping fun ω => pStop ω φ :=
  Stopping.fold_min Finset.univ fun i _ => stopping_stop (φ i)

theorem measurable_stop (Φ : WideFormula n) : Measurable fun ω => stop ω Φ := by
  induction Φ with
  | leaf s => exact measurable_const
  | gate c ι φ ih =>
    simp only [stop_gate]
    exact Measurable.div_restr (Measurable.fold_min Finset.univ fun i _ => ih i)
      fun ρ => 44 * (kOf φ ρ : ℝ)

theorem measurable_pStop {ι : Type} [Fintype ι] (φ : ι → WideFormula n) :
    Measurable fun ω => pStop ω φ :=
  Measurable.fold_min Finset.univ fun i _ => measurable_stop (φ i)

/-! ### The values of the stopping time -/

/-- A finite set that contains every value of `q(Φ)`. -/
noncomputable def vals : WideFormula n → Finset ℝ
  | .leaf _ => {1}
  | @WideFormula.gate _ _ ι _ φ =>
    (insert 1 ((Finset.univ : Finset ι).biUnion fun i => vals (φ i))).biUnion fun p =>
      (Finset.range (n + 2)).image fun k : ℕ => p / (44 * (k : ℝ))

theorem fold_min_mem {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    s.fold min 1 f ∈ insert 1 (s.image f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.fold_insert hi]
    rcases min_choice (f i) (s.fold min 1 f) with h | h <;> rw [h]
    · simp
    · rw [Finset.image_insert]
      rcases Finset.mem_insert.mp ih with h' | h'
      · rw [h']
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h')

theorem pStop_mem (ω : Fin n → Bool × ℝ) {ι : Type} [Fintype ι] (φ : ι → WideFormula n)
    (hvals : ∀ i, stop ω (φ i) ∈ vals (φ i)) :
    pStop ω φ ∈ insert 1 (Finset.univ.biUnion fun i => vals (φ i)) := by
  have h := fold_min_mem Finset.univ fun i => stop ω (φ i)
  rcases Finset.mem_insert.mp h with h | h
  · rw [pStop, h]
    exact Finset.mem_insert_self _ _
  · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩)
    rw [pStop, ← hi]
    exact hvals i

theorem stop_mem_vals (ω : Fin n → Bool × ℝ) (Φ : WideFormula n) : stop ω Φ ∈ vals Φ := by
  induction Φ with
  | leaf s => exact Finset.mem_singleton_self 1
  | gate c ι φ ih =>
    rw [stop_gate, vals]
    refine Finset.mem_biUnion.mpr ⟨pStop ω φ, pStop_mem ω φ ih, ?_⟩
    exact Finset.mem_image.mpr ⟨kOf φ (restr (pStop ω φ) ω),
      Finset.mem_range.mpr (Nat.lt_succ_of_le (kOf_le φ _)), rfl⟩

/-! ### Lemma 9 -/

/-- `16/44 < 1/e`. -/
theorem sixteen_div_le : (16 : ℝ) / 44 ≤ 1 / Real.exp 1 := by
  rw [div_le_div_iff₀ (by norm_num) (Real.exp_pos 1)]
  linarith [Real.exp_one_lt_d9]

open Classical in
/-- **Lemma 9** (Rossman), for one value `v` of the stopping time and a time `t ≤ v` (`t = αv` in
the paper): `P[D(Φ↾R_{αq}) ≥ ℓ | q(Φ) = q] ≤ (α/e)^ℓ`. The proof partitions the event
`q(Φ) = v` by the values of `p(Φ)` and `R_{p(Φ)}`, which are known at time `p(Φ)`, and applies
the switching lemma to the restriction that `markov` describes. -/
theorem lemma9 (c : Bool) {ι : Type} [Fintype ι] (φ : ι → WideFormula n) {v t : ℝ} (hv : 0 < v)
    (ht₀ : 0 ≤ t) (htv : t ≤ v) (ℓ : ℕ) :
    law n {ω | stop ω (.gate c ι φ) = v ∧
        ℓ ≤ treeDepth fun x => (WideFormula.gate c ι φ).Eval (fill (restr t ω) x)} ≤
      ENNReal.ofReal ((t / (Real.exp 1 * v)) ^ ℓ) * law n {ω | stop ω (.gate c ι φ) = v} := by
  let Φ : WideFormula n := .gate c ι φ
  let PS : Finset ℝ := insert 1 (Finset.univ.biUnion fun i => vals (φ i))
  let I : Finset (ℝ × Partial n) := PS ×ˢ Finset.univ
  let piece (x : ℝ × Partial n) : Set (Fin n → Bool × ℝ) :=
    {ω | pStop ω φ = x.1 ∧ restr x.1 ω = x.2 ∧ stop ω Φ = v}
  let deep (ω : Fin n → Bool × ℝ) : Prop :=
    ℓ ≤ treeDepth fun x => Φ.Eval (fill (restr t ω) x)
  let b : ℝ := (t / (Real.exp 1 * v)) ^ ℓ
  -- the pieces cover the event, are disjoint and measurable
  have hcover : {ω | stop ω Φ = v} = ⋃ x ∈ I, piece x := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro h
      exact ⟨(pStop ω φ, restr (pStop ω φ) ω), Finset.mem_product.mpr
        ⟨pStop_mem ω φ fun i => stop_mem_vals ω (φ i), Finset.mem_univ _⟩, rfl, rfl, h⟩
    · rintro ⟨x, -, -, -, h⟩
      exact h
  have hdisj : (I : Set (ℝ × Partial n)).PairwiseDisjoint piece := by
    rintro ⟨P, ρ⟩ - ⟨P', ρ'⟩ - hne
    refine Set.disjoint_left.mpr fun ω h h' => hne ?_
    obtain ⟨h₁, h₂, -⟩ := h
    obtain ⟨h₁', h₂', -⟩ := h'
    change pStop ω φ = P at h₁
    change pStop ω φ = P' at h₁'
    change restr P ω = ρ at h₂
    change restr P' ω = ρ' at h₂'
    have hP : P = P' := h₁.symm.trans h₁'
    subst hP
    exact Prod.ext rfl (h₂.symm.trans h₂')
  have hmeas (x : ℝ × Partial n) : MeasurableSet (piece x) :=
    ((measurableSet_eq_fun (measurable_pStop φ) measurable_const).inter
      ((measurableSet_restr_eq x.1 x.2).inter
        (measurableSet_eq_fun (measurable_stop Φ) measurable_const)))
  -- the bound on each piece
  have hpiece (x : ℝ × Partial n) :
      law n (piece x ∩ {ω | deep ω}) ≤ ENNReal.ofReal b * law n (piece x) := by
    obtain ⟨P, ρ⟩ := x
    by_cases hne : (piece (P, ρ)).Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      simp
    obtain ⟨ω₀, hP, hρ, hv₀⟩ := hne
    change pStop ω₀ φ = P at hP
    change restr P ω₀ = ρ at hρ
    have hP₀ : 0 < P := hP ▸ pStop_pos ω₀ φ
    have hP₁ : P ≤ 1 := hP ▸ pStop_le_one φ ω₀
    let K : ℕ := kOf φ ρ
    have hK : (1 : ℝ) ≤ K := by exact_mod_cast one_le_kOf φ ρ
    have hvP : v = P / (44 * K) := by
      rw [← hv₀]
      change stop ω₀ (.gate c ι φ) = _
      rw [stop_gate, hP, hρ]
    have hPv : P = 44 * K * v := by
      rw [hvP]
      field_simp
    let β := t / P
    have hβ₀ : 0 ≤ β := div_nonneg ht₀ hP₀.le
    have hβ₁ : β ≤ 1 := (div_le_one hP₀).mpr (htv.trans (by rw [hPv]; nlinarith))
    have hβt : β * P = t := div_mul_cancel₀ t hP₀.ne'
    -- the event that is decided at time `P`
    let E : Set (Fin n → Bool × ℝ) := {ω | pStop ω φ = P ∧ stop ω Φ = v}
    have hE : Determined P E := by
      rintro ω ω' hview ⟨h₁, h₂⟩
      have h₃ : pStop ω' φ = pStop ω φ := stopping_pStop φ P ω ω' hview h₁.ge
      have h₄ : restr P ω' = restr P ω := (restr_eq_of_view hview).symm
      refine ⟨h₃.trans h₁, ?_⟩
      rw [← h₂]
      change stop ω' (.gate c ι φ) = stop ω (.gate c ι φ)
      rw [stop_gate, stop_gate, h₃, h₁, h₄]
    let g : Partial n → Prop := fun θ => ℓ ≤ treeDepth fun x => Φ.Eval (fill θ x)
    have hset₁ : piece (P, ρ) = E ∩ {ω | restr P ω = ρ} := by
      ext ω
      simp only [piece, E, Set.mem_ofPred_eq, Set.mem_inter_iff]
      tauto
    have hset₂ : piece (P, ρ) ∩ {ω | deep ω} =
        E ∩ {ω | restr P ω = ρ} ∩ {ω | g (restr (β * P) ω)} := by
      rw [hβt, hset₁]
    rw [hset₂, markov hP₀.le hP₁ hβ₀ hβ₁ hE ρ g, ← hset₁, mul_comm]
    gcongr
    -- the switching lemma for the restricted gate
    have hg (i : ι) : HasTree K fun y => (φ i).Eval (fill ρ y) :=
      (hasTree_treeDepth _).mono (treeDepth_le_kOf φ ρ i)
    have hsw := switching_gate c hg hβ₀ hβ₁ ℓ
    change _ ≤ (t / (Real.exp 1 * v)) ^ ℓ
    refine le_trans (le_of_eq ?_) (hsw.trans (pow_le_pow_left₀ (by positivity) ?_ ℓ))
    · congr 1
      ext θ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, Φ, fill_merge]
      rfl
    have hv' : 0 < Real.exp 1 * v := by positivity
    calc 16 * β * K = t / v * (16 / 44) := by
          simp only [β]
          rw [hPv]
          field_simp
      _ ≤ t / v * (1 / Real.exp 1) :=
          mul_le_mul_of_nonneg_left sixteen_div_le (div_nonneg ht₀ hv.le)
      _ = t / (Real.exp 1 * v) := by
          field_simp
  -- assemble
  calc law n {ω | stop ω Φ = v ∧ deep ω}
      ≤ law n (⋃ x ∈ I, piece x ∩ {ω | deep ω}) := by
        refine measure_mono fun ω hω => ?_
        have h : ω ∈ ⋃ x ∈ I, piece x := hcover ▸ hω.1
        simp only [Set.mem_iUnion, exists_prop] at h ⊢
        obtain ⟨x, hx, hωx⟩ := h
        exact ⟨x, hx, hωx, hω.2⟩
    _ ≤ ∑ x ∈ I, law n (piece x ∩ {ω | deep ω}) := measure_biUnion_finset_le _ _
    _ ≤ ∑ x ∈ I, ENNReal.ofReal b * law n (piece x) := Finset.sum_le_sum fun x _ => hpiece x
    _ = ENNReal.ofReal b * law n {ω | stop ω Φ = v} := by
        rw [← Finset.mul_sum, hcover, measure_biUnion_finset hdisj fun x _ => hmeas x]

/-- Lemma 9 at `α = 1`, for all values of the stopping time up to `b`: the restriction at the
stopping time leaves decision-tree depth at least `ℓ` with probability at most `e^{-ℓ}`. -/
theorem lemma9_stop (c : Bool) {ι : Type} [Fintype ι] (φ : ι → WideFormula n) (b : ℝ) (ℓ : ℕ) :
    law n {ω | stop ω (.gate c ι φ) ≤ b ∧
        ℓ ≤ treeDepth fun x => (WideFormula.gate c ι φ).Eval
          (fill (restr (stop ω (.gate c ι φ)) ω) x)} ≤
      ENNReal.ofReal (Real.exp (-ℓ)) * law n {ω | stop ω (.gate c ι φ) ≤ b} := by
  classical
  let Φ : WideFormula n := .gate c ι φ
  let V := (vals Φ).filter fun v => 0 < v ∧ v ≤ b
  have hdisj : (V : Set ℝ).PairwiseDisjoint fun v => {ω | stop ω Φ = v} :=
    fun v _ w _ hvw => Set.disjoint_left.mpr fun ω h h' => hvw (h.symm.trans h')
  calc law n {ω | stop ω Φ ≤ b ∧
          ℓ ≤ treeDepth fun x => Φ.Eval (fill (restr (stop ω Φ) ω) x)}
      ≤ law n (⋃ v ∈ V, {ω | stop ω Φ = v ∧
          ℓ ≤ treeDepth fun x => Φ.Eval (fill (restr v ω) x)}) := by
        refine measure_mono fun ω hω => ?_
        simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
        exact ⟨stop ω Φ, Finset.mem_filter.mpr ⟨stop_mem_vals ω Φ, stop_pos ω Φ, hω.1⟩, rfl,
          hω.2⟩
    _ ≤ ∑ v ∈ V, law n {ω | stop ω Φ = v ∧
          ℓ ≤ treeDepth fun x => Φ.Eval (fill (restr v ω) x)} := measure_biUnion_finset_le _ _
    _ ≤ ∑ v ∈ V, ENNReal.ofReal (Real.exp (-ℓ)) * law n {ω | stop ω Φ = v} := by
        refine Finset.sum_le_sum fun v hv => ?_
        have hv₀ := (Finset.mem_filter.mp hv).2.1
        refine (lemma9 c φ hv₀ hv₀.le le_rfl ℓ).trans_eq ?_
        congr 2
        rw [div_mul_cancel_right₀ hv₀.ne', ← Real.exp_neg, ← Real.exp_natCast_mul]
        ring_nf
    _ = ENNReal.ofReal (Real.exp (-ℓ)) * law n (⋃ v ∈ V, {ω | stop ω Φ = v}) := by
        rw [measure_biUnion_finset hdisj fun v _ =>
          measurableSet_eq_fun (measurable_stop Φ) measurable_const, Finset.mul_sum]
    _ ≤ ENNReal.ofReal (Real.exp (-ℓ)) * law n {ω | stop ω Φ ≤ b} := by
        gcongr
        intro ω hω
        simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq] at hω
        obtain ⟨v, hv, rfl⟩ := hω
        exact (Finset.mem_filter.mp hv).2.2

/-- Lemma 9 for the values of the stopping time in a window `(a, b]`, at a fixed time `t ≤ a`. -/
theorem lemma9_window (c : Bool) {ι : Type} [Fintype ι] (φ : ι → WideFormula n) {a t : ℝ}
    (ha : 0 < a) (ht₀ : 0 ≤ t) (hta : t ≤ a) (b : ℝ) (ℓ : ℕ) :
    law n {ω | a < stop ω (.gate c ι φ) ∧ stop ω (.gate c ι φ) ≤ b ∧
        ℓ ≤ treeDepth fun x => (WideFormula.gate c ι φ).Eval (fill (restr t ω) x)} ≤
      ENNReal.ofReal ((t / (Real.exp 1 * a)) ^ ℓ) * law n {ω | stop ω (.gate c ι φ) ≤ b} := by
  classical
  let Φ : WideFormula n := .gate c ι φ
  let V := (vals Φ).filter fun v => a < v ∧ v ≤ b
  have hdisj : (V : Set ℝ).PairwiseDisjoint fun v => {ω | stop ω Φ = v} :=
    fun v _ w _ hvw => Set.disjoint_left.mpr fun ω h h' => hvw (h.symm.trans h')
  calc law n {ω | a < stop ω Φ ∧ stop ω Φ ≤ b ∧
          ℓ ≤ treeDepth fun x => Φ.Eval (fill (restr t ω) x)}
      ≤ law n (⋃ v ∈ V, {ω | stop ω Φ = v ∧
          ℓ ≤ treeDepth fun x => Φ.Eval (fill (restr t ω) x)}) := by
        refine measure_mono fun ω hω => ?_
        simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
        exact ⟨stop ω Φ, Finset.mem_filter.mpr ⟨stop_mem_vals ω Φ, hω.1, hω.2.1⟩, rfl, hω.2.2⟩
    _ ≤ ∑ v ∈ V, law n {ω | stop ω Φ = v ∧
          ℓ ≤ treeDepth fun x => Φ.Eval (fill (restr t ω) x)} := measure_biUnion_finset_le _ _
    _ ≤ ∑ v ∈ V, ENNReal.ofReal ((t / (Real.exp 1 * a)) ^ ℓ) * law n {ω | stop ω Φ = v} := by
        refine Finset.sum_le_sum fun v hv => ?_
        have hav := (Finset.mem_filter.mp hv).2.1
        have hv₀ : 0 < Real.exp 1 * v := mul_pos (Real.exp_pos 1) (ha.trans hav)
        have hle : (t / (Real.exp 1 * v)) ^ ℓ ≤ (t / (Real.exp 1 * a)) ^ ℓ :=
          pow_le_pow_left₀ (div_nonneg ht₀ hv₀.le)
            (div_le_div_of_nonneg_left ht₀ (mul_pos (Real.exp_pos 1) ha)
              (mul_le_mul_of_nonneg_left hav.le (Real.exp_pos 1).le)) ℓ
        exact (lemma9 c φ (ha.trans hav) ht₀ (hta.trans hav.le) ℓ).trans (by gcongr)
    _ = ENNReal.ofReal ((t / (Real.exp 1 * a)) ^ ℓ) * law n (⋃ v ∈ V, {ω | stop ω Φ = v}) := by
        rw [measure_biUnion_finset hdisj fun v _ =>
          measurableSet_eq_fun (measurable_stop Φ) measurable_const, Finset.mul_sum]
    _ ≤ ENNReal.ofReal ((t / (Real.exp 1 * a)) ^ ℓ) * law n {ω | stop ω Φ ≤ b} := by
        gcongr
        intro ω hω
        simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq] at hω
        obtain ⟨v, hv, rfl⟩ := hω
        exact (Finset.mem_filter.mp hv).2.2

end Rossman

end TrulyConcurrentDebate
