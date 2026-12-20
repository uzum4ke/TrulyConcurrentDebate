module

public import TrulyConcurrentDebate.SwitchingProof
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Rossman's random process

Rossman, *The average sensitivity of bounded-depth formulas* (2015), Definition 7: "Let
`σ ∈ {0,1}^n` ("assignment") and `τ ∈ [0,1]^n` ("timestamp") be independent uniformly distributed
random variables. For `0 ≤ p ≤ 1`, let `R_p^{σ,τ}` … be the restriction" that sets `x_i` to `σ_i`
if `τ_i > p` and leaves it free if `τ_i ≤ p`.

The sample space is `Fin n → Bool × ℝ`, with a fair bit and an independent uniform timestamp in
`[0,1]` in each coordinate. A restriction is a partial assignment, as in the proof of the switching
lemma (`Switching.Partial`).

The proof of Rossman's Lemma 9 conditions on what is known at a time `p`: which timestamps are at
most `p`, and the bits and timestamps of the others (`view`). `markov` is the fact it uses. Given
this knowledge, the restriction at an earlier time `β p` refines the one at `p` by an independent
restriction that leaves each free variable free with probability `β`. `Stopping` describes random
times, such as Rossman's `q(Φ)`, that are known at time `s` once they are at least `s`.
-/

@[expose] public section

open MeasureTheory

namespace TrulyConcurrentDebate

namespace Rossman

open Switching

variable {n : ℕ}

/-! ### The sample space -/

/-- A fair bit. -/
noncomputable def bitLaw : Measure Bool := (uniform Bool).toMeasure

/-- A uniform timestamp in `[0,1]`. -/
noncomputable def timeLaw : Measure ℝ := volume.restrict (Set.Icc 0 1)

/-- One coordinate: a bit `σ_i` and an independent timestamp `τ_i`. -/
noncomputable def coordLaw : Measure (Bool × ℝ) := bitLaw.prod timeLaw

/-- The law of `(σ, τ)`: independent coordinates. -/
noncomputable def law (n : ℕ) : Measure (Fin n → Bool × ℝ) := Measure.pi fun _ => coordLaw

instance : IsProbabilityMeasure bitLaw := by
  unfold bitLaw
  infer_instance

instance : IsProbabilityMeasure timeLaw :=
  ⟨by simp [timeLaw, Measure.restrict_apply MeasurableSet.univ, Real.volume_Icc]⟩

instance : IsProbabilityMeasure coordLaw := by
  unfold coordLaw
  infer_instance

instance : IsProbabilityMeasure (law n) := by
  unfold law
  infer_instance

theorem bitLaw_singleton (b : Bool) : bitLaw {b} = 1 / 2 := by
  rw [bitLaw, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b), uniform,
    PMF.ofFintype_apply, Fintype.card_bool, Nat.cast_ofNat, one_div]

theorem timeLaw_Iic {t : ℝ} (h₁ : t ≤ 1) : timeLaw (Set.Iic t) = ENNReal.ofReal t := by
  rw [timeLaw, Measure.restrict_apply' measurableSet_Icc,
    show Set.Iic t ∩ Set.Icc 0 1 = Set.Icc 0 t by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans h₁⟩⟩,
    Real.volume_Icc, sub_zero]

theorem timeLaw_Ioc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    timeLaw (Set.Ioc a b) = ENNReal.ofReal (b - a) := by
  rw [timeLaw, Measure.restrict_apply' measurableSet_Icc,
    show Set.Ioc a b ∩ Set.Icc 0 1 = Set.Ioc a b by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, by linarith [h.1], by linarith [h.2]⟩,
    Real.volume_Ioc]

theorem timeLaw_Ioi {t : ℝ} (h₀ : 0 ≤ t) : timeLaw (Set.Ioi t) = ENNReal.ofReal (1 - t) := by
  rw [← timeLaw_Ioc h₀ le_rfl, timeLaw, Measure.restrict_apply' measurableSet_Icc,
    Measure.restrict_apply' measurableSet_Icc]
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc, Set.mem_Icc]
  constructor
  · exact fun h => ⟨⟨h.1, h.2.2⟩, h.2⟩
  · exact fun h => ⟨h.1.1, h.2⟩

/-- The law of a box. -/
theorem law_pi (s : Fin n → Set (Bool × ℝ)) :
    law n (Set.univ.pi s) = ∏ i, coordLaw (s i) :=
  Measure.pi_pi _ s

/-- A union of boxes whose sides come from a family of disjoint measurable cells. -/
theorem pi_union_boxes {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V]
    (cells : V → Set (Bool × ℝ)) (hmeas : ∀ v, MeasurableSet (cells v))
    (hdisj : ∀ v w, v ≠ w → Disjoint (cells v) (cells w)) (P : (ι → V) → Prop)
    [DecidablePred P] :
    Measure.pi (fun _ : ι => coordLaw) {y | ∃ θ, P θ ∧ ∀ i, y i ∈ cells (θ i)} =
      ∑ θ ∈ Finset.univ.filter P, ∏ i, coordLaw (cells (θ i)) := by
  classical
  have hset : {y : ι → Bool × ℝ | ∃ θ, P θ ∧ ∀ i, y i ∈ cells (θ i)} =
      ⋃ θ ∈ Finset.univ.filter P, Set.univ.pi fun i => cells (θ i) := by
    ext y
    simp
  rw [hset, measure_biUnion_finset]
  · exact Finset.sum_congr rfl fun θ _ => Measure.pi_pi _ _
  · intro θ _ θ' _ hθ
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hθ
    refine Set.disjoint_left.mpr fun y hy hy' => ?_
    exact Set.disjoint_left.mp (hdisj _ _ hi) (hy i (Set.mem_univ i)) (hy' i (Set.mem_univ i))
  · exact fun θ _ => MeasurableSet.univ_pi fun i => hmeas _

/-! ### Restrictions -/

/-- The value of `R_t` at a coordinate: free if the timestamp is at most `t`, and the bit
otherwise. -/
noncomputable def cell (t : ℝ) (c : Bool × ℝ) : Option Bool := if c.2 ≤ t then none else some c.1

/-- `R_t^{σ,τ}` as a partial assignment. -/
noncomputable def restr (t : ℝ) (ω : Fin n → Bool × ℝ) : Partial n := fun i => cell t (ω i)

theorem measurableSet_cell (t : ℝ) (v : Option Bool) : MeasurableSet {c | cell t c = v} := by
  rcases v with _ | b
  · have : {c : Bool × ℝ | cell t c = none} = Set.univ ×ˢ Set.Iic t := by
      ext c
      simp [cell]
    rw [this]
    exact MeasurableSet.univ.prod measurableSet_Iic
  · have : {c : Bool × ℝ | cell t c = some b} = {b} ×ˢ Set.Ioi t := by
      ext c
      simp only [cell, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Ioi]
      by_cases h : c.2 ≤ t
      · simp [h, not_lt.mpr h]
      · simp [h, not_le.mp h]
    rw [this]
    exact (measurableSet_singleton b).prod measurableSet_Ioi

theorem coordLaw_cell {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (v : Option Bool) :
    coordLaw {c | cell t c = v} = ENNReal.ofReal (wt t v) := by
  rcases v with _ | b
  · have : {c : Bool × ℝ | cell t c = none} = Set.univ ×ˢ Set.Iic t := by
      ext c
      simp [cell]
    rw [this, coordLaw, Measure.prod_prod, measure_univ, one_mul, timeLaw_Iic h₁]
    rfl
  · have : {c : Bool × ℝ | cell t c = some b} = {b} ×ˢ Set.Ioi t := by
      ext c
      simp only [cell, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Ioi]
      by_cases h : c.2 ≤ t
      · simp [h, not_lt.mpr h]
      · simp [h, not_le.mp h]
    rw [this, coordLaw, Measure.prod_prod, bitLaw_singleton, timeLaw_Ioi h₀, wt,
      ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, div_eq_mul_inv, div_eq_mul_inv,
      one_mul, mul_comm]

/-- The law of `R_t`: "for any fixed `p`, `R_p^{σ,τ}` is simply a random restriction with
distribution `R_p`". -/
theorem law_restr {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (ρ : Partial n) :
    law n {ω | restr t ω = ρ} = ENNReal.ofReal (W t ρ) := by
  have : {ω : Fin n → Bool × ℝ | restr t ω = ρ} = Set.univ.pi fun i => {c | cell t c = ρ i} := by
    ext ω
    simp [restr, funext_iff]
  rw [this, law_pi, W, ENNReal.ofReal_prod_of_nonneg fun i _ => ?_]
  · exact Finset.prod_congr rfl fun i _ => coordLaw_cell h₀ h₁ _
  · rcases ρ i with _ | b
    · exact h₀
    · exact div_nonneg (by linarith) two_pos.le

theorem measurableSet_restr_eq (t : ℝ) (ρ : Partial n) :
    MeasurableSet {ω : Fin n → Bool × ℝ | restr t ω = ρ} := by
  have : {ω : Fin n → Bool × ℝ | restr t ω = ρ} = Set.univ.pi fun i => {c | cell t c = ρ i} := by
    ext ω
    simp [restr, funext_iff]
  rw [this]
  exact MeasurableSet.univ_pi fun i => measurableSet_cell t _

/-- The timestamp of a coordinate. -/
theorem measurable_time (i : Fin n) : Measurable fun ω : Fin n → Bool × ℝ => (ω i).2 :=
  measurable_snd.comp (measurable_pi_apply i)

/-- The bit of a coordinate. -/
theorem measurable_bit (i : Fin n) : Measurable fun ω : Fin n → Bool × ℝ => (ω i).1 :=
  measurable_fst.comp (measurable_pi_apply i)

/-- The restriction at a random time is measurable. -/
theorem measurableSet_restr_eq_of {T : (Fin n → Bool × ℝ) → ℝ} (hT : Measurable T)
    (ρ : Partial n) : MeasurableSet {ω | restr (T ω) ω = ρ} := by
  have : {ω | restr (T ω) ω = ρ} = ⋂ i, {ω | cell (T ω) (ω i) = ρ i} := by
    ext ω
    simp [restr, funext_iff]
  rw [this]
  refine MeasurableSet.iInter fun i => ?_
  rcases ρ i with _ | b
  · have : {ω : Fin n → Bool × ℝ | cell (T ω) (ω i) = none} = {ω | (ω i).2 ≤ T ω} := by
      ext ω
      simp [cell]
    rw [this]
    exact measurableSet_le (measurable_time i) hT
  · have : {ω : Fin n → Bool × ℝ | cell (T ω) (ω i) = some b} =
        {ω | T ω < (ω i).2} ∩ (fun ω : Fin n → Bool × ℝ => (ω i).1) ⁻¹' {b} := by
      ext ω
      simp only [cell, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff]
      by_cases h : (ω i).2 ≤ T ω
      · simp [h, not_lt.mpr h]
      · simp [h, not_le.mp h]
    rw [this]
    exact (measurableSet_lt hT (measurable_time i)).inter
      (measurable_bit i (measurableSet_singleton b))

/-! ### Refining a restriction -/

/-- `ρ`, with its free variables restricted further by `θ`. -/
def merge (ρ θ : Partial n) : Partial n := fun i => (ρ i).elim (θ i) some

theorem fill_merge (ρ θ : Partial n) (x : Word n) : fill (merge ρ θ) x = fill ρ (fill θ x) := by
  funext i
  unfold fill merge
  rcases ρ i with _ | b <;> rfl

/-- `ρ'` fixes every variable that `ρ` fixes, to the same value. -/
def Refines (ρ' ρ : Partial n) : Prop := ∀ i b, ρ i = some b → ρ' i = some b

theorem fill_fill_of_refines {ρ' ρ : Partial n} (h : Refines ρ' ρ) (x : Word n) :
    fill ρ (fill ρ' x) = fill ρ' x := by
  funext i
  unfold fill
  rcases hρ : ρ i with _ | b
  · rfl
  · rw [h i b hρ]
    rfl

/-- An earlier restriction refines a later one. -/
theorem restr_refines {s t : ℝ} (hst : s ≤ t) (ω : Fin n → Bool × ℝ) :
    Refines (restr s ω) (restr t ω) := by
  intro i b h
  unfold restr cell at *
  split_ifs at h with h₁
  split_ifs with h₂
  · exact absurd (h₂.trans hst) h₁
  · exact h

/-! ### What is known at a time -/

/-- What is known at time `t`: the coordinates with timestamps above `t`, with their bits and
timestamps. -/
noncomputable def view (t : ℝ) (ω : Fin n → Bool × ℝ) : Fin n → Option (Bool × ℝ) :=
  fun i => if (ω i).2 ≤ t then none else some (ω i)

/-- An event that is decided by what is known at time `t`. -/
def Determined (t : ℝ) (E : Set (Fin n → Bool × ℝ)) : Prop :=
  ∀ ω ω', view t ω = view t ω' → ω ∈ E → ω' ∈ E

theorem restr_eq_of_view {t : ℝ} {ω ω' : Fin n → Bool × ℝ} (h : view t ω = view t ω') :
    restr t ω = restr t ω' := by
  funext i
  have hi := congrFun h i
  unfold view at hi
  unfold restr cell
  split_ifs at hi ⊢ with h₁ h₂ h₂ <;> simp_all

theorem view_mono {s t : ℝ} (hst : s ≤ t) {ω ω' : Fin n → Bool × ℝ} (h : view s ω = view s ω') :
    view t ω = view t ω' := by
  funext i
  have hi := congrFun h i
  unfold view at hi ⊢
  by_cases h₁ : (ω i).2 ≤ s
  · by_cases h₂ : (ω' i).2 ≤ s
    · simp [h₁.trans hst, h₂.trans hst]
    · simp [h₁, h₂] at hi
  · by_cases h₂ : (ω' i).2 ≤ s
    · simp [h₁, h₂] at hi
    · simp only [h₁, h₂, ↓reduceIte, Option.some.injEq] at hi
      rw [hi]

/-! ### The restriction at an earlier time -/

section Markov

variable (ρ : Partial n)

/-- The variables that `ρ` leaves free. -/
def IsFree (i : Fin n) : Prop := ρ i = none

instance : DecidablePred (IsFree ρ) := fun i => inferInstanceAs (Decidable (ρ i = none))

/-- A partial assignment of the free variables of `ρ`, extended by `none`. -/
def extend (θ : {i // IsFree ρ i} → Option Bool) : Partial n :=
  fun i => if h : IsFree ρ i then θ ⟨i, h⟩ else none

theorem merge_extend (θ : Partial n) :
    merge ρ (extend ρ fun i => θ i) = merge ρ θ := by
  funext i
  by_cases h : ρ i = none
  · simp [merge, extend, IsFree, h]
  · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp h
    simp [merge, hb]

theorem sum_wt (β : ℝ) : ∑ v : Option Bool, wt β v = 1 := by
  simp only [Fintype.sum_option, Fintype.sum_bool, wt]
  ring

/-- The weights of the partial assignments of the free variables of `ρ`. -/
theorem sum_W_merge (β : ℝ) (g : Partial n → Prop) [DecidablePred g] :
    ∑ θ ∈ Finset.univ.filter (fun θ => g (merge ρ θ)), W β θ =
      ∑ θ ∈ Finset.univ.filter (fun θ : {i // IsFree ρ i} → Option Bool =>
        g (merge ρ (extend ρ θ))), ∏ i, wt β (θ i) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (IsFree ρ) fun _ : Fin n => Option Bool
  rw [Finset.sum_filter, Finset.sum_filter, ← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hm (b : {i // ¬ IsFree ρ i} → Option Bool) :
      merge ρ (e.symm (a, b)) = merge ρ (extend ρ a) := by
    rw [← merge_extend ρ (e.symm (a, b))]
    congr 2
    funext i
    simp [e, Equiv.piEquivPiSubtypeProd, i.property]
  simp only [hm]
  split_ifs with hg
  · have hW (b : {i // ¬ IsFree ρ i} → Option Bool) :
        W β (e.symm (a, b)) = (∏ i, wt β (a i)) * ∏ i, wt β (b i) := by
      rw [W, ← Fintype.prod_subtype_mul_prod_subtype (IsFree ρ)]
      congr 1
      · exact Finset.prod_congr rfl fun i _ => by simp [e, Equiv.piEquivPiSubtypeProd, i.property]
      · exact Finset.prod_congr rfl fun i _ => by simp [e, Equiv.piEquivPiSubtypeProd, i.property]
    simp only [hW, ← Finset.mul_sum]
    rw [← Fintype.prod_sum]
    simp only [sum_wt, Finset.prod_const_one, mul_one]
  · simp

/-- The coordinates that are free at time `t`, and their state at time `β t`. -/
def lateCell (t β : ℝ) (v : Option Bool) : Set (Bool × ℝ) := {c | c.2 ≤ t ∧ cell (β * t) c = v}

theorem measurableSet_lateCell (t β : ℝ) (v : Option Bool) : MeasurableSet (lateCell t β v) :=
  (measurableSet_le measurable_snd measurable_const).inter (measurableSet_cell _ v)

theorem coordLaw_lateCell {t β : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (v : Option Bool) : coordLaw (lateCell t β v) = ENNReal.ofReal (t * wt β v) := by
  have hβt : β * t ≤ t := mul_le_of_le_one_left ht₀ hβ₁
  rcases v with _ | b
  · have : lateCell t β none = Set.univ ×ˢ Set.Iic (β * t) := by
      ext c
      simp only [lateCell, cell, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, Set.mem_Iic,
        true_and]
      by_cases h : c.2 ≤ β * t
      · simp [h.trans hβt, h]
      · simp [h]
    rw [this, coordLaw, Measure.prod_prod, measure_univ, one_mul,
      timeLaw_Iic (hβt.trans ht₁), wt, mul_comm]
  · have : lateCell t β (some b) = {b} ×ˢ Set.Ioc (β * t) t := by
      ext c
      simp only [lateCell, cell, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff,
        Set.mem_Ioc]
      by_cases h : c.2 ≤ β * t
      · simp [h, not_lt.mpr h]
      · simp only [h, ↓reduceIte, Option.some.injEq, not_le.mp h, true_and]
        tauto
    rw [this, coordLaw, Measure.prod_prod, bitLaw_singleton,
      timeLaw_Ioc (mul_nonneg hβ₀ ht₀) ht₁, wt, ← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_div_of_pos two_pos, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring

/-- The weight of the boxes in which the coordinates free at time `t` have a given state at time
`β t`. -/
theorem pi_lateCell {t β : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (P : ({i // IsFree ρ i} → Option Bool) → Prop) [DecidablePred P] :
    Measure.pi (fun _ : {i // IsFree ρ i} => coordLaw)
        {y | ∃ θ, P θ ∧ ∀ i, y i ∈ lateCell t β (θ i)} =
      ENNReal.ofReal (t ^ Fintype.card {i // IsFree ρ i} *
        ∑ θ ∈ Finset.univ.filter P, ∏ i, wt β (θ i)) := by
  have hwt (v : Option Bool) : 0 ≤ wt β v := by
    rcases v with _ | b
    · exact hβ₀
    · exact div_nonneg (by linarith) two_pos.le
  rw [pi_union_boxes _ (measurableSet_lateCell t β) ?_ P]
  · simp only [coordLaw_lateCell ht₀ ht₁ hβ₀ hβ₁]
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun θ _ =>
      mul_nonneg (pow_nonneg ht₀ _) (Finset.prod_nonneg fun i _ => hwt _)]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => mul_nonneg ht₀ (hwt _),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  · intro v w hvw
    refine Set.disjoint_left.mpr fun c hc hc' => hvw ?_
    exact hc.2.symm.trans hc'.2

end Markov

open Classical in
/-- Conditioning on what is known at time `t`: "we can view `R_{αq}^{σ,τ}` as the composition of
`ϱ` and an independent random restriction `θ`" (Rossman, proof of Lemma 9). For an event `E`
decided at time `t` and a restriction `ρ` at time `t`, the restriction at time `β t` is `ρ`
refined by a restriction that leaves each variable free with probability `β`. -/
theorem markov {t β : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    {E : Set (Fin n → Bool × ℝ)} (hE : Determined t E) (ρ : Partial n) (g : Partial n → Prop) :
    law n (E ∩ {ω | restr t ω = ρ} ∩ {ω | g (restr (β * t) ω)}) =
      law n (E ∩ {ω | restr t ω = ρ}) *
        ENNReal.ofReal (∑ θ ∈ Finset.univ.filter (fun θ => g (merge ρ θ)), W β θ) := by
  let p := IsFree ρ
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => Bool × ℝ) p
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => coordLaw) p
  let A : Set ({i // ¬ p i} → Bool × ℝ) :=
    {z | ∃ ω ∈ E ∩ {ω | restr t ω = ρ}, (e ω).2 = z}
  let B (h : Partial n → Prop) : Set ({i // p i} → Bool × ℝ) :=
    {y | ∃ θ, h (merge ρ (extend ρ θ)) ∧ ∀ i, y i ∈ lateCell t β (θ i)}
  have hβt : β * t ≤ t := mul_le_of_le_one_left ht₀ hβ₁
  -- on `restr t ω = ρ`, the restriction at time `β t` refines `ρ` on its free variables
  have hlate {ω : Fin n → Bool × ℝ} (hω : restr t ω = ρ) :
      restr (β * t) ω = merge ρ (extend ρ fun i => cell (β * t) (ω i)) := by
    funext i
    by_cases hi : ρ i = none
    · simp [merge, extend, IsFree, hi, restr]
    · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hi
      have h := congrFun hω i
      simp only [restr, cell, hb] at h
      have h₁ : ¬ (ω i).2 ≤ t := fun h' => by simp [h'] at h
      rw [ite_eq_right h₁] at h
      simp only [merge, hb, Option.elim, restr, cell]
      rw [ite_eq_right fun h₂ => h₁ (h₂.trans hβt)]
      exact h
  have hset (h : Partial n → Prop) :
      E ∩ {ω | restr t ω = ρ} ∩ {ω | h (restr (β * t) ω)} = e ⁻¹' (B h ×ˢ A) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod]
    constructor
    · rintro ⟨⟨hωE, hω⟩, hh⟩
      refine ⟨⟨fun i => cell (β * t) (ω i), ?_, fun i => ⟨?_, rfl⟩⟩, ⟨ω, ⟨hωE, hω⟩, rfl⟩⟩
      · rwa [← hlate hω]
      · have h := congrFun hω i
        simp only [restr, cell, show ρ i = none from i.property] at h
        split_ifs at h with h₁
        exact h₁
    · rintro ⟨⟨θ, hθ, hy⟩, ⟨ω', ⟨hω'E, hω'⟩, hz⟩⟩
      -- `ω` and `ω'` agree off the free variables and have small timestamps on them
      have hagree (i : Fin n) (hi : ¬ p i) : ω' i = ω i := congrFun hz ⟨i, hi⟩
      have hview : view t ω' = view t ω := by
        funext i
        by_cases hi : p i
        · have h₁ := congrFun hω' i
          simp only [restr, cell, show ρ i = none from hi] at h₁
          split_ifs at h₁ with h₂
          have h₃ : (ω i).2 ≤ t := (hy ⟨i, hi⟩).1
          simp only [view, h₂, h₃, ↓reduceIte]
        · rw [view, view, hagree i hi]
      have hω : restr t ω = ρ := (restr_eq_of_view hview).symm.trans hω'
      refine ⟨⟨hE ω' ω hview hω'E, hω⟩, ?_⟩
      rw [hlate hω]
      convert hθ using 3
      funext i
      exact (hy i).2
  have hB (h : Partial n → Prop) [DecidablePred h] :
      Measure.pi (fun _ : {i // p i} => coordLaw) (B h) =
        ENNReal.ofReal (t ^ Fintype.card {i // p i} *
          ∑ θ ∈ Finset.univ.filter (fun θ => h (merge ρ θ)), W β θ) := by
    rw [sum_W_merge ρ β h]
    exact pi_lateCell ρ ht₀ ht₁ hβ₀ hβ₁ _
  have hlaw (h : Partial n → Prop) [DecidablePred h] :
      law n (E ∩ {ω | restr t ω = ρ} ∩ {ω | h (restr (β * t) ω)}) =
        ENNReal.ofReal (t ^ Fintype.card {i // p i} *
          ∑ θ ∈ Finset.univ.filter (fun θ => h (merge ρ θ)), W β θ) *
          Measure.pi (fun _ : {i // ¬ p i} => coordLaw) A := by
    rw [hset h, law, hmp.measure_preimage_equiv, Measure.prod_prod, hB h]
  have htrue := hlaw fun _ => True
  rw [Finset.filter_true_of_mem fun _ _ => trivial, sum_W, mul_one,
    show E ∩ {ω | restr t ω = ρ} ∩ {ω | (fun _ => True) (restr (β * t) ω)} =
      E ∩ {ω | restr t ω = ρ} by ext; simp] at htrue
  rw [hlaw g, htrue, ENNReal.ofReal_mul (pow_nonneg ht₀ _), mul_right_comm]

/-! ### Stopping times -/

/-- A random time that is known at time `s` once it is at least `s`. Rossman calls `q(Φ)` "the
stopping time for a stochastic process indexed by formulas". -/
def Stopping (T : (Fin n → Bool × ℝ) → ℝ) : Prop :=
  ∀ s ω ω', view s ω = view s ω' → s ≤ T ω → T ω' = T ω

theorem stopping_const (c : ℝ) : Stopping fun _ : Fin n → Bool × ℝ => c :=
  fun _ _ _ _ _ => rfl

/-- The event that a stopping time takes the value `v` is decided at time `v`. -/
theorem Stopping.determined {T : (Fin n → Bool × ℝ) → ℝ} (hT : Stopping T) (v : ℝ) :
    Determined v {ω | T ω = v} := by
  intro ω ω' h hω
  rw [Set.mem_ofPred_eq] at hω ⊢
  rw [hT v ω ω' h hω.ge, hω]

/-- The least of several stopping times and `1`. -/
theorem Stopping.fold_min {ι : Type*} (s : Finset ι) {T : ι → (Fin n → Bool × ℝ) → ℝ}
    (hT : ∀ i ∈ s, Stopping (T i)) : Stopping fun ω => s.fold min 1 fun i => T i ω := by
  intro r ω ω' h hr
  rw [Finset.le_fold_min] at hr
  exact Finset.fold_congr fun i hi => hT i hi r ω ω' h (hr.2 i hi)

/-- A stopping time `T`, divided by a factor at least one that is known at time `T`. -/
theorem Stopping.div_restr {T : (Fin n → Bool × ℝ) → ℝ} (hT : Stopping T)
    (hT₀ : ∀ ω, 0 ≤ T ω) (κ : Partial n → ℝ) (hκ : ∀ ρ, 1 ≤ κ ρ) :
    Stopping fun ω => T ω / κ (restr (T ω) ω) := by
  intro s ω ω' h hs
  have hsT : s ≤ T ω := hs.trans (div_le_self (hT₀ ω) (hκ _))
  have h₁ := hT s ω ω' h hsT
  have h₂ := restr_eq_of_view (view_mono hsT h)
  simp only [h₁, h₂]

/-! ### Measurability -/

theorem Measurable.fold_min {ι : Type*} (s : Finset ι) {T : ι → (Fin n → Bool × ℝ) → ℝ}
    (hT : ∀ i ∈ s, Measurable (T i)) : Measurable fun ω => s.fold min 1 fun i => T i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.fold_insert hi]
    exact (hT i (Finset.mem_insert_self i s)).min
      (ih fun j hj => hT j (Finset.mem_insert_of_mem hj))

theorem Measurable.div_restr {T : (Fin n → Bool × ℝ) → ℝ} (hT : Measurable T)
    (κ : Partial n → ℝ) : Measurable fun ω => T ω / κ (restr (T ω) ω) := by
  classical
  have h (ω : Fin n → Bool × ℝ) : T ω / κ (restr (T ω) ω) =
      ∑ ρ : Partial n, {ω | restr (T ω) ω = ρ}.indicator (fun ω => T ω / κ ρ) ω := by
    rw [Finset.sum_eq_single (restr (T ω) ω)]
    · rw [Set.indicator_of_mem (by rfl)]
    · intro ρ _ hρ
      exact Set.indicator_of_notMem (Ne.symm hρ) _
    · simp
  simp only [h]
  exact Finset.measurable_sum _ fun ρ _ =>
    (hT.div_const _).indicator (measurableSet_restr_eq_of hT ρ)

end Rossman

end TrulyConcurrentDebate
