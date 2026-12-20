module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TrulyConcurrentDebate.Basic

/-!
# Probability and expectation on finite sets

`Δ(P)` in the paper is the set of probability distributions on a finite set `P`. We use
Mathlib's `PMF P`. This file provides real-valued probabilities `Pr`, expectations `expect`
and the product `μᵢ ⊗ νᵢ̄` of the independent draws made by the two advocates.
-/

@[expose] public section

open scoped ENNReal

namespace TrulyConcurrentDebate

variable {α β : Type*}

/-- The probability of an event, as a real number. -/
noncomputable def Pr (μ : PMF α) (s : Set α) : ℝ := (μ.toOuterMeasure s).toReal

/-- The expectation of a real function. It is only used on finite types. -/
noncomputable def expect (μ : PMF α) (g : α → ℝ) : ℝ := ∑' a, (μ a).toReal * g a

theorem expect_eq_sum [Fintype α] (μ : PMF α) (g : α → ℝ) :
    expect μ g = ∑ a, (μ a).toReal * g a := tsum_fintype _

theorem sum_toReal [Fintype α] (μ : PMF α) : ∑ a, (μ a).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun a _ => μ.apply_ne_top a, ← tsum_fintype (L := .unconditional _),
    μ.tsum_coe, ENNReal.toReal_one]

theorem Pr_nonneg (μ : PMF α) (s : Set α) : 0 ≤ Pr μ s := ENNReal.toReal_nonneg

@[simp] theorem Pr_empty (μ : PMF α) : Pr μ ∅ = 0 := by simp [Pr]

section Finite

variable [Finite α] [Finite β]

theorem Pr_eq_expect (μ : PMF α) (s : Set α) [DecidablePred (· ∈ s)] :
    Pr μ s = expect μ fun a => if a ∈ s then 1 else 0 := by
  have := Fintype.ofFinite α
  rw [Pr, PMF.toOuterMeasure_apply_fintype, expect_eq_sum, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : a ∈ s <;> simp [h]
  · intro a _
    by_cases h : a ∈ s <;> simp [h, μ.apply_ne_top a]

@[simp] theorem expect_const (μ : PMF α) (c : ℝ) : expect μ (fun _ => c) = c := by
  have := Fintype.ofFinite α
  rw [expect_eq_sum, ← Finset.sum_mul, sum_toReal, one_mul]

theorem expect_mono (μ : PMF α) {g h : α → ℝ} (hgh : ∀ a, g a ≤ h a) :
    expect μ g ≤ expect μ h := by
  have := Fintype.ofFinite α
  rw [expect_eq_sum, expect_eq_sum]
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hgh a) ENNReal.toReal_nonneg

theorem expect_le (μ : PMF α) {g : α → ℝ} {c : ℝ} (h : ∀ a, g a ≤ c) : expect μ g ≤ c :=
  (expect_mono μ h).trans_eq (expect_const μ c)

theorem le_expect (μ : PMF α) {g : α → ℝ} {c : ℝ} (h : ∀ a, c ≤ g a) : c ≤ expect μ g :=
  (expect_const μ c).symm.trans_le (expect_mono μ h)

theorem expect_const_sub (μ : PMF α) (c : ℝ) (g : α → ℝ) :
    expect μ (fun a => c - g a) = c - expect μ g := by
  have := Fintype.ofFinite α
  simp only [expect_eq_sum, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal, one_mul]

theorem expect_add (μ : PMF α) (g h : α → ℝ) :
    expect μ (fun a => g a + h a) = expect μ g + expect μ h := by
  have := Fintype.ofFinite α
  simp only [expect_eq_sum, mul_add, Finset.sum_add_distrib]

theorem expect_sub (μ : PMF α) (g h : α → ℝ) :
    expect μ (fun a => g a - h a) = expect μ g - expect μ h := by
  have := Fintype.ofFinite α
  simp only [expect_eq_sum, mul_sub, Finset.sum_sub_distrib]

theorem expect_const_mul (μ : PMF α) (c : ℝ) (g : α → ℝ) :
    expect μ (fun a => c * g a) = c * expect μ g := by
  have := Fintype.ofFinite α
  simp only [expect_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem expect_finset_sum {ι : Type*} (μ : PMF α) (s : Finset ι) (g : ι → α → ℝ) :
    expect μ (fun a => ∑ i ∈ s, g i a) = ∑ i ∈ s, expect μ (g i) := by
  have := Fintype.ofFinite α
  simp only [expect_eq_sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem expect_nonneg (μ : PMF α) {g : α → ℝ} (h : ∀ a, 0 ≤ g a) : 0 ≤ expect μ g :=
  le_expect μ h

@[simp] theorem expect_pure (a : α) (g : α → ℝ) : expect (PMF.pure a) g = g a := by
  classical
  have := Fintype.ofFinite α
  rw [expect_eq_sum, Finset.sum_eq_single a] <;> simp +contextual [PMF.pure_apply]

theorem expect_bind (μ : PMF α) (k : α → PMF β) (g : β → ℝ) :
    expect (μ.bind k) g = expect μ fun a => expect (k a) g := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  simp only [expect_eq_sum, PMF.bind_apply, tsum_fintype]
  have h (b : β) : (∑ a, μ a * k a b).toReal = ∑ a, (μ a).toReal * (k a b).toReal := by
    rw [ENNReal.toReal_sum fun a _ => ENNReal.mul_ne_top (μ.apply_ne_top a) ((k a).apply_ne_top b)]
    simp
  simp only [h, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem expect_map (μ : PMF α) (f : α → β) (g : β → ℝ) :
    expect (μ.map f) g = expect μ fun a => g (f a) := by
  rw [PMF.map, expect_bind]; simp

theorem expect_comm (μ : PMF α) (ν : PMF β) (g : α → β → ℝ) :
    expect μ (fun a => expect ν (g a)) = expect ν fun b => expect μ fun a => g a b := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  simp only [expect_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

@[simp] theorem Pr_univ (μ : PMF α) : Pr μ Set.univ = 1 := by
  classical
  rw [Pr_eq_expect]
  simp

theorem Pr_le_one (μ : PMF α) (s : Set α) : Pr μ s ≤ 1 := by
  classical
  rw [Pr_eq_expect]
  exact expect_le μ fun a => by split_ifs <;> norm_num

@[simp] theorem Pr_pure (a : α) (s : Set α) [Decidable (a ∈ s)] :
    Pr (PMF.pure a) s = if a ∈ s then 1 else 0 := by
  classical
  rw [Pr_eq_expect, expect_pure]
  congr

theorem Pr_bind (μ : PMF α) (k : α → PMF β) (s : Set β) :
    Pr (μ.bind k) s = expect μ fun a => Pr (k a) s := by
  classical
  simp only [Pr_eq_expect, expect_bind]

theorem Pr_map (μ : PMF α) (f : α → β) (s : Set β) : Pr (μ.map f) s = Pr μ (f ⁻¹' s) := by
  classical
  simp only [Pr_eq_expect, expect_map, Set.mem_preimage]

/-- The square of a mean is at most the mean of the squares. -/
theorem sq_expect_le (μ : PMF α) (g : α → ℝ) : expect μ g ^ 2 ≤ expect μ fun a => g a ^ 2 := by
  have h : 0 ≤ expect μ fun a => (g a ^ 2 - 2 * expect μ g * g a) + expect μ g ^ 2 :=
    expect_nonneg μ fun a => by nlinarith [sq_nonneg (g a - expect μ g)]
  rw [expect_add, expect_sub, expect_const_mul, expect_const] at h
  nlinarith

theorem abs_expect_le (μ : PMF α) (g : α → ℝ) : |expect μ g| ≤ expect μ fun a => |g a| :=
  abs_le.mpr ⟨by
    have := expect_mono μ fun a => neg_abs_le (g a)
    have h := expect_const_mul μ (-1) fun a => |g a|
    simp only [neg_one_mul] at h
    linarith, expect_mono μ fun a => le_abs_self (g a)⟩

end Finite

/-- The uniform distribution on a finite set. -/
noncomputable def uniform (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    exact ENNReal.mul_inv_cancel (by simp) (by simp))

theorem expect_uniform {α : Type*} [Fintype α] [Nonempty α] (g : α → ℝ) :
    expect (uniform α) g = (∑ a, g a) / Fintype.card α := by
  simp only [expect_eq_sum, uniform, PMF.ofFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ← Finset.mul_sum]
  ring

/-- The expected verdict is the probability that the verdict is one. -/
theorem expect_bit (μ : PMF Bool) : expect μ bit = Pr μ {true} := by
  rw [Pr_eq_expect]
  congr 1

theorem Pr_ne_true (μ : PMF Bool) : Pr μ {v | v ≠ true} = 1 - expect μ bit := by
  rw [Pr_eq_expect, ← expect_const_sub]
  congr 1
  funext b
  cases b <;> simp

theorem Pr_ne_false (μ : PMF Bool) : Pr μ {v | v ≠ false} = expect μ bit := by
  rw [Pr_eq_expect]
  congr 1
  funext b
  cases b <;> simp

section Product

variable {P : Advocate → Type*}

/-- The law `μᵢ ⊗ νᵢ̄` of a pair of plans drawn independently by `i` and its opponent. -/
noncomputable def product (i : Advocate) (μ : PMF (P i)) (ν : PMF (P i.opp)) : PMF (∀ j, P j) :=
  μ.bind fun p => ν.map fun q => Advocate.pair i p q

/-- The product does not depend on which advocate is named first. -/
theorem product_neg (μ : PMF (P .pos)) (ν : PMF (P .neg)) :
    product (P := P) .neg ν μ = product .pos μ ν := by
  refine (PMF.bind_comm ν μ fun q p => PMF.pure (Advocate.pair (P := P) .neg q p)).trans ?_
  simp only [Advocate.pair_neg]
  rfl

theorem expect_product [∀ j, Finite (P j)] (i : Advocate) (μ : PMF (P i)) (ν : PMF (P i.opp))
    (g : (∀ j, P j) → ℝ) :
    expect (product i μ ν) g = expect μ fun p => expect ν fun q => g (Advocate.pair i p q) := by
  simp only [product, expect_bind, expect_map]

end Product

end TrulyConcurrentDebate
