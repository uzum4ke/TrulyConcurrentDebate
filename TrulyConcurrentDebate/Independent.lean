module

public import TrulyConcurrentDebate.FiniteLaw
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

/-!
# Independent draws on finite sets

The product of finitely many laws, its moments, and the elementary probability bounds used in §3
and in Appendices B and C: Markov, the union bound and Chebyshev.
-/

@[expose] public section

open scoped ENNReal

namespace TrulyConcurrentDebate

/-! ### Elementary bounds -/

section Bounds

variable {α : Type*} [Finite α] (μ : PMF α)

theorem Pr_mono {s t : Set α} (h : s ⊆ t) : Pr μ s ≤ Pr μ t := by
  classical
  rw [Pr_eq_expect, Pr_eq_expect]
  refine expect_mono μ fun a => ?_
  by_cases ha : a ∈ s
  · simp [ha, h ha]
  · simp only [ha, ite_false]
    split_ifs <;> norm_num

/-- Markov's inequality, for a function that is at least one on the event. -/
theorem Pr_le_expect {s : Set α} {g : α → ℝ} (h₀ : ∀ a, 0 ≤ g a) (h₁ : ∀ a ∈ s, 1 ≤ g a) :
    Pr μ s ≤ expect μ g := by
  classical
  rw [Pr_eq_expect]
  refine expect_mono μ fun a => ?_
  split_ifs with h
  exacts [h₁ a h, h₀ a]

/-- The union bound. -/
theorem Pr_exists_le {ι : Type*} (s : Finset ι) (E : ι → Set α) :
    Pr μ {a | ∃ i ∈ s, a ∈ E i} ≤ ∑ i ∈ s, Pr μ (E i) := by
  classical
  simp only [Pr_eq_expect μ (E _), ← expect_finset_sum]
  refine Pr_le_expect μ (fun a => Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num) ?_
  rintro a ⟨i, hi, ha⟩
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => if a ∈ E i then (1 : ℝ) else 0)
    (fun i _ => by split_ifs <;> norm_num) hi)
  simp [ha]

theorem Pr_union_le (s t : Set α) : Pr μ (s ∪ t) ≤ Pr μ s + Pr μ t := by
  classical
  rw [Pr_eq_expect μ s, Pr_eq_expect μ t, ← expect_add]
  refine Pr_le_expect μ (fun a => by split_ifs <;> norm_num) ?_
  rintro a (h | h) <;> simp only [h, ite_true] <;> split_ifs <;> norm_num

theorem Pr_compl (s : Set α) : Pr μ sᶜ = 1 - Pr μ s := by
  classical
  rw [Pr_eq_expect μ s, Pr_eq_expect, ← expect_const_sub]
  refine congrArg (expect μ) (funext fun a => ?_)
  by_cases h : a ∈ s <;> simp [h]

theorem exists_le_expect (g : α → ℝ) : ∃ a, expect μ g ≤ g a := by
  by_contra! h
  have := Fintype.ofFinite α
  obtain ⟨a, ha⟩ := μ.support_nonempty
  have hlt : ∑ a, (μ a).toReal * g a < ∑ a, (μ a).toReal * expect μ g :=
    Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (h b).le ENNReal.toReal_nonneg)
      ⟨a, Finset.mem_univ a, mul_lt_mul_of_pos_left (h a)
        (ENNReal.toReal_pos ((μ.mem_support_iff a).mp ha) (μ.apply_ne_top a))⟩
  rw [← expect_eq_sum, ← Finset.sum_mul, sum_toReal, one_mul] at hlt
  exact hlt.false

theorem exists_expect_le (g : α → ℝ) : ∃ a, g a ≤ expect μ g := by
  obtain ⟨a, ha⟩ := exists_le_expect μ fun a => -1 * g a
  rw [expect_const_mul] at ha
  exact ⟨a, by linarith⟩

end Bounds

theorem expect_uniform_equiv {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (e : α ≃ β) (g : β → ℝ) : expect (uniform α) (fun a => g (e a)) = expect (uniform β) g := by
  rw [expect_uniform, expect_uniform, Fintype.card_congr e, e.sum_comp]

/-- A coin that shows `true` with probability `p`. -/
noncomputable def coin (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (if b then p else 1 - p)) (by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by simpa using h₀) (by simpa using h₁)]
    simp)

theorem expect_coin {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (g : Bool → ℝ) :
    expect (coin p h₀ h₁) g = p * g true + (1 - p) * g false := by
  rw [expect_eq_sum, Fintype.sum_bool]
  simp only [coin, PMF.ofFintype_apply, ite_true, Bool.false_eq_true, ite_false]
  rw [ENNReal.toReal_ofReal h₀, ENNReal.toReal_ofReal (sub_nonneg.mpr h₁)]

/-! ### Products of finitely many laws -/

section Independent

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, Finite (X i)]

open Classical in
/-- The law of independent draws, one from each `μ i`. -/
noncomputable def independent (μ : ∀ i, PMF (X i)) : PMF (∀ i, X i) :=
  have := fun i => Fintype.ofFinite (X i)
  PMF.ofFintype (fun f => ∏ i, μ i (f i)) (by
    have h := Finset.prod_univ_sum (fun i => (Finset.univ : Finset (X i))) fun i x => μ i x
    rw [Fintype.piFinset_univ] at h
    rw [← h]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← tsum_fintype (L := .unconditional _), PMF.tsum_coe])

variable (μ : ∀ i, PMF (X i))

theorem independent_apply (f : ∀ i, X i) : independent μ f = ∏ i, μ i (f i) := rfl

/-- The expectation of a product of functions of separate draws. -/
theorem expect_independent_prod (g : ∀ i, X i → ℝ) :
    expect (independent μ) (fun f => ∏ i, g i (f i)) = ∏ i, expect (μ i) (g i) := by
  classical
  let := fun i => Fintype.ofFinite (X i)
  simp only [expect_eq_sum]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [independent, PMF.ofFintype_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]

/-- Each draw has its own law. -/
theorem expect_independent_eval (i : ι) (g : X i → ℝ) :
    expect (independent μ) (fun f => g (f i)) = expect (μ i) g := by
  classical
  have h := expect_independent_prod μ (Function.update (fun _ _ => (1 : ℝ)) i g)
  rw [Finset.prod_eq_single i (fun j _ hj => by rw [Function.update_of_ne hj, expect_const])
    (by simp), Function.update_self] at h
  rw [← h]
  refine congrArg (expect _) (funext fun f => ?_)
  rw [Finset.prod_eq_single i (fun j _ hj => by rw [Function.update_of_ne hj]) (by simp),
    Function.update_self]

/-- Two separate draws are independent. -/
theorem expect_independent_mul {i j : ι} (hij : i ≠ j) (g : X i → ℝ) (k : X j → ℝ) :
    expect (independent μ) (fun f => g (f i) * k (f j)) = expect (μ i) g * expect (μ j) k := by
  classical
  have h := expect_independent_prod μ
    (Function.update (Function.update (fun _ _ => (1 : ℝ)) i g) j k)
  have hi : Function.update (Function.update (fun _ _ => (1 : ℝ)) i g) j k i = g := by
    rw [Function.update_of_ne hij, Function.update_self]
  have hl (l : ι) (hl : l ≠ i ∧ l ≠ j) :
      Function.update (Function.update (fun _ _ => (1 : ℝ)) i g) j k l = fun _ => 1 := by
    rw [Function.update_of_ne hl.2, Function.update_of_ne hl.1]
  rw [Finset.prod_eq_mul i j hij (fun l _ h => by rw [hl l h, expect_const]) (by simp) (by simp),
    hi, Function.update_self] at h
  rw [← h]
  refine congrArg (expect _) (funext fun f => ?_)
  rw [Finset.prod_eq_mul i j hij (fun l _ h => by rw [hl l h]) (by simp) (by simp), hi,
    Function.update_self]

end Independent

/-! ### Independent draws from one law -/

section Repeated

variable {ι : Type*} [Fintype ι] {X : Type*} [Finite X] (μ : PMF X)

theorem uniform_pi [DecidableEq ι] [Fintype X] [Nonempty X] :
    uniform (ι → X) = independent fun _ : ι => uniform X := by
  ext f
  change (Fintype.card (ι → X) : ℝ≥0∞)⁻¹ = ∏ _i : ι, (Fintype.card X : ℝ≥0∞)⁻¹
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow]

/-- The expectation of a product of one function of each of several draws. -/
theorem expect_prod_eq_pow (g : X → ℝ) :
    expect (independent fun _ : ι => μ) (fun f => ∏ i, g (f i)) =
      expect μ g ^ Fintype.card ι := by
  refine (expect_independent_prod (fun _ : ι => μ) fun _ => g).trans ?_
  rw [Finset.prod_const, Finset.card_univ]

/-- The second moment of a sum of independent centred terms. -/
theorem expect_sq_sum {ψ : X → ℝ} (hψ : expect μ ψ = 0) :
    expect (independent fun _ : ι => μ) (fun f => (∑ i, ψ (f i)) ^ 2) =
      Fintype.card ι * expect μ fun x => ψ x ^ 2 := by
  classical
  simp only [sq, Finset.sum_mul_sum, expect_finset_sum]
  have h (i j : ι) : expect (independent fun _ : ι => μ) (fun f => ψ (f i) * ψ (f j)) =
      if i = j then expect μ fun x => ψ x * ψ x else 0 := by
    split_ifs with hij
    · subst hij
      exact expect_independent_eval (fun _ : ι => μ) i fun x => ψ x * ψ x
    · rw [expect_independent_mul (fun _ : ι => μ) hij, hψ, zero_mul]
  simp [h]

/-- Chebyshev's inequality for a sum of independent centred terms. -/
theorem Pr_lt_abs_sum_le {ψ : X → ℝ} (hψ : expect μ ψ = 0) {t : ℝ} (ht : 0 < t) :
    Pr (independent fun _ : ι => μ) {f | t ≤ |∑ i, ψ (f i)|} ≤
      Fintype.card ι * expect μ (fun x => ψ x ^ 2) / t ^ 2 := by
  rw [← expect_sq_sum μ hψ, div_eq_inv_mul, ← expect_const_mul]
  refine Pr_le_expect _ (fun f => by positivity) fun f hf => ?_
  rw [← div_eq_inv_mul, one_le_div (by positivity), ← sq_abs (∑ i, ψ (f i))]
  exact pow_le_pow_left₀ ht.le hf 2

/-- A sum of independent terms in `[0,1]` falls below half its mean `m` with probability at most
`4/m`. -/
theorem Pr_sum_lt_half_le {φ : X → ℝ} (h₀ : ∀ x, 0 ≤ φ x) (h₁ : ∀ x, φ x ≤ 1) {m : ℝ}
    (hm : m = Fintype.card ι * expect μ φ) (hpos : 0 < m) :
    Pr (independent fun _ : ι => μ) {f | ∑ i, φ (f i) < m / 2} ≤ 4 / m := by
  have hψ : expect μ (fun x => φ x - expect μ φ) = 0 := by
    rw [expect_sub, expect_const, sub_self]
  have hsum (f : ι → X) : ∑ i, (φ (f i) - expect μ φ) = ∑ i, φ (f i) - m := by
    rw [Finset.sum_sub_distrib, hm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hvar : expect μ (fun x => (φ x - expect μ φ) ^ 2) ≤ expect μ φ := by
    generalize hq : expect μ φ = q
    have h : expect μ (fun x => (φ x - q) ^ 2) ≤
        expect μ fun x => (φ x - 2 * q * φ x) + q ^ 2 :=
      expect_mono μ fun x => by nlinarith [h₀ x, h₁ x]
    rw [expect_add, expect_sub, expect_const_mul, expect_const, hq] at h
    nlinarith [sq_nonneg q]
  have hvar' : Fintype.card ι * expect μ (fun x => (φ x - expect μ φ) ^ 2) ≤ m :=
    hm ▸ mul_le_mul_of_nonneg_left hvar (Nat.cast_nonneg _)
  refine (Pr_mono _ fun f hf => ?_).trans
    ((Pr_lt_abs_sum_le μ hψ (half_pos hpos)).trans ?_)
  · rw [Set.mem_ofPred_eq] at hf ⊢
    rw [hsum, abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  · refine (div_le_div_of_nonneg_right hvar' (by positivity)).trans (le_of_eq ?_)
    field_simp
    norm_num

end Repeated

end TrulyConcurrentDebate
