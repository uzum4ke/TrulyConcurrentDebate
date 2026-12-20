module

public import TrulyConcurrentDebate.Independent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Hoeffding's inequality on finite sets

The exponential moment bound comes from Mathlib. From it we get the two forms used in the paper: a
tail bound for independent draws, and the existence of a short list of draws whose average is close
to the mean for every one of finitely many payoffs.
-/

@[expose] public section

open Real

namespace TrulyConcurrentDebate

/-- Hoeffding's bound on the exponential moment of a variable with values in `[0,1]`. -/
theorem expect_exp_le {X : Type*} [Finite X] (μ : PMF X) {φ : X → ℝ} (h₀ : ∀ x, 0 ≤ φ x)
    (h₁ : ∀ x, φ x ≤ 1) (t : ℝ) :
    expect μ (fun x => exp (t * (φ x - expect μ φ))) ≤ exp (t ^ 2 / 8) := by
  have := Fintype.ofFinite X
  let : MeasurableSpace X := ⊤
  have : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  have hint (g : X → ℝ) : ∫ x, g x ∂μ.toMeasure = expect μ g := by
    rw [PMF.integral_eq_sum, expect_eq_sum]
    rfl
  have h := (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := μ.toMeasure) (X := φ)
    (a := 0) (b := 1) (Measurable.of_discrete).aemeasurable
    (Filter.Eventually.of_forall fun x => ⟨h₀ x, h₁ x⟩)).mgf_le t
  rw [ProbabilityTheory.mgf, hint, hint] at h
  refine h.trans_eq (congrArg exp ?_)
  simp
  ring

section Tail

variable {X : Type*} [Finite X] (μ : PMF X) {φ : X → ℝ}

/-- **Hoeffding's inequality**, lower tail, for `R` independent draws. -/
theorem Pr_sum_le_le (h₀ : ∀ x, 0 ≤ φ x) (h₁ : ∀ x, φ x ≤ 1) (R : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Pr (independent fun _ : Fin R => μ) {f | ∑ i, φ (f i) ≤ R * (expect μ φ - t)} ≤
      exp (-(2 * R * t ^ 2)) := by
  have hE : expect (independent fun _ : Fin R => μ)
      (fun f => ∏ i, exp (-(4 * t) * (φ (f i) - expect μ φ))) ≤ exp (2 * R * t ^ 2) := by
    refine (expect_prod_eq_pow μ fun x => exp (-(4 * t) * (φ x - expect μ φ))).trans_le ?_
    refine (pow_le_pow_left₀ (expect_nonneg μ fun x => (exp_pos _).le)
      (expect_exp_le μ h₀ h₁ _) _).trans_eq ?_
    rw [Fintype.card_fin, ← exp_natCast_mul]
    ring_nf
  have key : Pr (independent fun _ : Fin R => μ) {f | ∑ i, φ (f i) ≤ R * (expect μ φ - t)} ≤
      expect (independent fun _ : Fin R => μ) fun f => exp (-(4 * R * t ^ 2)) *
        ∏ i, exp (-(4 * t) * (φ (f i) - expect μ φ)) := by
    refine Pr_le_expect _ (fun f => mul_nonneg (exp_pos _).le
      (Finset.prod_nonneg fun _ _ => (exp_pos _).le)) fun f hf => ?_
    rw [Set.mem_ofPred_eq] at hf
    rw [← exp_sum, ← exp_add, one_le_exp_iff, ← Finset.mul_sum, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith
  refine key.trans ?_
  rw [expect_const_mul]
  refine (mul_le_mul_of_nonneg_left hE (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  ring_nf

/-- **Hoeffding's inequality**, upper tail. -/
theorem Pr_le_sum_le (h₀ : ∀ x, 0 ≤ φ x) (h₁ : ∀ x, φ x ≤ 1) (R : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Pr (independent fun _ : Fin R => μ) {f | R * (expect μ φ + t) ≤ ∑ i, φ (f i)} ≤
      exp (-(2 * R * t ^ 2)) := by
  have h := Pr_sum_le_le μ (φ := fun x => 1 - φ x) (fun x => sub_nonneg.mpr (h₁ x))
    (fun x => sub_le_self _ (h₀ x)) R ht
  refine (Pr_mono _ fun f hf => ?_).trans h
  rw [Set.mem_ofPred_eq] at hf ⊢
  rw [expect_const_sub, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

end Tail

/-- A list of `s` draws whose average payoff is within `η` of the mean, simultaneously for every
`c`. "Sample `s` rows independently from an optimal mixture. By Hoeffding's inequality" some
sample succeeds. -/
theorem exists_list {A C : Type*} [Finite A] [Fintype C] [Nonempty C] (μ : PMF A)
    {g : C → A → ℝ} (h₀ : ∀ c a, 0 ≤ g c a) (h₁ : ∀ c a, g c a ≤ 1) {η : ℝ} (hη : 0 < η) {s : ℕ}
    (hs : 0 < s) (hcard : log (Fintype.card C) ≤ 2 * s * η ^ 2) :
    ∃ a : Fin s → A, ∀ c, expect μ (g c) - η ≤ (∑ j, g c (a j)) / s := by
  let F (a : Fin s → A) : ℝ := ∑ c, ∏ j, exp (-(4 * η) * (g c (a j) - expect μ (g c)))
  have hF : expect (independent fun _ : Fin s => μ) F ≤ Fintype.card C * exp (2 * s * η ^ 2) := by
    simp only [F]
    rw [expect_finset_sum, ← nsmul_eq_mul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun c _ => ?_
    refine (expect_prod_eq_pow μ fun x => exp (-(4 * η) * (g c x - expect μ (g c)))).trans_le ?_
    refine (pow_le_pow_left₀ (expect_nonneg μ fun x => (exp_pos _).le)
      (expect_exp_le μ (h₀ c) (h₁ c) _) _).trans_eq ?_
    rw [Fintype.card_fin, ← exp_natCast_mul]
    ring_nf
  obtain ⟨a, ha⟩ := exists_expect_le (independent fun _ : Fin s => μ) F
  refine ⟨a, fun c => ?_⟩
  have hc := (Finset.single_le_sum (f := fun c => ∏ j, exp (-(4 * η) *
    (g c (a j) - expect μ (g c)))) (fun c _ => Finset.prod_nonneg fun _ _ => (exp_pos _).le)
    (Finset.mem_univ c)).trans (ha.trans hF)
  have hC : (0 : ℝ) < Fintype.card C := Nat.cast_pos.mpr Fintype.card_pos
  rw [← exp_sum, ← le_log_iff_exp_le (mul_pos hC (exp_pos _)), log_mul hC.ne' (exp_pos _).ne',
    log_exp, ← Finset.mul_sum, Finset.sum_sub_distrib] at hc
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hc
  have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  rw [le_div_iff₀ hs']
  nlinarith

end TrulyConcurrentDebate
