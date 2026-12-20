module

public import TrulyConcurrentDebate.FiniteLaw
import Mathlib.Topology.Sion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# The finite minimax theorem

Used in §2 for the game value (2.3). Derived from Mathlib's Sion–von Neumann theorem.
-/

@[expose] public section

open Finset

namespace TrulyConcurrentDebate

section Weights

variable {A : Type*} [Fintype A]

/-- Probability vectors on a finite set. -/
private def weights (A : Type*) [Fintype A] : Set (A → ℝ) :=
  {w | (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1}

private theorem convex_weights : Convex ℝ (weights A) := by
  intro x hx y hy s t hs ht hst
  refine ⟨fun a => add_nonneg (mul_nonneg hs (hx.1 a)) (mul_nonneg ht (hy.1 a)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hx.2, hy.2,
    mul_one, hst]

private theorem isCompact_weights : IsCompact (weights A) := by
  refine (isCompact_Icc (a := (0 : A → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · have h : weights A = (⋂ a, {w | 0 ≤ w a}) ∩ {w | ∑ a, w a = 1} := by
      ext w; simp [weights]
    rw [h]
    exact (isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · intro w hw
    exact ⟨fun a => hw.1 a, fun a =>
      (single_le_sum (fun b _ => hw.1 b) (mem_univ a)).trans_eq hw.2⟩

/-- The distribution with a given probability vector. -/
private noncomputable def ofWeights (w : A → ℝ) (hw : w ∈ weights A) : PMF A :=
  PMF.ofFintype (fun a => ENNReal.ofReal (w a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => hw.1 a, hw.2, ENNReal.ofReal_one])

private theorem toReal_ofWeights (w : A → ℝ) (hw : w ∈ weights A) (a : A) :
    (ofWeights w hw a).toReal = w a := by
  rw [ofWeights, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw.1 a)]

private theorem toReal_mem_weights (μ : PMF A) : (fun a => (μ a).toReal) ∈ weights A :=
  ⟨fun _ => ENNReal.toReal_nonneg, sum_toReal μ⟩

private theorem weights_nonempty [Nonempty A] : (weights A).Nonempty :=
  ⟨_, toReal_mem_weights (PMF.pure (Classical.arbitrary A))⟩

end Weights

/-- **Finite minimax theorem.** Every finite matrix game has a saddle point in mixed strategies.
The row player `μ` maximises and the column player `ν` minimises. -/
theorem exists_saddle {A C : Type*} [Finite A] [Finite C] [Nonempty A] [Nonempty C]
    (W : A → C → ℝ) :
    ∃ (μ : PMF A) (ν : PMF C),
      (∀ μ' : PMF A, expect μ' (fun a => expect ν (W a)) ≤ expect μ fun a => expect ν (W a)) ∧
      ∀ ν' : PMF C, expect μ (fun a => expect ν (W a)) ≤ expect μ fun a => expect ν' (W a) := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite C
  let f : (C → ℝ) → (A → ℝ) → ℝ := fun ν μ => ∑ a, ∑ c, μ a * (ν c * W a c)
  have key : ∃ ν ∈ weights C, ∃ μ ∈ weights A, IsSaddlePointOn (weights C) (weights A) f ν μ := by
    refine Sion.exists_isSaddlePointOn weights_nonempty convex_weights isCompact_weights
      ?_ ?_ convex_weights weights_nonempty isCompact_weights ?_ ?_
    · intro μ _
      exact (by fun_prop : Continuous fun ν => f ν μ).continuousOn.lowerSemicontinuousOn
    · intro μ _
      refine ConvexOn.quasiconvexOn ⟨convex_weights, fun x _ y _ s t _ _ _ => le_of_eq ?_⟩
      simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by ring
    · intro ν _
      exact (by fun_prop : Continuous fun μ => f ν μ).continuousOn.upperSemicontinuousOn
    · intro ν _
      refine ConcaveOn.quasiconcaveOn ⟨convex_weights, fun x _ y _ s t _ _ _ => le_of_eq ?_⟩
      simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by ring
  obtain ⟨ν, hν, μ, hμ, h⟩ := key
  have hf (μ' : PMF A) (ν' : PMF C) : expect μ' (fun a => expect ν' (W a)) =
      f (fun c => (ν' c).toReal) fun a => (μ' a).toReal := by
    simp only [f, expect_eq_sum, mul_sum]
  refine ⟨ofWeights μ hμ, ofWeights ν hν, fun μ' => ?_, fun ν' => ?_⟩
  · simp only [hf, toReal_ofWeights]
    exact h ν hν _ (toReal_mem_weights μ')
  · simp only [hf, toReal_ofWeights]
    exact h _ (toReal_mem_weights ν') μ hμ

/-- A linear function on mixed strategies attains its minimum at a pure strategy. -/
theorem exists_isLeast_expect {C : Type*} [Finite C] [Nonempty C] (g : C → ℝ) :
    ∃ c, IsLeast (Set.range fun ν : PMF C => expect ν g) (g c) := by
  obtain ⟨c, hc⟩ := Finite.exists_min g
  refine ⟨c, ⟨PMF.pure c, expect_pure c g⟩, ?_⟩
  rintro _ ⟨ν, rfl⟩
  exact le_expect ν hc

/-- A linear function on mixed strategies attains its maximum at a pure strategy. -/
theorem exists_isGreatest_expect {A : Type*} [Finite A] [Nonempty A] (g : A → ℝ) :
    ∃ a, IsGreatest (Set.range fun μ : PMF A => expect μ g) (g a) := by
  obtain ⟨a, ha⟩ := Finite.exists_max g
  refine ⟨a, ⟨PMF.pure a, expect_pure a g⟩, ?_⟩
  rintro _ ⟨μ, rfl⟩
  exact expect_le μ ha

end TrulyConcurrentDebate
