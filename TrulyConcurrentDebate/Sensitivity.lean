module

public import TrulyConcurrentDebate.Alternating
import Mathlib.Data.Nat.Choose.Central

/-!
# Average sensitivity of formulas

The zero-error bounds in Appendix A use Rossman's bound on the average sensitivity of formulas of
bounded depth. This file defines the formulas and the average sensitivity, states the bound as a
hypothesis, and computes the average sensitivity of parity and majority.
-/

@[expose] public section

open Real

namespace TrulyConcurrentDebate

variable {n : ℕ}

/-! ### Formulas with unbounded fan-in -/

/-- A formula with AND and OR gates of unbounded fan-in. "The leaves are literals or constants." -/
inductive WideFormula (n : ℕ) : Type 1
  /-- A literal or a constant. -/
  | leaf (s : Source n) : WideFormula n
  /-- An OR of the inputs `φ i` if `c` is true, and their AND if it is false. -/
  | gate (c : Bool) (ι : Type) [Fintype ι] (φ : ι → WideFormula n) : WideFormula n

namespace WideFormula

/-- The formula returns one on the word `x`. -/
def Eval (x : Word n) : WideFormula n → Prop
  | leaf s => s.eval x = true
  | gate c _ φ => Gate c fun i => (φ i).Eval x

/-- The number of gates. -/
def size : WideFormula n → ℕ
  | leaf _ => 0
  | gate _ _ φ => 1 + ∑ i, (φ i).size

/-- The greatest number of gates on a path from a leaf to the root. -/
def depth : WideFormula n → ℕ
  | leaf _ => 0
  | gate _ _ φ => 1 + Finset.univ.sup fun i => (φ i).depth

/-- The formula computes the function `F`. -/
def Computes (φ : WideFormula n) (F : Word n → Bool) : Prop := ∀ x, φ.Eval x ↔ F x = true

end WideFormula

/-! ### Average sensitivity -/

/-- The word `x` with the bit at `j` changed. -/
def flip (x : Word n) (j : Fin n) : Word n := Function.update x j !x j

/-- The bits that are pivotal for `F` at `x`. Changing one of them changes the value. -/
def pivotal (F : Word n → Bool) (x : Word n) : Finset (Fin n) :=
  Finset.univ.filter fun j => F (flip x j) ≠ F x

/-- `as(F)`, "the expected number of pivotal bits under the uniform law". -/
noncomputable def averageSensitivity (F : Word n → Bool) : ℝ :=
  expect (uniform (Word n)) fun x => ((pivotal F x).card : ℝ)

/-- **Rossman's formula bound**, a cited result that is stated here as a hypothesis. Theorem 4 of
his preprint reads: depth `d + 1` formulas of size `s` have average sensitivity
`O((1/d) log s)^d`. As in the paper, the bound is used in the form `d as(F)^(1/d) = O(d + log(s+1))`
for every `d ≥ 1`. The extra `d` matters only when `log s` is smaller than `d`. -/
def FormulaSensitivityBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n d : ℕ) (φ : WideFormula n) (F : Word n → Bool), φ.Computes F → 1 ≤ d →
    φ.depth ≤ d + 1 →
      d * averageSensitivity F ^ (1 / d : ℝ) ≤ C * (d + logb 2 (φ.size + 1))

theorem averageSensitivity_eq (F : Word n → Bool) :
    averageSensitivity F = (∑ x, ((pivotal F x).card : ℝ)) / 2 ^ n := by
  rw [averageSensitivity, expect_uniform]
  simp [Word]

theorem averageSensitivity_nonneg (F : Word n → Bool) : 0 ≤ averageSensitivity F := by
  rw [averageSensitivity_eq]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)

theorem weight_flip_of_true {x : Word n} {j : Fin n} (h : x j = true) :
    weight (flip x j) + 1 = weight x := by
  have := weight_update x j !x j
  rw [congrArg Bool.toNat h, congrArg (fun b => (!b).toNat) h] at this
  exact this

theorem weight_flip_of_false {x : Word n} {j : Fin n} (h : x j = false) :
    weight (flip x j) = weight x + 1 := by
  have := weight_update x j !x j
  rw [congrArg Bool.toNat h, congrArg (fun b => (!b).toNat) h] at this
  exact this

/-- "Parity has sensitivity `N`." -/
theorem averageSensitivity_parity : averageSensitivity (parity (N := n)) = n := by
  have h (x : Word n) : pivotal parity x = Finset.univ := by
    refine Finset.filter_true_of_mem fun j _ => ?_
    rw [parity_eq_bodd, parity_eq_bodd]
    cases hx : x j with
    | false => rw [weight_flip_of_false hx, Nat.bodd_succ]; exact Bool.not_ne_self _
    | true => rw [← weight_flip_of_true hx, Nat.bodd_succ]; exact (Bool.not_ne_self _).symm
  rw [averageSensitivity_eq]
  simp [h, Word]

/-! ### Majority -/

/-- Majority on `2k + 1` bits. -/
abbrev majority (k : ℕ) : Word (2 * k + 1) → Bool := threshold (k + 1)

theorem card_pivotal_majority {k : ℕ} (x : Word (2 * k + 1)) :
    (pivotal (majority k) x).card = if weight x = k ∨ weight x = k + 1 then k + 1 else 0 := by
  have hone := weight_eq_card x
  have hzero : (Finset.univ.filter fun j => x j = false).card + weight x = 2 * k + 1 := by
    rw [hone, add_comm]
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j => x j = true)
    simpa using this
  have hp (j) : majority k (flip x j) ≠ majority k x ↔
      (weight x = k ∧ x j = false) ∨ (weight x = k + 1 ∧ x j = true) := by
    rw [majority, threshold, threshold, ne_eq, decide_eq_decide]
    cases hx : x j with
    | false => rw [weight_flip_of_false hx]; simp; omega
    | true => have := weight_flip_of_true hx; simp; omega
  rw [pivotal, Finset.filter_congr fun j _ => hp j]
  by_cases h₁ : weight x = k
  · simp only [h₁, true_and, true_or, ite_true]
    rw [Finset.filter_congr (q := fun j => x j = false) fun j _ => by simp]
    omega
  · by_cases h₂ : weight x = k + 1
    · simp only [h₂, true_and, or_true, ite_true]
      rw [Finset.filter_congr (q := fun j => x j = true) fun j _ => by simp]
      omega
    · simp [h₁, h₂]

/-- "For majority the other bits must tie, giving `as(F) = n 2^(1−n) C(n−1, (n−1)/2)`." Here
`n = 2k + 1`. -/
theorem averageSensitivity_majority (k : ℕ) :
    averageSensitivity (majority k) = (2 * k + 1) * (2 * k).choose k / 2 ^ (2 * k) := by
  have hsum : ∑ x : Word (2 * k + 1), ((pivotal (majority k) x).card : ℝ) =
      (2 * k + 1).choose k * (k + 1) + (2 * k + 1).choose (k + 1) * (k + 1) := by
    simp only [card_pivotal_majority]
    have (x : Word (2 * k + 1)) :
        ((if weight x = k ∨ weight x = k + 1 then k + 1 else 0 : ℕ) : ℝ) =
          (if weight x = k then (k + 1 : ℝ) else 0) +
            if weight x = k + 1 then (k + 1 : ℝ) else 0 := by
      split_ifs <;> first | omega | simp
    simp only [this]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const,
      Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    exact congrArg₂ (fun a b : ℕ => (a : ℝ) * (k + 1) + b * (k + 1)) (card_layer _ _)
      (card_layer _ _)
  have h : ((2 * k + 1).choose (k + 1) * (k + 1) : ℝ) = (2 * k + 1) * (2 * k).choose k := by
    exact_mod_cast (Nat.add_one_mul_choose_eq (2 * k) k).symm
  rw [averageSensitivity_eq, hsum, ← Nat.choose_symm_half, h, pow_succ]
  field_simp
  ring

/-- The central binomial coefficient is at least `4^k / √(4k+1)`. -/
theorem sixteen_pow_le (k : ℕ) : 16 ^ k ≤ (4 * k + 1) * k.centralBinom ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (k + 1) ^ 2 by positivity)
    have h : (k + 1) ^ 2 * ((4 * (k + 1) + 1) * (k + 1).centralBinom ^ 2) =
        (4 * k + 5) * (2 * (2 * k + 1) * k.centralBinom) ^ 2 := by
      rw [← Nat.succ_mul_centralBinom_succ]
      ring
    rw [h]
    calc (k + 1) ^ 2 * 16 ^ (k + 1) = 16 * (k + 1) ^ 2 * 16 ^ k := by ring
      _ ≤ 16 * (k + 1) ^ 2 * ((4 * k + 1) * k.centralBinom ^ 2) := Nat.mul_le_mul_left _ ih
      _ = (16 * (k + 1) ^ 2 * (4 * k + 1)) * k.centralBinom ^ 2 := by ring
      _ ≤ ((4 * k + 5) * (2 * (2 * k + 1)) ^ 2) * k.centralBinom ^ 2 :=
        Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring

/-- The average sensitivity of majority is at least of order `√n`. -/
theorem sqrt_le_averageSensitivity_majority (k : ℕ) :
    √((2 * k + 1 : ℕ) / 2) ≤ averageSensitivity (majority k) := by
  refine Real.sqrt_le_iff.mpr ⟨averageSensitivity_nonneg _, ?_⟩
  have h : (16 ^ k : ℝ) ≤ (4 * k + 1) * (2 * k).choose k ^ 2 := by exact_mod_cast sixteen_pow_le k
  have h₂ : ((2 : ℝ) ^ (2 * k)) ^ 2 = 16 ^ k := by rw [← pow_mul, mul_right_comm, pow_mul]; norm_num
  rw [averageSensitivity_majority, div_pow, h₂, le_div_iff₀ (by positivity), mul_pow]
  push_cast
  have h₃ : (0 : ℝ) ≤ (2 * k + 1) * (2 * k).choose k ^ 2 := by positivity
  calc (2 * k + 1 : ℝ) / 2 * 16 ^ k
      ≤ (2 * k + 1) / 2 * ((4 * k + 1) * (2 * k).choose k ^ 2) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ (2 * k + 1) ^ 2 * (2 * k).choose k ^ 2 := by nlinarith

end TrulyConcurrentDebate
