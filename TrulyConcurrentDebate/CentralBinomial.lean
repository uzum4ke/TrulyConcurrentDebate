module

public import Mathlib

/-!
# The spread of the binomial distribution

Dinur's powering (her Section 5) compares the opinions that a vertex receives along walks of
slightly different lengths. In the lazy graph the non-lazy part of a walk of length `k` has the
binomial length `Bin(k, 1/2)`, and the comparison rests on the distance between `Bin(k, 1/2)` and
`Bin(k', 1/2)` for nearby `k` and `k'`.

* `binW k N = C(k, N) / 2^k`, the binomial probabilities.
* `sum_abs_binW_succ_sub`: one more fair coin moves the distribution by the largest binomial
  probability in total. The binomial coefficients rise up to the middle and fall after it, so the
  differences telescope.
* `binW_mid_sq_le`: the largest binomial probability is at most `1/√(k+1)`, from
  `C(2a, a)^2 (3a + 1) ≤ 16^a`.
* `binW_sum_ge`: the averages of a function with values in `[0, 1]` under `Bin(k, 1/2)` and
  `Bin(k', 1/2)` differ by at most `|k - k'|/√(min(k, k') + 1)`.
-/

@[expose] public section

namespace TrulyConcurrentDebate.Binomials

open Finset

/-- The binomial probability `C(k, N) / 2^k`. -/
noncomputable def binW (k N : ℕ) : ℝ := (k.choose N : ℝ) / 2 ^ k

theorem binW_nonneg (k N : ℕ) : 0 ≤ binW k N := by
  unfold binW
  positivity

theorem binW_eq_zero {k N : ℕ} (h : k < N) : binW k N = 0 := by
  simp [binW, Nat.choose_eq_zero_of_lt h]

theorem sum_binW (k : ℕ) : ∑ N ∈ range (k + 1), binW k N = 1 := by
  simp only [binW, ← sum_div]
  rw [div_eq_one_iff_eq (by positivity)]
  exact_mod_cast Nat.sum_range_choose k

/-! ### Unimodality -/

theorem choose_le_choose_succ {n r : ℕ} (h : 2 * r + 1 ≤ n) : n.choose r ≤ n.choose (r + 1) := by
  have e := Nat.choose_succ_right_eq n r
  have : n.choose r * (r + 1) ≤ n.choose (r + 1) * (r + 1) := by
    rw [e]
    exact Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_of_mul_le_mul_right this (Nat.succ_pos r)

theorem choose_succ_le_choose {n r : ℕ} (h : n ≤ 2 * r + 1) : n.choose (r + 1) ≤ n.choose r := by
  have e := Nat.choose_succ_right_eq n r
  have : n.choose (r + 1) * (r + 1) ≤ n.choose r * (r + 1) := by
    rw [e]
    exact Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_of_mul_le_mul_right this (Nat.succ_pos r)

/-- The binomial coefficients `C(t, N - 1)`, with `0` for `N = 0`. -/
def shifted (t N : ℕ) : ℝ := if N = 0 then 0 else (t.choose (N - 1) : ℝ)

theorem shifted_succ (t N : ℕ) : shifted t (N + 1) = t.choose N := by
  simp [shifted]

/-- The differences of a unimodal sequence telescope to twice its largest value. -/
theorem sum_abs_shifted (t : ℕ) :
    ∑ N ∈ range (t + 2), |shifted t N - shifted t (N + 1)| = 2 * t.choose (t / 2) := by
  have hm : t / 2 + 1 ≤ t + 2 := by omega
  rw [← sum_range_add_sum_Ico _ hm]
  have h₁ : ∀ N ∈ range (t / 2 + 1), |shifted t N - shifted t (N + 1)| =
      shifted t (N + 1) - shifted t N := fun N hN => by
    have hN := mem_range.mp hN
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ?_)]
    rcases N with _ | N
    · simp [shifted]
    · rw [shifted_succ, shifted_succ]
      exact_mod_cast choose_le_choose_succ (by omega)
  have h₂ : ∀ N ∈ Ico (t / 2 + 1) (t + 2), |shifted t N - shifted t (N + 1)| =
      shifted t N - shifted t (N + 1) := fun N hN => by
    have hN := mem_Ico.mp hN
    rw [abs_of_nonneg (sub_nonneg.mpr ?_)]
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [shifted_succ, shifted_succ]
    exact_mod_cast choose_succ_le_choose (by omega)
  have tel := sum_range_sub' (fun k => shifted t (t / 2 + 1 + k)) (t + 2 - (t / 2 + 1))
  simp only [← add_assoc] at tel
  have e : t / 2 + 1 + (t + 2 - (t / 2 + 1)) = (t + 1) + 1 := by omega
  rw [sum_congr rfl h₁, sum_congr rfl h₂, sum_range_sub, sum_Ico_eq_sum_range, tel, add_zero, e,
    shifted_succ, shifted_succ, Nat.choose_succ_self]
  simp [shifted]
  ring

/-- **One more coin**: `Bin(t + 1, 1/2)` and `Bin(t, 1/2)` differ in total by the largest
probability of `Bin(t, 1/2)`. -/
theorem sum_abs_binW_succ_sub (t : ℕ) :
    ∑ N ∈ range (t + 2), |binW (t + 1) N - binW t N| = binW t (t / 2) := by
  have h (N : ℕ) : binW (t + 1) N - binW t N = (shifted t N - shifted t (N + 1)) / 2 ^ (t + 1) := by
    rcases N with _ | N
    · simp [binW, shifted, pow_succ]
      field_simp
      ring
    · rw [shifted_succ, shifted_succ, binW, binW, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      field_simp
      ring
  have h' (N : ℕ) : |binW (t + 1) N - binW t N| =
      |shifted t N - shifted t (N + 1)| / 2 ^ (t + 1) := by
    rw [h, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (t + 1))]
  simp only [h']
  rw [← sum_div, sum_abs_shifted, binW, pow_succ]
  field_simp

/-! ### The central binomial coefficient -/

theorem centralBinom_sq_mul_le (a : ℕ) : a.centralBinom ^ 2 * (3 * a + 1) ≤ 16 ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h := Nat.succ_mul_centralBinom_succ a
    have hpoly : (2 * a + 1) ^ 2 * (3 * a + 4) ≤ 4 * (a + 1) ^ 2 * (3 * a + 1) := by
      ring_nf
      nlinarith
    have key : (a + 1) ^ 2 * ((a + 1).centralBinom ^ 2 * (3 * (a + 1) + 1)) ≤
        (a + 1) ^ 2 * 16 ^ (a + 1) :=
      calc (a + 1) ^ 2 * ((a + 1).centralBinom ^ 2 * (3 * (a + 1) + 1))
          = ((a + 1) * (a + 1).centralBinom) ^ 2 * (3 * a + 4) := by ring
        _ = 4 * a.centralBinom ^ 2 * ((2 * a + 1) ^ 2 * (3 * a + 4)) := by rw [h]; ring
        _ ≤ 4 * a.centralBinom ^ 2 * (4 * (a + 1) ^ 2 * (3 * a + 1)) :=
          Nat.mul_le_mul_left _ hpoly
        _ = 16 * (a + 1) ^ 2 * (a.centralBinom ^ 2 * (3 * a + 1)) := by ring
        _ ≤ 16 * (a + 1) ^ 2 * 16 ^ a := Nat.mul_le_mul_left _ ih
        _ = (a + 1) ^ 2 * 16 ^ (a + 1) := by ring
    exact Nat.le_of_mul_le_mul_left key (by positivity)

theorem binW_two_mul (a : ℕ) : binW (2 * a) a = a.centralBinom / 4 ^ a := by
  rw [binW, Nat.centralBinom_eq_two_mul_choose, pow_mul]
  norm_num

/-- `(C(2a, a) / 4^a)^2 ≤ 1 / (3a + 1)`. -/
theorem centralBinom_div_sq_le (a : ℕ) : ((a.centralBinom : ℝ) / 4 ^ a) ^ 2 * (3 * a + 1) ≤ 1 := by
  have h : ((a.centralBinom ^ 2 * (3 * a + 1) : ℕ) : ℝ) ≤ ((16 ^ a : ℕ) : ℝ) :=
    Nat.cast_le.mpr (centralBinom_sq_mul_le a)
  push_cast at h
  rw [div_pow, ← pow_mul, show (4 : ℝ) ^ (a * 2) = 16 ^ a by
    rw [pow_mul']; norm_num, div_mul_eq_mul_div, div_le_one (by positivity)]
  exact h

/-- **The largest binomial probability** is at most `1/√(t+1)`. -/
theorem binW_mid_sq_le (t : ℕ) : binW t (t / 2) ^ 2 * (t + 1) ≤ 1 := by
  obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' t
  · rw [show 2 * a / 2 = a by omega, binW_two_mul]
    refine le_trans ?_ (centralBinom_div_sq_le a)
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    push_cast
    linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  · rw [show (2 * a + 1) / 2 = a by omega]
    have e : binW (2 * a + 1) a = binW (2 * (a + 1)) (a + 1) := by
      rw [binW, binW, show 2 * (a + 1) = 2 * a + 1 + 1 by ring, Nat.choose_succ_succ,
        Nat.choose_symm_half, pow_succ]
      push_cast
      field_simp
      ring
    rw [e, binW_two_mul]
    refine le_trans ?_ (centralBinom_div_sq_le (a + 1))
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    push_cast
    linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]

/-! ### Nearby lengths -/

theorem sum_abs_binW_sub_le {a b : ℕ} (hab : a ≤ b) :
    ∑ N ∈ range (b + 1), |binW a N - binW b N| ≤ ∑ t ∈ Ico a b, binW t (t / 2) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ico_succ_top hab]
    change ∑ N ∈ range (b + 2), _ ≤ _
    calc ∑ N ∈ range (b + 2), |binW a N - binW (b + 1) N|
        ≤ ∑ N ∈ range (b + 2), (|binW a N - binW b N| + |binW (b + 1) N - binW b N|) :=
          sum_le_sum fun N _ => by
            rw [abs_sub_comm (binW (b + 1) N)]
            exact abs_sub_le _ _ _
      _ = ∑ N ∈ range (b + 1), |binW a N - binW b N| + binW b (b / 2) := by
          rw [sum_add_distrib, sum_abs_binW_succ_sub, sum_range_succ _ (b + 1),
            binW_eq_zero (by omega : a < b + 1), binW_eq_zero (by omega : b < b + 1)]
          simp
      _ ≤ _ := by linarith [ih]

theorem sum_abs_binW_sub_le_mul {a b : ℕ} {x : ℝ} (hab : a ≤ b) (hx : 0 ≤ x)
    (hmin : 1 ≤ x ^ 2 * (a + 1)) :
    ∑ N ∈ range (b + 1), |binW a N - binW b N| ≤ (b - a : ℕ) * x := by
  refine (sum_abs_binW_sub_le hab).trans ?_
  have h : ∀ t ∈ Ico a b, binW t (t / 2) ≤ x := fun t ht => by
    have ht := (mem_Ico.mp ht).1
    have h₁ := binW_mid_sq_le t
    have h₂ : (a + 1 : ℝ) ≤ t + 1 := by exact_mod_cast Nat.succ_le_succ ht
    have h₃ : binW t (t / 2) ^ 2 ≤ x ^ 2 := by
      have hpos : (0 : ℝ) < a + 1 := by positivity
      have : binW t (t / 2) ^ 2 * (a + 1) ≤ x ^ 2 * (a + 1) := by
        nlinarith [sq_nonneg (binW t (t / 2))]
      exact le_of_mul_le_mul_right this hpos
    exact (pow_le_pow_iff_left₀ (binW_nonneg _ _) hx two_ne_zero).mp h₃
  calc ∑ t ∈ Ico a b, binW t (t / 2) ≤ ∑ _t ∈ Ico a b, x := sum_le_sum h
    _ = _ := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul]

theorem sum_binW_extend {k K : ℕ} (h : k ≤ K) (q : ℕ → ℝ) :
    ∑ N ∈ range (k + 1), binW k N * q N = ∑ N ∈ range (K + 1), binW k N * q N := by
  rw [← sum_range_add_sum_Ico _ (by omega : k + 1 ≤ K + 1)]
  have : ∑ N ∈ Ico (k + 1) (K + 1), binW k N * q N = 0 := sum_eq_zero fun N hN => by
    rw [binW_eq_zero (by have := mem_Ico.mp hN; omega), zero_mul]
  rw [this, add_zero]

/-- **Nearby lengths.** A function `q` with values in `[0, 1]` has averages under `Bin(k, 1/2)` and
`Bin(k', 1/2)` that differ by at most `Δ x` when `|k - k'| ≤ Δ` and
`x ≥ 1/√(min(k, k') + 1)`. -/
theorem sum_binW_ge {k k' Δ : ℕ} {x : ℝ} (hk : k ≤ k' + Δ) (hk' : k' ≤ k + Δ) (hx : 0 ≤ x)
    (hmin : 1 ≤ x ^ 2 * (min k k' + 1)) (q : ℕ → ℝ) (hq0 : ∀ N, 0 ≤ q N) (hq1 : ∀ N, q N ≤ 1) :
    ∑ N ∈ range (k' + 1), binW k' N * q N - Δ * x ≤ ∑ N ∈ range (k + 1), binW k N * q N := by
  have hterm (a b : ℕ) (N : ℕ) : binW b N * q N - binW a N * q N ≤ |binW a N - binW b N| := by
    rw [← sub_mul, abs_sub_comm]
    calc (binW b N - binW a N) * q N ≤ |binW b N - binW a N| * q N :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (hq0 N)
      _ ≤ |binW b N - binW a N| * 1 := mul_le_mul_of_nonneg_left (hq1 N) (abs_nonneg _)
      _ = _ := mul_one _
  have hterm' (a b : ℕ) (N : ℕ) : binW b N * q N - binW a N * q N ≤ |binW b N - binW a N| := by
    rw [abs_sub_comm]
    exact hterm a b N
  have hΔx : 0 ≤ (Δ : ℝ) * x := mul_nonneg (Nat.cast_nonneg _) hx
  rcases le_total k k' with hkk | hkk
  · rw [min_eq_left hkk] at hmin
    rw [sum_binW_extend hkk q]
    have h₁ := sum_abs_binW_sub_le_mul hkk hx hmin
    have h₂ : ((k' - k : ℕ) : ℝ) * x ≤ Δ * x :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k' - k ≤ Δ)) hx
    have h₃ : ∑ N ∈ range (k' + 1), binW k' N * q N - ∑ N ∈ range (k' + 1), binW k N * q N ≤
        ∑ N ∈ range (k' + 1), |binW k N - binW k' N| := by
      rw [← sum_sub_distrib]
      exact sum_le_sum fun N _ => hterm k k' N
    linarith
  · rw [min_eq_right hkk] at hmin
    rw [sum_binW_extend hkk q]
    have h₁ := sum_abs_binW_sub_le_mul hkk hx hmin
    have h₂ : ((k - k' : ℕ) : ℝ) * x ≤ Δ * x :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k - k' ≤ Δ)) hx
    have h₃ : ∑ N ∈ range (k + 1), binW k' N * q N - ∑ N ∈ range (k + 1), binW k N * q N ≤
        ∑ N ∈ range (k + 1), |binW k' N - binW k N| := by
      rw [← sum_sub_distrib]
      exact sum_le_sum fun N _ => hterm' k k' N
    linarith

end TrulyConcurrentDebate.Binomials
