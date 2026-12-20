module

public import TrulyConcurrentDebate.PublicLowerBound

/-!
# Uniform inputs

Remark B.1. A public debate that computes parity with an advantage on a uniform record has a layer
gap between some two adjacent layers near the middle. Padding and permuting the record moves them to
the middle, so the bound of Theorem 3.1 holds on average.
-/

@[expose] public section

namespace TrulyConcurrentDebate

/-! ### The binomial law -/

/-- "Since `S` is binomial with `n − 1` fair trials, Chebyshev gives
`Pr[|S − (n−1)/2| > (n−1)/4] ≤ 4/(n−1)`." Here `m = n − 1`. -/
theorem sum_choose_tail_le {m : ℕ} (hm : 1 ≤ m) :
    ∑ s ∈ Finset.range (m + 1), m.choose s *
      (if (m : ℝ) / 4 ≤ |(s : ℝ) - m / 2| then (1 : ℝ) else 0) ≤ 4 / m * 2 ^ m := by
  classical
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmean : expect (uniform Bool) (fun b => bit b - 1 / 2) = 0 := by
    rw [expect_uniform, Fintype.sum_bool]
    norm_num
  have hvar : expect (uniform Bool) (fun b => (bit b - 1 / 2) ^ 2) = 1 / 4 := by
    rw [expect_uniform, Fintype.sum_bool, Fintype.card_bool]
    norm_num
  have h := Pr_lt_abs_sum_le (ι := Fin m) (uniform Bool) hmean (show 0 < (m : ℝ) / 4 by positivity)
  rw [hvar, ← uniform_pi, Pr_eq_expect, expect_uniform,
    div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at h
  have hsum (z : Word m) : ∑ i, (bit (z i) - 1 / 2) = (weight z : ℝ) - m / 2 := by
    rw [Finset.sum_sub_distrib, ← cast_weight]
    simp
    ring
  simp only [Set.mem_ofPred_eq, hsum] at h
  rw [sum_word_eq fun s => if (m : ℝ) / 4 ≤ |(s : ℝ) - m / 2| then (1 : ℝ) else 0] at h
  refine h.trans_eq ?_
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  field_simp

/-! ### Parity and neighbouring layers -/

/-- The sign `(−1)^{k+1}`, which is positive on odd weights. -/
def oddSign (k : ℕ) : ℝ := if k.bodd then 1 else -1

theorem oddSign_succ (k : ℕ) : oddSign (k + 1) = -oddSign k := by
  simp only [oddSign, Nat.bodd_succ]
  cases k.bodd <;> simp

theorem abs_oddSign (k : ℕ) : |oddSign k| = 1 := by
  unfold oddSign
  split_ifs <;> simp

/-- "Complete the chosen coordinate to give an odd word `X` and an even word `Y`. Conditional on
`S = s`, the endpoints are uniform on the layers of weights `s, s+1`, with their order determined by
the parity of `s`." Here the statement is an identity of sums, from Pascal's rule. -/
theorem sum_oddSign_mul {m : ℕ} (M : ℕ → ℝ) :
    ∑ k ∈ Finset.range (m + 2), (m + 1).choose k * (oddSign k * M k) =
      ∑ s ∈ Finset.range (m + 1), m.choose s * (oddSign (s + 1) * (M (s + 1) - M s)) := by
  have h₁ : ∑ k ∈ Finset.range (m + 2), (m + 1).choose k * (oddSign k * M k) =
      oddSign 0 * M 0 + ∑ s ∈ Finset.range (m + 1),
        ((m.choose s : ℝ) + m.choose (s + 1)) * (oddSign (s + 1) * M (s + 1)) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_succ_succ, Nat.choose_zero_right]
    push_cast
    ring
  have h₂ : ∑ s ∈ Finset.range (m + 1), (m.choose s : ℝ) * (oddSign s * M s) =
      oddSign 0 * M 0 + ∑ s ∈ Finset.range (m + 1),
        (m.choose (s + 1) : ℝ) * (oddSign (s + 1) * M (s + 1)) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ _ m]
    simp [Nat.choose_succ_self]
    ring
  have h₃ : ∑ s ∈ Finset.range (m + 1), m.choose s * (oddSign (s + 1) * (M (s + 1) - M s)) =
      ∑ s ∈ Finset.range (m + 1), (m.choose s : ℝ) * (oddSign (s + 1) * M (s + 1)) +
        ∑ s ∈ Finset.range (m + 1), (m.choose s : ℝ) * (oddSign s * M s) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [oddSign_succ]
    ring
  rw [h₁, h₃, h₂]
  simp only [add_mul, Finset.sum_add_distrib]
  ring

/-- If the average error of `V` on parity is at most `1/2 − γ`, then two adjacent layers near the
middle have means that differ by at least `γ`. -/
theorem exists_adjacent_layers {m : ℕ} (hm : 1 ≤ m) {V : Word (m + 1) → ℝ} (h₀ : ∀ z, 0 ≤ V z)
    (h₁ : ∀ z, V z ≤ 1) {γ : ℝ} (hγ : 4 / (m : ℝ) < γ)
    (herr : expect (uniform (Word (m + 1))) (fun z => |V z - bit (parity z)|) ≤ 1 / 2 - γ) :
    ∃ s ≤ m, |(s : ℝ) - m / 2| < m / 4 ∧ γ ≤ |layerMean (s + 1) V - layerMean s V| := by
  by_contra! hne
  have hcard : (Fintype.card (Word (m + 1)) : ℝ) = 2 * 2 ^ m := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    ring
  -- The error in terms of signed sums.
  have hsign : ∑ z : Word (m + 1), oddSign (weight z) = 0 := by
    rw [sum_word_eq oddSign]
    have := sum_oddSign_mul (m := m) fun _ => 1
    simpa using this
  have herr' : 2 * γ * 2 ^ m ≤ ∑ z : Word (m + 1), oddSign (weight z) * V z := by
    have hpoint (z : Word (m + 1)) : |V z - bit (parity z)| =
        (1 + oddSign (weight z)) / 2 - oddSign (weight z) * V z := by
      rw [parity_eq_bodd, oddSign]
      cases (weight z).bodd
      · simp [abs_of_nonneg (h₀ z)]
      · rw [bit_true, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (h₁ z))]
        simp
    rw [expect_uniform, div_le_iff₀ (by rw [hcard]; positivity), hcard,
      Finset.sum_congr rfl fun z _ => hpoint z, Finset.sum_sub_distrib, ← Finset.sum_div,
      Finset.sum_add_distrib, hsign] at herr
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at herr
    rw [hcard] at herr
    linarith
  have hlayers : ∑ z : Word (m + 1), oddSign (weight z) * V z =
      ∑ s ∈ Finset.range (m + 1), m.choose s * (oddSign (s + 1) *
        (layerMean (s + 1) V - layerMean s V)) := by
    refine Eq.trans ?_ (sum_oddSign_mul fun k => layerMean k V)
    rw [← sum_layers]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.sum_congr rfl fun z hz => by rw [mem_layer.mp hz], ← Finset.mul_sum,
      sum_layer (by have := Finset.mem_range.mp hk; omega)]
    ring
  have hterm (s : ℕ) (hs : s ∈ Finset.range (m + 1)) :
      m.choose s * (oddSign (s + 1) * (layerMean (s + 1) V - layerMean s V)) ≤
        m.choose s * γ + m.choose s *
          (if (m : ℝ) / 4 ≤ |(s : ℝ) - m / 2| then (1 : ℝ) else 0) := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) (Nat.cast_nonneg _)
    rw [abs_mul, abs_oddSign, one_mul]
    have hγ₀ : 0 < γ := lt_of_le_of_lt (by positivity) hγ
    split_ifs with hc
    · have : |layerMean (s + 1) V - layerMean s V| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [layerMean_nonneg (k := s) h₀, layerMean_nonneg (k := s + 1) h₀,
          layerMean_le_one (k := s) h₁, layerMean_le_one (k := s + 1) h₁]
      linarith
    · rw [add_zero]
      exact (hne s (Finset.mem_range_succ_iff.mp hs) (lt_of_not_ge hc)).le
  have hbin : ∑ s ∈ Finset.range (m + 1), (m.choose s : ℝ) = 2 ^ m := by
    exact_mod_cast Nat.sum_range_choose m
  have h := (herr'.trans_eq hlayers).trans ((Finset.sum_le_sum hterm).trans_eq
    Finset.sum_add_distrib)
  rw [← Finset.sum_mul, hbin] at h
  have htail := sum_choose_tail_le hm
  have : 4 / (m : ℝ) * 2 ^ m < γ * 2 ^ m := mul_lt_mul_of_pos_right hγ (by positivity)
  linarith

/-- "Put `m = 1 + min(s, n−1−s)` and `h = 2m − 1`. Append `s − m + 1` ones and `n − s − m` zeros to
each word on `h` bits. The two middle layers of this smaller cube map to weights `s, s+1`. A uniform
permutation of all `n` positions makes each image uniform on its layer." Some single permutation
therefore keeps the gap. -/
theorem exists_centring {n s : ℕ} (hs : s < n) {V : Word n → ℝ} {γ : ℝ}
    (hgap : γ ≤ |layerMean (s + 1) V - layerMean s V|) :
    ∃ σ : Substitution (2 * min s (n - 1 - s) + 1) n,
      γ ≤ layerGap fun x => V (σ.apply x) := by
  obtain ⟨l, hl⟩ : ∃ l, l = min s (n - 1 - s) := ⟨_, rfl⟩
  rw [← hl]
  obtain ⟨p, hp⟩ : ∃ p, s = l + p := ⟨s - l, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, n = (2 * l + 1) * 1 + (p + q) := ⟨n - (2 * l + 1) - p, by omega⟩
  subst hq
  have hmid : mid (2 * l + 1) = l + 1 := by unfold mid; omega
  let τ := copies (2 * l + 1) ((2 * l + 1) * 1 + (p + q)) 1 p
  have hτ (x : Word (2 * l + 1)) : weight (τ.apply x) = weight x + p := by
    rw [weight_copies, one_mul]
  let μ := uniform (Equiv.Perm (Fin ((2 * l + 1) * 1 + (p + q))))
  have hmean {k k' : ℕ} (hk : k ≤ 2 * l + 1) (hkk : k' = k + p) :
      expect μ (fun π => layerMean k fun x => V (τ.apply x ∘ π)) = layerMean k' V := by
    rw [← layerMean_expect, layerMean_congr (G' := fun _ => layerMean k' V) fun x hx => ?_,
      layerMean_const hk]
    rw [hkk, ← hx, ← hτ]
    exact expect_perm V (τ.apply x)
  obtain ⟨π, hπ⟩ := exists_le_expect μ fun π =>
    layerGap fun x => V (τ.apply x ∘ π)
  refine ⟨fun i => τ (π i), hgap.trans (le_trans ?_ hπ)⟩
  rw [← hmean (k := l + 1) (by omega) (show s + 1 = l + 1 + p by omega),
    ← hmean (k := l) (by omega) hp, ← expect_sub]
  refine (abs_expect_le _ _).trans (le_of_eq (congrArg (expect μ) (funext fun π => ?_)))
  rw [layerGap, hmid, Nat.add_sub_cancel]

/-- **Remark B.1**, derived from Theorem 3.1. -/
theorem LayerBound.uniform_inputs {r Q a : ℕ} (H : LayerBound r Q a) {γ : ℝ} (h₀ : 0 < γ)
    (h₁ : γ ≤ 1 / 2) : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (D : PublicDebate r)
      (J : ReadingJudge D.Path n Q) (E : D.PaidBits),
        expect (uniform (Word n)) (fun z =>
          |(D.readingProtocol J).value z - bit (TrulyConcurrentDebate.parity z)|) ≤ 1 / 2 - γ →
            (n : ℝ) ≤ C * ((E.cost : ℝ) + 1) ^ a := by
  obtain ⟨C, hC, H⟩ := H.of_layerGap h₀ (by linarith)
  refine ⟨2 * C + (4 / γ + 2), by positivity, fun n D J E herr => ?_⟩
  have hB : (1 : ℝ) ≤ ((E.cost : ℝ) + 1) ^ a :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg E.cost : (0 : ℝ) ≤ E.cost)])
  have hcoef : 0 < 4 / γ + 2 := by positivity
  by_cases hn : 4 / γ + 2 < n
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by
      have : (0 : ℝ) < n := hcoef.trans hn
      have : 0 < n := by exact_mod_cast this
      omega⟩
    push_cast at hn
    have hm₀ : (1 : ℝ) < m := by linarith [show 0 < 4 / γ by positivity]
    have hm : 1 < m := by exact_mod_cast hm₀
    have hγ : 4 / (m : ℝ) < γ := by
      rw [div_lt_iff₀ (by linarith), ← div_lt_iff₀' h₀]
      linarith
    obtain ⟨s, hs, hcentral, hgap⟩ := exists_adjacent_layers hm.le
      (fun z => (D.readingProtocol J).value_nonneg z)
      (fun z => (D.readingProtocol J).value_le_one z) hγ herr
    obtain ⟨σ, hσ⟩ := exists_centring (Nat.lt_succ_of_le hs) hgap
    have hh := H _ _ σ D J E hσ
    have hms : m + 1 - 1 - s = m - s := by omega
    rw [hms] at hh
    have hsize : ((m : ℝ) + 1) ≤ 2 * (2 * min s (m - s) + 1 : ℕ) := by
      rw [abs_lt] at hcentral
      push_cast
      rw [Nat.cast_sub hs]
      rcases min_choice (s : ℝ) (m - s) with h | h <;> rw [h] <;> linarith
    push_cast at hsize hh ⊢
    have : 0 ≤ (4 / γ + 2) * ((E.cost : ℝ) + 1) ^ a := by positivity
    linarith
  · have h₂ : 0 ≤ 2 * C * ((E.cost : ℝ) + 1) ^ a := by positivity
    have h₃ : 4 / γ + 2 ≤ (4 / γ + 2) * ((E.cost : ℝ) + 1) ^ a :=
      le_mul_of_one_le_right hcoef.le hB
    linarith

/-- **Remark B.1** (uniform inputs), assuming the switching lemma. For parity on the uniform
`n`-cube, a public game as in Theorem 3.1 satisfies, at fixed `r ≥ 1` and `0 < γ ≤ 1/2`: if
`𝔼_z |V(z) − ⊕z| ≤ 1/2 − γ` then `B + 1 = Ω_{r,γ}(n^{1/a_r})`. -/
theorem uniform_inputs (hs : SwitchingLemma 16) {r : ℕ} (hr : 1 ≤ r) {γ : ℝ} (h₀ : 0 < γ)
    (h₁ : γ ≤ 1 / 2) : ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (D : PublicDebate r) (J : RandomJudge D.Path n)
      (E : D.PaidBits), expect (uniform (Word n))
        (fun z => |(D.protocol J).value z - bit (parity z)|) ≤ 1 / 2 - γ →
          c * (n : ℝ) ^ (1 / roundExponent r : ℝ) ≤ E.cost + 1 := by
  obtain ⟨C, hC, h⟩ := (hs.layerBound hr 1).uniform_inputs h₀ h₁
  exact ⟨_, by positivity, fun n D J E herr => rpow_le_of_le_mul_pow hC (Nat.cast_nonneg n)
    (by positivity) (one_le_roundExponent hr) (h n D J E herr)⟩

/-- **Remark B.1** for `r = 1`, without the switching lemma. -/
theorem uniform_inputs_one_round {γ : ℝ} (h₀ : 0 < γ) (h₁ : γ ≤ 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (D : PublicDebate 1) (J : RandomJudge D.Path n) (E : D.PaidBits),
      expect (uniform (Word n)) (fun z => |(D.protocol J).value z - bit (parity z)|) ≤ 1 / 2 - γ →
        c * √n ≤ E.cost + 1 := by
  obtain ⟨C, hC, h⟩ := (layerBound_one_round 1).uniform_inputs h₀ h₁
  exact ⟨(√C)⁻¹, by positivity, fun n D J E herr =>
    sqrt_le_of_le_mul_sq hC (by positivity) (h n D J E herr)⟩

end TrulyConcurrentDebate
