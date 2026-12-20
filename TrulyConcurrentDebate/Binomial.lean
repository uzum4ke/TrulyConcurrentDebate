module

public import TrulyConcurrentDebate.Certificates

/-!
# Binomial tails

The number of successes among independent trials, its monotonicity in the success probability, and
the exact sum that Example C.1 evaluates. A binomial variable is the weight of a random set that
contains each element with probability `p`.
-/

@[expose] public section

namespace TrulyConcurrentDebate

theorem pmf_ext_expect {α : Type*} [Finite α] {μ ν : PMF α}
    (h : ∀ g : α → ℝ, expect μ g = expect ν g) : μ = ν := by
  classical
  have := Fintype.ofFinite α
  ext a
  have ha := h fun b => if b = a then 1 else 0
  simp only [expect_eq_sum, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at ha
  exact (ENNReal.toReal_eq_toReal_iff' (μ.apply_ne_top a) (ν.apply_ne_top a)).mp ha

/-- Applying a function to each of several independent draws. -/
theorem independent_map {ι : Type*} [Fintype ι] {X Y : ι → Type*} [∀ i, Finite (X i)]
    [∀ i, Finite (Y i)] (μ : ∀ i, PMF (X i)) (f : ∀ i, X i → Y i) :
    (independent μ).map (fun x i => f i (x i)) = independent fun i => (μ i).map (f i) := by
  classical
  have := fun i => Fintype.ofFinite (X i)
  have := fun i => Fintype.ofFinite (Y i)
  have key (ν : PMF (∀ i, Y i)) (y : ∀ i, Y i) :
      (ν y).toReal = expect ν fun z => ∏ i, if z i = y i then 1 else 0 := by
    rw [expect_eq_sum]
    simp [Finset.prod_ite_zero, ← funext_iff]
  ext y
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  rw [key, key, expect_map,
    expect_independent_prod μ fun i x => if f i x = y i then (1 : ℝ) else 0,
    expect_independent_prod (fun i => (μ i).map (f i)) fun i z => if z = y i then (1 : ℝ) else 0]
  exact Finset.prod_congr rfl fun i _ =>
    (expect_map (μ i) (f i) fun z => if z = y i then (1 : ℝ) else 0).symm

open Classical in
/-- An event is a coin toss. -/
theorem map_decide_eq_coin {X : Type*} [Finite X] (μ : PMF X) (J : X → Prop) :
    μ.map (fun x => decide (J x)) =
      coin (Pr μ {x | J x}) (Pr_nonneg _ _) (Pr_le_one _ _) := by
  refine pmf_ext_expect fun g => ?_
  rw [expect_map, expect_coin, Pr_eq_expect]
  have h (x : X) : g (decide (J x)) =
      (g true - g false) * (if x ∈ {x | J x} then 1 else 0) + g false := by
    by_cases hx : J x <;> simp [hx]
  simp only [h, expect_add, expect_const_mul, expect_const]
  ring

open Classical in
/-- The number of successes among `R` independent trials is binomial. -/
theorem Pr_count {X : Type*} [Finite X] (μ : PMF X) (J : X → Prop) (R : ℕ) (Q : ℕ → Prop) :
    Pr (independent fun _ : Fin R => μ) {v | Q (Finset.univ.filter fun i => J (v i)).card} =
      Pr (hiddenSet R (Pr μ {x | J x}) (Pr_nonneg _ _) (Pr_le_one _ _)) {w | Q (weight w)} := by
  rw [hiddenSet, ← map_decide_eq_coin, ← independent_map (fun _ : Fin R => μ) fun _ x =>
    decide (J x), Pr_map]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, weight_eq_card, decide_eq_true_eq]

/-- "By monotonicity in `p`." An event that is closed under adding elements is more likely for a
larger success probability. -/
theorem Pr_hiddenSet_mono {n : ℕ} {p q : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hpq : p ≤ q) {S : Set (Word n)}
    (hS : ∀ w w', (∀ i, w i = true → w' i = true) → w ∈ S → w' ∈ S) :
    Pr (hiddenSet n p hp₀ hp₁) S ≤ Pr (hiddenSet n q hq₀ hq₁) S := by
  classical
  rcases hpq.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hp : 0 < 1 - p := by linarith
  have h₀ : 0 ≤ (q - p) / (1 - p) := div_nonneg (by linarith) hp.le
  have h₁ : (q - p) / (1 - p) ≤ 1 := (div_le_one hp).mpr (by linarith)
  let ν : PMF (Bool × Bool) :=
    (coin p hp₀ hp₁).bind fun b => (coin _ h₀ h₁).map (Prod.mk b)
  have hfst : ν.map Prod.fst = coin p hp₀ hp₁ := pmf_ext_expect fun g => by
    rw [expect_map, expect_bind]
    simp only [expect_map, expect_const]
  have hor : ν.map (fun c => c.1 || c.2) = coin q hq₀ hq₁ := pmf_ext_expect fun g => by
    rw [expect_map, expect_bind]
    simp only [expect_map, expect_coin, Bool.true_or, Bool.false_or]
    field_simp
    ring
  rw [hiddenSet, hiddenSet, ← hfst, ← hor, ← independent_map (fun _ : Fin n => ν) fun _ => Prod.fst,
    ← independent_map (fun _ : Fin n => ν) fun _ c => c.1 || c.2, Pr_map, Pr_map]
  exact Pr_mono _ fun v hv => hS _ _ (fun i hi => by simp only [hi, Bool.true_or]) hv

theorem weight_mono {n : ℕ} {w w' : Word n} (h : ∀ i, w i = true → w' i = true) :
    weight w ≤ weight w' := by
  rw [weight_eq_card, weight_eq_card]
  exact Finset.card_le_card fun i hi => by simpa using h i (by simpa using hi)

/-- The probability that `8 Bin(r,p) < r`, a lower tail. -/
noncomputable def lowerTail (r : ℕ) (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) : ℝ :=
  Pr (hiddenSet r p h₀ h₁) {w | 8 * weight w < r}

/-- The probability that `8 Bin(r,p) ≥ r`, an upper tail. -/
noncomputable def upperTail (r : ℕ) (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) : ℝ :=
  Pr (hiddenSet r p h₀ h₁) {w | r ≤ 8 * weight w}

section Tails

variable {r : ℕ} {p q : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)

theorem upperTail_mono (hpq : p ≤ q) : upperTail r p hp₀ hp₁ ≤ upperTail r q hq₀ hq₁ :=
  Pr_hiddenSet_mono hp₀ hp₁ hq₀ hq₁ hpq fun _ _ h (hw : r ≤ 8 * weight _) =>
    hw.trans (Nat.mul_le_mul_left 8 (weight_mono h))

theorem lowerTail_eq : lowerTail r p hp₀ hp₁ = 1 - upperTail r p hp₀ hp₁ := by
  rw [lowerTail, upperTail, ← Pr_compl]
  congr 1
  ext w
  simp

theorem lowerTail_anti (hpq : p ≤ q) : lowerTail r q hq₀ hq₁ ≤ lowerTail r p hp₀ hp₁ := by
  rw [lowerTail_eq, lowerTail_eq]
  exact sub_le_sub_left (upperTail_mono hp₀ hp₁ hq₀ hq₁ hpq) 1

theorem expect_bit_coin : expect (coin p hp₀ hp₁) bit = p := by
  rw [expect_coin]
  simp

/-- "By Hoeffding's inequality the probability that `a₀` is ineligible is at most
`exp(−2R(3/16 − 1/8)²) = exp(−R/128)`." -/
theorem lowerTail_le_exp : lowerTail r (3 / 16) (by norm_num) (by norm_num) ≤
    Real.exp (-(r / 128)) := by
  have h := Pr_sum_le_le (coin (3 / 16 : ℝ) (by norm_num) (by norm_num)) (φ := bit)
    (fun b => by cases b <;> simp) (fun b => by cases b <;> simp) r
    (show (0 : ℝ) ≤ 1 / 16 by norm_num)
  simp only [expect_bit_coin, ← cast_weight] at h
  refine (Pr_mono _ fun w hw => ?_).trans (h.trans_eq (congrArg Real.exp (by ring)))
  have : ((8 * weight w : ℕ) : ℝ) < r := Nat.cast_lt.mpr hw
  push_cast at this
  rw [Set.mem_ofPred_eq]
  linarith

/-- "A second application of Hoeffding gives probability at most `exp(−R/128)` for this
overshoot." -/
theorem upperTail_le_exp : upperTail r (1 / 16) (by norm_num) (by norm_num) ≤
    Real.exp (-(r / 128)) := by
  have h := Pr_le_sum_le (coin (1 / 16 : ℝ) (by norm_num) (by norm_num)) (φ := bit)
    (fun b => by cases b <;> simp) (fun b => by cases b <;> simp) r
    (show (0 : ℝ) ≤ 1 / 16 by norm_num)
  simp only [expect_bit_coin, ← cast_weight] at h
  refine (Pr_mono _ fun w hw => ?_).trans (h.trans_eq (congrArg Real.exp (by ring)))
  have : (r : ℝ) ≤ (8 * weight w : ℕ) := Nat.cast_le.mpr hw
  push_cast at this
  rw [Set.mem_ofPred_eq]
  linarith

end Tails

open Classical in
/-- The binomial law: `Pr[Q(Bin(r,p))] = ∑_i [Q(i)] C(r,i) p^i (1−p)^{r−i}`. -/
theorem Pr_weight_hiddenSet {r : ℕ} {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (Q : ℕ → Prop) :
    Pr (hiddenSet r p h₀ h₁) {w | Q (weight w)} = ∑ i ∈ Finset.range (r + 1),
      r.choose i * (p ^ i * (1 - p) ^ (r - i) * if Q i then 1 else 0) := by
  rw [Pr_eq_expect, expect_eq_sum, ← sum_word_eq fun i =>
    p ^ i * (1 - p) ^ (r - i) * if Q i then 1 else 0]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Set.mem_ofPred_eq]
  congr 1
  rw [hiddenSet, independent_apply, ENNReal.toReal_prod]
  have h (i : Fin r) : (coin p h₀ h₁ (w i)).toReal = if w i = true then p else 1 - p := by
    simp only [coin, PMF.ofFintype_apply]
    rw [ENNReal.toReal_ofReal]
    split_ifs <;> linarith
  rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
    ← weight_eq_card]
  congr 2
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r)))
    fun i => w i = true
  rw [← weight_eq_card, Finset.card_univ, Fintype.card_fin] at this
  omega

end TrulyConcurrentDebate
