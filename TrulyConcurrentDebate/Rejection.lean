module

public import TrulyConcurrentDebate.Independent
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Proposals, acceptance and conditioning

The sampling steps in the proof of Proposition 8.6. Proposals `b_1, …, b_K` are drawn
independently from a law `μ`. The receiver accepts each one independently with probability
`a(b_j)` and keeps the first one accepted (`select`). Each proposal carries a companion `c_j`, which
in the proof is the sender's tuple of replies for that proposal.

* `expect_select` gives the exact law of the selection: a geometric number of failed trials, then
  a proposal with the law proportional to `μ a`.
* `cond ν o b` is `ν` conditioned on `o = b`, and `bind_cond` recovers `ν` from the law of `o` and
  these conditionals.
* `rejection` puts the two together for the proposal law `m / L` and acceptance probability
  `p(b) / m(b)`, where `p` is the law of `o` and `m ≥ p`. Some proposal is accepted with
  probability `1 − (1 − 1/L)^K`, and given that, the selected value has law `p`. With `K ≥ L` this
  is at least `1 − e^{-1}` (`one_sub_exp_le`).
-/

@[expose] public section

namespace TrulyConcurrentDebate

namespace Rejection

variable {B C Q : Type} [Finite B] [Finite C] [Finite Q]

/-- `K` independent draws from `μ`. -/
noncomputable def iid (μ : PMF B) : (K : ℕ) → PMF (Fin K → B)
  | 0 => PMF.pure Fin.elim0
  | K + 1 => μ.bind fun b => (iid μ K).map fun t => Fin.cons b t

/-- "The receiver accepts each proposal independently, given the proposals, with probability
`a(b_j)`, using the first one accepted." The result is `none` if no proposal is accepted. -/
noncomputable def select (a : B → ℝ) (h₀ : ∀ b, 0 ≤ a b) (h₁ : ∀ b, a b ≤ 1) :
    (K : ℕ) → (Fin K → B × C) → PMF (Option (B × C))
  | 0, _ => PMF.pure none
  | K + 1, v => (coin (a (v 0).1) (h₀ _) (h₁ _)).bind fun acc =>
      if acc then PMF.pure (some (v 0)) else select a h₀ h₁ K (Fin.tail v)

/-- The law of the selection. Each trial succeeds with probability `s = 𝔼_μ a`. The first
success comes at trial `k + 1` with probability `(1 − s)^k`, and the proposal it selects has the
sub-probability law `μ a`. -/
theorem expect_select (μ : PMF B) (a : B → ℝ) (h₀ : ∀ b, 0 ≤ a b) (h₁ : ∀ b, a b ≤ 1)
    (R : B → C) (g : Option (B × C) → ℝ) (K : ℕ) :
    expect (iid μ K) (fun v => expect (select a h₀ h₁ K fun j => (v j, R (v j))) g) =
      (∑ k ∈ Finset.range K, (1 - expect μ a) ^ k) *
          expect μ (fun b => a b * g (some (b, R b))) +
        (1 - expect μ a) ^ K * g none := by
  induction K with
  | zero => simp [iid, select]
  | succ K ih =>
    have hstep (b : B) (t : Fin K → B) :
        expect (select a h₀ h₁ (K + 1) fun j => ((Fin.cons b t : Fin (K + 1) → B) j,
          R ((Fin.cons b t : Fin (K + 1) → B) j))) g =
            a b * g (some (b, R b)) +
              (1 - a b) * expect (select a h₀ h₁ K fun j => (t j, R (t j))) g := by
      rw [select, expect_bind, expect_coin]
      simp only [Fin.cons_zero, ite_true, Bool.false_eq_true, ite_false, expect_pure]
      congr 3
    simp only [iid, expect_bind, expect_map, hstep]
    set x := 1 - expect μ a
    set T := (∑ k ∈ Finset.range K, x ^ k) * expect μ (fun b => a b * g (some (b, R b))) +
      x ^ K * g none
    have hinner (b : B) : (expect (iid μ K) fun t => a b * g (some (b, R b)) +
        (1 - a b) * expect (select a h₀ h₁ K fun j => (t j, R (t j))) g) =
          a b * g (some (b, R b)) + T * (1 - a b) := by
      rw [expect_add, expect_const, expect_const_mul, ih]
      ring
    simp only [hinner]
    rw [expect_add, expect_const_mul, expect_const_sub, Finset.sum_range_succ']
    simp only [pow_succ, ← Finset.sum_mul, pow_zero, T]
    ring

/-! ### Conditioning on a statistic -/

open Classical in
/-- `ν` conditioned on `o = b`. When `o = b` has probability zero this is `ν` itself; it is then
never used. -/
noncomputable def cond (ν : PMF Q) (o : Q → B) (b : B) : PMF Q :=
  if h : ∃ q ∈ {q | o q = b}, q ∈ ν.support then ν.filter {q | o q = b} h else ν

omit [Finite B] [Finite Q] in
theorem eq_of_mem_support_cond {ν : PMF Q} {o : Q → B} {b : B} (hb : ν.map o b ≠ 0) {q : Q}
    (hq : q ∈ (cond ν o b).support) : o q = b := by
  have h : ∃ q ∈ {q | o q = b}, q ∈ ν.support := by
    obtain ⟨q, hq, hqb⟩ := (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr hb)
    exact ⟨q, hqb, hq⟩
  rw [cond, dite_eq_left h, PMF.mem_support_filter_iff] at hq
  exact hq.1

omit [Finite Q] in
/-- Drawing `b` from the law of `o` and then from `ν` conditioned on `o = b` is drawing from `ν`. -/
theorem bind_cond (ν : PMF Q) (o : Q → B) : (ν.map o).bind (cond ν o) = ν := by
  classical
  have := Fintype.ofFinite B
  ext q
  rw [PMF.bind_apply, tsum_fintype (L := .unconditional _), Finset.sum_eq_single (o q)]
  · by_cases hq : ν q = 0
    · have : cond ν o (o q) q = 0 := by
        unfold cond
        split_ifs <;> simp [hq]
      rw [this, mul_zero, hq]
    · have h : ∃ q' ∈ {q' | o q' = o q}, q' ∈ ν.support := ⟨q, rfl, hq⟩
      have hne : ν.map o (o q) ≠ 0 :=
        (PMF.mem_support_iff _ _).mp ((PMF.mem_support_map_iff _ _ _).mpr ⟨q, hq, rfl⟩)
      have hsum : ∑' q', {q' | o q' = o q}.indicator ν q' = ν.map o (o q) := by
        rw [PMF.map_apply]
        refine tsum_congr fun q' => ?_
        by_cases h' : o q' = o q
        · simp [Set.indicator, h']
        · simp [Set.indicator, h', Ne.symm h']
      rw [cond, dite_eq_left h, PMF.filter_apply, hsum,
        Set.indicator_of_mem (show q ∈ {q' | o q' = o q} from rfl), mul_comm (ν q),
        ← mul_assoc, ENNReal.mul_inv_cancel hne (PMF.apply_ne_top _ _), one_mul]
  · intro b _ hb
    by_cases h : ν.map o b = 0
    · rw [h, zero_mul]
    · have : q ∉ (cond ν o b).support := fun hq => hb (eq_of_mem_support_cond h hq).symm
      rw [(PMF.apply_eq_zero_iff _ _).mpr this, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem expect_cond (ν : PMF Q) (o : Q → B) (g : Q → ℝ) :
    expect ν g = expect (ν.map o) fun b => expect (cond ν o b) g := by
  conv_lhs => rw [← bind_cond ν o]
  rw [expect_bind]

omit [Finite Q] in
/-- An expectation only depends on the values on the support. -/
theorem expect_congr_support (μ : PMF Q) {g h : Q → ℝ} (hgh : ∀ q ∈ μ.support, g q = h q) :
    expect μ g = expect μ h := by
  unfold expect
  refine tsum_congr fun q => ?_
  by_cases hq : q ∈ μ.support
  · rw [hgh q hq]
  · rw [(PMF.apply_eq_zero_iff μ q).mpr hq]
    simp

/-! ### Proposals from the pointwise maximum -/

/-- The acceptance probability `p(b) / m(b)`, where `p` is the law of `o`. -/
noncomputable def accept (ν : PMF Q) (o : Q → B) (m : B → ℝ) (b : B) : ℝ :=
  (ν.map o b).toReal / m b

omit [Finite B] [Finite Q] in
theorem accept_nonneg {ν : PMF Q} {o : Q → B} {m : B → ℝ} (hm : ∀ b, (ν.map o b).toReal ≤ m b)
    (b : B) : 0 ≤ accept ν o m b :=
  div_nonneg ENNReal.toReal_nonneg (ENNReal.toReal_nonneg.trans (hm b))

omit [Finite B] [Finite Q] in
theorem accept_le_one {ν : PMF Q} {o : Q → B} {m : B → ℝ} (hm : ∀ b, (ν.map o b).toReal ≤ m b)
    (b : B) : accept ν o m b ≤ 1 :=
  div_le_one_of_le₀ (hm b) (ENNReal.toReal_nonneg.trans (hm b))

/-- **Steps 1 and 2 of the proof of Proposition 8.6.** Proposals are drawn from `m / L`, where
`m ≥ p` pointwise and `L = ∑ m`, and accepted with probability `p(b) / m(b)`. "Each trial
succeeds with probability `1/L`", and "conditional on success the selected opening has law
`p`". If the receiver then draws from `ν` conditioned on the selected value, the result has the
law `ν` on success. -/
theorem rejection [Fintype B] (ν : PMF Q) (o : Q → B) {m : B → ℝ}
    (hm : ∀ b, (ν.map o b).toReal ≤ m b) {L : ℝ} (hL : ∑ b, m b = L) (μ : PMF B)
    (hμ : ∀ b, (μ b).toReal * L = m b) (R : B → C) (g : Option (B × C) → ℝ) (G : Q → ℝ)
    (hg : ∀ b, ν.map o b ≠ 0 → g (some (b, R b)) = expect (cond ν o b) G) (K : ℕ) :
    expect (iid μ K) (fun v => expect
      (select (accept ν o m) (accept_nonneg hm) (accept_le_one hm) K fun j => (v j, R (v j))) g) =
        (1 - (1 - 1 / L) ^ K) * expect ν G + (1 - 1 / L) ^ K * g none := by
  classical
  have hp1 : ∑ b, (ν.map o b).toReal = 1 := sum_toReal _
  have hL1 : 1 ≤ L := hL ▸ hp1 ▸ Finset.sum_le_sum fun b _ => hm b
  have hL0 : L ≠ 0 := by positivity
  have hμb (b : B) : (μ b).toReal = m b / L := by rw [← hμ b, mul_div_cancel_right₀ _ hL0]
  have hterm (b : B) (y : ℝ) : (μ b).toReal * (accept ν o m b * y) =
      (ν.map o b).toReal * y / L := by
    rw [hμb, accept]
    by_cases hmb : m b = 0
    · have : (ν.map o b).toReal = 0 :=
        le_antisymm (hmb ▸ hm b) ENNReal.toReal_nonneg
      rw [hmb, this]
      simp
    · field_simp
  have hs : expect μ (accept ν o m) = 1 / L := by
    rw [expect_eq_sum]
    have := fun b => hterm b 1
    simp only [mul_one] at this
    simp only [this, ← Finset.sum_div, hp1]
  have hw : expect μ (fun b => accept ν o m b * g (some (b, R b))) = 1 / L * expect ν G := by
    rw [expect_eq_sum]
    simp only [hterm, ← Finset.sum_div]
    rw [expect_cond ν o G, expect_eq_sum]
    have (b : B) : (ν.map o b).toReal * g (some (b, R b)) =
        (ν.map o b).toReal * expect (cond ν o b) G := by
      by_cases hb : ν.map o b = 0
      · simp [hb]
      · rw [hg b hb]
    simp only [this]
    ring
  rw [expect_select, hs, hw]
  have hgeom := geom_sum_mul (1 - 1 / L) K
  have : (∑ k ∈ Finset.range K, (1 - 1 / L) ^ k) * (1 / L) = 1 - (1 - 1 / L) ^ K := by
    linear_combination -hgeom
  rw [← this]
  ring

/-- "Some proposal is accepted with probability at least `1 − e^{-1}`" once `K ≥ L ≥ 1`. -/
theorem one_sub_exp_le {L : ℝ} (hL : 1 ≤ L) {K : ℕ} (hK : L ≤ K) :
    1 - Real.exp (-1) ≤ 1 - (1 - 1 / L) ^ K := by
  have hL0 : 0 < L := by linarith
  have h₀ : 0 ≤ 1 - 1 / L := by
    rw [sub_nonneg, div_le_one hL0]
    exact hL
  have h₁ : 1 - 1 / L ≤ Real.exp (-(1 / L)) := by
    have := Real.add_one_le_exp (-(1 / L))
    linarith
  have h₂ : (1 - 1 / L) ^ K ≤ Real.exp (-1) := by
    calc (1 - 1 / L) ^ K ≤ Real.exp (-(1 / L)) ^ K := pow_le_pow_left₀ h₀ h₁ K
      _ = Real.exp (K * -(1 / L)) := (Real.exp_natCast_mul K _).symm
      _ ≤ Real.exp (-1) := by
        rw [Real.exp_le_exp, mul_neg, neg_le_neg_iff, mul_one_div, one_le_div hL0]
        exact hK
  linarith

end Rejection

end TrulyConcurrentDebate
