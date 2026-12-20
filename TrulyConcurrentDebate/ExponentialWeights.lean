module

public import TrulyConcurrentDebate.Learning
public import Mathlib.Algebra.Order.Positive.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Attaining the regret bound in the finite game

Proposition E.1 and the two remarks after it. The full-information multiplicative updates give
small regret on every record. One potential argument covers the exponential update and the update
`1 + τ g`, which stays rational in the basic model.
-/

@[expose] public section

open Real unitInterval

namespace TrulyConcurrentDebate

/-- A positive weight for each element. -/
abbrev Weights (A : Type*) := A → {x : ℝ // 0 < x}

namespace Weights

variable {A : Type*} [Finite A] [Nonempty A]

/-- "Normalise each side's weights to obtain its mixed policy." -/
noncomputable def normalise (w : Weights A) : PMF A :=
  PMF.normalize (fun a => ENNReal.ofReal (w a))
    (fun h => (ENNReal.ofReal_pos.mpr (w (Classical.arbitrary A)).property).ne'
      (tsum_eq_zero_iff.mp h _))
    (by
      have := Fintype.ofFinite A
      rw [tsum_fintype]
      exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top)

theorem expect_normalise [Fintype A] (w : Weights A) (g : A → ℝ) :
    expect w.normalise g = (∑ a, (w a : ℝ) * g a) / ∑ a, (w a : ℝ) := by
  rw [expect_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [normalise, PMF.normalize_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, tsum_fintype,
    ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (w a).property.le,
    Finset.sum_congr rfl fun b _ => ENNReal.toReal_ofReal (w b).property.le]
  ring

omit [Finite A] in
theorem sum_pos [Fintype A] (w : Weights A) : 0 < ∑ a, (w a : ℝ) :=
  Finset.sum_pos (fun a _ => (w a).property) Finset.univ_nonempty

/-- The comparison of `W_{H+1}` with a single weight. Every gain lies in `[0,1]`, and the update
multiplies a weight by `φ` of its gain. The exponential update has `κ = ξ²` and `κ' = 0`, and the
rational one has `κ = 0` and `κ' = τ²/2`. -/
theorem gain_le [Fintype A] {w : ℕ → Weights A} {g : ℕ → A → I} {φ : I → {x : ℝ // 0 < x}}
    (hzero : ∀ a, w 0 a = 1) (hsucc : ∀ t a, w (t + 1) a = w t a * φ (g t a)) {c κ κ' : ℝ}
    (hupper : ∀ x : I, (φ x : ℝ) ≤ 1 + c * x + κ) (hlower : ∀ x : I, exp (c * x - κ') ≤ φ x)
    (H : ℕ) (a : A) :
    c * ∑ t ∈ Finset.range H, (g t a : ℝ) ≤ log (Fintype.card A) +
      c * ∑ t ∈ Finset.range H, expect (w t).normalise (fun b => (g t b : ℝ)) +
        H * (κ + κ') := by
  set b : ℕ → ℝ := fun t => expect (w t).normalise fun b => (g t b : ℝ)
  have hcard : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have htotal (t : ℕ) : ∑ a, (w t a : ℝ) ≤
      Fintype.card A * exp (c * ∑ s ∈ Finset.range t, b s + t * κ) := by
    induction t with
    | zero => simp [hzero]
    | succ t ih =>
      have hb : ∑ a, (w t a : ℝ) * g t a = (∑ a, (w t a : ℝ)) * b t := by
        rw [show b t = _ from expect_normalise (w t) _, mul_div_cancel₀ _ (sum_pos (w t)).ne']
      calc ∑ a, (w (t + 1) a : ℝ)
          ≤ ∑ a, (w t a : ℝ) * (1 + c * g t a + κ) := Finset.sum_le_sum fun a _ => by
            rw [hsucc, Positive.val_mul]
            exact mul_le_mul_of_nonneg_left (hupper _) (w t a).property.le
        _ = (1 + κ) * ∑ a, (w t a : ℝ) + c * ∑ a, (w t a : ℝ) * g t a := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun a _ => by ring
        _ = (∑ a, (w t a : ℝ)) * (c * b t + κ + 1) := by rw [hb]; ring
        _ ≤ (∑ a, (w t a : ℝ)) * exp (c * b t + κ) :=
            mul_le_mul_of_nonneg_left (add_one_le_exp _) (sum_pos (w t)).le
        _ ≤ Fintype.card A * exp (c * ∑ s ∈ Finset.range t, b s + t * κ) * exp (c * b t + κ) :=
            mul_le_mul_of_nonneg_right ih (exp_pos _).le
        _ = _ := by
            rw [mul_assoc, ← exp_add, Finset.sum_range_succ]
            push_cast
            ring_nf
  have hsingle (t : ℕ) : exp (c * ∑ s ∈ Finset.range t, (g s a : ℝ) - t * κ') ≤ w t a := by
    induction t with
    | zero => simp [hzero]
    | succ t ih =>
      rw [hsucc, Positive.val_mul]
      refine le_of_eq_of_le ?_ (mul_le_mul ih (hlower (g t a)) (exp_pos _).le (w t a).property.le)
      rw [← exp_add, Finset.sum_range_succ]
      push_cast
      ring_nf
  have h := (hsingle H).trans ((Finset.single_le_sum (fun a _ => (w H a).property.le)
    (Finset.mem_univ a)).trans (htotal H))
  have := (le_log_iff_exp_le (mul_pos hcard (exp_pos _))).mpr h
  rw [log_mul hcard.ne' (exp_pos _).ne', log_exp] at this
  linarith

end Weights

namespace Protocol

variable {N : ℕ} (P : Protocol N)

/-- The payoff vector `g_t`. "For either side let `g_t(p)` be the expected payoff of pure plan `p`
against the other current mixture at this record, using `J_z` for `+` and `1 − J_z` for `−`." -/
noncomputable def payoffVector (z : Word N) (μ : ∀ i, PMF (P.Plan i)) : ∀ i, P.Plan i → I
  | .pos, p => ⟨expect (μ .neg) fun q => P.entry z p q,
      le_expect _ fun _ => P.entry_nonneg z _ _, expect_le _ fun _ => P.entry_le_one z _ _⟩
  | .neg, q => ⟨1 - expect (μ .pos) fun p => P.entry z p q,
      sub_nonneg.mpr (expect_le _ fun _ => P.entry_le_one z _ _),
      sub_le_self _ (le_expect _ fun _ => P.entry_nonneg z _ _)⟩

/-- The weights of both sides at a record. "Initialise `w₁(p) = 1`." Step `t` of the paper has
index `t − 1` here. -/
noncomputable def weights (φ : I → {x : ℝ // 0 < x}) (z : Word N) : ℕ → ∀ i, Weights (P.Plan i)
  | 0 => fun _ _ => 1
  | t + 1 => fun i p => weights φ z t i p *
      φ (P.payoffVector z (fun j => (weights φ z t j).normalise) i p)

variable {P}

/-- The policies produced by the update. -/
noncomputable def learned (φ : I → {x : ℝ // 0 < x}) (f : Problem N) (t : ℕ) (i : Advocate) :
    P.Policy f i := fun z => (P.weights φ z t i).normalise

variable {f : Problem N} {H : ℕ} [NeZero H]

/-- The regret on every record of a multiplicative update. -/
theorem regret_learned_le {φ : I → {x : ℝ // 0 < x}} {c κ κ' : ℝ} (hc : 0 < c)
    (hupper : ∀ x : I, (φ x : ℝ) ≤ 1 + c * x + κ) (hlower : ∀ x : I, exp (c * x - κ') ≤ φ x)
    (z : f.promise) (i : Advocate) :
    regret (P := P) (fun t : Fin H => learned φ f t .pos) (fun t => learned φ f t .neg) z i ≤
      log (Nat.card (P.Plan i)) / (c * H) + (κ + κ') / c := by
  have hH : (0 : ℝ) < H := Nat.cast_pos.mpr (NeZero.pos H)
  let g (t : ℕ) (i : Advocate) (p : P.Plan i) : ℝ :=
    P.payoffVector z (fun j => (P.weights φ z t j).normalise) i p
  have key (i : Advocate) (p : P.Plan i) : (∑ t : Fin H, g t i p) / H ≤
      (∑ t : Fin H, expect (P.weights φ z t i).normalise (g t i)) / H +
        (log (Nat.card (P.Plan i)) / (c * H) + (κ + κ') / c) := by
    let := Fintype.ofFinite (P.Plan i)
    have h := Weights.gain_le (w := fun t => P.weights φ z t i)
      (g := fun t => P.payoffVector z (fun j => (P.weights φ z t j).normalise) i)
      (fun _ => rfl) (fun _ _ => rfl) hupper hlower H p
    rw [← Fin.sum_univ_eq_sum_range (fun t => g t i p) H, ← Fin.sum_univ_eq_sum_range
      (fun t => expect (P.weights φ z t i).normalise (g t i)) H] at h
    rw [Nat.card_eq_fintype_card, ← sub_nonneg]
    refine (div_nonneg (sub_nonneg.mpr h) (mul_pos hc hH).le).trans_eq ?_
    field_simp
    ring
  cases i with
  | pos =>
    refine sub_le_iff_le_add'.mpr (best_le fun p => ?_)
    rw [expect_average]
    refine (key .pos p).trans_eq (congrArg (· / (H : ℝ) + _) ?_)
    exact Finset.sum_congr rfl fun t _ => (P.score_eq_entry z _ _).symm
  | neg =>
    refine sub_le_comm.mp (le_worst fun q => ?_)
    have h₁ : expect (average (fun t : Fin H => learned φ f t .pos) z) (fun p => P.entry z p q) =
        1 - (∑ t : Fin H, g t .neg q) / H := by
      rw [expect_average, eq_sub_iff_add_eq, ← add_div, ← Finset.sum_add_distrib]
      have (t : Fin H) : expect (learned φ f t .pos z) (fun p => P.entry z p q) + g t .neg q =
        1 := add_sub_cancel _ _
      simp [this, hH.ne']
    have h₂ : pairedScore (P := P) (fun t : Fin H => learned φ f t .pos)
        (fun t => learned φ f t .neg) z =
          1 - (∑ t : Fin H, expect (P.weights φ z t .neg).normalise (g t .neg)) / H := by
      rw [pairedScore, eq_sub_iff_add_eq, ← add_div, ← Finset.sum_add_distrib]
      have (t : Fin H) : P.score z (learned φ f t .pos z) (learned φ f t .neg z) +
          expect (P.weights φ z t .neg).normalise (g t .neg) = 1 := by
        rw [score_eq_entry', add_comm]
        refine (congrArg (· + _) (expect_const_sub _ 1 _)).trans ?_
        exact sub_add_cancel _ _
      simp [this, hH.ne']
    rw [h₁, h₂]
    linarith [key .neg q]

/-! ### The exponential update -/

/-- "Update all weights by `w_{t+1}(p) = w_t(p) exp(ξ g_t(p))`." -/
noncomputable def expUpdate (ξ : ℝ) (x : I) : {x : ℝ // 0 < x} := ⟨exp (ξ * x), exp_pos _⟩

variable (P) in
/-- The bound `d_i = ln|P_i| / (ξ H) + ξ`. -/
noncomputable def weightBound (ξ : ℝ) (H : ℕ) (i : Advocate) : ℝ :=
  log (Nat.card (P.Plan i)) / (ξ * H) + ξ

/-- **Proposition E.1** (exponential weights). The full-information update run for `H ≥ 1` steps
with `0 < ξ ≤ 1` gives on every record `r_{i,z} ≤ d_i`. -/
theorem regret_expWeights_le {ξ : ℝ} (h₀ : 0 < ξ) (h₁ : ξ ≤ 1) (z : f.promise) (i : Advocate) :
    regret (P := P) (fun t : Fin H => learned (expUpdate ξ) f t .pos)
      (fun t => learned (expUpdate ξ) f t .neg) z i ≤ P.weightBound ξ H i := by
  refine (regret_learned_le (κ := ξ ^ 2) (κ' := 0) h₀ (fun x => ?_) (fun x => ?_) z i).trans_eq ?_
  · have hx := x.property
    have hmul : ξ * x ≤ ξ := mul_le_of_le_one_right h₀.le hx.2
    have hnn : 0 ≤ ξ * x := mul_nonneg h₀.le hx.1
    have h := (abs_le.mp (abs_exp_sub_one_sub_id_le (x := ξ * x)
      (by rw [abs_of_nonneg hnn]; linarith))).2
    change exp (ξ * x) ≤ _
    nlinarith
  · rw [sub_zero]
    rfl
  · rw [weightBound, add_zero, sq, mul_div_cancel_left₀ _ h₀.ne']

section Distribution

variable (𝒟 : PMF f.promise)

/-- **Proposition E.1**. "Thus `R_+ + R_− ≤ d_+ + d_−` simultaneously for every record
distribution." The policies do not depend on `𝒟`. -/
theorem meanRegret_expWeights_le {ξ : ℝ} (h₀ : 0 < ξ) (h₁ : ξ ≤ 1) :
    meanRegret (P := P) 𝒟 (fun t : Fin H => learned (expUpdate ξ) f t .pos)
        (fun t => learned (expUpdate ξ) f t .neg) .pos +
      meanRegret (P := P) 𝒟 (fun t : Fin H => learned (expUpdate ξ) f t .pos)
        (fun t => learned (expUpdate ξ) f t .neg) .neg ≤
      P.weightBound ξ H .pos + P.weightBound ξ H .neg :=
  add_le_add (expect_le 𝒟 fun z => regret_expWeights_le h₀ h₁ z .pos)
    (expect_le 𝒟 fun z => regret_expWeights_le h₀ h₁ z .neg)

/-- **Proposition E.1**. "`|ℰ_pair − E_V| ≤ max_i d_i` simultaneously for every record
distribution." -/
theorem abs_pairedError_expWeights_le {ξ : ℝ} (h₀ : 0 < ξ) (h₁ : ξ ≤ 1) :
    |pairedError (P := P) 𝒟 (fun t : Fin H => learned (expUpdate ξ) f t .pos)
        (fun t => learned (expUpdate ξ) f t .neg) - P.valueError 𝒟| ≤
      max (P.weightBound ξ H .pos) (P.weightBound ξ H .neg) :=
  (abs_pairedError_sub_valueError_le 𝒟 _ _).trans (expect_le 𝒟 fun z =>
    max_le_max (regret_expWeights_le h₀ h₁ z .pos) (regret_expWeights_le h₀ h₁ z .neg))

end Distribution

/-! ### The rational update -/

/-- "Use `w_{t+1}(p) = w_t(p) (1 + τ g_t(p))`." -/
noncomputable def linearUpdate (τ : ℝ) (hτ : 0 < τ) (x : I) : {x : ℝ // 0 < x} :=
  ⟨1 + τ * x, add_pos_of_pos_of_nonneg one_pos (mul_nonneg hτ.le x.property.1)⟩

/-- `ln(1 + x) ≥ x − x²/2` for `x ≥ 0`. -/
theorem sub_sq_div_two_le_log {x : ℝ} (hx : 0 ≤ x) : x - x ^ 2 / 2 ≤ log (1 + x) := by
  refine le_trans ?_ (le_log_one_add_of_nonneg hx)
  rw [le_div_iff₀ (by linarith)]
  nlinarith [pow_nonneg hx 3]

/-- "The same comparison gives a bound per side of `ln|P_i| / (τ H) + τ/2`." -/
theorem regret_linearWeights_le {τ : ℝ} (hτ : 0 < τ) (z : f.promise) (i : Advocate) :
    regret (P := P) (fun t : Fin H => learned (linearUpdate τ hτ) f t .pos)
      (fun t => learned (linearUpdate τ hτ) f t .neg) z i ≤
        log (Nat.card (P.Plan i)) / (τ * H) + τ / 2 := by
  refine (regret_learned_le (κ := 0) (κ' := τ ^ 2 / 2) hτ (fun x => ?_) (fun x => ?_) z i).trans_eq
    ?_
  · exact (add_zero _).ge
  · have hx := x.property
    have hnn : 0 ≤ τ * x := mul_nonneg hτ.le hx.1
    have hle : τ * x ≤ τ := mul_le_of_le_one_right hτ.le hx.2
    change _ ≤ 1 + τ * (x : ℝ)
    refine (le_log_iff_exp_le (by linarith)).mp (le_trans ?_ (sub_sq_div_two_le_log hnn))
    nlinarith
  · field_simp
    ring

/-- For `ξ < τ < 2ξ` the bound of the rational update is at most `d_i`. -/
theorem linear_bound_le {ξ τ : ℝ} (hξ : 0 < ξ) (h₁ : ξ < τ) (h₂ : τ < 2 * ξ) (i : Advocate) :
    log (Nat.card (P.Plan i)) / (τ * H) + τ / 2 ≤ P.weightBound ξ H i := by
  have hH : (0 : ℝ) < H := Nat.cast_pos.mpr (NeZero.pos H)
  refine add_le_add (div_le_div_of_nonneg_left (log_natCast_nonneg _) (mul_pos hξ hH) ?_)
    (by linarith)
  exact mul_le_mul_of_nonneg_right h₁.le hH.le

/-- With a rational rate and rational payoff entries every weight is rational. -/
theorem weights_rational {z : Word N} (hP : ∀ p q, ∃ r : ℚ, P.entry z p q = r) {τ : ℚ}
    (hτ : (0 : ℝ) < τ) (t : ℕ) (i : Advocate) (p : P.Plan i) :
    ∃ r : ℚ, (P.weights (linearUpdate τ hτ) z t i p : ℝ) = r := by
  let K := (Rat.castHom ℝ).fieldRange
  have mem {x : ℝ} : x ∈ K ↔ ∃ r : ℚ, x = r := by
    simp only [K, RingHom.mem_fieldRange, Rat.coe_castHom, eq_comm]
  simp only [← mem] at hP ⊢
  induction t generalizing i with
  | zero => exact K.one_mem
  | succ t ih =>
    have hmean (j : Advocate) (g : P.Plan j → ℝ) (hg : ∀ p, g p ∈ K) :
        expect (P.weights (linearUpdate τ hτ) z t j).normalise g ∈ K := by
      let := Fintype.ofFinite (P.Plan j)
      rw [Weights.expect_normalise]
      exact K.div_mem (K.sum_mem fun p _ => K.mul_mem (ih j p) (hg p))
        (K.sum_mem fun p _ => ih j p)
    refine K.mul_mem (ih i p) (K.add_mem K.one_mem (K.mul_mem (mem.mpr ⟨τ, rfl⟩) ?_))
    cases i with
    | pos => exact hmean .neg _ fun q => hP p q
    | neg => exact K.sub_mem K.one_mem (hmean .pos _ fun q => hP q p)

/-- "In the basic model we can attain the same bound with rational arithmetic. Choose a rational
`τ` strictly between `ξ` and `2ξ`." -/
theorem exists_rational_rate {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ (τ : ℚ) (hτ : (0 : ℝ) < τ), ξ < τ ∧ τ < 2 * ξ ∧ ∀ (z : f.promise) (i : Advocate),
      regret (P := P) (fun t : Fin H => learned (linearUpdate τ hτ) f t .pos)
        (fun t => learned (linearUpdate τ hτ) f t .neg) z i ≤ P.weightBound ξ H i := by
  obtain ⟨τ, h₁, h₂⟩ := exists_rat_btwn (show ξ < 2 * ξ by linarith)
  exact ⟨τ, hξ.trans h₁, h₁, h₂, fun z i =>
    (regret_linearWeights_le _ z i).trans (linear_bound_le hξ h₁ h₂ i)⟩

/-! ### The choice of the rate -/

omit [NeZero H] in
/-- "Put `L = ln(|P_+||P_−|) + 1` and `ξ = √(L/H)` for `H ≥ L`. The sum is at most `3 √(L/H)`." -/
theorem weightBound_add_le {L : ℝ}
    (hL : L = log (Nat.card (P.Plan .pos) * Nat.card (P.Plan .neg)) + 1) (hH : L ≤ H) :
    0 < √(L / H) ∧ √(L / H) ≤ 1 ∧
      P.weightBound √(L / H) H .pos + P.weightBound √(L / H) H .neg ≤ 3 * √(L / H) := by
  have hpos (i : Advocate) : (0 : ℝ) < Nat.card (P.Plan i) := Nat.cast_pos.mpr Nat.card_pos
  rw [log_mul (hpos _).ne' (hpos _).ne'] at hL
  have hL₁ : 1 ≤ L := by
    linarith [log_natCast_nonneg (Nat.card (P.Plan .pos)),
      log_natCast_nonneg (Nat.card (P.Plan .neg))]
  have hH₀ : (0 : ℝ) < H := by linarith
  have hquot : 0 < L / H := div_pos (by linarith) hH₀
  have hξ := sqrt_pos.mpr hquot
  refine ⟨hξ, sqrt_le_one.mpr ((div_le_one hH₀).mpr hH), ?_⟩
  have hsq : √(L / H) * √(L / H) * H = L := by
    rw [mul_self_sqrt hquot.le, div_mul_cancel₀ _ hH₀.ne']
  have hfrac : L / (√(L / H) * H) = √(L / H) := by
    rw [div_eq_iff (mul_pos hξ hH₀).ne']
    linarith
  have hsum : log (Nat.card (P.Plan .pos)) / (√(L / H) * H) +
      log (Nat.card (P.Plan .neg)) / (√(L / H) * H) ≤ L / (√(L / H) * H) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (mul_pos hξ hH₀).le
  rw [hfrac] at hsum
  simp only [weightBound]
  linarith

end Protocol

namespace Debate

variable {O : LabelledOrder} (D : Debate O) {N : ℕ}

/-- In the basic model every payoff entry is zero or one, so the rational update applies. -/
theorem entry_rational (J : Judge D.Transcript N) (z : Word N) (p : D.Plan .pos)
    (q : D.Plan .neg) : ∃ r : ℚ, (D.protocol J.toRandom).entry z p q = r := by
  have h : (D.protocol J.toRandom).entry z p q =
      bit (J.verdict z (transcript (Advocate.pair .pos p q))) :=
    (congrArg (expect · bit) (J.verdict_toRandom z _)).trans (expect_pure _ _)
  rw [h]
  cases J.verdict z (transcript (Advocate.pair .pos p q))
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

/-- "`log|P_i| = ∑_{o(e) = i} |X_e| log|M_e|`." -/
theorem logb_card_plan (i : Advocate) [Fintype {e : O // O.owner e = i}] :
    logb 2 (Nat.card (D.Plan i)) =
      ∑ e : {e : O // O.owner e = i}, Nat.card (D.Query e) * logb 2 (Nat.card (D.Report e)) := by
  rw [Nat.card_pi, Nat.cast_prod, logb_prod _ _ fun e _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne']
  exact Finset.sum_congr rfl fun e _ => by rw [Nat.card_fun, Nat.cast_pow, logb_pow]

end Debate

end TrulyConcurrentDebate
