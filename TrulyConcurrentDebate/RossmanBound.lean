module

public import TrulyConcurrentDebate.RossmanLive
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Rossman's bound on average sensitivity

Rossman, *The average sensitivity of bounded-depth formulas*, Theorem 4: "Depth `d + 1` formulas
of size `s` have average sensitivity `O((1/d) log s)^d`". This file proves it in the form in which
the paper cites it, `FormulaSensitivityBound`, so that the hypothesis is discharged
(`formula_sensitivity_bound`).

The proof is Rossman's (§6). With `p = 1/as(Φ)` and facts (1) and (2),
"`1 = p·as(Φ) = E_{ρ∼R_p}[as(Φ↾ρ)] ≤ E[D(Φ↾R_p)]`". By Lemma 9 the event `q(Φ) > p` contributes at
most `Σ_k e^{-k}`, and Theorem 10 bounds `P[q(Φ) ≤ p]` from above.

Where Rossman bounds `D(Φ↾R_p)` by `s^2`, after reducing to bottom fan-in at most `s`, this proof
uses the second moment `E[D(Φ↾R_p)^2] ≤ 32 s^3` (`sum_W_treeDepth_sq`) and `D ≤ K + D^2/K`. That
gives `P[q(Φ) ≤ p] ≥ 1/(800 s^3)` where Rossman has `P[q(Φ) ≤ p] = Ω(1/s^2)`. The exponent of `s`
changes only the constant of Theorem 4.
-/

@[expose] public section

open MeasureTheory

namespace TrulyConcurrentDebate

namespace Rossman

open Switching

variable {n : ℕ}

/-- The events `{R_t = θ}` partition the sample space. -/
theorem sum_toReal_restr_inter {S : Set (Fin n → Bool × ℝ)} (hS : MeasurableSet S) (t : ℝ)
    (T : Finset (Partial n)) :
    ∑ θ ∈ T, (law n ({ω | restr t ω = θ} ∩ S)).toReal =
      (law n ({ω | restr t ω ∈ T} ∩ S)).toReal := by
  have hset : {ω | restr t ω ∈ T} ∩ S = ⋃ θ ∈ T, {ω | restr t ω = θ} ∩ S := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨_, h₁, rfl, h₂⟩, fun ⟨θ, hθ, h₁, h₂⟩ => ⟨h₁ ▸ hθ, h₂⟩⟩
  rw [hset, measure_biUnion_finset (f := fun θ => {ω | restr t ω = θ} ∩ S)
      (fun θ _ θ' _ hne => Set.disjoint_left.mpr
      fun ω h h' => hne (h.1.symm.trans h'.1))
      fun θ _ => (measurableSet_restr_eq t θ).inter hS,
    ENNReal.toReal_sum fun θ _ => measure_ne_top _ _]

/-- `a·D ≤ K·a + (D^2/K)·w` for `0 ≤ a ≤ w`: the step that replaces Rossman's `D ≤ s^2`. -/
theorem mul_le_split {a w D K : ℝ} (ha : 0 ≤ a) (haw : a ≤ w) (hD : 0 ≤ D) (hK : 0 < K) :
    a * D ≤ K * a + D ^ 2 / K * w := by
  have hw : 0 ≤ w := ha.trans haw
  rcases le_or_gt D K with h | h
  · have : 0 ≤ D ^ 2 / K * w := by positivity
    nlinarith
  · have h₁ : a * D ≤ a * (D ^ 2 / K) := by
      apply mul_le_mul_of_nonneg_left _ ha
      rw [le_div_iff₀ hK]
      nlinarith
    have h₂ : a * (D ^ 2 / K) ≤ D ^ 2 / K * w := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left haw (by positivity)
    nlinarith [mul_nonneg hK.le ha]

/-- `Σ_{k ≥ 1} e^{-k} ≤ 3/5`. -/
theorem sum_exp_neg_le (n : ℕ) : ∑ k ∈ Finset.range n, Real.exp (-((k : ℝ) + 1)) ≤ 3 / 5 := by
  have hr₀ : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have hr₁ : Real.exp (-1) ≤ 3 / 8 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hterm (k : ℕ) : Real.exp (-((k : ℝ) + 1)) = Real.exp (-1) * Real.exp (-1) ^ k := by
    rw [← pow_succ', ← Real.exp_natCast_mul]
    push_cast
    ring_nf
  simp only [hterm]
  rw [← Finset.mul_sum, Finset.range_eq_Ico]
  have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hr₀ (by linarith)
  rw [pow_zero] at h
  calc Real.exp (-1) * ∑ i ∈ Finset.Ico 0 n, Real.exp (-1) ^ i
      ≤ Real.exp (-1) * (1 / (1 - Real.exp (-1))) := mul_le_mul_of_nonneg_left h hr₀
    _ ≤ 3 / 5 := by
        rw [mul_one_div, div_le_iff₀ (by linarith)]
        linarith

/-- The probability that the stopping time comes before `p = 1/as(Φ)`, from below: Rossman's
"Combining these inequalities", with `1/(800 s^3)` in place of `Ω(1/s^2)`. -/
theorem one_div_le_prob (c : Bool) {ι : Type} [Fintype ι] (φ : ι → WideFormula n)
    (F : Word n → Bool) (hF : (WideFormula.gate c ι φ).Computes F)
    (hA : 2 < averageSensitivity F) :
    1 / (800 * ((WideFormula.gate c ι φ).size : ℝ) ^ 3) ≤
      (law n {ω | stop ω (.gate c ι φ) ≤ 1 / averageSensitivity F}).toReal := by
  classical
  set A := averageSensitivity F with hAdef
  set p : ℝ := 1 / A with hpdef
  have hA₀ : 0 < A := by linarith
  have hp₀ : 0 ≤ p := by positivity
  have hp : p ≤ 1 / 2 := by
    rw [hpdef]
    exact one_div_le_one_div_of_le (by norm_num) hA.le
  have hp₁ : p ≤ 1 := by linarith
  have hpA : p * A = 1 := by
    rw [hpdef]
    field_simp
  have hs₁ : (1 : ℝ) ≤ (WideFormula.gate c ι φ).size := one_le_size_gate c φ
  let D : Partial n → ℕ := fun θ => treeDepth fun x => (WideFormula.gate c ι φ).Eval (fill θ x)
  set Q : Set (Fin n → Bool × ℝ) := {ω | stop ω (.gate c ι φ) ≤ p} with hQ
  have hQm : MeasurableSet Q := measurableSet_le (measurable_stop _) measurable_const
  set π := (law n Q).toReal with hπ
  let a : Partial n → ℝ := fun θ => (law n ({ω | restr p ω = θ} ∩ Q)).toReal
  let b : Partial n → ℝ := fun θ => (law n ({ω | restr p ω = θ} ∩ Qᶜ)).toReal
  have hab (θ : Partial n) : a θ + b θ = W p θ := by
    simp only [a, b]
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    have h := measure_inter_add_sdiff (μ := law n) {ω | restr p ω = θ} hQm
    rw [Set.sdiff_eq] at h
    rw [h, law_restr hp₀ hp₁, ENNReal.toReal_ofReal (W_nonneg hp₀ hp₁ θ)]
  have ha₀ (θ : Partial n) : 0 ≤ a θ := ENNReal.toReal_nonneg
  have hb₀ (θ : Partial n) : 0 ≤ b θ := ENNReal.toReal_nonneg
  have haW (θ : Partial n) : a θ ≤ W p θ := by linarith [hab θ, hb₀ θ]
  -- "`1 = p·as(Φ) = E_ρ[as(Φ↾ρ)] ≤ E[D(Φ↾R_p)]`", by facts (1) and (2)
  have h₁ : 1 ≤ ∑ θ : Partial n, W p θ * D θ := by
    have h := sum_W_averageSensitivity F p
    rw [hpA] at h
    rw [← h]
    refine Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left ?_ (W_nonneg hp₀ hp₁ θ)
    exact averageSensitivity_le_of_hasTree
      ((hasTree_treeDepth _).congr fun x => (hF (fill θ x)).symm)
  -- the event `q(Φ) ≤ p`, by the second moment
  have h₂ (K : ℝ) (hK : 0 < K) :
      ∑ θ : Partial n, a θ * D θ ≤
        K * π + 32 * ((WideFormula.gate c ι φ).size : ℝ) ^ 3 / K := by
    have hsum : ∑ θ : Partial n, a θ = π := by
      have h := sum_toReal_restr_inter hQm p Finset.univ
      simp only [Finset.mem_univ, Set.ofPred_true, Set.univ_inter] at h
      exact h
    have hM := sum_W_treeDepth_sq hp₀ hp c φ
    calc ∑ θ : Partial n, a θ * D θ
        ≤ ∑ θ : Partial n, (K * a θ + (D θ : ℝ) ^ 2 / K * W p θ) :=
          Finset.sum_le_sum fun θ _ => mul_le_split (ha₀ θ) (haW θ) (Nat.cast_nonneg _) hK
      _ = K * π + (∑ θ : Partial n, W p θ * (D θ : ℝ) ^ 2) / K := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, Finset.sum_div]
          congr 1
          refine Finset.sum_congr rfl fun θ _ => ?_
          ring
      _ ≤ K * π + 32 * ((WideFormula.gate c ι φ).size : ℝ) ^ 3 / K := by
          gcongr
  -- the event `q(Φ) > p`, by Lemma 9: "`P[D(Φ↾R_q(Φ)) ≥ k] ≤ 1/e^k`"
  have h₃ : ∑ θ : Partial n, b θ * D θ ≤ 3 / 5 := by
    have hD (θ : Partial n) :
        (D θ : ℝ) = ∑ k ∈ Finset.range n, if k < D θ then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole]
      have hle : D θ ≤ n := treeDepth_le_card _
      have : (Finset.range n).filter (fun k => k < D θ) = Finset.range (D θ) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
      rw [this, Finset.card_range]
    have hk (k : ℕ) :
        ∑ θ : Partial n, (if k < D θ then b θ else 0) ≤ Real.exp (-((k : ℝ) + 1)) := by
      rw [← Finset.sum_filter]
      have hsub : {ω | restr p ω ∈ Finset.univ.filter fun θ => k < D θ} ∩ Qᶜ ⊆
          {ω | stop ω (.gate c ι φ) ≤ 1 ∧ k + 1 ≤ treeDepth fun x =>
            (WideFormula.gate c ι φ).Eval (fill (restr (stop ω (.gate c ι φ)) ω) x)} := by
        rintro ω ⟨h₁, h₂⟩
        simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and] at h₁
        simp only [hQ, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at h₂
        refine ⟨stop_le_one ω _, Nat.succ_le_of_lt (h₁.trans_le ?_)⟩
        exact treeDepth_le_of_refines (fun y => (WideFormula.gate c ι φ).Eval y)
          (restr_refines h₂.le ω)
      calc ∑ θ ∈ Finset.univ.filter (fun θ => k < D θ), b θ
          = (law n ({ω | restr p ω ∈ Finset.univ.filter fun θ => k < D θ} ∩ Qᶜ)).toReal :=
            sum_toReal_restr_inter hQm.compl p _
        _ ≤ (law n {ω | stop ω (.gate c ι φ) ≤ 1 ∧ k + 1 ≤ treeDepth fun x =>
              (WideFormula.gate c ι φ).Eval (fill (restr (stop ω (.gate c ι φ)) ω) x)}).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
        _ ≤ Real.exp (-((k : ℝ) + 1)) := by
            refine ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le ?_
            refine (lemma9_stop c φ 1 (k + 1)).trans ?_
            refine (mul_le_mul_of_nonneg_left prob_le_one zero_le).trans ?_
            rw [mul_one]
            push_cast
            exact le_rfl
    calc ∑ θ : Partial n, b θ * D θ
        = ∑ k ∈ Finset.range n, ∑ θ : Partial n, (if k < D θ then b θ else 0) := by
          simp only [hD, Finset.mul_sum, mul_ite, mul_one, mul_zero]
          exact Finset.sum_comm
      _ ≤ ∑ k ∈ Finset.range n, Real.exp (-((k : ℝ) + 1)) :=
          Finset.sum_le_sum fun k _ => hk k
      _ ≤ 3 / 5 := sum_exp_neg_le n
  -- "Combining these inequalities"
  have hK : (0 : ℝ) < 160 * ((WideFormula.gate c ι φ).size : ℝ) ^ 3 := by positivity
  have h₄ := h₂ _ hK
  have hsplit : ∑ θ : Partial n, W p θ * D θ =
      ∑ θ : Partial n, a θ * D θ + ∑ θ : Partial n, b θ * D θ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [← hab θ]
    ring
  have h₅ : 32 * ((WideFormula.gate c ι φ).size : ℝ) ^ 3 /
      (160 * ((WideFormula.gate c ι φ).size : ℝ) ^ 3) = 1 / 5 := by
    field_simp
    norm_num
  rw [h₅] at h₄
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- **Theorem 4** (Rossman), in the form the paper cites: `FormulaSensitivityBound`. The constant
is `44^2 e^2 (ln 800 + 4 + ln C) + 2`, where `C` is the constant of Theorem 10. -/
theorem formula_sensitivity_bound : FormulaSensitivityBound := by
  set C₀ : ℝ := Real.log 800 + 4 + Real.log tailConst with hC₀
  have hlog800 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 800)
  have hlogC := Real.log_nonneg one_le_tailConst
  have hC₀' : 4 ≤ C₀ := by linarith
  have hC₀pos : 0 < C₀ := by linarith
  have hCt := tailConst_pos
  refine ⟨44 ^ 2 * Real.exp 2 * C₀ + 2, by positivity, ?_⟩
  intro n d φ F hF hd hdep
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set A := averageSensitivity F with hAdef
  have hA₀ : 0 ≤ A := averageSensitivity_nonneg F
  have hlogb₀ : 0 ≤ Real.logb 2 (φ.size + 1) :=
    Real.logb_nonneg (by norm_num) (by linarith [(Nat.cast_nonneg φ.size : (0 : ℝ) ≤ φ.size)])
  -- the case `as(Φ) ≤ 2`
  by_cases hA : A ≤ 2
  · have h₁ : A ^ (1 / d : ℝ) ≤ 2 := by
      calc A ^ (1 / d : ℝ) ≤ 2 ^ (1 / d : ℝ) := Real.rpow_le_rpow hA₀ hA (by positivity)
        _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (by rw [div_le_one (by positivity)]; exact hd')
        _ = 2 := Real.rpow_one 2
    have h₂ : (d : ℝ) * A ^ (1 / d : ℝ) ≤ d * 2 :=
      mul_le_mul_of_nonneg_left h₁ (by positivity)
    have h₃ : 0 ≤ 44 ^ 2 * Real.exp 2 * C₀ * (d + Real.logb 2 (φ.size + 1)) := by positivity
    nlinarith
  rw [not_le] at hA
  cases φ with
  | leaf s =>
    -- a literal has average sensitivity at most one
    exfalso
    have h : HasTree s.support.card fun x => F x = true :=
      hasTree_of_depends _ fun x y h => by
        rw [← hF x, ← hF y]
        change s.eval x = true ↔ s.eval y = true
        rw [Source.eval_congr s h]
    have : A ≤ 1 :=
      (averageSensitivity_le_of_hasTree h).trans (by exact_mod_cast Source.card_support_le s)
    linarith
  | gate c ι φ =>
    set s : ℝ := ((WideFormula.gate c ι φ).size : ℝ) with hs
    have hs₁ : 1 ≤ s := one_le_size_gate c φ
    have hπ := one_div_le_prob c φ F hF hA
    -- Theorem 10 at `L = as(Φ)^{1/d}/44^2`
    set y := A ^ (1 / d : ℝ) with hy
    have hyd : y ^ d = A := by
      rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hA₀, one_div_mul_cancel (by positivity),
        Real.rpow_one]
    set L := y / 44 ^ 2 with hL
    have hLd : 44 ^ (d + 1) * L ^ d ≤ A := by
      rw [hL, div_pow, hyd, ← pow_mul]
      have h44 : (44 : ℝ) ^ (d + 1) ≤ 44 ^ (2 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
      calc (44 : ℝ) ^ (d + 1) * (A / 44 ^ (2 * d)) ≤ 44 ^ (2 * d) * (A / 44 ^ (2 * d)) := by
            gcongr
        _ = A := by field_simp
    have hLd₀ : 0 < 44 ^ (d + 1) * L ^ d := by
      have : 0 < y := Real.rpow_pos_of_pos (by linarith) _
      positivity
    have hthr : 1 / A ≤ 1 / (44 ^ (d + 1) * L ^ d) := one_div_le_one_div_of_le hLd₀ hLd
    have htail := tailBound hd c ι φ hdep L
    have hπ₂ : (law n {ω | stop ω (.gate c ι φ) ≤ 1 / A}).toReal ≤
        s * tailConst ^ d / Real.exp (Real.exp (-2) * d * L) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity)
        ((measure_mono fun ω hω => by
          simp only [Set.mem_ofPred_eq] at hω ⊢
          exact hω.trans hthr).trans htail)
    set X := Real.exp (-2) * d * L with hX
    have hexpX : Real.exp X ≤ 800 * s ^ 4 * tailConst ^ d := by
      have h := hπ.trans hπ₂
      rw [div_le_div_iff₀ (by positivity) (Real.exp_pos X)] at h
      nlinarith
    have hXle : X ≤ Real.log 800 + 4 * Real.log s + d * Real.log tailConst := by
      have h := Real.log_le_log (Real.exp_pos X) hexpX
      rw [Real.log_exp, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h
      push_cast at h
      linarith
    have hlogs : Real.log s ≤ Real.logb 2 (s + 1) := by
      rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
      have h₁ : Real.log s ≤ Real.log (s + 1) := Real.log_le_log (by linarith) (by linarith)
      have h₂ : 0 ≤ Real.log (s + 1) := Real.log_nonneg (by linarith)
      have h₃ : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      have h₄ : 0 ≤ Real.log s := Real.log_nonneg hs₁
      nlinarith
    -- "`d·as(Φ)^{1/d} = O(ln s + d)`"
    have hdy : (d : ℝ) * y = 44 ^ 2 * Real.exp 2 * X := by
      have h : Real.exp 2 * Real.exp (-2) = 1 := by
        rw [← Real.exp_add]
        norm_num
      calc (d : ℝ) * y = d * y * (Real.exp 2 * Real.exp (-2)) := by rw [h, mul_one]
        _ = 44 ^ 2 * Real.exp 2 * (Real.exp (-2) * d * (y / 44 ^ 2)) := by ring
    have hXC : X ≤ C₀ * (d + Real.logb 2 (s + 1)) := by
      have h₁ := mul_nonneg (sub_nonneg.mpr hd') hlog800
      have h₂ := mul_nonneg (sub_nonneg.mpr hC₀') (le_trans (Real.log_nonneg hs₁) hlogs)
      have h₃ : (0 : ℝ) ≤ 4 * d := by positivity
      rw [hC₀] at h₂ ⊢
      nlinarith
    have hfinal : (d : ℝ) * y ≤ 44 ^ 2 * Real.exp 2 * C₀ * (d + Real.logb 2 (s + 1)) := by
      rw [hdy, mul_assoc (44 ^ 2 * Real.exp 2)]
      exact mul_le_mul_of_nonneg_left hXC (by positivity)
    have h₀ : 0 ≤ (d : ℝ) + Real.logb 2 (s + 1) := by
      have := le_trans (Real.log_nonneg hs₁) hlogs
      positivity
    nlinarith

end Rossman

end TrulyConcurrentDebate
