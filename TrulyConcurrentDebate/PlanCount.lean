module

public import TrulyConcurrentDebate.ThreeStage

/-!
# The number of plans

Appendix E notes that for the local protocols `log|P_i| = ∑ |X_e| log|M_e|` is polynomial in `N + S`
at fixed error. The identity holds for every debate, and the bound is proved here for Theorems 6.4
and 7.2.
-/

@[expose] public section

open Real

namespace TrulyConcurrentDebate

namespace Debate

variable {O : LabelledOrder} (D : Debate O)

open scoped Classical in
/-- The number of pure plans of one advocate. -/
theorem card_plan [Fintype O] (i : Advocate) : Nat.card (D.Plan i) =
    ∏ e : {e : O // O.owner e = i}, Nat.card (D.Report e) ^ Nat.card (D.Query e) := by
  rw [Nat.card_pi]
  exact Finset.prod_congr rfl fun e _ => Nat.card_fun

open scoped Classical in
/-- "`log|P_i| = ∑_{o(e)=i} |X_e| log|M_e|`". -/
theorem log_card_plan [Fintype O] (i : Advocate) : log (Nat.card (D.Plan i)) =
    ∑ e : {e : O // O.owner e = i}, Nat.card (D.Query e) * log (Nat.card (D.Report e)) := by
  rw [card_plan, Nat.cast_prod, log_prod fun e _ => by
    exact_mod_cast (pow_pos Nat.card_pos _).ne']
  exact Finset.sum_congr rfl fun e _ => by rw [Nat.cast_pow, log_pow]

theorem log_card_plan_le {X W : ℕ} (hX : ∀ e, Nat.card (D.Query e) ≤ X)
    (hW : ∀ e, Nat.card (D.Report e) ≤ 2 ^ W) (i : Advocate) :
    log (Nat.card (D.Plan i)) ≤ (Nat.card O * (X * W) : ℕ) := by
  classical
  have := Fintype.ofFinite O
  rw [log_card_plan]
  have hone (e : O) : Nat.card (D.Query e) * log (Nat.card (D.Report e)) ≤ (X * W : ℕ) := by
    have h₁ : log (Nat.card (D.Report e)) ≤ W := by
      have hpos : (0 : ℝ) < Nat.card (D.Report e) := Nat.cast_pos.mpr Nat.card_pos
      calc log (Nat.card (D.Report e)) ≤ log ((2 ^ W : ℕ) : ℝ) :=
            log_le_log hpos (Nat.cast_le.mpr (hW e))
        _ = W * log 2 := by rw [Nat.cast_pow, log_pow]; rfl
        _ ≤ W * 1 := mul_le_mul_of_nonneg_left (by linarith [log_two_lt_d9]) (Nat.cast_nonneg W)
        _ = W := mul_one _
    rw [Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.mpr (hX e)) h₁ (log_natCast_nonneg _) (Nat.cast_nonneg X)
  refine (Finset.sum_le_card_nsmul Finset.univ _ _ fun e _ => hone e.val).trans ?_
  rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.cast_le, Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

theorem card_report_le (e : O) : Nat.card (D.Report e) ≤ Nat.card D.Transcript :=
  Nat.card_le_card_of_surjective (fun m => m e) (Function.surjective_eval e)

/-- Every query value arises from a transcript. -/
theorem card_query_le (e : O) : Nat.card (D.Query e) ≤ Nat.card D.Transcript := by
  classical
  refine Nat.card_le_card_of_surjective (fun m => D.query e (D.before m e)) fun x => ?_
  obtain ⟨u, rfl⟩ := D.query_surjective e x
  refine ⟨fun d => if h : d ∈ O.past e then u ⟨d, h⟩ else Classical.arbitrary _, ?_⟩
  exact congrArg _ (funext fun d => dite_eq_left d.property)

/-- A debate with `B` bits has at most `2^(B+1)` values of each query and each report. -/
theorem card_transcript_le (E : Encoding D.Transcript) : Nat.card D.Transcript ≤ 2 ^ (E.cost + 1) :=
  E.card_le.trans (Nat.sub_le _ _)

end Debate

/-- A product of an exponential and a square of a logarithm is polynomial. -/
theorem mul_two_pow_clog_le (a k : ℕ) {x : ℕ} (hx : 2 ≤ x) :
    a * (2 ^ (k * Nat.clog 2 x) * (k * Nat.clog 2 x ^ 2)) ≤ x ^ (2 * (a + 2 * k + 2)) := by
  have hL : 1 ≤ Nat.clog 2 x := Nat.clog_pos one_lt_two hx
  have h₂ : 2 ^ Nat.clog 2 x ≤ x ^ 2 := by
    have := Nat.pow_pred_clog_lt_self (b := 2) (by omega : 1 < x)
    obtain ⟨j, hj⟩ : ∃ j, Nat.clog 2 x = j + 1 := ⟨_, (Nat.sub_add_cancel hL).symm⟩
    rw [hj] at this ⊢
    rw [pow_succ]
    have : 2 ^ j < x := this
    nlinarith
  generalize Nat.clog 2 x = L at *
  calc a * (2 ^ (k * L) * (k * L ^ 2)) ≤ 2 ^ a * (2 ^ (k * L) * (2 ^ k * (2 ^ L) ^ 2)) := by
        gcongr
        · exact Nat.lt_two_pow_self.le
        · exact Nat.lt_two_pow_self.le
        · exact Nat.lt_two_pow_self.le
    _ = 2 ^ (a + k * L + k + 2 * L) := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]; ring_nf
    _ ≤ 2 ^ (L * (a + 2 * k + 2)) := Nat.pow_le_pow_right two_pos (by nlinarith)
    _ = (2 ^ L) ^ (a + 2 * k + 2) := pow_mul _ _ _
    _ ≤ (x ^ 2) ^ (a + 2 * k + 2) := Nat.pow_le_pow_left h₂ _
    _ = x ^ (2 * (a + 2 * k + 2)) := (pow_mul _ _ _).symm

open TwoStageEvent in
/-- Each query of Construction 6.2 is one opening, or is empty. -/
theorem TwoStage.card_query_le {N : ℕ} {g : Word N → Bool} (P : TwoStage N g) (M : ℕ) [NeZero M]
    [NeZero P.q] {w : ℕ} (hw : ∀ i t k, fieldWidth (P.Report M (ask i t k)) ≤ w)
    (e : twoStageOrder M) : Nat.card ((P.debate M).Query e) ≤ 2 ^ w := by
  classical
  have hempty (e : twoStageOrder M) (he : ∀ d, ¬d < e) :
      Nat.card ((P.debate M).Query e) ≤ 2 ^ w := by
    have : IsEmpty ((twoStageOrder M).past e) := ⟨fun d => he d.val d.property⟩
    refine le_trans (le_of_eq ?_) Nat.one_le_two_pow
    exact Nat.card_unique (α := ∀ d : (twoStageOrder M).past e, P.Report M d)
  cases e with
  | header i => exact hempty _ fun d => not_lt_header d i
  | ask i t k => exact hempty _ fun d => not_lt_ask d i t k
  | answer i t k =>
    have hfin : Finite (P.Report M (ask i.opp t k)) :=
      (P.debate M).finite_report (ask i.opp t k)
    refine le_trans ?_ ((Nat.le_pow_clog one_lt_two _).trans
      (Nat.pow_le_pow_right two_pos (hw i.opp t k)))
    refine Nat.card_le_card_of_injective (α := ∀ d : (twoStageOrder M).past (answer i t k),
      P.Report M d) (β := P.Report M (ask i.opp t k))
        (fun u => u ⟨ask i.opp t k, lt_answer.mpr rfl⟩) fun u u' h => funext fun d => ?_
    obtain ⟨d, hd⟩ := d
    obtain rfl := lt_answer.mp hd
    exact h

/-- "For our local protocols `log|P_i| = ∑_{o(e)=i} |X_e| log|M_e|` is polynomial in `N + S` at
fixed error." This is the case of Theorem 6.4. The exponent depends on `ε` alone. -/
theorem two_stages_plans (hPCPP : StrongCanonicalPCPP) {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) :
    ∃ M K c : ℕ, 1 ≤ M ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ (f : Problem N) (C : Circuit N), C.Decides f →
      ∃ (R : twoStageOrder M → Type) (_ : ∀ e, Finite (R e)) (_ : ∀ e, Nonempty (R e))
        (J : Judge (Debate.fullDisclosure (twoStageOrder M) R).Transcript N),
          ((Debate.fullDisclosure (twoStageOrder M) R).protocol J.toRandom).Correct f ε ∧
          (Debate.fullDisclosure (twoStageOrder M) R).fixedFields.cost ≤
            K * (Nat.clog 2 (N + 1) ^ 2 + Nat.clog 2 (C.size + 2)) ∧
          ∀ i, log (Nat.card ((Debate.fullDisclosure (twoStageOrder M) R).Plan i)) ≤
            ((N + C.size + 2) ^ c : ℕ) := by
  obtain ⟨M, q, K, hM, hq, h⟩ := exists_twoStage hPCPP h₀ h₁
  refine ⟨M, K, 2 * (Nat.card (twoStageOrder M) + 2 * (2 * K + 1) + 2), NeZero.one_le,
    fun {N} hN f C hC => ?_⟩
  have : NeZero N := ⟨by omega⟩
  obtain ⟨P, rfl, hP, hcost, hask⟩ := h C
  refine ⟨P.Report M, inferInstance, inferInstance, P.judge,
    Protocol.correct_of_securesWith hC fun z i => ⟨_, hP z i⟩, hcost, fun i => ?_⟩
  refine ((P.debate M).log_card_plan_le (P.card_query_le M hask) (fun e =>
    ((P.debate M).card_report_le e).trans
      ((P.debate M).card_transcript_le (P.debate M).fixedFields)) i).trans (Nat.cast_le.mpr ?_)
  refine le_trans ?_ (mul_two_pow_clog_le (Nat.card (twoStageOrder M)) (2 * K + 1)
    (show 2 ≤ N + C.size + 2 by omega))
  have hL : 1 ≤ Nat.clog 2 (N + C.size + 2) := Nat.clog_pos one_lt_two (by omega)
  have hx : Nat.clog 2 (N + 1) ≤ Nat.clog 2 (N + C.size + 2) := Nat.clog_mono_right 2 (by omega)
  have hy : Nat.clog 2 (C.size + 2) ≤ Nat.clog 2 (N + C.size + 2) :=
    Nat.clog_mono_right 2 (by omega)
  generalize Nat.clog 2 (N + C.size + 2) = L at *
  generalize Nat.clog 2 (N + 1) = x at *
  generalize Nat.clog 2 (C.size + 2) = y at *
  refine Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos ?_) ?_)
  · calc K * (x + y) ≤ K * (2 * L) := Nat.mul_le_mul_left K (by omega)
      _ ≤ (2 * K + 1) * L := by nlinarith
  · have hsq : x ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hx 2
    have hLL : L ≤ L ^ 2 := Nat.le_self_pow two_ne_zero L
    calc (P.debate M).fixedFields.cost + 1 ≤ K * (x ^ 2 + y) + 1 := Nat.succ_le_succ hcost
      _ ≤ K * (2 * L ^ 2) + L ^ 2 :=
          Nat.add_le_add (Nat.mul_le_mul_left K (by omega)) (by omega)
      _ = (2 * K + 1) * L ^ 2 := by ring

/-- The same for Theorem 7.2. Here the whole transcript has logarithmic length, so every query has
polynomially many values. -/
theorem three_stages_plans (hPCPP : StrongCanonicalPCPP) {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) :
    ∃ (M c : ℕ) (K : ℝ), 1 ≤ M ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ (f : Problem N) (C : Circuit N),
      C.Decides f → ∃ (D : Debate (threeStageOrder M)) (J : Judge D.Transcript N),
        (D.protocol J.toRandom).Correct f ε ∧
          (D.fixedFields.cost : ℝ) ≤ K * logb 2 (N + C.size + 2) ∧
          ∀ i, log (Nat.card (D.Plan i)) ≤ ((N + C.size + 2) ^ c : ℕ) := by
  obtain ⟨M, K, hM, h⟩ := three_stages hPCPP h₀ h₁
  obtain ⟨k, hk⟩ := exists_nat_ge K
  refine ⟨M, 2 * (Nat.card (threeStageOrder M) + 2 * (k + 1) + 2), K, hM,
    fun {N} hN f C hC => ?_⟩
  obtain ⟨D, J, hJ, hcost⟩ := h hN f C hC
  refine ⟨D, J, hJ, hcost, fun i => ?_⟩
  have hB : D.fixedFields.cost ≤ k * Nat.clog 2 (N + C.size + 2) := by
    have h₂ : logb 2 (N + C.size + 2) ≤ Nat.clog 2 (N + C.size + 2) := by
      have := Nat.le_ceil (logb 2 ((N + C.size + 2 : ℕ) : ℝ))
      rw [show ⌈logb 2 ((N + C.size + 2 : ℕ) : ℝ)⌉₊ = Nat.clog 2 (N + C.size + 2) by
        exact_mod_cast natCeil_logb_natCast 2 (N + C.size + 2)] at this
      exact_mod_cast this
    have h₃ : 0 ≤ logb 2 ((N : ℝ) + C.size + 2) := logb_nonneg one_lt_two
      (by linarith [(Nat.cast_nonneg C.size : (0 : ℝ) ≤ C.size), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
    have : (D.fixedFields.cost : ℝ) ≤ k * Nat.clog 2 (N + C.size + 2) :=
      hcost.trans (mul_le_mul hk h₂ h₃ (Nat.cast_nonneg k))
    exact_mod_cast this
  have hL : 1 ≤ Nat.clog 2 (N + C.size + 2) := Nat.clog_pos one_lt_two (by omega)
  have hcard := D.card_transcript_le D.fixedFields
  refine (D.log_card_plan_le (fun e => (D.card_query_le e).trans hcard)
    (fun e => (D.card_report_le e).trans hcard) i).trans (Nat.cast_le.mpr ?_)
  refine le_trans ?_ (mul_two_pow_clog_le (Nat.card (threeStageOrder M)) (k + 1)
    (show 2 ≤ N + C.size + 2 by omega))
  generalize Nat.clog 2 (N + C.size + 2) = L at *
  have hLL : L ≤ L ^ 2 := Nat.le_self_pow two_ne_zero L
  refine Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos ?_) ?_)
  · linarith
  · calc D.fixedFields.cost + 1 ≤ k * L + L := by omega
      _ ≤ (k + 1) * L ^ 2 := by nlinarith

end TrulyConcurrentDebate
