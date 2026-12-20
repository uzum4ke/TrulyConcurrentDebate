module

public import TrulyConcurrentDebate.CircuitSize
public import TrulyConcurrentDebate.Disclosure
public import TrulyConcurrentDebate.ExactPublic
public import TrulyConcurrentDebate.ThreeStage

/-!
# Communication at fixed depth

Theorem 1.1 and Theorem 2.6, and the bounded-error part of Theorem 8.2. The lower bounds rest on the
switching lemma and the local protocols on the strong PCPP of Paradise, both stated as hypotheses.
-/

@[expose] public section

open Asymptotics Filter Real

namespace TrulyConcurrentDebate

variable {N : ℕ}

/-! ### Circuits for the tasks -/

/-- "Parity has a linear-size circuit. Adding the bits in binary and comparing the sum with `t`
takes polynomial size", and "Binary adders and comparators compute all prefix balances in polynomial
size". -/
theorem Task.exists_circuit [NeZero N] (T : Task) :
    ∃ C : Circuit N, C.Decides (T.problem N) ∧ C.size ≤ 2 ^ (12 * Nat.clog 2 N + 6) + 1 := by
  cases T with
  | parity =>
    obtain ⟨C, hC, h⟩ := ((hasDepth_parity (N := N)).mono
      (show _ ≤ 12 * Nat.clog 2 N + 5 by omega)).exists_circuit
    exact ⟨C, fun z => congrFun h z, hC⟩
  | threshold θ =>
    obtain ⟨C, hC, h⟩ := ((hasDepth_threshold (N := N) ⌈θ * N⌉₊).mono
      (show _ ≤ 12 * Nat.clog 2 N + 5 by omega)).exists_circuit
    exact ⟨C, fun z => congrFun h z, hC⟩
  | audit =>
    obtain ⟨C, hC, h⟩ :=
      (hasDepth_overdraft (AuditEncoding.schedule (auditSize N) N)).exists_circuit
    exact ⟨C, fun z => congrFun h z, hC⟩

section Size

variable {S : ℕ}

theorem one_le_logb_succ (hN : 1 ≤ N) : 1 ≤ logb 2 ((N : ℝ) + 1) := by
  rw [le_logb_iff_rpow_le one_lt_two (by positivity), rpow_one]
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

/-- The description length of the circuits is logarithmic in the length of the record. -/
theorem logb_size_le (hN : 1 ≤ N) (hS : S ≤ 2 ^ (12 * Nat.clog 2 N + 6) + 1) :
    logb 2 ((N : ℝ) + S + 2) ≤ 32 * logb 2 (N + 1) := by
  have h₁ := one_le_logb_succ hN
  have h₂ : (Nat.clog 2 N : ℝ) ≤ logb 2 N + 1 := clog_le_logb_add_one hN
  have h₃ : logb 2 (N : ℝ) ≤ logb 2 (N + 1) :=
    logb_le_logb_of_le one_lt_two (by exact_mod_cast hN) (by linarith)
  have h₄ : N ≤ 2 ^ (12 * Nat.clog 2 N + 6) :=
    (Nat.le_pow_clog one_lt_two N).trans (Nat.pow_le_pow_right two_pos (by omega))
  have h₅ : N + S + 2 ≤ 2 ^ (12 * Nat.clog 2 N + 8) := by
    have : 2 ^ 6 ≤ 2 ^ (12 * Nat.clog 2 N + 6) := Nat.pow_le_pow_right two_pos (by omega)
    rw [show 12 * Nat.clog 2 N + 8 = 12 * Nat.clog 2 N + 6 + 2 by ring, pow_add]
    omega
  have h₆ : logb 2 ((N : ℝ) + S + 2) ≤ 12 * Nat.clog 2 N + 8 := by
    rw [logb_le_iff_le_rpow one_lt_two (by positivity)]
    have : (2 : ℝ) ^ ((12 : ℝ) * Nat.clog 2 N + 8) = 2 ^ (12 * Nat.clog 2 N + 8) := by
      exact_mod_cast rpow_natCast 2 (12 * Nat.clog 2 N + 8)
    rw [this]
    exact_mod_cast h₅
  linarith

end Size

/-! ### Upper bounds -/

/-- **Theorem 1.1** and **Theorem 2.6**, two stages. "Two stages of separate exchanges with full
disclosure of each event's own past suffice with `O_ε(log²(N+1))` bits." The order is
`twoStageOrder M`, and `M` and the constant depend on `ε` alone. -/
theorem Task.two_stages (hPCPP : StrongCanonicalPCPP) {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) :
    ∃ (M : ℕ) (K : ℝ), 1 ≤ M ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ T : Task,
      ∃ (R : twoStageOrder M → Type) (_ : ∀ e, Finite (R e)) (_ : ∀ e, Nonempty (R e))
        (J : Judge (Debate.fullDisclosure (twoStageOrder M) R).Transcript N),
          ((Debate.fullDisclosure (twoStageOrder M) R).protocol J.toRandom).Correct
            (T.problem N) ε ∧
          ((Debate.fullDisclosure (twoStageOrder M) R).fixedFields.cost : ℝ) ≤
            K * logb 2 (N + 1) ^ 2 := by
  obtain ⟨M, K, hM, h⟩ := TrulyConcurrentDebate.two_stages hPCPP h₀ h₁
  refine ⟨M, |K| * 33, hM, fun {N} hN T => ?_⟩
  have : NeZero N := ⟨by omega⟩
  obtain ⟨C, hC, hS⟩ := T.exists_circuit (N := N)
  obtain ⟨R, hR, hR', J, hJ, hcost⟩ := h hN _ C hC
  refine ⟨R, hR, hR', J, hJ, hcost.trans ?_⟩
  have h₂ := one_le_logb_succ hN
  have h₃ : logb 2 ((C.size : ℝ) + 2) ≤ 32 * logb 2 (N + 1) :=
    (logb_le_logb_of_le one_lt_two (by positivity)
      (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])).trans (logb_size_le hN hS)
  have h₄ : 0 ≤ logb 2 ((C.size : ℝ) + 2) :=
    logb_nonneg one_lt_two (by linarith [(Nat.cast_nonneg C.size : (0 : ℝ) ≤ C.size)])
  calc K * (logb 2 (N + 1) ^ 2 + logb 2 (C.size + 2))
      ≤ |K| * (logb 2 (N + 1) ^ 2 + logb 2 (C.size + 2)) :=
        mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
    _ ≤ |K| * (logb 2 (N + 1) ^ 2 + 32 * logb 2 (N + 1) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg K)
        nlinarith
    _ = |K| * 33 * logb 2 (N + 1) ^ 2 := by ring

/-- **Theorem 1.1** and **Theorem 2.6**, three stages, upper bound. The order is
`threeStageOrder M`, there is no public draw and the judge is deterministic. -/
theorem Task.three_stages (hPCPP : StrongCanonicalPCPP) {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) :
    ∃ (M : ℕ) (K : ℝ), 1 ≤ M ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ T : Task,
      ∃ (D : Debate (threeStageOrder M)) (J : Judge D.Transcript N),
        (D.protocol J.toRandom).Correct (T.problem N) ε ∧
          (D.fixedFields.cost : ℝ) ≤ K * logb 2 (N + 1) := by
  obtain ⟨M, K, hM, h⟩ := TrulyConcurrentDebate.three_stages hPCPP h₀ h₁
  refine ⟨M, |K| * 32, hM, fun {N} hN T => ?_⟩
  have : NeZero N := ⟨by omega⟩
  obtain ⟨C, hC, hS⟩ := T.exists_circuit (N := N)
  obtain ⟨D, J, hJ, hcost⟩ := h hN _ C hC
  refine ⟨D, J, hJ, hcost.trans ?_⟩
  have h₃ := logb_size_le hN hS
  have h₄ : 0 ≤ logb 2 ((N : ℝ) + C.size + 2) := logb_nonneg one_lt_two
    (by linarith [(Nat.cast_nonneg C.size : (0 : ℝ) ≤ C.size), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  calc K * logb 2 (N + C.size + 2) ≤ |K| * logb 2 (N + C.size + 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self K) h₄
    _ ≤ |K| * (32 * logb 2 (N + 1)) := mul_le_mul_of_nonneg_left h₃ (abs_nonneg K)
    _ = |K| * 32 * logb 2 (N + 1) := by ring

/-! ### The logarithmic lower bound on arbitrary orders -/

section LowerBound

variable {Ω : Type} [Finite Ω] (law : PMF Ω) {O : Ω → LabelledOrder} (D : ∀ ω, Debate (O ω))
  (J : ∀ ω, RandomJudge (D ω).Transcript N) {B : ℕ} {ε : ℝ}

/-- **Proposition 8.1** on the three tasks. "Use Proposition 8.1 for the logarithmic lower bound on
arbitrary orders." For audits the bound is pulled back to majority on `2m − 1 ≥ N/9` bits. -/
theorem Task.le_two_pow_of_initialDraw {T : Task} (hT : T.Interior) (hN : 3 ≤ N)
    (E : ∀ ω, Encoding (D ω).Transcript) (hB : ∀ ω, (E ω).cost ≤ B) (hε : ε ≤ 1 / 2)
    (h : (Protocol.initialDraw law fun ω => (D ω).protocol (J ω)).Directional (T.problem N) ε) :
    (1 - 2 * ε) * (N / 9) ≤ 2 ^ (B + 1) - 1 := by
  have hδ : 0 ≤ 1 - 2 * ε := by linarith
  have hN₀ : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  cases T with
  | parity =>
    have := relevant_le_of_directional law D J E hB _ h
    rw [ncard_relevant_eq relevant_parity] at this
    exact (mul_le_mul_of_nonneg_left (by linarith) hδ).trans this
  | threshold θ =>
    obtain ⟨h₀, h₁⟩ := hT
    have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have := relevant_le_of_directional law D J E hB _ h
    rw [ncard_relevant_eq (relevant_threshold (Nat.ceil_pos.mpr (by positivity))
      (Nat.ceil_le.mpr (by nlinarith)))] at this
    exact (mul_le_mul_of_nonneg_left (by linarith) hδ).trans this
  | audit =>
    have hm := auditSize_pos hN
    have : NeZero (2 * auditSize N - 1) := ⟨by omega⟩
    obtain ⟨σ, hσ⟩ : ∃ σ : Substitution (2 * auditSize N - 1) N,
        σ = AuditEncoding.encoding (auditSize N) N := ⟨_, rfl⟩
    have hpull : (Protocol.initialDraw law fun ω => (D ω).protocol
        ((J ω).pullback σ)).Directional
          (.total (TrulyConcurrentDebate.threshold (auditSize N))) ε := by
      have hp : (fun ω => (D ω).protocol ((J ω).pullback σ)) =
          fun ω => ((D ω).protocol (J ω)).pullback σ.apply :=
        funext fun ω => (D ω).protocol_pullback σ (J ω)
      rw [hp]
      exact h.pullback (hσ ▸ AuditEncoding.encodes hm (three_mul_auditSize_le hN))
    have := relevant_le_of_directional law D _ E hB _ hpull
    rw [ncard_relevant_eq (relevant_threshold hm (by omega))] at this
    have hn : (N : ℝ) ≤ 9 * (2 * auditSize N - 1 : ℕ) := by
      exact_mod_cast (show N ≤ 9 * (2 * auditSize N - 1) by rw [auditSize]; omega)
    exact (mul_le_mul_of_nonneg_left (by linarith) hδ).trans this

end LowerBound

/-! ### Optimal costs on causal orders -/

/-- The optimal cost of deciding `f` at error `ε` in at most `r` stages, with the order and the
queries free, a free initial public draw on which the whole debate may depend, and a judge with a
private random tape. The cost is the largest over the draws. It is `⊤` if no debate works. -/
noncomputable def stagedCost (r : ℕ) (ε : ℝ) (f : Problem N) : ℕ∞ :=
  ⨅ (Ω : Type) (_ : Finite Ω) (law : PMF Ω) (O : Ω → LabelledOrder) (_ : ∀ ω, (O ω).height ≤ r)
    (D : ∀ ω, Debate (O ω)) (J : ∀ ω, RandomJudge (D ω).Transcript N)
    (_ : (Protocol.initialDraw law fun ω => (D ω).protocol (J ω)).Correct f ε)
    (E : ∀ ω, Encoding (D ω).Transcript), ⨆ ω, ((E ω).cost : ℕ∞)

/-- The optimal cost on the order `O` with deterministic judge, no public draw, and free alphabets,
queries and encodings. -/
noncomputable def orderCost (O : LabelledOrder) (ε : ℝ) (f : Problem N) : ℕ∞ :=
  ⨅ (D : Debate O) (J : Judge D.Transcript N) (_ : (D.protocol J.toRandom).Correct f ε)
    (E : Encoding D.Transcript), (E.cost : ℕ∞)

theorem orderCost_le {O : LabelledOrder} {ε : ℝ} {f : Problem N} {D : Debate O}
    {J : Judge D.Transcript N} (hJ : (D.protocol J.toRandom).Correct f ε)
    (E : Encoding D.Transcript) : orderCost O ε f ≤ E.cost :=
  iInf_le_of_le D <| iInf_le_of_le J <| iInf_le_of_le hJ <| iInf_le _ E

/-- A draw with one outcome changes nothing. -/
theorem Protocol.Correct.initialDraw_unit {P : Protocol N} {f : Problem N} {ε : ℝ}
    (h : P.Correct f ε) : (Protocol.initialDraw (PMF.pure ()) fun _ => P).Correct f ε := by
  intro z i
  obtain ⟨μ, hμ⟩ := h z i
  refine ⟨_, hμ.map (P' := Protocol.initialDraw (PMF.pure ()) fun _ => P) (fun p _ => p)
    fun q => ⟨q (), fun p => ?_⟩⟩
  refine (PMF.pure_bind _ _).trans (congrArg (P.verdict z) ?_)
  cases i <;> funext i' <;> cases i' <;> rfl

/-- Draws, random judges and other orders can only lower the optimal cost. -/
theorem stagedCost_le_orderCost {O : LabelledOrder} {r : ℕ} (hr : O.height ≤ r) {ε : ℝ}
    {f : Problem N} : stagedCost r ε f ≤ orderCost O ε f := by
  refine le_iInf fun D => le_iInf fun J => le_iInf fun hJ => le_iInf fun E => ?_
  unfold stagedCost
  refine iInf_le_of_le Unit <| iInf_le_of_le (inferInstance : Finite Unit) <|
    iInf_le_of_le (PMF.pure ()) <| iInf_le_of_le (fun _ : Unit => O) <|
      iInf_le_of_le (fun _ => hr) <| iInf_le_of_le (fun _ : Unit => D) <|
        iInf_le_of_le (fun _ : Unit => J.toRandom) <| iInf_le_of_le hJ.initialDraw_unit <|
          iInf_le_of_le (fun _ : Unit => E) ?_
  exact iSup_le fun _ => le_rfl

/-- A bound that every admissible debate satisfies passes to the optimum. -/
theorem le_two_pow_stagedCost {r : ℕ} {ε X : ℝ} {f : Problem N}
    (h : ∀ (Ω : Type) [Finite Ω] (law : PMF Ω) (O : Ω → LabelledOrder) (D : ∀ ω, Debate (O ω))
      (J : ∀ ω, RandomJudge (D ω).Transcript N) (E : ∀ ω, Encoding (D ω).Transcript) (B : ℕ),
        (∀ ω, (E ω).cost ≤ B) →
          (Protocol.initialDraw law fun ω => (D ω).protocol (J ω)).Correct f ε →
            X ≤ 2 ^ (B + 1) - 1)
    (hfin : stagedCost r ε f ≠ ⊤) : X ≤ 2 ^ ((stagedCost r ε f).toNat + 1) - 1 := by
  by_contra hlt
  set B := (stagedCost r ε f).toNat with hBdef
  have hB : stagedCost r ε f = B := (ENat.natCast_toNat hfin).symm
  have : ((B + 1 : ℕ) : ℕ∞) ≤ stagedCost r ε f := by
    refine le_iInf fun Ω => le_iInf fun _ => le_iInf fun law => le_iInf fun O => le_iInf fun _ =>
      le_iInf fun D => le_iInf fun J => le_iInf fun hJ => le_iInf fun E => ?_
    by_contra hlt'
    have hle : ⨆ ω, ((E ω).cost : ℕ∞) ≤ B := by
      refine ENat.lt_add_one_iff (ENat.natCast_ne_top B) |>.mp ?_
      exact_mod_cast not_le.mp hlt'
    exact hlt (h Ω law O D J E B
      (fun ω => Nat.cast_le.mp ((le_iSup (fun ω => ((E ω).cost : ℕ∞)) ω).trans hle)) hJ)
  rw [hB, Nat.cast_le] at this
  omega

/-- The address count bounds the optimum from below. -/
theorem Task.le_two_pow_stagedCost {T : Task} (hT : T.Interior) (hN : 3 ≤ N) {r : ℕ} {ε : ℝ}
    (hε : ε < 1 / 2) (hfin : stagedCost r ε (T.problem N) ≠ ⊤) :
    (1 - 2 * ε) * (N / 9) ≤ 2 ^ ((stagedCost r ε (T.problem N)).toNat + 1) - 1 :=
  TrulyConcurrentDebate.le_two_pow_stagedCost (fun _ _ law _ D J E _ hB hJ =>
    T.le_two_pow_of_initialDraw law D J hT hN E hB hε.le hJ.directional) hfin

/-- Logarithmic bounds on both sides give `Θ(log(N+1))`. -/
theorem isTheta_logb_succ {u : ℕ → ℕ} {ε K : ℝ} (hε : ε < 1 / 2)
    (hu : ∀ N : ℕ, 3 ≤ N → (u N : ℝ) ≤ K * logb 2 (N + 1))
    (hl : ∀ N : ℕ, 3 ≤ N → (1 - 2 * ε) * (N / 9) ≤ 2 ^ (u N + 1) - 1) :
    (fun N => (u N : ℝ)) =Θ[atTop] fun N : ℕ => logb 2 ((N : ℝ) + 1) := by
  have hlog : Tendsto (fun N : ℕ => logb 2 ((N : ℝ) + 1)) atTop atTop :=
    (tendsto_logb_atTop one_lt_two).comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  constructor
  · refine IsBigO.of_bound K ?_
    filter_upwards [eventually_ge_atTop 3] with N hN
    rw [norm_of_nonneg (Nat.cast_nonneg _),
      norm_of_nonneg (zero_le_one.trans (one_le_logb_succ (by omega)))]
    exact hu N hN
  · have hδ : 0 < (1 - 2 * ε) / 9 := by linarith
    refine IsBigO.of_bound 2 ?_
    filter_upwards [hlog.eventually_ge_atTop (2 * (2 - logb 2 ((1 - 2 * ε) / 9))),
      eventually_ge_atTop 3] with N h hN
    have hN₀ : (3 : ℝ) ≤ N := by exact_mod_cast hN
    have hlb : (1 - 2 * ε) / 9 * ((N + 1) / 2) ≤ 2 ^ ((u N : ℝ) + 1) := by
      have : (2 : ℝ) ^ ((u N : ℝ) + 1) = 2 ^ (u N + 1) := by
        exact_mod_cast rpow_natCast 2 (u N + 1)
      rw [this]
      nlinarith [hl N hN]
    have := logb_le_logb_of_le one_lt_two (by positivity) hlb
    rw [logb_mul hδ.ne' (by positivity), logb_div (by positivity) two_ne_zero,
      logb_self_eq_one one_lt_two, logb_rpow two_pos (by norm_num)] at this
    rw [norm_of_nonneg (zero_le_one.trans (one_le_logb_succ (by omega))),
      norm_of_nonneg (Nat.cast_nonneg _)]
    linarith

/-- **Theorem 1.1** and **Theorem 2.6**, three stages. "With three stages and prescribed functions
of the past as queries, the optimum is `Θ_ε(log(N+1))`, even allowing a free initial public draw and
private terminal randomness." It holds for the optimum over all debates of height at most three with
these resources, and for the optimum without them on the one order `threeStageOrder M`. -/
theorem Task.three_stage_optimum (hPCPP : StrongCanonicalPCPP) {ε : ℝ} (h₀ : 0 < ε)
    (h₁ : ε < 1 / 2) : ∃ M : ℕ, 1 ≤ M ∧ (threeStageOrder M).height = 3 ∧
      ∀ T : Task, T.Interior →
        ((fun N : ℕ => ((stagedCost 3 ε (T.problem N)).toNat : ℝ)) =Θ[atTop]
          fun N : ℕ => logb 2 ((N : ℝ) + 1)) ∧
        ((fun N : ℕ => ((orderCost (threeStageOrder M) ε (T.problem N)).toNat : ℝ)) =Θ[atTop]
          fun N : ℕ => logb 2 ((N : ℝ) + 1)) := by
  obtain ⟨M, K, hM, h⟩ := Task.three_stages hPCPP h₀ h₁
  refine ⟨M, hM, height_threeStageOrder hM, fun T hT => ?_⟩
  have hle (N : ℕ) : stagedCost 3 ε (T.problem N) ≤ orderCost (threeStageOrder M) ε (T.problem N) :=
    stagedCost_le_orderCost (height_threeStageOrder hM).le
  have hcost (N : ℕ) (hN : 3 ≤ N) : ∃ B : ℕ, (B : ℝ) ≤ K * logb 2 (N + 1) ∧
      orderCost (threeStageOrder M) ε (T.problem N) ≤ B := by
    obtain ⟨D, J, hJ, hB⟩ := h (by omega : 1 ≤ N) T
    exact ⟨_, hB, orderCost_le hJ _⟩
  have hfin (N : ℕ) (hN : 3 ≤ N) : orderCost (threeStageOrder M) ε (T.problem N) ≠ ⊤ := by
    obtain ⟨B, -, hB⟩ := hcost N hN
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top B) hB
  have hlow (N : ℕ) (hN : 3 ≤ N) := T.le_two_pow_stagedCost hT hN (r := 3) h₁
    (ne_top_of_le_ne_top (hfin N hN) (hle N))
  have hmono (N : ℕ) (hN : 3 ≤ N) : (stagedCost 3 ε (T.problem N)).toNat ≤
      (orderCost (threeStageOrder M) ε (T.problem N)).toNat :=
    ENat.toNat_le_toNat (hle N) (hfin N hN)
  have hup (N : ℕ) (hN : 3 ≤ N) :
      ((orderCost (threeStageOrder M) ε (T.problem N)).toNat : ℝ) ≤ K * logb 2 (N + 1) := by
    obtain ⟨B, hBK, hB⟩ := hcost N hN
    exact (Nat.cast_le.mpr (ENat.toNat_le_of_le_natCast hB)).trans hBK
  constructor
  · exact isTheta_logb_succ h₁
      (fun N hN => (Nat.cast_le.mpr (hmono N hN)).trans (hup N hN)) hlow
  · refine isTheta_logb_succ h₁ hup fun N hN => (hlow N hN).trans ?_
    exact sub_le_sub_right (pow_le_pow_right₀ one_le_two (Nat.succ_le_succ (hmono N hN))) 1

/-! ### The main theorems -/

/-- The conclusion of **Theorem 1.1** for one task and one error level. The fields of the judge and
of the debates carry "at most one trusted read", public lotteries and private terminal
randomness. -/
structure Task.Separated (T : Task) (ε : ℝ) : Prop where
  /-- "For every fixed integer `r ≥ 1`, public simultaneous debate in at most `r` rounds requires
  `Ω(N^{1/a_r})` bits, even with public lotteries and a privately randomised terminal judge." -/
  public_rounds : ∀ r : ℕ, 1 ≤ r → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (D : PublicDebate r)
    (J : RandomJudge D.Path N) (E : D.PaidBits), (D.protocol J).Directional (T.problem N) ε →
      c * (N : ℝ) ^ (1 / roundExponent r : ℝ) ≤ E.cost
  /-- "Two stages of separate exchanges with full disclosure of each event's own past suffice with
  `O_ε(log²(N+1))` bits." -/
  two_stages : ∃ (M : ℕ) (K : ℝ), (twoStageOrder M).height = 2 ∧ ∀ N : ℕ, 1 ≤ N →
    ∃ (R : twoStageOrder M → Type) (_ : ∀ e, Finite (R e)) (_ : ∀ e, Nonempty (R e))
      (J : Judge (Debate.fullDisclosure (twoStageOrder M) R).Transcript N),
        ((Debate.fullDisclosure (twoStageOrder M) R).protocol J.toRandom).Correct
          (T.problem N) ε ∧
        ((Debate.fullDisclosure (twoStageOrder M) R).fixedFields.cost : ℝ) ≤
          K * logb 2 (N + 1) ^ 2
  /-- "With three stages and prescribed functions of the past as queries, the optimum is
  `Θ_ε(log(N+1))`, even allowing a free initial public draw and private terminal randomness." -/
  three_stages : (fun N : ℕ => ((stagedCost 3 ε (T.problem N)).toNat : ℝ)) =Θ[atTop]
    fun N : ℕ => logb 2 ((N : ℝ) + 1)
  /-- The upper bound for three stages needs neither resource. One order serves every `N`. -/
  three_stage_order : ∃ M : ℕ, (threeStageOrder M).height = 3 ∧
    (fun N : ℕ => ((orderCost (threeStageOrder M) ε (T.problem N)).toNat : ℝ)) =Θ[atTop]
      fun N : ℕ => logb 2 ((N : ℝ) + 1)

theorem Task.separated (hs : SwitchingLemma 16) (hPCPP : StrongCanonicalPCPP) {T : Task}
    (hT : T.Interior) {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) : T.Separated ε where
  public_rounds r hr := T.rpow_le_cost hs hT hr h₀.le h₁
  two_stages := by
    obtain ⟨M, K, hM, h⟩ := Task.two_stages hPCPP h₀ h₁
    exact ⟨M, K, height_twoStageOrder hM, fun N hN => h hN T⟩
  three_stages := by
    obtain ⟨M, -, -, h⟩ := Task.three_stage_optimum hPCPP h₀ h₁
    exact (h T hT).1
  three_stage_order := by
    obtain ⟨M, -, hM, h⟩ := Task.three_stage_optimum hPCPP h₀ h₁
    exact ⟨M, hM, (h T hT).2⟩

/-- "The bounds for one, two and three rounds are respectively `Ω(√N)`, `Ω(N^{1/5})` and
`Ω(N^{1/9})`." -/
theorem roundExponent_one_two_three :
    roundExponent 1 = 2 ∧ roundExponent 2 = 5 ∧ roundExponent 3 = 9 := ⟨rfl, rfl, rfl⟩

/-- **Theorem 1.1** (communication at fixed depth). "Fix `0 < ε < 1/2`. Let the task on
`z ∈ {0,1}^N` be parity or the threshold `1{|z| ≥ ⌈θN⌉}`, where `|z|` is Hamming weight and
`0 < θ < 1` is fixed." Then public rounds need a power of `N` and separate exchanges a power of
`log N`, as spelt out in `Task.Separated`. -/
theorem communication_at_fixed_depth (hs : SwitchingLemma 16) (hPCPP : StrongCanonicalPCPP)
    {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) :
    Task.parity.Separated ε ∧ ∀ θ : ℝ, 0 < θ → θ < 1 → (Task.threshold θ).Separated ε :=
  ⟨Task.separated (T := .parity) hs hPCPP trivial h₀ h₁,
    fun _ hθ₀ hθ₁ => Task.separated (T := .threshold _) hs hPCPP ⟨hθ₀, hθ₁⟩ h₀ h₁⟩

/-- **Theorem 2.6** (exceeding delegated authority). "There is a family of schedules with the
following bounds even when the final balance is zero and the total number of purchases is fixed."
The family is `AuditEncoding.schedule`, and the promise of `auditTask` fixes both quantities. -/
theorem exceeding_delegated_authority (hs : SwitchingLemma 16) (hPCPP : StrongCanonicalPCPP)
    {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) : Task.audit.Separated ε :=
  Task.separated (T := .audit) hs hPCPP trivial h₀ h₁

end TrulyConcurrentDebate
