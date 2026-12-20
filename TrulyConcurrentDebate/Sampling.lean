module

public import TrulyConcurrentDebate.Hoeffding
public import TrulyConcurrentDebate.OneRound
public import TrulyConcurrentDebate.Separation

/-!
# Sampling with a threshold gap

Appendix D. Proposition D.1 is the two-round public debate that samples the record, and Corollary
D.2 is the optimal communication when a public draw supplies the sample.
-/

@[expose] public section

open Real

namespace TrulyConcurrentDebate

variable {N : ℕ}

/-! ### The sample -/

namespace Sampling

/-- The least number of ones for which the sample mean is at least `(a+b)/(2N)`. -/
noncomputable def cutoff (N k a b : ℕ) : ℕ := ⌈(k * (a + b) : ℝ) / (2 * N)⌉₊

/-- The sample size `⌈2(N/g)² ln(1/ε)⌉` with `g = b − a`. -/
noncomputable def size (N a b : ℕ) (ε : ℝ) : ℕ :=
  ⌈2 * ((N : ℝ) / (b - a : ℕ)) ^ 2 * log (1 / ε)⌉₊

theorem expect_bit_uniform [NeZero N] (z : Word N) :
    expect (uniform (Fin N)) (fun j => bit (z j)) = weight z / N := by
  rw [expect_uniform, Fintype.card_fin, cast_weight]

/-- "On either promised region Hoeffding bounds the error by `exp(−kg²/(2N²))`." -/
theorem Pr_sample_le [NeZero N] {a b : ℕ} (hab : a < b) (k : ℕ)
    (z : (gapThreshold N a b).promise) :
    Pr (uniform (Fin k → Fin N))
      {s | threshold (cutoff N k a b) (z.val ∘ s) ≠ (gapThreshold N a b).decision z} ≤
        exp (-(k * ((b - a : ℕ) : ℝ) ^ 2 / (2 * N ^ 2))) := by
  classical
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hg : ((b - a : ℕ) : ℝ) = b - a := Nat.cast_sub hab.le
  have h₀ (j : Fin N) : 0 ≤ bit (z.val j) := by cases z.val j <;> simp
  have h₁ (j : Fin N) : bit (z.val j) ≤ 1 := by cases z.val j <;> simp
  have ht : (0 : ℝ) ≤ (b - a : ℕ) / (2 * N) := by positivity
  have hcut (s : Fin k → Fin N) : threshold (cutoff N k a b) (z.val ∘ s) = true ↔
      (k * (a + b) : ℝ) / (2 * N) ≤ ∑ i, bit (z.val (s i)) := by
    rw [threshold, decide_eq_true_iff, cutoff, Nat.ceil_le, cast_weight]
    rfl
  have hexp : exp (-(2 * k * (((b - a : ℕ) : ℝ) / (2 * N)) ^ 2)) =
      exp (-(k * ((b - a : ℕ) : ℝ) ^ 2 / (2 * N ^ 2))) := by
    congr 2
    field_simp
  rw [← hexp, uniform_pi]
  obtain ⟨z, hz⟩ := z
  by_cases hb : b ≤ weight z
  · have hf : (gapThreshold N a b).decision ⟨z, hz⟩ = true := decide_eq_true hb
    refine (Pr_mono _ fun s hs => ?_).trans (Pr_sum_le_le (uniform (Fin N)) h₀ h₁ k ht)
    rw [Set.mem_ofPred_eq, hf, Ne, hcut, not_le] at hs
    rw [Set.mem_ofPred_eq, expect_bit_uniform]
    refine hs.le.trans ?_
    have hb' : (b : ℝ) ≤ weight z := by exact_mod_cast hb
    rw [hg, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)
    rw [le_sub_iff_add_le, ← add_div, div_le_div_iff₀ (by positivity) hN]
    nlinarith
  · have ha : weight z ≤ a := hz.resolve_right hb
    have hf : (gapThreshold N a b).decision ⟨z, hz⟩ = false := decide_eq_false hb
    refine (Pr_mono _ fun s hs => ?_).trans (Pr_le_sum_le (uniform (Fin N)) h₀ h₁ k ht)
    rw [Set.mem_ofPred_eq, hf, Ne, Bool.not_eq_false, hcut] at hs
    rw [Set.mem_ofPred_eq, expect_bit_uniform]
    refine le_trans ?_ hs
    have ha' : (weight z : ℝ) ≤ a := by exact_mod_cast ha
    rw [hg, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)
    rw [← le_sub_iff_add_le, ← sub_div, div_le_div_iff₀ hN (by positivity)]
    nlinarith

/-- The size of the sample makes the error at most `ε`. -/
theorem exp_size_le {a b : ℕ} (hN : 1 ≤ N) (hab : a < b) {ε : ℝ} (h₀ : 0 < ε) :
    exp (-(size N a b ε * ((b - a : ℕ) : ℝ) ^ 2 / (2 * N ^ 2))) ≤ ε := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hg : (0 : ℝ) < (b - a : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hab
  rw [← le_log_iff_exp_le h₀, neg_le, ← log_inv, ← one_div, le_div_iff₀ (by positivity)]
  have := Nat.le_ceil (2 * ((N : ℝ) / (b - a : ℕ)) ^ 2 * log (1 / ε))
  calc log (1 / ε) * (2 * N ^ 2) =
        2 * ((N : ℝ) / (b - a : ℕ)) ^ 2 * log (1 / ε) * ((b - a : ℕ) : ℝ) ^ 2 := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)

theorem size_pos {a b : ℕ} (hN : 1 ≤ N) (hab : a < b) {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1) :
    0 < size N a b ε := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hg : (0 : ℝ) < (b - a : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hab
  have hlog : 0 < log (1 / ε) := log_pos (one_lt_one_div h₀ h₁)
  exact Nat.ceil_pos.mpr (by positivity)

/-! ### Proposition D.1 -/

section Debate

variable [NeZero N] {k : ℕ}

variable (N k) in
/-- The debate of Proposition D.1. "Each advocate sends `k` residues modulo `N`." Then "In round two
both report the sampled bits." -/
def debate : PublicDebate 2 :=
  .round (Fin k → Fin N) (Fin k → Fin N) fun _ _ => .round (Word k) (Word k) fun _ _ => .stop

variable [NeZero k]

/-- "Add the two vectors componentwise to obtain the sample addresses." On disagreement
"authenticate the first disputed entry and keep the whole vector of whoever predicted it correctly".
The answer is the threshold test on the vector kept. -/
noncomputable def judge (a b : ℕ) : Judge (debate N k).Path N where
  address h := (h.1 + h.2.1) (OneRound.firstDifference h.2.2.1 h.2.2.2.1)
  rule h v := threshold (cutoff N k a b)
    (if v = h.2.2.1 (OneRound.firstDifference h.2.2.1 h.2.2.2.1) then h.2.2.1 else h.2.2.2.1)

/-- The plan that sends the vector `u` and then the true bits at the sampled addresses. -/
def honest (z : Word N) : (i : Advocate) → (Fin k → Fin N) → (debate N k).Plan i
  | .pos, u => (u, fun u₁ u₂ => (z ∘ (u₁ + u₂), fun _ _ => ()))
  | .neg, u => (u, fun u₁ u₂ => (z ∘ (u₁ + u₂), fun _ _ => ()))

/-- The address vector of the opponent. -/
def vector : (i : Advocate) → (debate N k).Plan i.opp → (Fin k → Fin N)
  | .pos, q => q.1
  | .neg, q => q.1

/-- The path with the given address vectors and reports. -/
def path (u₁ u₂ : Fin k → Fin N) (x y : Word k) : (debate N k).Path :=
  (⟨u₁, u₂, x, y, ()⟩ : Σ (_ : Fin k → Fin N) (_ : Fin k → Fin N) (_ : Word k) (_ : Word k), Unit)

/-- "Whenever one vector is truthful this recovers the true sample, even if the other depends on the
first round." -/
theorem verdict_honest (a b : ℕ) (z : Word N) (i : Advocate) (u : Fin k → Fin N)
    (q : (debate N k).Plan i.opp) :
    ((debate N k).protocol (judge a b).toRandom).verdict z (Advocate.pair i (honest z i u) q) =
      PMF.pure (threshold (cutoff N k a b) (z ∘ (u + vector i q))) := by
  have key (u₁ u₂ : Fin k → Fin N) (x y : Word k) (h : x = z ∘ (u₁ + u₂) ∨ y = z ∘ (u₁ + u₂)) :
      (judge (k := k) a b).verdict z (path u₁ u₂ x y) =
        threshold (cutoff N k a b) (z ∘ (u₁ + u₂)) := by
    refine congrArg (threshold _) ?_
    change (if z ((u₁ + u₂) (OneRound.firstDifference x y)) = x (OneRound.firstDifference x y)
      then x else y) = _
    rcases h with rfl | rfl
    · exact ite_eq_left rfl
    · by_cases hx : x = z ∘ (u₁ + u₂)
      · subst hx
        exact ite_eq_left rfl
      · exact ite_eq_right (OneRound.firstDifference_spec hx).symm
  have hplay (p : ∀ i, (debate N k).Plan i) : (debate N k).play p = PMF.pure
      (path (p .pos).1 (p .neg).1 ((p .pos).2 (p .pos).1 (p .neg).1).1
        ((p .neg).2 (p .pos).1 (p .neg).1).1) := by
    simp only [debate, PublicDebate.play, PMF.pure_map]
    rfl
  refine (congrArg (fun μ => μ.bind ((judge a b).toRandom.verdict z)) (hplay _)).trans ?_
  refine (PMF.pure_bind _ _).trans ((Judge.verdict_toRandom _ _ _).trans (congrArg PMF.pure ?_))
  cases i with
  | pos => exact key u q.1 _ _ (.inl rfl)
  | neg => exact (key q.1 u _ _ (.inr rfl)).trans (by rw [add_comm]; rfl)

theorem securesWith {a b : ℕ} (hab : a < b) (z : (gapThreshold N a b).promise) (i : Advocate) :
    ((debate N k).protocol (judge a b).toRandom).SecuresWith z i ((gapThreshold N a b).decision z)
      (exp (-(k * ((b - a : ℕ) : ℝ) ^ 2 / (2 * N ^ 2))))
      ((uniform (Fin k → Fin N)).map (honest z.val i)) := by
  classical
  refine (Protocol.securesWith_iff_pure _).mpr fun q => ?_
  refine le_trans (le_of_eq ?_) (Pr_sample_le hab k z)
  refine (Protocol.Pr_outcome _ _ _ _ _ _).trans ((expect_map _ _ _).trans ?_)
  rw [Pr_eq_expect]
  refine Eq.trans ?_ (expect_uniform_equiv (Equiv.addRight (vector i q)) _)
  refine congrArg (expect _) (funext fun u => (expect_pure q _).trans ?_)
  refine (congrArg (Pr · {v | v ≠ (gapThreshold N a b).decision z})
    (verdict_honest a b z.val i _ q)).trans ?_
  rw [Pr_pure]
  exact if_congr Iff.rfl rfl rfl

omit [NeZero k] in
theorem cost_le : (debate N k).fixedFields.cost ≤ 2 * k * (Nat.clog 2 N + 1) := by
  have hbits : fieldWidth (Word k) = k := by
    rw [fieldWidth, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.clog_pow 2 _ one_lt_two]
  have haddr : fieldWidth (Fin k → Fin N) ≤ k * Nat.clog 2 N := by
    refine fieldWidth_le_of_card_le ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, mul_comm,
      pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two N) k
  refine maxLength_le fun m => ?_
  simp only [debate, PublicDebate.fixedFields, PublicDebate.fieldBits, List.length_append,
    length_field, hbits, List.length_nil]
  linarith

end Debate

end Sampling

/-- **Proposition D.1** (two public rounds suffice for a wide margin). "For `F_{a,b}` and
`0 < ε < 1/2`, put `k = ⌈2(N/g)² ln(1/ε)⌉`. There is a two-round public debate satisfying (2.2) with
a deterministic judge, at most one read and `2k(⌈log N⌉ + 1)` bits." -/
theorem two_round_sampling [NeZero N] {a b : ℕ} (hab : a < b) {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1) :
    ∃ (D : PublicDebate 2) (J : Judge D.Path N), D.IsBasic ∧
      (D.protocol J.toRandom).Correct (gapThreshold N a b) ε ∧
      ∃ E : D.PaidBits, E.cost ≤ 2 * Sampling.size N a b ε * (Nat.clog 2 N + 1) := by
  have : NeZero (Sampling.size N a b ε) := ⟨(Sampling.size_pos NeZero.one_le hab h₀ h₁).ne'⟩
  refine ⟨Sampling.debate N (Sampling.size N a b ε), Sampling.judge a b, ?_, fun z i => ?_, _,
    Sampling.cost_le⟩
  · simp only [Sampling.debate, PublicDebate.IsBasic, implies_true]
  · exact ⟨_, fun ν => (Sampling.securesWith hab z i ν).trans
      (Sampling.exp_size_le NeZero.one_le hab h₀)⟩

/-- **Proposition D.1** as a bound on `B^Pub_{2,ε}(F_{a,b})`. -/
theorem publicCost_two_le [NeZero N] {a b : ℕ} (hab : a < b) {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1) :
    PublicDebate.publicCost 2 ε (gapThreshold N a b) ≤
      (2 * Sampling.size N a b ε * (Nat.clog 2 N + 1) : ℕ) := by
  obtain ⟨D, J, hD, hJ, E, hE⟩ := two_round_sampling (N := N) hab h₀ h₁
  exact (PublicDebate.publicCost_le hD hJ E).trans (Nat.cast_le.mpr hE)

/-! ### A public sample -/

/-- Guarantees on every outcome of a free public draw combine. If the answer secured at an outcome
is wrong with probability at most `δ'` over the draw, the errors add. "This guarantee holds for
every list even against an opponent who sees the list before choosing a policy." -/
theorem Protocol.secures_initialDraw {Ω : Type} [Finite Ω] (law : PMF Ω) {P : Ω → Protocol N}
    {z : Word N} {i : Advocate} {b : Bool} {δ δ' : ℝ} (answer : Ω → Bool)
    (h : ∀ ω, (P ω).Secures z i (answer ω) δ) (hlaw : Pr law {ω | answer ω ≠ b} ≤ δ') :
    (Protocol.initialDraw law P).Secures z i b (δ + δ') := by
  classical
  have := Fintype.ofFinite Ω
  choose μ hμ using h
  have hδ (ω : Ω) : 0 ≤ δ :=
    (Pr_nonneg _ _).trans (hμ ω (PMF.pure (Classical.arbitrary _)))
  refine ⟨independent μ, (Protocol.securesWith_iff_pure _).mpr fun q => ?_⟩
  refine (Protocol.Pr_outcome _ _ _ _ _ _).trans_le ?_
  have hverdict (p : ∀ ω, (P ω).Plan i) :
      Pr ((Protocol.initialDraw law P).verdict z (Advocate.pair i p q)) {v | v ≠ b} =
        expect law fun ω => Pr ((P ω).verdict z (Advocate.pair i (p ω) (q ω))) {v | v ≠ b} := by
    refine (Pr_bind _ _ _).trans (congrArg (expect law) (funext fun ω => ?_))
    congr 2
    cases i <;> funext i' <;> cases i' <;> rfl
  refine (congrArg (expect (independent μ))
    (funext fun p => (expect_pure q _).trans (hverdict p))).trans_le ?_
  rw [expect_comm]
  have hone (ω : Ω) (q : (P ω).Plan i.opp) : expect (independent μ) (fun p =>
      Pr ((P ω).verdict z (Advocate.pair i (p ω) q)) {v | v ≠ b}) ≤
        δ + if ω ∈ {ω | answer ω ≠ b} then 1 else 0 := by
    rw [expect_independent_eval μ ω fun p =>
      Pr ((P ω).verdict z (Advocate.pair i p q)) {v | v ≠ b}]
    by_cases hω : answer ω = b
    · rw [ite_eq_right (show ω ∉ {ω | answer ω ≠ b} from not_not.mpr hω), add_zero]
      have := hμ ω (PMF.pure q)
      rw [Protocol.Pr_outcome, hω] at this
      simpa only [expect_pure] using this
    · rw [ite_eq_left (show ω ∈ {ω | answer ω ≠ b} from hω)]
      exact (expect_le _ fun _ => Pr_le_one _ _).trans (le_add_of_nonneg_left (hδ ω))
  refine (expect_mono law fun ω => hone ω (q ω)).trans ?_
  rw [expect_add, expect_const, ← Pr_eq_expect]
  linarith

/-- The word of sampled bits, as a substitution. -/
def Sampling.read {k : ℕ} (s : Fin k → Fin N) : Substitution N k := fun j => .bit (s j) false

theorem Sampling.apply_read {k : ℕ} (s : Fin k → Fin N) (z : Word N) :
    (Sampling.read s).apply z = z ∘ s := funext fun _ => Bool.xor_false _

/-- The optimal cost `B*` "over all orders and local queries with an initial public draw and at most
one trusted read". The judge may also be random. -/
noncomputable def freeCost (ε : ℝ) (f : Problem N) : ℕ∞ := ⨅ r, stagedCost r ε f

theorem freeCost_le {r : ℕ} {ε : ℝ} {f : Problem N} : freeCost ε f ≤ stagedCost r ε f :=
  iInf_le _ r

/-- "Use (8.1) and `B* + 1 ≥ 1` for the lower bound." -/
theorem logb_le_freeCost {a b : ℕ} (hab : a < b) (hb : b ≤ N) {ε : ℝ} (h₀ : 0 ≤ ε)
    (h₁ : ε ≤ 1 / 2) (hfin : freeCost ε (gapThreshold N a b) ≠ ⊤) :
    (1 - 2 * ε) * logb 2 (1 + N / (b - a : ℕ)) ≤
      (freeCost ε (gapThreshold N a b)).toNat + 1 := by
  obtain ⟨r, hr⟩ := ciInf_mem fun r => stagedCost r ε (gapThreshold N a b)
  have hr' : stagedCost r ε (gapThreshold N a b) = freeCost ε (gapThreshold N a b) := hr
  have hbound := le_two_pow_stagedCost (X := (1 - 2 * ε) * N / (b - a : ℕ))
    (fun _ _ law _ D J E _ hB hJ => gapThreshold_le_of_directional law D J E hB hab hb
      hJ.directional) (hr' ▸ hfin)
  rw [hr'] at hbound
  set B := (freeCost ε (gapThreshold N a b)).toNat
  have hx : (0 : ℝ) ≤ N / (b - a : ℕ) := by positivity
  have hpow : (1 + (N : ℝ) / (b - a : ℕ)) ^ (1 - 2 * ε) ≤ 2 ^ ((B : ℝ) + 1) := by
    refine (rpow_one_add_le_one_add_mul_self (by linarith) (by linarith) (by linarith)).trans ?_
    rw [show (2 : ℝ) ^ ((B : ℝ) + 1) = 2 ^ (B + 1) by exact_mod_cast rpow_natCast 2 (B + 1)]
    rw [mul_div_assoc] at hbound
    linarith
  have := logb_le_logb_of_le one_lt_two (by positivity) hpow
  rwa [logb_rpow_eq_mul_logb_of_pos (by positivity), logb_rpow two_pos (by norm_num)] at this

/-- **Corollary D.2**, the upper bound, with an explicit debate. "Three stages suffice for the upper
bound." -/
theorem stagedCost_three_le (hPCPP : StrongCanonicalPCPP) {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N a b : ℕ, a < b → b ≤ N → ∃ B : ℕ,
      stagedCost 3 ε (gapThreshold N a b) ≤ B ∧
        (B : ℝ) ≤ K * logb 2 (Sampling.size N a b (ε / 2) + 1) := by
  obtain ⟨M, K, hM, h⟩ := three_stages hPCPP (half_pos h₀) (by linarith : ε / 2 < 1 / 2)
  refine ⟨|K| * 32, by positivity, fun N a b hab hb => ?_⟩
  have : NeZero N := ⟨by omega⟩
  have hk := Sampling.size_pos (N := N) NeZero.one_le hab (half_pos h₀) (by linarith)
  set k := Sampling.size N a b (ε / 2) with hkdef
  have : NeZero k := ⟨hk.ne'⟩
  obtain ⟨C, hS, hC⟩ := ((hasDepth_threshold (N := k) (Sampling.cutoff N k a b)).mono
    (show _ ≤ 12 * Nat.clog 2 k + 5 by omega)).exists_circuit
  obtain ⟨D, J, hJ, hcost⟩ := h hk (.total (threshold (Sampling.cutoff N k a b))) C
    fun z => congrFun hC z
  refine ⟨D.fixedFields.cost, ?_, ?_⟩
  · have hcorrect : (Protocol.initialDraw (uniform (Fin k → Fin N)) fun s =>
        D.protocol (J.toRandom.pullback (Sampling.read s))).Correct (gapThreshold N a b) ε := by
      intro z i
      rw [show ε = ε / 2 + ε / 2 by ring]
      refine Protocol.secures_initialDraw _
        (fun s => threshold (Sampling.cutoff N k a b) (z.val ∘ s)) (fun s => ?_)
        ((Sampling.Pr_sample_le hab k z).trans
          (Sampling.exp_size_le NeZero.one_le hab (half_pos h₀)))
      rw [D.protocol_pullback]
      have := hJ ⟨z.val ∘ s, trivial⟩ i
      rw [← Sampling.apply_read s z.val] at this ⊢
      exact this
    unfold stagedCost
    refine iInf_le_of_le (Fin k → Fin N) <| iInf_le_of_le inferInstance <|
      iInf_le_of_le (uniform (Fin k → Fin N)) <|
        iInf_le_of_le (fun _ : Fin k → Fin N => threeStageOrder M) <|
          iInf_le_of_le (fun _ => (height_threeStageOrder hM).le) <| iInf_le_of_le (fun _ => D) <|
            iInf_le_of_le (fun s => J.toRandom.pullback (Sampling.read s)) <|
              iInf_le_of_le hcorrect <| iInf_le_of_le (fun _ => D.fixedFields) ?_
    exact iSup_le fun _ => le_rfl
  · refine hcost.trans ?_
    have h₃ := logb_size_le hk hS
    have h₄ : 0 ≤ logb 2 ((k : ℝ) + C.size + 2) := logb_nonneg one_lt_two
      (by linarith [(Nat.cast_nonneg C.size : (0 : ℝ) ≤ C.size), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    calc K * logb 2 (k + C.size + 2) ≤ |K| * logb 2 (k + C.size + 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self K) h₄
      _ ≤ |K| * (32 * logb 2 (k + 1)) := mul_le_mul_of_nonneg_left h₃ (abs_nonneg K)
      _ = |K| * 32 * logb 2 (k + 1) := by ring

/-- "The cost is `O_ε(log(k+1)) = O_ε(log(1+N/g))` bits." -/
theorem logb_size_sample_le {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ N a b : ℕ, a < b → b ≤ N →
      logb 2 (Sampling.size N a b ε + 1) ≤ K * logb 2 (1 + N / (b - a : ℕ)) := by
  have hlog : 0 < log (1 / ε) := log_pos (one_lt_one_div h₀ h₁)
  refine ⟨2 + logb 2 (2 * log (1 / ε) + 2),
    add_nonneg zero_le_two (logb_nonneg one_lt_two (by linarith)), fun N a b hab hb => ?_⟩
  have hg : (0 : ℝ) < (b - a : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hab
  have hx : 1 ≤ (N : ℝ) / (b - a : ℕ) := by
    rw [le_div_iff₀ hg, one_mul]
    exact_mod_cast (Nat.sub_le b a).trans hb
  set x := (N : ℝ) / (b - a : ℕ)
  have hk : (Sampling.size N a b ε : ℝ) + 1 ≤ (1 + x) ^ 2 * (2 * log (1 / ε) + 2) := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ 2 * x ^ 2 * log (1 / ε) by positivity)).le
    change (Sampling.size N a b ε : ℝ) ≤ _ at this
    have hsq : x ^ 2 ≤ (1 + x) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hsq hlog.le]
  have hone : 1 ≤ logb 2 (1 + x) := by
    rw [le_logb_iff_rpow_le one_lt_two (by positivity), rpow_one]
    linarith
  have hL : 0 ≤ logb 2 (2 * log (1 / ε) + 2) := logb_nonneg one_lt_two (by linarith)
  refine (logb_le_logb_of_le one_lt_two (by positivity) hk).trans ?_
  rw [logb_mul (by positivity) (by positivity), logb_pow]
  push_cast
  nlinarith

/-- **Corollary D.2** (optimal communication with a public sample). "Write `B*` for the minimum
communication for `F_{a,b}` over all orders and local queries with an initial public draw and at
most one trusted read. For `0 < ε < 1/2`, `B* + 1 = Θ_ε(log(1+N/g))`. Three stages suffice for the
upper bound." The constants depend on `ε` alone, so the bounds are uniform in `N`, `a` and `b`. The
lower bound allows a random judge. -/
theorem optimal_with_public_sample (hPCPP : StrongCanonicalPCPP) {ε : ℝ} (h₀ : 0 < ε)
    (h₁ : ε < 1 / 2) : ∃ c K : ℝ, 0 < c ∧ ∀ N a b : ℕ, a < b → b ≤ N →
      stagedCost 3 ε (gapThreshold N a b) ≠ ⊤ ∧
      c * logb 2 (1 + N / (b - a : ℕ)) ≤ (freeCost ε (gapThreshold N a b)).toNat + 1 ∧
      (freeCost ε (gapThreshold N a b)).toNat ≤ (stagedCost 3 ε (gapThreshold N a b)).toNat ∧
      ((stagedCost 3 ε (gapThreshold N a b)).toNat : ℝ) + 1 ≤
        K * logb 2 (1 + N / (b - a : ℕ)) := by
  obtain ⟨K, hK, h⟩ := stagedCost_three_le hPCPP h₀ h₁
  obtain ⟨K', hK', h'⟩ := logb_size_sample_le (half_pos h₀) (by linarith)
  refine ⟨1 - 2 * ε, K * K' + 1, by linarith, fun N a b hab hb => ?_⟩
  obtain ⟨B, hB, hBK⟩ := h N a b hab hb
  have hfin : stagedCost 3 ε (gapThreshold N a b) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top B) hB
  have hg : (0 : ℝ) < (b - a : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hab
  have hx : 1 ≤ (N : ℝ) / (b - a : ℕ) := by
    rw [le_div_iff₀ hg, one_mul]
    exact_mod_cast (Nat.sub_le b a).trans hb
  have hone : 1 ≤ logb 2 (1 + (N : ℝ) / (b - a : ℕ)) := by
    rw [le_logb_iff_rpow_le one_lt_two (by positivity), rpow_one]
    linarith
  refine ⟨hfin, logb_le_freeCost hab hb h₀.le h₁.le (ne_top_of_le_ne_top hfin freeCost_le),
    ENat.toNat_le_toNat freeCost_le hfin, ?_⟩
  have : ((stagedCost 3 ε (gapThreshold N a b)).toNat : ℝ) ≤ B :=
    Nat.cast_le.mpr (ENat.toNat_le_of_le_natCast hB)
  have := mul_le_mul_of_nonneg_left (h' N a b hab hb) hK
  rw [add_mul, one_mul, mul_assoc]
  linarith

/-! ### Public rounds with a gap -/

/-- "For cutoffs with `min(a,N−b) = Θ(N)`, Corollary 3.7 still gives `B + 1 = Ω((N/g)^{1/a_r})` at
fixed `r, ε` in public rounds, even with the sample supplied." The sample is a public lottery. -/
theorem gapThreshold_public_rounds_interior (hs : SwitchingLemma 16) {r : ℕ} (hr : 1 ≤ r)
    {ε : ℝ} (h₀ : 0 ≤ ε) (h₁ : ε < 1 / 2) {α : ℝ} (hα : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ ∀ N a b : ℕ, a < b → b ≤ N → α * N ≤ (min a (N - b) : ℕ) →
      ∀ (D : PublicDebate r) (J : RandomJudge D.Path N) (E : D.PaidBits),
        (D.protocol J).Directional (gapThreshold N a b) ε →
          c * ((N : ℝ) / (b - a : ℕ)) ^ (1 / roundExponent r : ℝ) ≤ E.cost + 1 := by
  obtain ⟨c, hc, h⟩ := gapThreshold_public_rounds hs hr 1 h₀ h₁
  refine ⟨c * α ^ (1 / roundExponent r : ℝ), by positivity, fun N a b hab hb hint D J E hJ => ?_⟩
  refine le_trans ?_ (h N a b hab hb D J E hJ)
  have hg : (0 : ℝ) < (b - a : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hab
  rw [mul_assoc, ← mul_rpow hα.le (by positivity)]
  refine mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) ?_ (by positivity)) hc.le
  rw [← mul_div_assoc]
  refine (div_le_div_of_nonneg_right hint hg.le).trans ?_
  rw [separation, add_comm, Nat.cast_succ, div_le_iff₀ hg]
  exact_mod_cast ((Nat.lt_mul_div_succ _ (Nat.sub_pos_of_lt hab)).trans_eq (mul_comm _ _)).le

end TrulyConcurrentDebate
