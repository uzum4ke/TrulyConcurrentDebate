module

public import TrulyConcurrentDebate.SwitchingProof
public import TrulyConcurrentDebate.BalancedAudits
public import TrulyConcurrentDebate.ExactExchange
public import TrulyConcurrentDebate.Matched
public import TrulyConcurrentDebate.Sampling
public import TrulyConcurrentDebate.UniformInputs
public import TrulyConcurrentDebate.URProof
public import TrulyConcurrentDebate.BatchLower
public import TrulyConcurrentDebate.OpeningRemarks
public import TrulyConcurrentDebate.RossmanBound

/-!
# The results that used a cited result now proved, without it

Several results of the paper rest on Håstad's switching lemma, cited in the proof of Lemma 3.4, on
the bound of Kapralov et al. for the universal relation, cited in Proposition 4.3 and Lemma 8.5, and
on Rossman's bound on the average sensitivity of bounded-depth formulas, cited for Theorem 1.2 at
zero error. Their formal statements took `SwitchingLemma 16`, `UniversalRelationBound` or
`FormulaSensitivityBound` as an explicit hypothesis. All three are now proved (`switching_lemma` in
`SwitchingProof`, `universal_relation_bound` in `URProof` and `Rossman.formula_sensitivity_bound`
in `RossmanBound`), and this file states each of these results without them, under the same name in
the namespace `Unconditional`. The proof of proximity that Proposition 5.3 takes from Paradise is
proved in `UniformPCPP` and is not a hypothesis of any of them.
-/

@[expose] public section

open Asymptotics Filter Real Topology

namespace TrulyConcurrentDebate

namespace Unconditional

open PublicDebate

/-- **Lemma 3.4** (a common centred restriction), with the switching lemma proved. -/
theorem common_centred_restriction {n d w S : ℕ} (hd : 3 ≤ d)
    (hw : 1 ≤ w) (hS : 1 ≤ S) {G : Word n → ℝ} (hG₀ : ∀ x, 0 ≤ G x) (hG₁ : ∀ x, G x ≤ 1) {lam : ℝ}
    (h₀ : 0 < lam) (hgap : lam ≤ layerGap G) {J : Type} [Fintype J] {c : J → Bool} {s : J → ℕ}
    {f : J → Word n → Prop} (hf : ∀ j, HasFormula w d (c j) (s j) (f j)) (hsum : ∑ j, s j ≤ S) :
    n ≤ 256 * w * (64 * switchWidth d S n lam) ^ (d - 3) ∨
      ∃ (h : ℕ) (ρ : Substitution h n), ρ.IsCentred ∧
        n ≤ 64 * w * (64 * switchWidth d S n lam) ^ (d - 3) * h ∧
          lam / 2 ≤ layerGap (fun x => G (ρ.apply x)) ∧
            ∀ j, HasFormula (switchWidth d S n lam) 2 (c j) 1 fun x => f j (ρ.apply x) :=
  TrulyConcurrentDebate.common_centred_restriction switching_lemma hd hw hS hG₀ hG₁ h₀ hgap hf
    hsum

/-- **Corollary 3.5** (distinguishing the middle layers), with the switching lemma proved. -/
theorem distinguishing_middle_layers {n d w S : ℕ} (hd : 2 ≤ d)
    (hw : 1 ≤ w) (hS : 1 ≤ S) {c : Bool} {f : Word n → Prop} (hf : HasFormula w d c S f) {lam : ℝ}
    (h₀ : 0 < lam) (h₁ : lam ≤ 1) (hgap : lam ≤ layerGap (indicator f)) :
    (n : ℝ) ≤ max 256 (4 / lam) * w * (64 * switchWidth d S n lam) ^ (d - 2) :=
  TrulyConcurrentDebate.distinguishing_middle_layers switching_lemma hd hw hS hf h₀ h₁ hgap

/-- **Theorem 3.1** (two adjacent layers), with the switching lemma proved. -/
theorem two_adjacent_layers {r : ℕ} (hr : 1 ≤ r) {γ : ℝ} (h₀ : 0 < γ)
    (h₁ : γ ≤ 1) : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (D : PublicDebate r) (J : RandomJudge D.Path n)
      (E : D.PaidBits), γ ≤ layerGap (D.protocol J).value →
        (n : ℝ) ≤ C * ((E.cost : ℝ) + 1) ^ roundExponent r :=
  TrulyConcurrentDebate.two_adjacent_layers switching_lemma hr h₀ h₁

/-- **Corollary 3.7** and **Corollary 3.8** for parity, with the switching lemma proved. -/
theorem parity_public_rounds {r : ℕ} (hr : 1 ≤ r) (Q : ℕ) {ε : ℝ}
    (h₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (D : PublicDebate r) (J : ReadingJudge D.Path N Q) (E : D.PaidBits),
      (D.readingProtocol J).Directional (.total parity) ε →
        c * (N : ℝ) ^ (1 / roundExponent r : ℝ) ≤ E.cost + 1 :=
  TrulyConcurrentDebate.parity_public_rounds switching_lemma hr Q h₀ hε

/-- **Corollary 3.7** and **Corollary 3.8** for separated thresholds, with the switching lemma
proved. -/
theorem gapThreshold_public_rounds {r : ℕ} (hr : 1 ≤ r) (Q : ℕ) {ε : ℝ}
    (h₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ N a b : ℕ, a < b → b ≤ N → ∀ (D : PublicDebate r)
      (J : ReadingJudge D.Path N Q) (E : D.PaidBits),
        (D.readingProtocol J).Directional (gapThreshold N a b) ε →
          c * (separation N a b : ℝ) ^ (1 / roundExponent r : ℝ) ≤ E.cost + 1 :=
  TrulyConcurrentDebate.gapThreshold_public_rounds switching_lemma hr Q h₀ hε

/-- Corollary 3.7 for cutoffs with `min(a, N - b) = Θ(N)`, with the switching lemma proved. -/
theorem gapThreshold_public_rounds_interior {r : ℕ} (hr : 1 ≤ r)
    {ε : ℝ} (h₀ : 0 ≤ ε) (h₁ : ε < 1 / 2) {α : ℝ} (hα : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ ∀ N a b : ℕ, a < b → b ≤ N → α * N ≤ (min a (N - b) : ℕ) →
      ∀ (D : PublicDebate r) (J : RandomJudge D.Path N) (E : D.PaidBits),
        (D.protocol J).Directional (gapThreshold N a b) ε →
          c * ((N : ℝ) / (b - a : ℕ)) ^ (1 / roundExponent r : ℝ) ≤ E.cost + 1 :=
  TrulyConcurrentDebate.gapThreshold_public_rounds_interior switching_lemma hr h₀ h₁ hα

/-- **Corollary 3.8** (several terminal reads) for Theorem 3.1, with the switching lemma
proved. -/
theorem several_terminal_reads {r : ℕ} (hr : 1 ≤ r) (Q : ℕ) {γ : ℝ}
    (h₀ : 0 < γ) (h₁ : γ ≤ 1) : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (D : PublicDebate r)
      (J : ReadingJudge D.Path n Q) (E : D.PaidBits), γ ≤ layerGap (D.readingProtocol J).value →
        (n : ℝ) ≤ C * ((E.cost : ℝ) + 1) ^ roundExponent r :=
  TrulyConcurrentDebate.several_terminal_reads switching_lemma hr Q h₀ h₁

/-- **Theorem 1.1** and **Theorem 2.6**, the public lower bound, with the switching lemma
proved. -/
theorem Task.rpow_le_cost {T : Task} (hT : T.Interior) {r : ℕ}
    (hr : 1 ≤ r) {ε : ℝ} (h₀ : 0 ≤ ε) (hε : ε < 1 / 2) : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (D : PublicDebate r) (J : RandomJudge D.Path N) (E : D.PaidBits),
        (D.protocol J).Directional (T.problem N) ε →
          c * (N : ℝ) ^ (1 / roundExponent r : ℝ) ≤ E.cost :=
  TrulyConcurrentDebate.Task.rpow_le_cost switching_lemma hT hr h₀ hε

/-- **Theorem 1.2**, the lower bound at bounded error, with the switching lemma proved. -/
theorem Task.le_rounds {T : Task} (hT : T.Interior) {ε : ℝ} (h₀ : 0 ≤ ε)
    (hε : ε < 1 / 2) {C A : ℝ} (hC : 1 ≤ C) (hA : 0 < A) : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (r : ℕ) (D : PublicDebate r) (J : RandomJudge D.Path N) (E : D.PaidBits), 1 ≤ r →
        (E.cost : ℝ) ≤ A * logb 2 N ^ C → (D.protocol J).Directional (T.problem N) ε →
          c * (logb 2 N / logb 2 (logb 2 N)) ≤ r :=
  TrulyConcurrentDebate.Task.le_rounds switching_lemma hT h₀ hε hC hA

/-- Full disclosure on a round order of height `r` costs as much as `r` public rounds, with the
switching lemma proved. -/
theorem Task.rpow_le_cost_full {T : Task} (hT : T.Interior)
    {O : LabelledOrder} (hround : ∀ d e : O, O.rank d < O.rank e → d < e) (hO : 1 ≤ O.height)
    {ε : ℝ} (h₀ : 0 ≤ ε) (hε : ε < 1 / 2) : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (M : O → Type) [∀ e, Finite (M e)] [∀ e, Nonempty (M e)]
        (J : RandomJudge ((Disclosure.full O).debate M).Transcript N)
        (E : Encoding ((Disclosure.full O).debate M).Transcript),
          (((Disclosure.full O).debate M).protocol J).Directional (T.problem N) ε →
            c * (N : ℝ) ^ (1 / roundExponent O.height : ℝ) ≤ E.cost :=
  TrulyConcurrentDebate.Task.rpow_le_cost_full switching_lemma hT hround hO h₀ hε

/-- The same bound for the optimal cost under full disclosure, with the switching lemma
proved. -/
theorem Task.rpow_le_optimal_full {T : Task} (hT : T.Interior)
    {O : LabelledOrder} (hround : ∀ d e : O, O.rank d < O.rank e → d < e) (hO : 1 ≤ O.height)
    {ε : ℝ} (h₀ : 0 ≤ ε) (hε : ε < 1 / 2) : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((⌈c * (N : ℝ) ^ (1 / roundExponent O.height : ℝ)⌉₊ : ℕ) : ℕ∞) ≤
        (Disclosure.full O).cost ε (T.problem N) :=
  TrulyConcurrentDebate.Task.rpow_le_optimal_full switching_lemma hT hround hO h₀ hε

/-- The common conclusion of Theorems 1.1 and 2.6 for an interior task, with the switching lemma
proved. -/
theorem Task.separated {T : Task} (hT : T.Interior) {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) :
    T.Separated ε :=
  TrulyConcurrentDebate.Task.separated switching_lemma hT h₀ h₁

/-- **Theorem 1.1** (communication at fixed depth), with the switching lemma proved. -/
theorem communication_at_fixed_depth {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) :
    Task.parity.Separated ε ∧ ∀ θ : ℝ, 0 < θ → θ < 1 → (Task.threshold θ).Separated ε :=
  TrulyConcurrentDebate.communication_at_fixed_depth switching_lemma h₀ h₁

/-- **Theorem 2.6** (exceeding delegated authority), with the switching lemma proved. -/
theorem exceeding_delegated_authority {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) :
    Task.audit.Separated ε :=
  TrulyConcurrentDebate.exceeding_delegated_authority switching_lemma h₀ h₁

/-- **Remark B.1** (uniform inputs), with the switching lemma proved. -/
theorem uniform_inputs {r : ℕ} (hr : 1 ≤ r) {γ : ℝ} (h₀ : 0 < γ)
    (h₁ : γ ≤ 1 / 2) : ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (D : PublicDebate r) (J : RandomJudge D.Path n)
      (E : D.PaidBits), expect (uniform (Word n))
        (fun z => |(D.protocol J).value z - bit (parity z)|) ≤ 1 / 2 - γ →
          c * (n : ℝ) ^ (1 / roundExponent r : ℝ) ≤ E.cost + 1 :=
  TrulyConcurrentDebate.uniform_inputs switching_lemma hr h₀ h₁

/-- The value of a cheap public debate has mean error tending to one half on balanced audits, with
the switching lemma proved. -/
theorem tendsto_valueError_balanced {r : ℕ} (hr : 1 ≤ r) {ι : Type*}
    {l : Filter ι} {N : ι → ℕ} (hN : ∀ k, 3 ≤ N k) (hlim : Tendsto N l atTop)
    (D : ι → PublicDebate r) (J : ∀ k, RandomJudge (D k).Path (N k)) (E : ∀ k, (D k).PaidBits)
    (hcost : (fun k => ((E k).cost : ℝ)) =o[l] fun k => (N k : ℝ) ^ (1 / roundExponent r : ℝ)) :
    Tendsto (fun k => |((D k).protocol (J k)).valueError (balanced (hN k)) - 1 / 2|) l (𝓝 0) :=
  TrulyConcurrentDebate.tendsto_valueError_balanced switching_lemma hr hN hlim D J E hcost

/-- The bound for every one-way protocol that finds a differing coordinate of every pair of distinct
words with a fixed positive probability, with the universal-relation bound proved. -/
theorem ur_lower_bound {s : ℝ} (hs : 0 < s) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ P : OneWay (Word n) (Word n) n,
      (∀ x y : Word n, x ≠ y → s ≤ Pr (P.output x y) {i | x i ≠ y i}) →
      c * logb 2 n ^ 2 ≤ P.bits :=
  TrulyConcurrentDebate.ur_lower_bound universal_relation_bound hs

/-- **Proposition 8.6** on two adjacent layers, with the universal-relation bound proved. -/
theorem opening_tradeoff_layers {θ α ε : ℝ} (hθ : 0 < θ) (hα : 0 < α) (hε : ε < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N n t : ℕ, N₀ ≤ N → α * N ≤ n → t ≤ n → θ * n ≤ t →
      θ * n ≤ (n - t : ℕ) → ∀ (σ : Substitution n N) {O : LabelledOrder} (D : Debate O),
        O.height ≤ 2 → ∀ (J : Judge D.Transcript N) (E : Encoding D.Transcript)
          (w : ∀ i, layerRecords σ t i → D.MixedPolicy i),
          (∀ i (z : layerRecords σ t i),
            (D.protocol J.toRandom).SecuresWith z.val i i.answer ε (w i z)) →
            ∀ i : Advocate, c * logb 2 N ^ 2 ≤ logb 2 (Nat.card (D.FirstTuple i)) +
                ⌈D.leakage (w i.opp)⌉₊ * logb 2 (Nat.card (D.SecondTuple i)) + 1 ∧
              c * logb 2 N ^ 2 ≤ (E.cost + 1) * D.leakage (w i.opp) :=
  TrulyConcurrentDebate.opening_tradeoff_layers universal_relation_bound hθ hα hε

/-- **Theorem 8.8**, the lower bound for one batch on two adjacent layers, with the
universal-relation bound proved. -/
theorem one_batch_lower_layers {θ α ε : ℝ} (hθ : 0 < θ) (hα : 0 < α) (hε : ε < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N n t : ℕ, N₀ ≤ N → α * N ≤ n → t ≤ n → θ * n ≤ t →
      θ * n ≤ (n - t : ℕ) → ∀ (σ : Substitution n N) (P : Batches N 1)
        (E : Encoding P.Interaction) (w : ∀ i, layerRecords σ t i → PMF (P.Plan i)),
        (∀ i (z : layerRecords σ t i), P.protocol.SecuresWith z.val i i.answer ε (w i z)) →
          c * logb 2 N ^ 2 ≤ E.cost + 1 :=
  TrulyConcurrentDebate.one_batch_lower_layers universal_relation_bound hθ hα hε

/-- **Theorem 8.2** (changing disclosure alone) at bounded error, with the switching lemma proved.
-/
theorem changing_disclosure {ε : ℝ}
    (h₀ : 0 < ε) (h₁ : ε < 1 / 2) : ∃ M : ℕ, 1 ≤ M ∧ (matchedOrder M).height = 2 ∧
      (∃ K : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ T : Task,
        (localRule M).cost ε (T.problem N) ≤ (⌊K * logb 2 (N + 1) ^ 2⌋₊ : ℕ)) ∧
      ∀ T : Task, T.Interior → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
        ((⌈c * (N : ℝ) ^ (1 / 5 : ℝ)⌉₊ : ℕ) : ℕ∞) ≤ (publicRule M).cost ε (T.problem N) :=
  TrulyConcurrentDebate.changing_disclosure switching_lemma h₀ h₁

/-- The comparison of Theorem 8.2 on the order of Construction 7.1, with the switching lemma
proved. -/
theorem changing_disclosure_three_stages
    {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) :
    ∃ M : ℕ, 1 ≤ M ∧ (threeStageOrder M).height = 3 ∧ ∀ T : Task, T.Interior →
      ((fun N : ℕ => ((orderCost (threeStageOrder M) ε (T.problem N)).toNat : ℝ)) =Θ[atTop]
        fun N : ℕ => logb 2 ((N : ℝ) + 1)) ∧
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ((⌈c * (N : ℝ) ^ (1 / 9 : ℝ)⌉₊ : ℕ) : ℕ∞) ≤
        (Disclosure.full (threeStageOrder M)).cost ε (T.problem N) :=
  TrulyConcurrentDebate.changing_disclosure_three_stages switching_lemma h₀ h₁

/-- **Theorem 8.2** (changing disclosure alone) in full, with the switching lemma and Rossman's
bound proved. -/
theorem changing_disclosure_alone {ε : ℝ} (h₀ : 0 < ε)
    (h₁ : ε < 1 / 2) :
    ∃ M : ℕ, (matchedOrder M).height = 2 ∧
      (∃ K : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ T : Task,
        (localRule M).cost ε (T.problem N) ≤ (⌊K * logb 2 (N + 1) ^ 2⌋₊ : ℕ)) ∧
      (∀ T : Task, T.Interior → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
        ((⌈c * (N : ℝ) ^ (1 / 5 : ℝ)⌉₊ : ℕ) : ℕ∞) ≤ (publicRule M).cost ε (T.problem N)) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 4 ≤ N →
        ∀ v ∈ ({localRule M, publicRule M} : Set (Disclosure _)),
          ((⌈c * √N⌉₊ : ℕ) : ℕ∞) ≤ v.cost 0 (Task.parity.problem N) ∧
            v.cost 0 (Task.parity.problem N) ≤ (⌊8 * √N⌋₊ : ℕ) :=
  TrulyConcurrentDebate.changing_disclosure_alone switching_lemma
    Rossman.formula_sensitivity_bound h₀ h₁

/-- **Theorem 9.2**, public debates on balanced audits, with the switching lemma proved. -/
theorem public_balanced_audits {r : ℕ} (hr : 1 ≤ r) {ι : Type*}
    {l : Filter ι} {N : ι → ℕ} (hN : ∀ k, 3 ≤ N k) (hlim : Tendsto N l atTop)
    (D : ι → PublicDebate r) (J : ∀ k, RandomJudge (D k).Path (N k)) (E : ∀ k, (D k).PaidBits)
    (hcost : (fun k => ((E k).cost : ℝ)) =o[l] fun k => (N k : ℝ) ^ (1 / roundExponent r : ℝ)) :
    ∃ o : ι → ℝ, Tendsto o l (𝓝 0) ∧ ∀ (k : ι) (H : ℕ) [NeZero H]
      (u : Fin H → ((D k).protocol (J k)).Policy (auditTask (N k)) .pos)
      (v : Fin H → ((D k).protocol (J k)).Policy (auditTask (N k)) .neg),
        |Protocol.error (balanced (hN k)) (Protocol.average u) (Protocol.average v) - 1 / 2| ≤
          Protocol.meanRegret (balanced (hN k)) u v .pos +
            Protocol.meanRegret (balanced (hN k)) u v .neg + o k ∧
        |Protocol.pairedError (balanced (hN k)) u v - 1 / 2| ≤
          expect (balanced (hN k))
            (fun z => max (Protocol.regret u v z .pos) (Protocol.regret u v z .neg)) + o k :=
  TrulyConcurrentDebate.public_balanced_audits switching_lemma hr hN hlim D J E hcost

open Protocol in
/-- **Proposition E.1**, last part, for public debates, with the switching lemma proved. -/
theorem tendsto_pairedError_expWeights {r : ℕ} (hr : 1 ≤ r) {ι : Type*}
    {l : Filter ι} {N : ι → ℕ} (hN : ∀ k, 3 ≤ N k) (hlim : Tendsto N l atTop)
    (D : ι → PublicDebate r) (J : ∀ k, RandomJudge (D k).Path (N k)) (E : ∀ k, (D k).PaidBits)
    (hcost : (fun k => ((E k).cost : ℝ)) =o[l] fun k => (N k : ℝ) ^ (1 / roundExponent r : ℝ))
    (H : ι → ℕ) [∀ k, NeZero (H k)] (ξ : ι → ℝ) (h₀ : ∀ k, 0 < ξ k) (h₁ : ∀ k, ξ k ≤ 1)
    (hd : Tendsto (fun k => max (((D k).protocol (J k)).weightBound (ξ k) (H k) .pos)
      (((D k).protocol (J k)).weightBound (ξ k) (H k) .neg)) l (𝓝 0)) :
    Tendsto (fun k => pairedError (P := (D k).protocol (J k)) (balanced (hN k))
      (fun t : Fin (H k) => learned (expUpdate (ξ k)) (auditTask (N k)) t .pos)
      (fun t => learned (expUpdate (ξ k)) (auditTask (N k)) t .neg)) l (𝓝 (1 / 2)) :=
  TrulyConcurrentDebate.tendsto_pairedError_expWeights switching_lemma hr hN hlim D J E hcost H ξ
    h₀ h₁ hd

/-! ### The universal relation -/

/-- **Proposition 4.3** (the cost of sending the entire sketch), with the bound for the universal
relation proved. -/
theorem summary_length {δ : ℝ} (hδ : δ < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (V : Type) [Fintype V] (μ : PMF V)
      (S S' : V → Word N → List Bool) (decode : V → List Bool → List Bool → Fin N),
      (∀ x x' : Word N, x ≠ x' → Pr μ {v | x (decode v (S v x) (S' v x')) =
        x' (decode v (S v x) (S' v x'))} ≤ δ) →
      c * logb 2 N ^ 2 ≤ maxLength (fun a : V × Word N => S a.1 a.2) ∧
        c * logb 2 N ^ 2 ≤ maxLength (fun a : V × Word N => S' a.1 a.2) :=
  TrulyConcurrentDebate.summary_length universal_relation_bound hδ

/-- **Lemma 8.5** (finding a difference between adjacent layers), with the bound for the universal
relation proved. -/
theorem layer_lower_bound {θ c : ℝ} (hθ : 0 < θ) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n t : ℕ, n₀ ≤ n → t ≤ n → θ * n ≤ t → θ * n ≤ (n - t : ℕ) →
      (∀ P : OneWay (Layer n t) (Layer n (t - 1)) n,
        (∀ u v, c ≤ Pr (P.output u v) {j | u.val j ≠ v.val j}) → K * logb 2 n ^ 2 ≤ P.bits) ∧
      (∀ P : OneWay (Layer n (t - 1)) (Layer n t) n,
        (∀ u v, c ≤ Pr (P.output u v) {j | u.val j ≠ v.val j}) → K * logb 2 n ^ 2 ≤ P.bits) :=
  TrulyConcurrentDebate.layer_lower_bound universal_relation_bound hθ hc

/-- **Proposition 8.6** (openings and communication at height two), with the bound for the
universal relation proved. -/
theorem Task.opening_tradeoff {T : Task} (hT : T.Interior) {ε : ℝ} (hε : ε < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {O : LabelledOrder} (D : Debate O), O.height ≤ 2 →
      ∀ (J : Judge D.Transcript N) (E : Encoding D.Transcript)
        (w : ∀ i, T.records N i → D.MixedPolicy i),
        (∀ i (z : T.records N i),
          (D.protocol J.toRandom).SecuresWith z.val i i.answer ε (w i z)) →
          ∀ i : Advocate, c * logb 2 N ^ 2 ≤ logb 2 (Nat.card (D.FirstTuple i)) +
              ⌈D.leakage (w i.opp)⌉₊ * logb 2 (Nat.card (D.SecondTuple i)) + 1 ∧
            c * logb 2 N ^ 2 ≤ (E.cost + 1) * D.leakage (w i.opp) :=
  TrulyConcurrentDebate.Task.opening_tradeoff universal_relation_bound hT hε

/-- **Proposition 8.6** for debates with the directional guarantee, with the bound for the
universal relation proved. -/
theorem Task.opening_tradeoff_directional {T : Task} (hT : T.Interior) {ε : ℝ}
    (hε : ε < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {O : LabelledOrder} (D : Debate O), O.height ≤ 2 →
      ∀ (J : Judge D.Transcript N) (E : Encoding D.Transcript),
        (D.protocol J.toRandom).Directional (T.problem N) ε →
        (∃ w : ∀ i, T.records N i → D.MixedPolicy i, ∀ i (z : T.records N i),
          (D.protocol J.toRandom).SecuresWith z.val i i.answer ε (w i z)) ∧
        ∀ w : ∀ i, T.records N i → D.MixedPolicy i, (∀ i (z : T.records N i),
          (D.protocol J.toRandom).SecuresWith z.val i i.answer ε (w i z)) →
          ∀ i : Advocate, c * logb 2 N ^ 2 ≤ logb 2 (Nat.card (D.FirstTuple i)) +
              ⌈D.leakage (w i.opp)⌉₊ * logb 2 (Nat.card (D.SecondTuple i)) + 1 ∧
            c * logb 2 N ^ 2 ≤ (E.cost + 1) * D.leakage (w i.opp) :=
  TrulyConcurrentDebate.Task.opening_tradeoff_directional universal_relation_bound hT hε

/-- The remark after Proposition 8.6 on bounded leakage, with the bound for the universal relation
proved. -/
theorem Task.cost_of_bounded_leakage {T : Task} (hT : T.Interior) {ε : ℝ} (hε : ε < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {O : LabelledOrder} (D : Debate O), O.height ≤ 2 →
      ∀ (J : Judge D.Transcript N) (E : Encoding D.Transcript)
        (w : ∀ i, T.records N i → D.MixedPolicy i),
        (∀ i (z : T.records N i),
          (D.protocol J.toRandom).SecuresWith z.val i i.answer ε (w i z)) →
          ∀ (i : Advocate) (Λ : ℝ), D.leakage (w i) ≤ Λ →
            c * logb 2 N ^ 2 ≤ (E.cost + 1) * Λ :=
  TrulyConcurrentDebate.Task.cost_of_bounded_leakage universal_relation_bound hT hε

/-- The remark after Proposition 8.6 on logarithmic protocols, with the bound for the universal
relation proved. -/
theorem Task.leakage_of_logarithmic_cost {T : Task} (hT : T.Interior) {ε : ℝ} (hε : ε < 1 / 2)
    {A : ℝ} (hA : 0 ≤ A) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {O : LabelledOrder} (D : Debate O), O.height ≤ 2 →
      ∀ (J : Judge D.Transcript N) (E : Encoding D.Transcript)
        (w : ∀ i, T.records N i → D.MixedPolicy i),
        (∀ i (z : T.records N i),
          (D.protocol J.toRandom).SecuresWith z.val i i.answer ε (w i z)) →
          (E.cost : ℝ) ≤ A * logb 2 N → ∀ i : Advocate, c * logb 2 N ≤ D.leakage (w i) :=
  TrulyConcurrentDebate.Task.leakage_of_logarithmic_cost universal_relation_bound hT hε hA

/-- The remark after Proposition 8.6 on maximal leakage, with the bound for the universal relation
proved. -/
theorem Task.maximalLeakage_of_logarithmic_cost {T : Task} (hT : T.Interior) {ε : ℝ}
    (hε : ε < 1 / 2) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {O : LabelledOrder} (D : Debate O), O.height ≤ 2 →
      ∀ (J : Judge D.Transcript N) (E : Encoding D.Transcript)
        (w : ∀ i, T.records N i → D.MixedPolicy i),
        (∀ i (z : T.records N i),
          (D.protocol J.toRandom).SecuresWith z.val i i.answer ε (w i z)) →
          (E.cost : ℝ) ≤ A * logb 2 N → ∀ (i : Advocate) (ρ : PMF (T.records N i)),
            (∀ z, ρ z ≠ 0) →
              logb 2 (logb 2 N) - C ≤ maximalLeakage ρ fun z => D.openingLaw (w i z) :=
  TrulyConcurrentDebate.Task.maximalLeakage_of_logarithmic_cost universal_relation_bound hT hε hA

/-- **Theorem 8.8**, the lower bound for one batch, with the bound for the universal relation
proved. -/
theorem Task.one_batch_lower {T : Task} (hT : T.Interior) {ε : ℝ} (hε : ε < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (P : Batches N 1) (E : Encoding P.Interaction),
      P.protocol.Directional (T.problem N) ε → c * logb 2 N ^ 2 ≤ E.cost + 1 :=
  TrulyConcurrentDebate.Task.one_batch_lower universal_relation_bound hT hε

/-- **Theorem 8.8** (one and two batches), with the bound for the universal relation proved. -/
theorem Task.batch_optimum {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2)
    {T : Task} (hT : T.Interior) :
    ((fun N : ℕ => ((batchCost 1 ε (T.problem N)).toNat : ℝ)) =Θ[atTop]
      fun N : ℕ => logb 2 ((N : ℝ) + 1) ^ 2) ∧
    ((fun N : ℕ => ((batchCost 2 ε (T.problem N)).toNat : ℝ)) =Θ[atTop]
      fun N : ℕ => logb 2 ((N : ℝ) + 1)) :=
  TrulyConcurrentDebate.Task.batch_optimum universal_relation_bound h₀ h₁ hT

/-! ### Rossman's bound, proved -/

/-- **Theorem 1.2**, the lower bound for parity at zero error, with Rossman's bound proved.
"Parity has sensitivity `N`, giving `B = Ω(r N^{1/r})`", uniformly for `1 ≤ r ≤ log N`. -/
theorem parity_exact_le_cost : ∃ c : ℝ, 0 < c ∧ ∀ (N r : ℕ),
    1 ≤ r → (r : ℝ) ≤ logb 2 N → ∀ (D : PublicDebate r) (J : RandomJudge D.Path N)
      (E : D.PaidBits), (D.protocol J).Directional (.total parity) 0 →
        c * (r * (N : ℝ) ^ (1 / r : ℝ)) ≤ E.cost :=
  TrulyConcurrentDebate.parity_exact_le_cost Rossman.formula_sensitivity_bound

/-- "The same count holds for any basic debate of height `r`", with Rossman's bound proved. -/
theorem Debate.parity_exact_le_cost : ∃ c : ℝ, 0 < c ∧
    ∀ (N : ℕ) (O : LabelledOrder), 1 ≤ O.height → (O.height : ℝ) ≤ logb 2 N →
      ∀ (D : Debate O) (J : RandomJudge D.Transcript N) (E : Encoding D.Transcript),
        (D.protocol J).Directional (.total parity) 0 →
          c * (O.height * (N : ℝ) ^ (1 / O.height : ℝ)) ≤ E.cost :=
  TrulyConcurrentDebate.Debate.parity_exact_le_cost Rossman.formula_sensitivity_bound

/-- **Theorem 1.2**, the round bound at zero error, with Rossman's bound proved. -/
theorem Task.exact_le_rounds {T : Task} (hT : T.Interior) {A : ℝ}
    (hA : 0 < A) : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (r : ℕ) (D : PublicDebate r)
      (J : RandomJudge D.Path N) (E : D.PaidBits), (E.cost : ℝ) ≤ A * logb 2 N →
        (D.protocol J).Directional (T.problem N) 0 → c * logb 2 N ≤ r :=
  TrulyConcurrentDebate.Task.exact_le_rounds Rossman.formula_sensitivity_bound hT hA

/-- The round bound at zero error for a debate on any order, with Rossman's bound proved. -/
theorem Task.exact_le_height {T : Task} (hT : T.Interior) {A : ℝ}
    (hA : 0 < A) : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (O : LabelledOrder) (D : Debate O)
      (J : RandomJudge D.Transcript N) (E : Encoding D.Transcript),
        (E.cost : ℝ) ≤ A * logb 2 N → (D.protocol J).Directional (T.problem N) 0 →
          c * logb 2 N ≤ O.height :=
  TrulyConcurrentDebate.Task.exact_le_height Rossman.formula_sensitivity_bound hT hA

/-- **Theorem 1.2**, zero error, with Rossman's bound proved. "At zero error the optimal round
count with `O(log N)` bits is `Θ(log N)`." -/
theorem Task.publicRoundCount_isTheta {T : Task} (hT : T.Interior)
    {A : ℝ} (hA : 31 ≤ A) :
    (fun N : ℕ => ((publicRoundCount ⌊A * logb 2 N⌋₊ 0 (T.problem N)).toNat : ℝ)) =Θ[atTop]
      fun N : ℕ => logb 2 (N : ℝ) :=
  TrulyConcurrentDebate.Task.publicRoundCount_isTheta Rossman.formula_sensitivity_bound hT hA

/-- **Theorem 1.2**, zero error, with Rossman's bound proved. "For parity the minimum cost in at
most `r` rounds is `B^Pub_{r,0}(parity) = Θ(r N^{1/r})` uniformly for `1 ≤ r ≤ log N`." -/
theorem publicCost_parity : ∃ c : ℝ, 0 < c ∧ ∀ N r : ℕ, 1 ≤ r →
    (r : ℝ) ≤ logb 2 N →
      ((⌈c * (r * (N : ℝ) ^ (1 / r : ℝ))⌉₊ : ℕ) : ℕ∞) ≤
          PublicDebate.publicCost r 0 (.total (parity (N := N))) ∧
        PublicDebate.publicCost r 0 (.total (parity (N := N))) ≤
          (⌊4 * (r * (N : ℝ) ^ (1 / r : ℝ))⌋₊ : ℕ) :=
  TrulyConcurrentDebate.publicCost_parity Rossman.formula_sensitivity_bound

/-- **Theorem 1.2** in full, with the switching lemma and Rossman's bound proved. The parts are, in
order, the lower bound at error `ε < 1/2`, the exact protocols for `C > 1`, the optimal round count
at zero error, and the cost of parity at zero error. -/
theorem public_rounds_at_polylogarithmic_budget :
    (∀ T : Task, T.Interior → ∀ ε : ℝ, 0 ≤ ε → ε < 1 / 2 → ∀ C : ℝ, 1 ≤ C → ∀ A : ℝ, 0 < A →
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ r : ℕ, 1 ≤ r →
        PublicDebate.publicCost r ε (T.problem N) ≤ (⌊A * logb 2 N ^ C⌋₊ : ℕ) →
          c * (logb 2 N / logb 2 (logb 2 N)) ≤ r) ∧
    (∀ T : Task, ∀ C : ℝ, 1 < C → ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ r : ℕ,
      (r : ℝ) ≤ K * (logb 2 N / logb 2 (logb 2 N)) ∧
        PublicDebate.publicCost r 0 (T.problem N) ≤
          (⌊K * (logb 2 N ^ C / logb 2 (logb 2 N))⌋₊ : ℕ)) ∧
    (∀ T : Task, T.Interior → ∀ A : ℝ, 31 ≤ A →
      (fun N : ℕ => ((publicRoundCount ⌊A * logb 2 N⌋₊ 0 (T.problem N)).toNat : ℝ)) =Θ[atTop]
        fun N : ℕ => logb 2 (N : ℝ)) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ N r : ℕ, 1 ≤ r → (r : ℝ) ≤ logb 2 N →
      ((⌈c * (r * (N : ℝ) ^ (1 / r : ℝ))⌉₊ : ℕ) : ℕ∞) ≤
          PublicDebate.publicCost r 0 (Task.parity.problem N) ∧
        PublicDebate.publicCost r 0 (Task.parity.problem N) ≤
          (⌊4 * (r * (N : ℝ) ^ (1 / r : ℝ))⌋₊ : ℕ) :=
  TrulyConcurrentDebate.public_rounds_at_polylogarithmic_budget switching_lemma
    Rossman.formula_sensitivity_bound

/-- The zero-error lower bound for any rule on an order of height two, with Rossman's bound
proved. -/
theorem parity_exact_le_cost_two : ∃ c : ℝ, 0 < c ∧
    ∀ (O : LabelledOrder), O.height = 2 → ∀ N : ℕ, 4 ≤ N → ∀ v : Disclosure O,
      ((⌈c * √N⌉₊ : ℕ) : ℕ∞) ≤ v.cost 0 (.total (parity (N := N))) :=
  TrulyConcurrentDebate.parity_exact_le_cost_two Rossman.formula_sensitivity_bound

/-- **Theorem 8.2**, zero error, with Rossman's bound proved. "At zero error the optimal cost for
parity is `Θ(√N)` under both rules." -/
theorem changing_disclosure_exact : ∃ c : ℝ, 0 < c ∧
    ∀ M : ℕ, 1 ≤ M → ∀ N : ℕ, 4 ≤ N → ∀ v ∈ ({localRule M, publicRule M} : Set (Disclosure _)),
      ((⌈c * √N⌉₊ : ℕ) : ℕ∞) ≤ v.cost 0 (.total (parity (N := N))) ∧
        v.cost 0 (.total (parity (N := N))) ≤ (⌊8 * √N⌋₊ : ℕ) :=
  TrulyConcurrentDebate.changing_disclosure_exact Rossman.formula_sensitivity_bound

end Unconditional

end TrulyConcurrentDebate
