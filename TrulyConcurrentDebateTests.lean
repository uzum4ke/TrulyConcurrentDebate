import TrulyConcurrentDebate
import Batteries.Tactic.OpenPrivate
import Lean.Util.CollectAxioms

/-!
# Statement checks and axiom audit

The examples restate the main results of Milestones 1 to 9, with Proposition 7.3, and the cited
results proved in Milestone 10, in the form in which the paper gives them. If a definition or a
theorem changes, they stop compiling. The audit at the end checks that no declaration of the project
uses `sorry` or an axiom beyond the three standard ones.

This file is deliberately not a `module`. Only then are the proofs of imported theorems loaded, and
the audit needs them.
-/

open TrulyConcurrentDebate

/-! ### Definition 2.1 and equation (2.1) -/

example {O : LabelledOrder} (D : Debate O) (p : ∀ i, D.Plan i) (m : D.Transcript) :
    Debate.IsPlay p m ↔ ∀ e, m e = p (O.owner e) ⟨e, rfl⟩ (D.query e fun d => m d) := Iff.rfl

/-! ### Definition 2.2 -/

example {T : Type} {N : ℕ} (J : Judge T N) (z : Word N) (m : T) :
    J.verdict z m = J.rule m (z (J.address m)) := rfl

example {O : LabelledOrder} (D : Debate O) (E : Encoding D.Transcript) :
    Nat.card D.Transcript ≤ 2 ^ (E.cost + 1) - 1 := E.card_le

/-! ### Definition 2.3, condition (2.2), and equation (2.3) -/

example {O : LabelledOrder} {N : ℕ} (D : Debate O) (J : Judge D.Transcript N) (f : Problem N)
    (ε : ℝ) : (D.protocol J.toRandom).Correct f ε ↔
      ∀ (z : f.promise) (i : Advocate), ∃ μ : PMF (D.Plan i), ∀ ν : PMF (D.Plan i.opp),
        Pr (product i μ ν) {p | J.verdict z (Debate.transcript p) ≠ f.decision z} ≤ ε :=
  D.correct_iff J f ε

example {N : ℕ} (P : Protocol N) (f : Problem N) (ε : ℝ) :
    P.Directional f ε ↔ ∀ z : f.promise, |P.value z - bit (f.decision z)| ≤ ε :=
  P.directional_iff_value

example {N : ℕ} (P : Protocol N) (z : Word N) :
    IsGreatest {w | ∃ μ, IsLeast (Set.range fun ν => P.score z μ ν) w} (P.value z) ∧
      IsLeast {w | ∃ ν, IsGreatest (Set.range fun μ => P.score z μ ν) w} (P.value z) :=
  ⟨P.value_isGreatest z, P.value_isLeast z⟩

/-! ### Definition 2.4 -/

example {r N : ℕ} (D : PublicDebate r) (J : Judge D.Path N) (f : Problem N) (ε : ℝ) :
    (D.protocol J.toRandom).Correct f ε ↔
      ∀ (z : f.promise) (i : Advocate), ∃ μ : PMF (D.Plan i), ∀ ν : PMF (D.Plan i.opp),
        Pr ((product (P := fun i => D.Plan i) i μ ν).bind D.play)
          {h | J.verdict z h ≠ f.decision z} ≤ ε :=
  D.correct_iff J f ε

/-! ### Propositions 2.5 and A.1 -/

example {O : LabelledOrder} (D : Debate O) (p : ∀ i, D.Plan i) : ∃! m, Debate.IsPlay p m :=
  Debate.existsUnique_isPlay p

example {E : Type} [PartialOrder E] [Finite E] :
    IsRoundOrder E ↔ ∀ a b c : E, Concurrent a b → Concurrent b c → Concurrent a c :=
  isRoundOrder_iff

/-! ### The reduction at the end of §2 -/

example {O : LabelledOrder} {N : ℕ} (D : Debate O) (hO : 0 < O.height)
    (J : Judge D.Transcript N) (f : Problem N) (ε : ℝ)
    (h : (D.protocol J.toRandom).Directional f ε) :
    ∃ (O' : LabelledOrder) (D' : Debate O') (J' : Judge D'.Transcript N),
      O'.height = O.height ∧ (D'.protocol J'.toRandom).Correct f ε ∧
      D'.fixedFields.cost = 2 * D.fixedFields.cost + 2 ∧
      ∀ E : Encoding D.Transcript, ∃ E' : Encoding D'.Transcript, E'.cost ≤ 2 * E.cost + 4 :=
  D.exists_correct_of_directional hO J f ε h

/-! ### Equation (2.4) and the encoding in Theorem 2.6 -/

example {N : ℕ} (s : Schedule N) (z : Word N) :
    s.overdraft z = true ↔ ∃ k : Fin N, ∑ j ∈ Finset.Iic k, (s j).sign * (z j).toNat < 0 :=
  decide_eq_true_iff

example {m N : ℕ} (hm : 1 ≤ m) (hN : 3 * (2 * m - 1) ≤ N) (x : Word (2 * m - 1)) :
    ((AuditEncoding.schedule m N).overdraft ((AuditEncoding.encoding m N).apply x) = true ↔
        m ≤ weight x) ∧
      (AuditEncoding.schedule m N).finalBalance ((AuditEncoding.encoding m N).apply x) = 0 ∧
      (AuditEncoding.schedule m N).purchases ((AuditEncoding.encoding m N).apply x) = 2 * m - 1 :=
  ⟨(iff_of_eq (congrArg (· = true) (AuditEncoding.overdraft_encoding hm hN x))).trans
      decide_eq_true_iff,
    AuditEncoding.finalBalance_encoding hm hN x, AuditEncoding.purchases_encoding hm hN x⟩

/-! ### Proposition 8.1 -/

example {Ω : Type} [Finite Ω] (law : PMF Ω) {N B : ℕ} {O : Ω → LabelledOrder}
    (D : ∀ ω, Debate (O ω)) (J : ∀ ω, RandomJudge (D ω).Transcript N) {ε : ℝ}
    (E : ∀ ω, Encoding (D ω).Transcript) (hB : ∀ ω, (E ω).cost ≤ B) (g : Word N → Bool)
    (h : (Protocol.initialDraw law fun ω => (D ω).protocol (J ω)).Directional (.total g) ε) :
    (1 - 2 * ε) *
        {j | ∃ x y : Word N, (∀ i, i ≠ j → x i = y i) ∧ g x ≠ g y}.ncard ≤ 2 ^ (B + 1) - 1 :=
  relevant_le_of_directional law D J E hB g h

example {O : LabelledOrder} {N : ℕ} (D : Debate O) (J : Judge D.Transcript N)
    (E : Encoding D.Transcript) {ε : ℝ} (hε : ε < 1 / 2) {a b : ℕ} (hab : a < b) (hb : b ≤ N)
    (h : (D.protocol J.toRandom).Directional (gapThreshold N a b) ε) :
    N - (b - a) + 1 ≤ 2 ^ (E.cost + 1) - 1 := D.gapThreshold_le J E hε hab hb h

example {Ω : Type} [Finite Ω] (law : PMF Ω) {N B : ℕ} {O : Ω → LabelledOrder}
    (D : ∀ ω, Debate (O ω)) (J : ∀ ω, RandomJudge (D ω).Transcript N) {ε : ℝ}
    (E : ∀ ω, Encoding (D ω).Transcript) (hB : ∀ ω, (E ω).cost ≤ B) {a b : ℕ} (hab : a < b)
    (hb : b ≤ N) (h : (Protocol.initialDraw law fun ω =>
      (D ω).protocol (J ω)).Directional (gapThreshold N a b) ε) :
    (1 - 2 * ε) * N / (b - a : ℕ) ≤ 2 ^ (B + 1) - 1 :=
  gapThreshold_le_of_directional law D J E hB hab hb h

/-! ### Lemma 8.3 -/

example {N : ℕ} [NeZero N] (C : Circuit N) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (D : PublicDebate (C.depth ⌈/⌉ k + 1)) (J : Judge D.Path N), D.IsBasic ∧
      (D.protocol J.toRandom).Correct (.total C.eval) 0 ∧
      ∃ E : D.PaidBits, E.cost ≤ 2 + (2 ^ k - 1) * (C.depth ⌈/⌉ k) := C.exists_descent hk

/-! ### The one-round upper bound in the proof of Theorem 1.1 -/

example {N : ℕ} [NeZero N] (f : Problem N) : PublicDebate.publicCost 1 0 f ≤ (2 * N : ℕ) :=
  OneRound.publicCost_le f

/-! ### Proposition 8.4 -/

open Asymptotics Filter in
example {ε : ℝ} (h₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    (fun N : ℕ => ((PublicDebate.optimalCost ε (.total (parity (N := N)))).toNat : ℝ))
      =Θ[atTop] fun N : ℕ => Real.logb 2 N :=
  Task.optimalCost_isTheta (T := .parity) trivial h₀ hε

open Asymptotics Filter in
example {θ ε : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (h₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    (fun N : ℕ => ((PublicDebate.optimalCost ε
      (.total (threshold (N := N) ⌈θ * N⌉₊))).toNat : ℝ)) =Θ[atTop] fun N : ℕ => Real.logb 2 N :=
  Task.optimalCost_isTheta (T := .threshold θ) ⟨hθ₀, hθ₁⟩ h₀ hε

open Asymptotics Filter in
example {ε : ℝ} (h₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    (fun N : ℕ => ((PublicDebate.optimalCost ε ((AuditEncoding.schedule (auditSize N) N).fixedTotals
      (2 * auditSize N - 1))).toNat : ℝ)) =Θ[atTop] fun N : ℕ => Real.logb 2 N :=
  Task.optimalCost_isTheta (T := .audit) trivial h₀ hε

/-! ### Proposition 9.1 -/

example {N : ℕ} {P : Protocol N} {f : Problem N} {ε : ℝ} (h : P.Directional f ε) (z : f.promise)
    (μ : PMF (P.Plan .pos)) (ν : PMF (P.Plan .neg)) {ρ₁ ρ₂ : ℝ}
    (h₁ : IsGreatest (Set.range fun μ' => P.score z μ' ν - P.score z μ ν) ρ₁)
    (h₂ : IsGreatest (Set.range fun ν' => -P.score z μ ν' - -P.score z μ ν) ρ₂) :
    Pr (P.outcome z .pos μ ν) {v | v ≠ f.decision z} ≤
      if f.decision z then ε + ρ₁ else ε + ρ₂ := by
  have h := h.Pr_ne_le z μ ν
  rw [Problem.side] at h
  cases hz : f.decision z <;> rw [hz] at h
  · rwa [h₂.unique (P.gain_neg_isGreatest z μ ν)]
  · rwa [h₁.unique (P.gain_pos_isGreatest z μ ν)]

/-! ### Theorem 9.2 -/

section

open Protocol

variable {N H : ℕ} [NeZero H] {P : Protocol N} {f : Problem N} (𝒟 : PMF f.promise)
  (u : Fin H → f.promise → PMF (P.Plan .pos)) (v : Fin H → f.promise → PMF (P.Plan .neg))

example : IsGreatest (Set.range fun w : f.promise → PMF (P.Plan .pos) =>
      meanScore 𝒟 w (average v) - expect 𝒟 (pairedScore u v)) (meanRegret 𝒟 u v .pos) ∧
    IsGreatest (Set.range fun w : f.promise → PMF (P.Plan .neg) =>
      expect 𝒟 (pairedScore u v) - meanScore 𝒟 (average u) w) (meanRegret 𝒟 u v .neg) :=
  ⟨isGreatest_meanRegret_pos 𝒟 u v, isGreatest_meanRegret_neg 𝒟 u v⟩

example : |(expect 𝒟 fun z => |P.score z (average u z) (average v z) - bit (f.decision z)|) -
      (expect 𝒟 fun z => |P.value z - bit (f.decision z)|)| ≤
    meanRegret 𝒟 u v .pos + meanRegret 𝒟 u v .neg := abs_error_sub_valueError_le 𝒟 u v

example : -(expect 𝒟 fun z => regret u v z (f.side z).opp) ≤
      (expect 𝒟 fun z => |pairedScore u v z - bit (f.decision z)|) -
        expect 𝒟 (fun z => |P.value z - bit (f.decision z)|) ∧
    (expect 𝒟 fun z => |pairedScore u v z - bit (f.decision z)|) -
        expect 𝒟 (fun z => |P.value z - bit (f.decision z)|) ≤
      expect 𝒟 fun z => regret u v z (f.side z) :=
  ⟨neg_le_pairedError_sub_valueError 𝒟 u v, pairedError_sub_valueError_le 𝒟 u v⟩

example {ε : ℝ} (h : P.Directional f ε) : P.valueError 𝒟 ≤ ε := h.valueError_le 𝒟

/-! ### Exact directional security -/

example (hV : ∀ z : f.promise, P.value z = bit (f.decision z)) :
    pairedError 𝒟 u v ≤ √((min (Nat.card (P.Plan .pos)) (Nat.card (P.Plan .neg)) : ℕ) *
      (meanRegret 𝒟 u v .pos + meanRegret 𝒟 u v .neg)) := pairedError_le_sqrt 𝒟 u v hV

/-! ### Proposition E.1 -/

example {ξ : ℝ} (h₀ : 0 < ξ) (h₁ : ξ ≤ 1) (z : f.promise) (i : Advocate) :
    regret (P := P) (fun t : Fin H => learned (expUpdate ξ) f t .pos)
      (fun t => learned (expUpdate ξ) f t .neg) z i ≤
        Real.log (Nat.card (P.Plan i)) / (ξ * H) + ξ := regret_expWeights_le h₀ h₁ z i

end

/-! ### Examples 9.3 and 9.4 -/

section

open Protocol PairingExample ValueExample

variable (K : ℕ) [NeZero K]

example : (game (sameNumber K)).Correct identity 0 ∧
    pairedError fairBit (numbers K .pos) (numbers K .neg) = 1 ∧
    (∀ i, meanRegret fairBit (numbers K .pos) (numbers K .neg) i = 1 / (2 * K)) ∧
    Protocol.error fairBit (average (numbers K .pos)) (average (numbers K .neg)) = 1 / K :=
  ⟨correct_star K, star_pairedError K fairBit, star_meanRegret K, star_error K fairBit⟩

example (c : ℕ) [NeZero c] {ε : ℝ} (hε : 0 < ε) (hK : max 3 (1 / ε) ≤ K) :
    (game (same K)).Correct identity ε ∧
    pairedError fairBit (cycles K c .pos) (cycles K c .neg) = 1 ∧
    (∀ i, meanRegret fairBit (cycles K c .pos) (cycles K c .neg) i = 0) ∧
    Protocol.error fairBit (average (cycles K c .pos)) (average (cycles K c .neg)) = 1 / K :=
  ⟨correct_of_le K hε hK, fixed_pairedError K c fairBit, fixed_meanRegret K c,
    fixed_error K c fairBit⟩

end

/-! ### Lemmas 3.2 and 3.6 -/

example {A C : Type} [Finite A] [Nonempty A] [Finite C] [Nonempty C] {W : A → C → ℝ}
    (h₀ : ∀ a b, 0 ≤ W a b) (h₁ : ∀ a b, W a b ≤ 1) {B s : ℕ} (hC : Nat.card C ≤ 2 ^ (B + 1))
    {η : ℝ} (hη : 0 < η) (hs : s = ⌈((B + 1) * Real.log 2 + 1) / (2 * η ^ 2)⌉₊) :
    matrixValue W - η ≤ ⨆ a : Fin s → A, ⨅ b, (∑ j, W (a j) b) / s ∧
      ⨆ a : Fin s → A, ⨅ b, (∑ j, W (a j) b) / s ≤ matrixValue W := by
  subst hs
  exact one_simultaneous_move h₀ h₁ hC hη

example {lam : ℝ} (h₀ : 0 < lam) (h₁ : lam ≤ 1) : ∃ K : ℝ, 0 < K ∧ ∀ (h b v : ℕ), 1 ≤ b → 1 ≤ v →
    ∀ (A C : Type) [Finite A] [Nonempty A] [Finite C] [Nonempty C], Nat.card A ≤ 2 ^ b →
      Nat.card C ≤ 2 ^ b → ∀ W : Word h → A → C → ℝ, (∀ x a c, 0 ≤ W x a c ∧ W x a c ≤ 1) →
        (∀ a c y, ∃ S : Finset (Fin h), S.card ≤ v ∧
          ∀ x, (∀ j ∈ S, x j = y j) → W x a c ≤ W y a c) →
            lam ≤ layerGap (fun x => matrixValue (W x)) → (h : ℝ) ≤ K * (v * b ^ 2) :=
  ⟨countConstant lam, countConstant_pos h₀ h₁,
    fun _ _ _ hb hv _ _ _ _ _ _ hA hC _ hW hcert hgap =>
      (counting_determined_coordinates h₀ h₁ hb hv hA hC (fun x a c => (hW x a c).1)
        (fun x a c => (hW x a c).2)
        (fun a c y => (hcert a c y).imp fun _ hS => ⟨hS.2, hS.1⟩) hgap).trans_eq (by ring)⟩

/-! ### Theorem 3.1, with the exponents (1.1) -/

example (n : ℕ) (G : Word n → ℝ) : layerGap G =
    |(∑ z with weight z = (n + 1) / 2, G z) / n.choose ((n + 1) / 2) -
      (∑ z with weight z = (n + 1) / 2 - 1, G z) / n.choose ((n + 1) / 2 - 1)| := rfl

example : roundExponent 1 = 2 := rfl

example (r : ℕ) (hr : 2 ≤ r) : roundExponent r = 4 * r - 3 := by
  rw [roundExponent, ite_eq_right (by omega)]

example {γ : ℝ} (h₀ : 0 < γ) (h₁ : γ ≤ 1) : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (D : PublicDebate 1)
    (J : RandomJudge D.Path n) (E : D.PaidBits), γ ≤ layerGap (D.protocol J).value →
      (n : ℝ) ≤ C * ((E.cost : ℝ) + 1) ^ 2 :=
  two_adjacent_layers_one_round h₀ h₁

example (hs : SwitchingLemma 5) {r : ℕ} (hr : 1 ≤ r) {γ : ℝ} (h₀ : 0 < γ) (h₁ : γ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (D : PublicDebate r) (J : RandomJudge D.Path n) (E : D.PaidBits),
      γ ≤ layerGap (D.protocol J).value → (n : ℝ) ≤ C * ((E.cost : ℝ) + 1) ^ roundExponent r :=
  two_adjacent_layers (hs.mono (by norm_num) (by norm_num)) hr h₀ h₁

/-! ### The switching lemma, a hypothesis of every bound for two or more rounds -/

example (c : ℝ) : SwitchingLemma c ↔ ∀ (n v u S : ℕ) (f : Word n → Prop),
    HasFormula v 2 true S f → ∀ (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1),
      Pr (randomRestriction n p h₀ h₁) {ρ | ¬ ∃ k < u, HasTree k fun x => f (restrict ρ x)} ≤
        (c * p * v) ^ u := Iff.rfl

/-! ### Corollary 3.7 and the public bounds of Theorems 1.1 and 2.6 -/

example {ε : ℝ} (h₀ : 0 ≤ ε) (hε : ε < 1 / 2) : ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (D : PublicDebate 1)
    (J : RandomJudge D.Path N) (E : D.PaidBits), (D.protocol J).Directional (.total parity) ε →
      c * √N ≤ E.cost + 1 :=
  parity_one_round h₀ hε

example (hs : SwitchingLemma 16) {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (h₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ N a b : ℕ, a < b → b ≤ N → ∀ (D : PublicDebate r)
      (J : RandomJudge D.Path N) (E : D.PaidBits),
        (D.protocol J).Directional (gapThreshold N a b) ε →
          c * ((1 + min a (N - b) / (b - a) : ℕ) : ℝ) ^ (1 / roundExponent r : ℝ) ≤ E.cost + 1 :=
  gapThreshold_public_rounds hs hr 1 h₀ hε

example (hs : SwitchingLemma 16) {T : Task} (hT : T.Interior) {r : ℕ} (hr : 1 ≤ r) {ε : ℝ}
    (h₀ : 0 ≤ ε) (hε : ε < 1 / 2) : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (D : PublicDebate r)
      (J : RandomJudge D.Path N) (E : D.PaidBits), (D.protocol J).Directional (T.problem N) ε →
        c * (N : ℝ) ^ (1 / roundExponent r : ℝ) ≤ E.cost :=
  T.rpow_le_cost hs hT hr h₀ hε

/-! ### Theorem 1.2 at bounded error -/

example (hs : SwitchingLemma 16) {T : Task} (hT : T.Interior) {ε : ℝ} (h₀ : 0 ≤ ε)
    (hε : ε < 1 / 2) {C A : ℝ} (hC : 1 ≤ C) (hA : 0 < A) : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (r : ℕ) (D : PublicDebate r) (J : RandomJudge D.Path N) (E : D.PaidBits), 1 ≤ r →
        (E.cost : ℝ) ≤ A * Real.logb 2 N ^ C → (D.protocol J).Directional (T.problem N) ε →
          c * (Real.logb 2 N / Real.logb 2 (Real.logb 2 N)) ≤ r :=
  T.le_rounds hs hT h₀ hε hC hA

example (T : Task) {C : ℝ} (hC : 1 < C) : ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∃ (r : ℕ) (D : PublicDebate r) (J : Judge D.Path N) (E : D.PaidBits), D.IsBasic ∧
      (D.protocol J.toRandom).Correct (T.problem N) 0 ∧
        (r : ℝ) ≤ K * (Real.logb 2 N / Real.logb 2 (Real.logb 2 N)) ∧
          (E.cost : ℝ) ≤ K * (Real.logb 2 N ^ C / Real.logb 2 (Real.logb 2 N)) :=
  T.exists_fast_exact_debate hC

/-! ### Remark B.1 -/

example {γ : ℝ} (h₀ : 0 < γ) (h₁ : γ ≤ 1 / 2) : ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (D : PublicDebate 1)
    (J : RandomJudge D.Path n) (E : D.PaidBits),
      expect (uniform (Word n)) (fun z => |(D.protocol J).value z - bit (parity z)|) ≤ 1 / 2 - γ →
        c * √n ≤ E.cost + 1 :=
  uniform_inputs_one_round h₀ h₁

example {r : ℕ} (hr : 1 ≤ r) {γ : ℝ} (h₀ : 0 < γ) (h₁ : γ ≤ 1 / 2) : ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ) (D : PublicDebate r) (J : RandomJudge D.Path n) (E : D.PaidBits),
      expect (uniform (Word n)) (fun z => |(D.protocol J).value z - bit (parity z)|) ≤ 1 / 2 - γ →
        c * (n : ℝ) ^ (1 / (if r = 1 then 2 else 4 * r - 3 : ℕ) : ℝ) ≤ E.cost + 1 :=
  Unconditional.uniform_inputs hr h₀ h₁

/-! ### Proposition 5.3 -/

example {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4) :
    ∃ q c : ℕ, 1 ≤ q ∧ ∀ (n : ℕ) (K : Circuit n),
      ∃ Q : ProximityTest (Fin n) (fun W => K.eval W = true) δ q,
        Q.tape ≤ c * Nat.clog 2 (n + K.size + 2) ∧ Q.last + 1 ≤ (n + K.size + 2) ^ c :=
  exists_proximityTest hδ hδ'

/-! ### Lemma 4.1 and Example C.1 -/

example {N ℓ : ℕ} {V C H : Type} (S : Sketch N ℓ V C H) (v : V) (x x' : Word N) :
    S.Recovers v x x' ↔ ∃ j, x j ≠ x' j ∧ ∃ a, a = S.level (S.coarse v x) (S.coarse v x') ∧
      S.decode v (S.fine v a x) (S.fine v a x') = some (j, x j, x' j) := by
  simp only [exists_eq_left]
  rfl

example {η : ℝ} (h₀ : 0 < η) (h₁ : η < 1 / 2) : ∃ K : ℕ, ∀ N : ℕ, 1 ≤ N → ∃ m c f : ℕ,
    m ≤ K * Nat.clog 2 (2 * N) ∧ c ≤ K * Nat.clog 2 (2 * N) ∧ f ≤ K * Nat.clog 2 (2 * N) ∧
      ∃ S : Sketch N (Nat.clog 2 (2 * N)) (Word m) (Word c) (Word f), ∀ x x' : Word N, x ≠ x' →
        1 - η ≤ Pr (uniform (Word m)) {v | S.Recovers v x x'} :=
  finding_a_disagreement h₀ h₁

example : 2 * 21 * 224 + 34 = 9442 ∧ Nat.clog 2 (2 * 10 ^ 6) = 21 := ⟨rfl, SeedLength.levels⟩

example : ∃ S : Sketch (10 ^ 6) 21 (Word 9442) (Word 4704) (Word 7800),
    ∀ x x' : Word (10 ^ 6), x ≠ x' →
      1 - 1 / 40 ≤ Pr (uniform (Word 9442)) {v | S.Recovers v x x'} :=
  SeedLength.seed_length

/-! ### The two other cited results, as they are stated -/

open Machine in
example : StrongCanonicalPCPP ↔ ∀ (R : List Bool → List Bool → Bool) (n : List Bool → ℕ),
    PolyTime (fun x : List Bool × List Bool => R x.1 x.2) → PolyTime n →
    (∀ x y, R x y = true → y.length = n x) →
    ∃ (α : ℝ) (Q c : ℕ) (p : List Bool → ℕ) (canonical : List Bool × List Bool → List Bool)
      (V : List Bool × (List Bool × List Bool) → ℕ ⊕ Bool),
      0 < α ∧ PolyTime canonical ∧ PolyTime V ∧
      (∀ x, p x ≤ (x.length + 2) ^ c) ∧
      (∀ x y, R x y = true → (canonical (x, y)).length = p x) ∧
      (∀ x (ρ : Word (c * Nat.clog 2 (x.length + 2))) (a : List Bool) (i : ℕ), a.length < Q →
        V (x, (ρ.list, a)) = .inl i → i < n x + p x) ∧
      (∀ x y, R x y = true → ∀ ρ : Word (c * Nat.clog 2 (x.length + 2)),
        verdict (fun a => V (x, (ρ.list, a))) (fun i => (y ++ canonical (x, y)).getD i false) Q [] =
          true) ∧
      ∀ x (y : Word (n x)) (P : Word (p x)) (μ : ℝ), μ ≤ 1 →
        (∀ (y' : Word (n x)) (P' : Word (p x)), R x y'.list = true →
          P'.list = canonical (x, y'.list) → μ ≤ max (relDist y y') (relDist P P')) →
        α * μ ≤ Pr (uniform (Word (c * Nat.clog 2 (x.length + 2))))
          {ρ | verdict (fun a => V (x, (ρ.list, a)))
            (fun i => (y.list ++ P.list).getD i false) Q [] = false} := Iff.rfl

example : FormulaSensitivityBound ↔ ∃ C : ℝ, 0 < C ∧
    ∀ (n d : ℕ) (φ : WideFormula n) (F : Word n → Bool), (∀ x, φ.Eval x ↔ F x = true) → 1 ≤ d →
      φ.depth ≤ d + 1 →
        d * averageSensitivity F ^ (1 / d : ℝ) ≤ C * (d + Real.logb 2 (φ.size + 1)) := Iff.rfl

example {n : ℕ} (F : Word n → Bool) : averageSensitivity F =
    (∑ x, ((Finset.univ.filter fun j => F (Function.update x j !x j) ≠ F x).card : ℝ)) / 2 ^ n :=
  averageSensitivity_eq F

/-! ### Theorems 6.4 and 7.2 -/

example {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) :
    ∃ (M : ℕ) (K : ℝ), 1 ≤ M ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ (f : Problem N) (C : Circuit N), C.Decides f →
      ∃ (R : twoStageOrder M → Type) (_ : ∀ e, Finite (R e)) (_ : ∀ e, Nonempty (R e))
        (J : Judge (Debate.fullDisclosure (twoStageOrder M) R).Transcript N),
          ((Debate.fullDisclosure (twoStageOrder M) R).protocol J.toRandom).Correct f ε ∧
          ((Debate.fullDisclosure (twoStageOrder M) R).fixedFields.cost : ℝ) ≤
            K * (Real.logb 2 (N + 1) ^ 2 + Real.logb 2 (C.size + 2)) :=
  two_stages h₀ h₁

example {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) :
    ∃ (M : ℕ) (K : ℝ), 1 ≤ M ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ (f : Problem N) (C : Circuit N), C.Decides f →
      ∃ (D : Debate (threeStageOrder M)) (J : Judge D.Transcript N),
        (D.protocol J.toRandom).Correct f ε ∧
          (D.fixedFields.cost : ℝ) ≤ K * Real.logb 2 (N + C.size + 2) :=
  three_stages h₀ h₁

example {M : ℕ} (hM : 1 ≤ M) :
    (twoStageOrder M).height = 2 ∧ Nat.card (twoStageOrder M) = 2 + 2 * (6 * (3 * M)) ∧
      (threeStageOrder M).height = 3 :=
  ⟨height_twoStageOrder hM, card_twoStageOrder M, height_threeStageOrder hM⟩

/-! ### Theorems 1.1 and 2.6 -/

section

open Asymptotics Filter

/-- The common conclusion of the two theorems for a family of problems. -/
def Conclusion (f : ∀ N, Problem N) (ε : ℝ) : Prop :=
  (∀ r : ℕ, 1 ≤ r → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (D : PublicDebate r)
    (J : RandomJudge D.Path N) (E : D.PaidBits), (D.protocol J).Directional (f N) ε →
      c * (N : ℝ) ^ (1 / (if r = 1 then 2 else 4 * r - 3 : ℕ) : ℝ) ≤ E.cost) ∧
  (∃ (M : ℕ) (K : ℝ), (twoStageOrder M).height = 2 ∧ ∀ N : ℕ, 1 ≤ N →
    ∃ (R : twoStageOrder M → Type) (_ : ∀ e, Finite (R e)) (_ : ∀ e, Nonempty (R e))
      (J : Judge (Debate.fullDisclosure (twoStageOrder M) R).Transcript N),
        ((Debate.fullDisclosure (twoStageOrder M) R).protocol J.toRandom).Correct (f N) ε ∧
        ((Debate.fullDisclosure (twoStageOrder M) R).fixedFields.cost : ℝ) ≤
          K * Real.logb 2 (N + 1) ^ 2) ∧
  (fun N : ℕ => ((stagedCost 3 ε (f N)).toNat : ℝ)) =Θ[atTop]
    fun N : ℕ => Real.logb 2 ((N : ℝ) + 1)

theorem Conclusion.of_separated {T : Task} {ε : ℝ} (h : T.Separated ε) :
    Conclusion T.problem ε := ⟨h.public_rounds, h.two_stages, h.three_stages⟩

example (hs : SwitchingLemma 16) {ε : ℝ} (h₀ : 0 < ε)
    (h₁ : ε < 1 / 2) : Conclusion (fun N => .total (parity (N := N))) ε ∧
      ∀ θ : ℝ, 0 < θ → θ < 1 → Conclusion (fun N => .total (threshold (N := N) ⌈θ * N⌉₊)) ε :=
  (communication_at_fixed_depth hs h₀ h₁).imp (Conclusion.of_separated (T := .parity))
    fun h θ hθ₀ hθ₁ => Conclusion.of_separated (T := .threshold θ) (h θ hθ₀ hθ₁)

example (hs : SwitchingLemma 16) {ε : ℝ} (h₀ : 0 < ε)
    (h₁ : ε < 1 / 2) : Conclusion (fun N => (AuditEncoding.schedule (auditSize N) N).fixedTotals
      (2 * auditSize N - 1)) ε :=
  Conclusion.of_separated (exceeding_delegated_authority hs h₀ h₁)

/-! The same two theorems with every cited result proved. -/

example {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) :
    Conclusion (fun N => .total (parity (N := N))) ε ∧
      ∀ θ : ℝ, 0 < θ → θ < 1 → Conclusion (fun N => .total (threshold (N := N) ⌈θ * N⌉₊)) ε :=
  (Unconditional.communication_at_fixed_depth h₀ h₁).imp
    (Conclusion.of_separated (T := .parity))
    fun h θ hθ₀ hθ₁ => Conclusion.of_separated (T := .threshold θ) (h θ hθ₀ hθ₁)

example {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) :
    Conclusion (fun N => (AuditEncoding.schedule (auditSize N) N).fixedTotals
      (2 * auditSize N - 1)) ε :=
  Conclusion.of_separated (Unconditional.exceeding_delegated_authority h₀ h₁)

end

/-! ### Proposition A.2 -/

example {O : LabelledOrder} {N : ℕ} (D : Debate O) {f : Problem N}
    (J : RandomJudge D.Transcript N) (E : Encoding D.Transcript)
    (h : (D.protocol J).Directional f 0) :
    ∃ (D' : PublicDebate O.height) (J' : RandomJudge D'.Path N) (E' : D'.PaidBits),
      (D'.protocol J').Directional f 0 ∧ E'.cost ≤ E.cost := D.exists_public_of_exact J E h

/-! ### Proposition 7.3 -/

section

open Machine MeasureTheory
open scoped ENNReal

example {ε : ℝ} (X : ExplicitTwoStageParams ε) :
    (∃ (p : Machine.Program) (k : ℕ), ∀ {N : ℕ} [NeZero N] (C : Circuit N) (z : Word N)
      (mem : Memory),
      (∀ w, coinLaw {ω | ∃ t, p.Outputs mem (enc ((⟨N, C⟩ : Σ N, Circuit N), z.list)) ω t
          (enc w)} =
        ((uniform ((X.protocol C).format.HonestDraw X.M)).map
          fun ω => X.encodeMoves C ((X.protocol C).format.honest z ω)) w) ∧
      ∫⁻ ω, (p.time mem (enc ((⟨N, C⟩ : Σ N, Circuit N), z.list)) ω : ℝ≥0∞) ∂coinLaw ≤
        ((N + C.size + 2) ^ k : ℕ)) ∧
    PolyTime X.table ∧ PolyTime X.params ∧
    (∃ c, ∀ K, (X.table K).length ≤ (size K + 2) ^ c) ∧
    (∀ {N : ℕ} [NeZero N] (C : Circuit N) (a : ℕ),
      X.memory C a = (X.table ⟨N, C⟩).getD a false) ∧
    (∃ c, ∀ {N : ℕ} [NeZero N] (C : Circuit N),
      addrBitsOf (X.dictParams ⟨N, C⟩) ≤ c * (Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2))) ∧
    (∃ (p : Machine.Program) (c k : ℕ), ∀ {N : ℕ} [NeZero N] (C : Circuit N)
      (τ : ((X.protocol C).debate X.M).Transcript) (ω : Coins),
      ∃ out : List Bool × Bool × Bool,
        p.Outputs (X.memory C) (enc (X.params ⟨N, C⟩, X.view C τ)) ω
          (c * (Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2) + 1) ^ k) (enc out) ∧
        value out.1 = ((X.protocol C).judge.address τ).val ∧
        out.2.1 = (X.protocol C).judge.rule τ false ∧
        out.2.2 = (X.protocol C).judge.rule τ true) :=
  X.proposition_7_3

example {ε : ℝ} (X : ExplicitThreeStageParams ε) :
    (∃ (p : Machine.Program) (k : ℕ), ∀ {N : ℕ} [NeZero N] (C : Circuit N) (z : Word N)
      (mem : Memory),
      (∀ w, coinLaw {ω | ∃ t, p.Outputs mem (enc ((⟨N, C⟩ : Σ N, Circuit N), z.list)) ω t
          (enc w)} =
        ((uniform ((X.protocol C).format.HonestDraw X.M)).map
          fun ω => X.encodeMoves C ((X.protocol C).format.honest z ω)) w) ∧
      ∫⁻ ω, (p.time mem (enc ((⟨N, C⟩ : Σ N, Circuit N), z.list)) ω : ℝ≥0∞) ∂coinLaw ≤
        ((N + C.size + 2) ^ k : ℕ)) ∧
    PolyTime X.table ∧ PolyTime X.params ∧
    (∃ c, ∀ K, (X.table K).length ≤ (size K + 2) ^ c) ∧
    (∀ {N : ℕ} [NeZero N] (C : Circuit N) (a : ℕ),
      X.memory C a = (X.table ⟨N, C⟩).getD a false) ∧
    (∃ c, ∀ {N : ℕ} [NeZero N] (C : Circuit N),
      addrBitsOf (X.dictParams ⟨N, C⟩) ≤ c * (Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2))) ∧
    (∃ (p : Machine.Program) (c k : ℕ), ∀ {N : ℕ} [NeZero N] (C : Circuit N)
      (τ : ((X.protocol C).debate X.M).Transcript) (ω : Coins),
      ∃ out : List Bool × Bool × Bool,
        p.Outputs (X.memory C) (enc (X.params ⟨N, C⟩, X.view C τ)) ω
          (c * (Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2) + 1) ^ k) (enc out) ∧
        value out.1 = ((X.protocol C).judge.address τ).val ∧
        out.2.1 = (X.protocol C).judge.rule τ false ∧
        out.2.2 = (X.protocol C).judge.rule τ true) :=
  X.proposition_7_3

/-- "Sampling finite menus by rejection from the next power of two takes fewer than two attempts in
expectation." -/
example {K : ℕ} (hK : 0 < K) (o : ℕ) :
    ∫⁻ ω, (attempts K (Nat.clog 2 K) o ω + 1 : ℝ≥0∞) ∂coinLaw < 2 :=
  lintegral_attempts_lt_two hK o

end

/-! ### Theorem 1.2 -/

open Asymptotics Filter in
example (hF : FormulaSensitivityBound) {A : ℝ} (hA : 31 ≤ A) {T : Task} (hT : T.Interior) :
    (fun N : ℕ => ((⨅ (r : ℕ) (_ : PublicDebate.publicCost r 0 (T.problem N) ≤
      (⌊A * Real.logb 2 N⌋₊ : ℕ)), (r : ℕ∞)).toNat : ℝ)) =Θ[atTop]
        fun N : ℕ => Real.logb 2 (N : ℝ) := T.publicRoundCount_isTheta hF hT hA

example (hF : FormulaSensitivityBound) : ∃ c : ℝ, 0 < c ∧ ∀ N r : ℕ, 1 ≤ r →
    (r : ℝ) ≤ Real.logb 2 N →
      ((⌈c * (r * (N : ℝ) ^ (1 / r : ℝ))⌉₊ : ℕ) : ℕ∞) ≤
          PublicDebate.publicCost r 0 (.total (parity (N := N))) ∧
        PublicDebate.publicCost r 0 (.total (parity (N := N))) ≤
          (⌊4 * (r * (N : ℝ) ^ (1 / r : ℝ))⌋₊ : ℕ) := publicCost_parity hF

example (hF : FormulaSensitivityBound) : ∃ c : ℝ, 0 < c ∧ ∀ (N r : ℕ), 1 ≤ r →
    (r : ℝ) ≤ Real.logb 2 N → ∀ (D : PublicDebate r) (J : RandomJudge D.Path N) (E : D.PaidBits),
      (D.protocol J).Directional (.total parity) 0 →
        c * (r * (N : ℝ) ^ (1 / r : ℝ)) ≤ E.cost := parity_exact_le_cost hF

example {N r b : ℕ} [NeZero N] (hr : 1 ≤ r) (h : N ≤ b ^ r) :
    PublicDebate.publicCost r 0 (.total (parity (N := N))) ≤ (2 * r * b : ℕ) :=
  publicCost_parity_le hr h

/-! ### Theorem 8.2 -/

example (hs : SwitchingLemma 16) (hF : FormulaSensitivityBound)
    {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) : ∃ (O : LabelledOrder) (loc pub : Disclosure O),
      O.height = 2 ∧ (∀ e, pub e = Set.univ) ∧
      (∃ K : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ T : Task,
        loc.cost ε (T.problem N) ≤ (⌊K * Real.logb 2 (N + 1) ^ 2⌋₊ : ℕ)) ∧
      (∀ T : Task, T.Interior → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
        ((⌈c * (N : ℝ) ^ (1 / 5 : ℝ)⌉₊ : ℕ) : ℕ∞) ≤ pub.cost ε (T.problem N)) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 4 ≤ N → ∀ v ∈ ({loc, pub} : Set (Disclosure O)),
        ((⌈c * √N⌉₊ : ℕ) : ℕ∞) ≤ v.cost 0 (.total (parity (N := N))) ∧
          v.cost 0 (.total (parity (N := N))) ≤ (⌊8 * √N⌋₊ : ℕ) := by
  obtain ⟨M, h⟩ := changing_disclosure_alone hs hF h₀ h₁
  exact ⟨matchedOrder M, localRule M, publicRule M, h.1, fun _ => rfl, h.2⟩

/-! ### The rest of Theorem 9.2 and Example 9.5 -/

example {N : ℕ} (hN : 3 ≤ N) (G : (auditTask N).promise → ℝ) : expect (balanced hN) G =
    ((∑ x with weight x = auditSize N, G (auditRecord hN x)) /
        (2 * auditSize N - 1).choose (auditSize N) +
      (∑ x with weight x = auditSize N - 1, G (auditRecord hN x)) /
        (2 * auditSize N - 1).choose (auditSize N - 1)) / 2 := expect_balanced hN G

open Asymptotics Filter Protocol in
example (hs : SwitchingLemma 16) {r : ℕ} (hr : 1 ≤ r) (D : ∀ _ : ℕ, PublicDebate r)
    (J : ∀ N, RandomJudge (D N).Path (N + 3)) (E : ∀ N, (D N).PaidBits)
    (hcost : (fun N => ((E N).cost : ℝ)) =o[atTop]
      fun N => ((N + 3 : ℕ) : ℝ) ^ (1 / roundExponent r : ℝ)) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (nhds 0) ∧ ∀ (N H : ℕ) [NeZero H]
      (u : Fin H → ((D N).protocol (J N)).Policy (auditTask (N + 3)) .pos)
      (v : Fin H → ((D N).protocol (J N)).Policy (auditTask (N + 3)) .neg),
        |Protocol.error (balanced (show 3 ≤ N + 3 by omega)) (average u) (average v) - 1 / 2| ≤
          meanRegret (balanced (show 3 ≤ N + 3 by omega)) u v .pos +
            meanRegret (balanced (show 3 ≤ N + 3 by omega)) u v .neg + o N := by
  obtain ⟨o, ho, h⟩ := public_balanced_audits hs hr (l := atTop) (N := fun N => N + 3)
    (fun _ => by omega) (tendsto_add_atTop_nat 3) D J E hcost
  exact ⟨o, ho, fun N H _ u v => (h N H u v).1⟩

example {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) :
    ∃ (K : ℕ) (_ : NeZero K), K = ⌈1 / ε⌉₊ ∧ (1 : ℝ) / K ≤ ε ∧
      (∃ (M : ℕ) (A : ℝ), 1 ≤ M ∧ ∀ {N : ℕ} (hN : 3 ≤ N), ∃ (D : Debate (twoStageOrder M))
        (J : Judge D.Transcript N), (D.fixedFields.cost : ℝ) ≤ A * Real.logb 2 (N + 1) ^ 2 ∧
          WrongPairs hN K D J) ∧
      ∃ (M : ℕ) (A : ℝ), 1 ≤ M ∧ ∀ {N : ℕ} (hN : 3 ≤ N), ∃ (D : Debate (threeStageOrder M))
        (J : Judge D.Transcript N), (D.fixedFields.cost : ℝ) ≤ A * Real.logb 2 (N + 1) ∧
          WrongPairs hN K D J := zero_regret_on_balanced_audits h₀ h₁

/-! ### Appendix D -/

example {N : ℕ} [NeZero N] {a b : ℕ} (hab : a < b) {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) :
    ∃ (D : PublicDebate 2) (J : Judge D.Path N), D.IsBasic ∧
      (D.protocol J.toRandom).Correct (gapThreshold N a b) ε ∧ ∃ E : D.PaidBits,
        E.cost ≤ 2 * ⌈2 * ((N : ℝ) / (b - a : ℕ)) ^ 2 * Real.log (1 / ε)⌉₊ *
          (Nat.clog 2 N + 1) := two_round_sampling hab h₀ (by linarith)

example {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) :
    ∃ c K : ℝ, 0 < c ∧ ∀ N a b : ℕ, a < b → b ≤ N →
      c * Real.logb 2 (1 + N / (b - a : ℕ)) ≤ (freeCost ε (gapThreshold N a b)).toNat + 1 ∧
        ((freeCost ε (gapThreshold N a b)).toNat : ℝ) + 1 ≤
          K * Real.logb 2 (1 + N / (b - a : ℕ)) := by
  obtain ⟨c, K, hc, h⟩ := optimal_with_public_sample h₀ h₁
  refine ⟨c, K, hc, fun N a b hab hb => ?_⟩
  obtain ⟨-, hlow, hle, hup⟩ := h N a b hab hb
  exact ⟨hlow, (add_le_add_left (Nat.cast_le.mpr hle) 1).trans hup⟩

/-! ### The universal relation, as the paper cites it -/

example : UniversalRelationBound ↔ ∀ δ : ℝ, δ < 1 → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ P : URProtocol n, (∀ x y : Word n, x ≠ y → (∀ i, y i = true → x i = true) →
      Pr (uniform (Word P.coins)) {ρ | x (P.output ρ x y) = y (P.output ρ x y)} ≤ δ) →
    c * Real.logb 2 n ^ 2 ≤ P.cost := Iff.rfl

/-! ### Proposition 4.3 -/

example (hUR : UniversalRelationBound) {δ : ℝ} (hδ : δ < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (V : Type) [Fintype V] (μ : PMF V)
      (S S' : V → Word N → List Bool) (decode : V → List Bool → List Bool → Fin N),
      (∀ x x' : Word N, x ≠ x' → Pr μ {v | x (decode v (S v x) (S' v x')) =
        x' (decode v (S v x) (S' v x'))} ≤ δ) →
      c * Real.logb 2 N ^ 2 ≤ maxLength (fun a : V × Word N => S a.1 a.2) ∧
        c * Real.logb 2 N ^ 2 ≤ maxLength (fun a : V × Word N => S' a.1 a.2) :=
  summary_length hUR hδ

/-! ### Lemma 8.5 -/

example (hUR : UniversalRelationBound) {θ c : ℝ} (hθ : 0 < θ) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n t : ℕ, n₀ ≤ n → t ≤ n → θ * n ≤ t → θ * n ≤ (n - t : ℕ) →
      (∀ P : OneWay {x : Word n // weight x = t} {x : Word n // weight x = t - 1} n,
        (∀ u v, c ≤ Pr (P.output u v) {j | u.val j ≠ v.val j}) →
          K * Real.logb 2 n ^ 2 ≤ P.bits) ∧
      (∀ P : OneWay {x : Word n // weight x = t - 1} {x : Word n // weight x = t} n,
        (∀ u v, c ≤ Pr (P.output u v) {j | u.val j ≠ v.val j}) →
          K * Real.logb 2 n ^ 2 ≤ P.bits) :=
  layer_lower_bound hUR hθ hc

/-! ### Proposition 8.6 -/

example {O : LabelledOrder} (D : Debate O) {Z : Type} {i : Advocate} (w : Z → D.MixedPolicy i) :
    D.leakage w = ∑ a, ⨆ z, ((w z).map D.opening a).toReal := rfl

example {O : LabelledOrder} (D : Debate O) {Z : Type} [Finite Z] [Nonempty Z] {i : Advocate}
    (w : Z → D.MixedPolicy i) :
    1 ≤ D.leakage w ∧ (D.leakage w = 1 ↔ ∀ z z', (w z).map D.opening = (w z').map D.opening) :=
  ⟨D.one_le_leakage w, D.leakage_eq_one_iff w⟩

example (hUR : UniversalRelationBound) {T : Task} (hT : T.Interior) {ε : ℝ} (hε : ε < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {O : LabelledOrder} (D : Debate O), O.height ≤ 2 →
      ∀ (J : Judge D.Transcript N) (E : Encoding D.Transcript),
        (D.protocol J.toRandom).Directional (T.problem N) ε →
        (∃ w : ∀ i, T.records N i → D.MixedPolicy i, ∀ i (z : T.records N i),
          (D.protocol J.toRandom).SecuresWith z.val i i.answer ε (w i z)) ∧
        ∀ w : ∀ i, T.records N i → D.MixedPolicy i, (∀ i (z : T.records N i),
          (D.protocol J.toRandom).SecuresWith z.val i i.answer ε (w i z)) →
          ∀ i : Advocate, c * Real.logb 2 N ^ 2 ≤ Real.logb 2 (Nat.card (D.FirstTuple i)) +
              ⌈D.leakage (w i.opp)⌉₊ * Real.logb 2 (Nat.card (D.SecondTuple i)) + 1 ∧
            c * Real.logb 2 N ^ 2 ≤ (E.cost + 1) * D.leakage (w i.opp) :=
  Task.opening_tradeoff_directional hUR hT hε

/-! ### Maximal leakage, the remark before Proposition 8.6 -/

example {X Y : Type} (π : PMF X) (κ : X → PMF Y) : maximalLeakage π κ =
    sSup {r | ∃ (U : Type) (_ : Fintype U) (k : X → PMF U) (e : Y → PMF U),
      r = Real.logb 2 ((expect π fun x => expect (k x) fun u => expect (κ x) fun y =>
        (e y u).toReal) / ⨆ u, ((π.bind k) u).toReal)} := rfl

example {X Y : Type} [Finite X] [Fintype Y] (π : PMF X) (κ : X → PMF Y) :
    maximalLeakage π κ = Real.logb 2 (∑ y, ⨆ x : {x // π x ≠ 0}, (κ x.val y).toReal) :=
  maximalLeakage_eq π κ

example {O : LabelledOrder} (D : Debate O) {Z : Type} [Finite Z] {i : Advocate}
    (w : Z → D.MixedPolicy i) (π : PMF Z) (hπ : ∀ z, π z ≠ 0) :
    maximalLeakage π (fun z => (w z).map D.opening) = Real.logb 2 (D.leakage w) :=
  D.maximalLeakage_openingLaw w π hπ

/-! ### Definition 8.7 and Theorem 8.8 -/

example {N k : ℕ} (P : Batches N k) (z : Word N) (p : ∀ i, P.Plan i) :
    P.protocol.verdict z p = P.law.map fun ω =>
      P.rule ω (P.run ω p) (z (P.address ω (P.run ω p))) := rfl

example {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) :
    (∃ (n : ℕ) (K : ℝ), ∀ {N : ℕ}, 1 ≤ N → ∀ (f : Problem N) (C : Circuit N), C.Decides f →
      ∃ P : Batches N 1, Nat.card P.Copy = n ∧ P.protocol.Correct f ε ∧
        (P.fixedFields.cost : ℝ) ≤ K * (Real.logb 2 (N + 1) ^ 2 + Real.logb 2 (C.size + 2))) ∧
    ∃ (n : ℕ) (K : ℝ), ∀ {N : ℕ}, 1 ≤ N → ∀ (f : Problem N) (C : Circuit N), C.Decides f →
      ∃ P : Batches N 2, Nat.card P.Copy = n ∧ P.protocol.Correct f ε ∧
        (P.fixedFields.cost : ℝ) ≤ K * Real.logb 2 (N + C.size + 2) :=
  ⟨one_batch h₀ h₁, two_batches h₀ h₁⟩

example (hUR : UniversalRelationBound) {T : Task} (hT : T.Interior) {ε : ℝ} (hε : ε < 1 / 2) :
    (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (P : Batches N 1) (E : Encoding P.Interaction),
      P.protocol.Directional (T.problem N) ε → c * Real.logb 2 N ^ 2 ≤ E.cost + 1) ∧
    ∀ {N k : ℕ}, 3 ≤ N → ∀ (P : Batches N k) (E : Encoding P.Interaction),
      P.protocol.Directional (T.problem N) ε → (1 - 2 * ε) * (N / 9) ≤ 2 ^ (E.cost + 1) - 1 :=
  ⟨Task.one_batch_lower hUR hT hε, fun hN P E h => Task.batches_lower hT hN P E h⟩

open Asymptotics Filter in
example (hUR : UniversalRelationBound) {ε : ℝ} (h₀ : 0 < ε)
    (h₁ : ε < 1 / 2) {T : Task} (hT : T.Interior) :
    ((fun N : ℕ => ((batchCost 1 ε (T.problem N)).toNat : ℝ)) =Θ[atTop]
      fun N : ℕ => Real.logb 2 ((N : ℝ) + 1) ^ 2) ∧
    ((fun N : ℕ => ((batchCost 2 ε (T.problem N)).toNat : ℝ)) =Θ[atTop]
      fun N : ℕ => Real.logb 2 ((N : ℝ) + 1)) :=
  Task.batch_optimum hUR h₀ h₁ hT

example {N k : ℕ} (ε : ℝ) (f : Problem N) : batchCost k ε f =
    ⨅ (P : Batches N k) (_ : P.protocol.Correct f ε) (E : Encoding P.Interaction),
      (E.cost : ℕ∞) := rfl

/-! ### Milestone 10: the switching lemma, proved -/

example : SwitchingLemma 16 := switching_lemma

example {T : Task} (hT : T.Interior) {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (h₀ : 0 ≤ ε)
    (hε : ε < 1 / 2) : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (D : PublicDebate r)
      (J : RandomJudge D.Path N) (E : D.PaidBits), (D.protocol J).Directional (T.problem N) ε →
        c * (N : ℝ) ^ (1 / roundExponent r : ℝ) ≤ E.cost :=
  Unconditional.Task.rpow_le_cost hT hr h₀ hε

/-! ### Milestone 10: the universal relation, proved -/

example : UniversalRelationBound := universal_relation_bound

example {T : Task} (hT : T.Interior) {ε : ℝ} (hε : ε < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (P : Batches N 1) (E : Encoding P.Interaction),
      P.protocol.Directional (T.problem N) ε → c * Real.logb 2 N ^ 2 ≤ E.cost + 1 :=
  Unconditional.Task.one_batch_lower hT hε

open Asymptotics Filter in
example {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) {T : Task}
    (hT : T.Interior) :
    ((fun N : ℕ => ((batchCost 1 ε (T.problem N)).toNat : ℝ)) =Θ[atTop]
      fun N : ℕ => Real.logb 2 ((N : ℝ) + 1) ^ 2) ∧
    ((fun N : ℕ => ((batchCost 2 ε (T.problem N)).toNat : ℝ)) =Θ[atTop]
      fun N : ℕ => Real.logb 2 ((N : ℝ) + 1)) :=
  Unconditional.Task.batch_optimum h₀ h₁ hT

/-! ### The remark after Proposition 8.6 -/

example {N : ℕ} {g : Word N → Bool} (P : TwoStage N g) (M : ℕ) [NeZero M] [NeZero P.q]
    {Z : Set (Word N)} [Nonempty Z] (hZ : ∀ z ∈ Z, ∀ z' ∈ Z, g z = g z') (i : Advocate) :
    (P.debate M).leakage (fun z : Z => P.policy M z.val i) = 1 :=
  P.leakage_policy M hZ i

example {T : Task} (hT : T.Interior) {ε : ℝ} (hε : ε < 1 / 2) {A : ℝ} (hA : 0 ≤ A) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {O : LabelledOrder} (D : Debate O), O.height ≤ 2 →
      ∀ (J : Judge D.Transcript N) (E : Encoding D.Transcript)
        (w : ∀ i, T.records N i → D.MixedPolicy i),
        (∀ i (z : T.records N i),
          (D.protocol J.toRandom).SecuresWith z.val i i.answer ε (w i z)) →
          (E.cost : ℝ) ≤ A * Real.logb 2 N → ∀ i : Advocate,
            c * Real.logb 2 N ≤ D.leakage (w i) :=
  Unconditional.Task.leakage_of_logarithmic_cost hT hε hA

example {T : Task} (hT : T.Interior) {ε : ℝ} (hε : ε < 1 / 2) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {O : LabelledOrder} (D : Debate O), O.height ≤ 2 →
      ∀ (J : Judge D.Transcript N) (E : Encoding D.Transcript)
        (w : ∀ i, T.records N i → D.MixedPolicy i),
        (∀ i (z : T.records N i),
          (D.protocol J.toRandom).SecuresWith z.val i i.answer ε (w i z)) →
          (E.cost : ℝ) ≤ A * Real.logb 2 N → ∀ (i : Advocate) (π : PMF (T.records N i)),
            (∀ z, π z ≠ 0) → Real.logb 2 (Real.logb 2 N) - C ≤
              maximalLeakage π fun z => (w i z).map D.opening :=
  Unconditional.Task.maximalLeakage_of_logarithmic_cost hT hε hA

/-! ### Milestone 10: Rossman's bound, proved -/

example : FormulaSensitivityBound := Rossman.formula_sensitivity_bound

example {n d : ℕ} (hd : 1 ≤ d) : Rossman.TailBound n d := Rossman.tailBound hd

example {n : ℕ} {p : ℝ} (h₀ : 0 ≤ p) (hp : p ≤ 1 / 2) (c : Bool) {ι : Type} [Fintype ι]
    (φ : ι → WideFormula n) :
    ∑ θ : Switching.Partial n, Switching.W p θ *
        (Rossman.treeDepth (fun x => (WideFormula.gate c ι φ).Eval (Switching.fill θ x)) : ℝ) ^ 2 ≤
      32 * ((WideFormula.gate c ι φ).size : ℝ) ^ 3 :=
  Rossman.sum_W_treeDepth_sq h₀ hp c φ

example : ∃ c : ℝ, 0 < c ∧ ∀ (N r : ℕ), 1 ≤ r → (r : ℝ) ≤ Real.logb 2 N →
    ∀ (D : PublicDebate r) (J : RandomJudge D.Path N) (E : D.PaidBits),
      (D.protocol J).Directional (.total parity) 0 →
        c * (r * (N : ℝ) ^ (1 / r : ℝ)) ≤ E.cost :=
  Unconditional.parity_exact_le_cost

open Asymptotics Filter in
example {T : Task} (hT : T.Interior) {A : ℝ} (hA : 31 ≤ A) :
    (fun N : ℕ => ((publicRoundCount ⌊A * Real.logb 2 N⌋₊ 0 (T.problem N)).toNat : ℝ)) =Θ[atTop]
      fun N : ℕ => Real.logb 2 (N : ℝ) :=
  Unconditional.Task.publicRoundCount_isTheta hT hA

/-! ### Axiom audit -/

open private runM collectAndGet from Lean.Util.CollectAxioms in
/-- The axioms used by each of the given declarations. This is `Lean.collectAxiomsCore`, with one
cache for all of them. -/
def collectAll (env : Lean.Environment) (decls : Array Lean.Name) :
    Array Lean.CollectedAxioms :=
  runM env (decls.mapM collectAndGet)

run_cmd do
  let env := (← Lean.getEnv).setExporting false
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let decls := env.constants.toList.toArray.filterMap fun (decl, _) =>
    if (Lean.privateToUserName decl).getRoot == `TrulyConcurrentDebate then some decl else none
  if decls.size < 100 then
    throwError "The audit only found {decls.size} declarations."
  for decl in decls, result in collectAll env decls do
    unless result.unresolved.isEmpty do
      throwError "The proofs behind {decl} are not loaded."
    for axiomName in result.axioms do
      unless allowed.contains axiomName do
        throwError "{decl} depends on unexpected axiom {axiomName}"
  Lean.logInfo m!"Axiom audit passed for {decls.size} project declarations."
