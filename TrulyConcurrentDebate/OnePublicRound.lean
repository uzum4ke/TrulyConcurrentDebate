module

public import TrulyConcurrentDebate.PublicBound

/-!
# One public round

Theorem 3.1 and Corollary 3.7 for `r = 1`. With one public round, `Ω(√N)` bits are necessary. No
result from the literature is assumed.
-/

@[expose] public section

open Real

namespace TrulyConcurrentDebate

open PublicDebate

/-- The proof of Theorem 3.1 for `r = 1`. "For `r = 1` every matrix entry depends on at most one
bit. Thus Lemma 3.6 gives `n = O_γ(b²)`." With `Q` adaptive reads an entry has an upper certificate
of size at most `Q`. -/
theorem layerBound_one_round (Q : ℕ) : LayerBound 1 Q 2 := by
  intro γ h₀ h₁
  have hβ : 0 < γ / (4 * (1 : ℕ)) := by positivity
  obtain ⟨c, hc, hclog⟩ := exists_clog_drawCount_le hβ
  have hcount := countConstant_pos (half_pos h₀) (by linarith)
  obtain ⟨C, hC, habs⟩ :=
    exists_absorb_log 2 (countConstant (γ / 2) * (max 1 Q : ℕ) * (2 * c) ^ 2)
  refine ⟨C, hC, fun n D J E hgap => habs n _ (by linarith [E.cost.cast_nonneg (α := ℝ)]) ?_⟩
  obtain ⟨G, hG, hgap', -⟩ := exists_basicGame le_rfl D J E h₀ hgap
  obtain ⟨b, hb⟩ : ∃ b, b = E.cost + 1 + Nat.clog 2 (drawCount n (γ / (4 * (1 : ℕ)))) := ⟨_, rfl⟩
  have hmenu : G.debate.MenusLE (2 ^ b) := hG.mono (by
    rw [hb, pow_add 2 (E.cost + 1)]
    exact Nat.mul_le_mul_left _ (Nat.le_pow_clog one_lt_two _))
  obtain ⟨A, C, _, _, _, _, next, hA, hC', -, hval⟩ :=
    G.exists_first_move Nat.one_le_two_pow hmenu
  choose t ht using fun a c => (next a c).exists_rule
  have hW : G.value (fun z t => bit (t.eval z)) =
      fun z => matrixValue fun a c => bit ((t a c).eval z) := funext fun z => by
    rw [hval]
    exact congrArg matrixValue (funext fun a => funext fun c => ht a c _ z)
  rw [hW] at hgap'
  have hn := counting_determined_coordinates (b := b) (v := max 1 Q) (half_pos h₀) (by linarith)
    (by omega) (le_max_left _ _) hA hC' (W := fun z a c => bit ((t a c).eval z))
    (fun z a c => by cases (t a c).eval z <;> simp) (fun z a c => by cases (t a c).eval z <;> simp)
    (fun a c y => ⟨(t a c).reads y, fun x hx =>
      (congrArg bit ((t a c).eval_eq_of_reads hx)).le,
      ((t a c).card_reads_le y).trans (le_max_right _ _)⟩) hgap'
  refine hn.trans ?_
  rw [mul_assoc (countConstant (γ / 2) * ((max 1 Q : ℕ) : ℝ)), ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2) (by positivity)
  have hL : 0 ≤ log ((n : ℝ) + 1) := log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hB : (0 : ℝ) ≤ E.cost := Nat.cast_nonneg _
  have := hclog n
  rw [hb]
  push_cast
  push_cast at this
  nlinarith

/-- **Theorem 3.1** (two adjacent layers) for `r = 1`. Let `V` be the value of any public game of
cost `B` in at most one round with at most one terminal source read, with public lotteries and
private terminal randomness allowed. If `D_n(V) ≥ γ` then `n = O_γ((B+1)²)`. -/
theorem two_adjacent_layers_one_round {γ : ℝ} (h₀ : 0 < γ) (h₁ : γ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (D : PublicDebate 1) (J : RandomJudge D.Path n) (E : D.PaidBits),
      γ ≤ layerGap (D.protocol J).value → (n : ℝ) ≤ C * ((E.cost : ℝ) + 1) ^ 2 :=
  layerBound_one_round 1 γ h₀ h₁

theorem sqrt_le_of_le_mul_sq {C x X : ℝ} (hC : 0 < C) (hX : 0 ≤ X) (h : x ≤ C * X ^ 2) :
    (√C)⁻¹ * √x ≤ X := by
  rw [← div_eq_inv_mul, div_le_iff₀ (sqrt_pos.mpr hC), mul_comm]
  refine (sqrt_le_sqrt h).trans_eq ?_
  rw [sqrt_mul hC.le, sqrt_sq hX]

/-- **Corollary 3.7** for `r = 1`, parity. The directional guarantee in at most one public round
requires `B + 1 = Ω_ε(√N)`, even with public lotteries and private terminal randomness. -/
theorem parity_one_round {ε : ℝ} (h₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (D : PublicDebate 1) (J : RandomJudge D.Path N) (E : D.PaidBits),
      (D.protocol J).Directional (.total parity) ε → c * √N ≤ E.cost + 1 := by
  obtain ⟨C, hC, h⟩ := (layerBound_one_round 1).parity h₀ hε
  exact ⟨(√C)⁻¹, by positivity, fun N D J E hf =>
    sqrt_le_of_le_mul_sq hC (by positivity) (h N D J E hf)⟩

/-- **Corollary 3.7** for `r = 1`, separated thresholds. The directional guarantee on `F_{a,b}` in
at most one public round requires `B + 1 = Ω_ε(√m)` with `m = 1 + ⌊min(a, N−b)/(b−a)⌋`. -/
theorem gapThreshold_one_round {ε : ℝ} (h₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N a b : ℕ), a < b → b ≤ N → ∀ (D : PublicDebate 1)
      (J : RandomJudge D.Path N) (E : D.PaidBits),
        (D.protocol J).Directional (gapThreshold N a b) ε →
          c * √(separation N a b) ≤ E.cost + 1 := by
  obtain ⟨C, hC, h⟩ := (layerBound_one_round 1).gapThreshold h₀ hε
  exact ⟨(√C)⁻¹, by positivity, fun N a b hab hb D J E hf =>
    sqrt_le_of_le_mul_sq hC (by positivity) (h N a b hab hb D J E hf)⟩

/-- **Corollary 3.8** for `r = 1`. The bound `n = O_γ((B+1)²)` still holds when the judge can make
any fixed number `Q` of adaptive reads of original bits after the debate. The constant depends on
`Q`. -/
theorem several_terminal_reads_one_round (Q : ℕ) {γ : ℝ} (h₀ : 0 < γ) (h₁ : γ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (D : PublicDebate 1) (J : ReadingJudge D.Path n Q) (E : D.PaidBits),
      γ ≤ layerGap (D.readingProtocol J).value → (n : ℝ) ≤ C * ((E.cost : ℝ) + 1) ^ 2 :=
  layerBound_one_round Q γ h₀ h₁

/-- The public bound `Ω(√N)` of **Theorem 1.1** and **Theorem 2.6** for one round. It holds for
parity, for thresholds at a fixed interior fraction, and for the spending audits with fixed
totals. -/
theorem Task.sqrt_le_cost_one_round {T : Task} (hT : T.Interior) {ε : ℝ} (h₀ : 0 ≤ ε)
    (hε : ε < 1 / 2) : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 3 ≤ N → ∀ (D : PublicDebate 1)
      (J : RandomJudge D.Path N) (E : D.PaidBits),
        (D.protocol J).Directional (T.problem N) ε → c * √N ≤ E.cost + 1 := by
  obtain ⟨C, hC, h⟩ := (layerBound_one_round 1).task hT h₀ hε
  exact ⟨(√C)⁻¹, by positivity, fun N hN D J E hf =>
    sqrt_le_of_le_mul_sq hC (by positivity) (h N hN D J E hf)⟩

end TrulyConcurrentDebate
