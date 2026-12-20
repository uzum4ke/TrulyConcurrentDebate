module

public import TrulyConcurrentDebate.Certificates
public import TrulyConcurrentDebate.ExactPublic
public import TrulyConcurrentDebate.Lottery
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# From a layer bound to parity, thresholds and audits

The parts of §3 that do not depend on the number of rounds: how many bits a terminal rule reads,
the first move of a game, the absorption of `log(n+1)` at the end of the proof of Theorem 3.1, and
the derivation of Corollary 3.7 and of the public bounds in Theorems 1.1 and 2.6 from Theorem 3.1.
-/

@[expose] public section

open Real Filter

namespace TrulyConcurrentDebate

/-- The exponent `a_r` of (1.1): `a_1 = 2` and `a_r = 4r − 3` for `r ≥ 2`. -/
def roundExponent (r : ℕ) : ℕ := if r = 1 then 2 else 4 * r - 3

theorem one_le_roundExponent {r : ℕ} (hr : 1 ≤ r) : 1 ≤ roundExponent r := by
  unfold roundExponent
  split_ifs <;> omega

/-! ### Adaptive reads -/

namespace ReadTree

variable {n N : ℕ} {T : Type}

/-- "The bits read along the realised path." -/
def reads (z : Word n) : {Q : ℕ} → ReadTree n T Q → Finset (Fin n)
  | 0, _ => ∅
  | _ + 1, t => insert t.1 (reads z (t.2 (z t.1)))

theorem card_reads_le (z : Word n) : {Q : ℕ} → (t : ReadTree n T Q) → (t.reads z).card ≤ Q
  | 0, _ => le_rfl
  | _ + 1, t => (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ (card_reads_le z (t.2 (z t.1))))

theorem eval_eq_of_reads {x z : Word n} : {Q : ℕ} → (t : ReadTree n T Q) →
    (∀ j ∈ t.reads z, x j = z j) → t.eval x = t.eval z
  | 0, _, _ => rfl
  | _ + 1, t, h => by
    have h₁ : x t.1 = z t.1 := h _ (Finset.mem_insert_self _ _)
    change eval x (t.2 (x t.1)) = eval z (t.2 (z t.1))
    rw [h₁]
    exact eval_eq_of_reads (t.2 (z t.1)) fun j hj => h j (Finset.mem_insert_of_mem hj)

/-- "Each simulated read still uses at most one original bit." The rule for `x` that simulates a
rule for the encoded record `z(x)`. -/
def pullback [NeZero n] (σ : Substitution n N) : {Q : ℕ} → ReadTree N T Q → ReadTree n T Q
  | 0, t => t
  | _ + 1, t => match σ t.1 with
    | .const b => (0, fun _ => pullback σ (t.2 b))
    | .bit i c => (i, fun v => pullback σ (t.2 (xor v c)))

theorem eval_pullback [NeZero n] (σ : Substitution n N) (x : Word n) : {Q : ℕ} →
    (t : ReadTree N T Q) → (t.pullback σ).eval x = t.eval (σ.apply x)
  | 0, _ => rfl
  | _ + 1, t => by
    change _ = eval (σ.apply x) (t.2 ((σ t.1).eval x))
    rw [pullback]
    cases σ t.1 with
    | const b => exact eval_pullback σ x (t.2 b)
    | bit i c => exact eval_pullback σ x (t.2 (xor (x i) c))

end ReadTree

namespace PublicDebate

variable {r n N Q : ℕ}

theorem readingProtocol_pullback [NeZero n] (D : PublicDebate r) (σ : Substitution n N)
    (J : ReadingJudge D.Path N Q) :
    D.readingProtocol (fun h => (J h).map (ReadTree.pullback σ)) =
      (D.readingProtocol J).pullback σ.apply := by
  have h (x : Word n) (h : D.Path) : ((J h).map (ReadTree.pullback σ)).map (ReadTree.eval x) =
      (J h).map (ReadTree.eval (σ.apply x)) := by
    rw [PMF.map_comp]
    exact congrArg (fun f => PMF.map f (J h)) (funext (ReadTree.eval_pullback σ x))
  simp only [readingProtocol, Protocol.pullback, h]

end PublicDebate

/-! ### The first move of a game without chance moves -/

namespace BasicGame

variable {Λ : Type}

theorem exists_rule (G : BasicGame Λ 0) :
    ∃ t, ∀ {X : Type} (ev : X → Λ → ℝ) (x : X), G.value ev x = ev x t := by
  obtain ⟨D, hD, J⟩ := G
  cases D with
  | stop => exact ⟨J (), fun _ _ => rfl⟩
  | lottery => exact hD.elim

/-- The value of a game is the value of the matrix of its continuation games after the first pair
of moves. "Pad early stops by singleton moves." -/
theorem exists_first_move {r M : ℕ} (hM : 1 ≤ M) (G : BasicGame Λ (r + 1))
    (hG : G.debate.MenusLE M) :
    ∃ (A C : Type) (_ : Finite A) (_ : Nonempty A) (_ : Finite C) (_ : Nonempty C)
      (next : A → C → BasicGame Λ r), Nat.card A ≤ M ∧ Nat.card C ≤ M ∧
        (∀ a c, (next a c).debate.MenusLE M) ∧ ∀ {X : Type} (ev : X → Λ → ℝ) (x : X),
          G.value ev x = matrixValue fun a c => (next a c).value ev x := by
  obtain ⟨D, hD, J⟩ := G
  cases D with
  | stop =>
    refine ⟨Unit, Unit, inferInstance, inferInstance, inferInstance, inferInstance,
      fun _ _ => ⟨.stop, trivial, fun _ => J ()⟩, by simpa using hM, by simpa using hM,
      fun _ _ => trivial, fun ev x => (matrixValue_const _).symm⟩
  | round A C next =>
    exact ⟨A, C, inferInstance, inferInstance, inferInstance, inferInstance,
      fun a c => ⟨next a c, hD a c, fun h => J ⟨a, c, h⟩⟩, hG.1, hG.2.1, hG.2.2, fun _ _ => rfl⟩
  | lottery => exact hD.elim

end BasicGame

/-! ### Absorbing the logarithm -/

/-- "`log(n+1) = o(n^{1/a_r})`, so the logarithm can be absorbed for sufficiently large `n`." -/
theorem exists_absorb_log (a : ℕ) (C : ℝ) : ∃ C' : ℝ, 0 < C' ∧ ∀ (n : ℕ) (X : ℝ), 1 ≤ X →
    (n : ℝ) ≤ C * (X + log (n + 1)) ^ a → (n : ℝ) ≤ C' * X ^ a := by
  set K := max C 0 * 2 ^ a with hK
  have hK₀ : 0 ≤ K := by positivity
  have hlim : ∀ᶠ n : ℕ in atTop, K * log ((n : ℝ) + 1) ^ a < n := by
    have h₁ : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h₂ := h₁.eventually ((isLittleO_pow_log_id_atTop (n := a)).bound
      (show 0 < (4 * (K + 1))⁻¹ by positivity))
    filter_upwards [h₂, eventually_ge_atTop 1] with n hn hn₁
    have hn₁' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn₁
    have hlog : 0 ≤ log ((n : ℝ) + 1) ^ a := pow_nonneg (log_nonneg (by linarith)) a
    rw [norm_of_nonneg hlog, id_eq, norm_of_nonneg (by positivity), ← div_eq_inv_mul,
      le_div_iff₀ (by positivity)] at hn
    nlinarith
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hlim
  refine ⟨K + n₀ + 1, by positivity, fun n X hX h => ?_⟩
  have hXa : 1 ≤ X ^ a := one_le_pow₀ hX
  have hlog : 0 ≤ log ((n : ℝ) + 1) := log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  by_cases hn : n₀ ≤ n
  · have hlt := hn₀ n hn
    have hle : (n : ℝ) ≤ K * max X (log (n + 1)) ^ a := by
      refine h.trans ?_
      rw [hK, mul_assoc, ← mul_pow]
      refine (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)).trans ?_
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) ?_ a) (le_max_right _ _)
      linarith [le_max_left X (log (n + 1)), le_max_right X (log ((n : ℝ) + 1))]
    rcases le_total (log ((n : ℝ) + 1)) X with hX' | hX'
    · rw [max_eq_left hX'] at hle
      refine hle.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      linarith [(Nat.cast_nonneg n₀ : (0 : ℝ) ≤ n₀)]
    · rw [max_eq_right hX'] at hle
      exact absurd (hle.trans_lt hlt) (lt_irrefl _)
  · have : (n : ℝ) ≤ n₀ := Nat.cast_le.mpr (by omega)
    nlinarith

/-- `log K` is at most a constant times `1 + log(n+1)` in Appendix B. -/
theorem exists_clog_drawCount_le {β : ℝ} (hβ : 0 < β) : ∃ c : ℝ, 1 ≤ c ∧ ∀ n : ℕ,
    (Nat.clog 2 (PublicDebate.drawCount n β) : ℝ) ≤ c * (1 + log (n + 1)) := by
  have hlog : 0 < log 2 := log_pos one_lt_two
  have hlog₁ : log 2 < 1 := by linarith [log_two_lt_d9]
  have hL : 0 ≤ log (1 / β ^ 2 + 1) := log_nonneg (by linarith [show 0 < 1 / β ^ 2 by positivity])
  refine ⟨1 + (1 + log (1 / β ^ 2 + 1)) / log 2, by
    linarith [show 0 ≤ (1 + log (1 / β ^ 2 + 1)) / log 2 by positivity], fun n => ?_⟩
  set K := PublicDebate.drawCount n β
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlogn : 0 ≤ log ((n : ℝ) + 1) := log_nonneg (by linarith)
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (listLength_pos n hβ)
  have hK : (K : ℝ) ≤ (n + 1) * (1 / β ^ 2 + 1) := by
    have h₁ := (Nat.ceil_lt_add_one (show 0 ≤ ((n + 1) * log 2 + 1) / (2 * β ^ 2) by
      positivity)).le
    refine (show (K : ℝ) ≤ _ from h₁).trans ?_
    have h₂ : ((n + 1) * log 2 + 1) / (2 * β ^ 2) ≤ 2 * (n + 1) / (2 * β ^ 2) :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have h₃ : 2 * ((n : ℝ) + 1) / (2 * β ^ 2) = (n + 1) * (1 / β ^ 2) := by field_simp
    rw [h₃] at h₂
    linarith
  have hclog : ((Nat.clog 2 K : ℝ) - 1) * log 2 ≤ log K := by
    by_cases hK₁ : 1 < K
    · have h₁ := Nat.pow_pred_clog_lt_self 2 hK₁
      have hpos := Nat.clog_pos one_lt_two hK₁
      have h₂ : (((Nat.clog 2 K).pred : ℕ) : ℝ) = Nat.clog 2 K - 1 := by
        rw [Nat.pred_eq_sub_one, Nat.cast_sub hpos, Nat.cast_one]
      rw [← h₂, ← log_pow]
      exact log_le_log (by positivity) (by exact_mod_cast h₁.le)
    · rw [Nat.clog_of_right_le_one (by omega)]
      have : 0 ≤ log K := log_natCast_nonneg K
      push_cast
      linarith
  have hlogK : log K ≤ log (n + 1) + log (1 / β ^ 2 + 1) := by
    rw [← log_mul (by positivity) (by positivity)]
    exact log_le_log hKpos hK
  have h₁ : (Nat.clog 2 K : ℝ) ≤ 1 + (log (n + 1) + log (1 / β ^ 2 + 1)) / log 2 := by
    have := (le_div_iff₀ hlog).mpr (hclog.trans hlogK)
    linarith
  refine h₁.trans ?_
  have h₂ : (log (n + 1) + log (1 / β ^ 2 + 1)) / log 2 ≤
      (1 + log (1 / β ^ 2 + 1)) / log 2 * (1 + log (n + 1)) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hL hlogn]) hlog.le
  nlinarith

/-! ### The statement of Theorem 3.1 -/

/-- The assertion of Theorem 3.1 for games of at most `r` rounds and at most `Q` adaptive reads,
with the exponent `a`. If `D_n(V) ≥ γ` then `n = O_{r,Q,γ}((B+1)^a)`. -/
def LayerBound (r Q a : ℕ) : Prop :=
  ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (D : PublicDebate r)
    (J : ReadingJudge D.Path n Q) (E : D.PaidBits), γ ≤ layerGap (D.readingProtocol J).value →
      (n : ℝ) ≤ C * ((E.cost : ℝ) + 1) ^ a

/-! ### Pulling back a decision that separates the middle layers -/

theorem layerGap_of_separated {n : ℕ} {V : Word n → ℝ} {ε : ℝ} (c : Bool)
    (h₁ : ∀ x, weight x = mid n → |V x - bit c| ≤ ε)
    (h₂ : ∀ x, weight x = mid n - 1 → |V x - bit (!c)| ≤ ε) : 1 - 2 * ε ≤ layerGap V := by
  have hle : mid n - 1 ≤ n := (Nat.sub_le _ _).trans mid_le
  have key (k : ℕ) (hk : k ≤ n) (b : Bool) (h : ∀ x, weight x = k → |V x - bit b| ≤ ε) :
      |layerMean k V - bit b| ≤ ε := by
    rw [abs_le]
    constructor
    · have := layerMean_mono (G := fun _ : Word n => bit b - ε) (G' := V) fun x hx => by
        linarith [(abs_le.mp (h x hx)).1]
      rw [layerMean_const hk] at this
      linarith
    · have := layerMean_mono (G := V) (G' := fun _ : Word n => bit b + ε) fun x hx => by
        linarith [(abs_le.mp (h x hx)).2]
      rw [layerMean_const hk] at this
      linarith
  have h₃ := abs_le.mp (key _ mid_le c h₁)
  have h₄ := abs_le.mp (key _ hle (!c) h₂)
  rw [layerGap]
  cases c
  · rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    simp only [bit_false, Bool.not_false, bit_true] at h₃ h₄
    linarith
  · refine le_trans ?_ (le_abs_self _)
    simp only [bit_false, Bool.not_true, bit_true] at h₃ h₄
    linarith

/-- If the value has a gap between the middle layers after pulling back along an encoding, then the
dimension is bounded as in Theorem 3.1. "The communication is unchanged and each read becomes a
constant or one read." -/
theorem LayerBound.of_layerGap {r Q a : ℕ} (H : LayerBound r Q a) {γ : ℝ} (h₀ : 0 < γ)
    (h₁ : γ ≤ 1) : ∃ C : ℝ, 0 < C ∧ ∀ (n N : ℕ) [NeZero n] (σ : Substitution n N)
      (D : PublicDebate r) (J : ReadingJudge D.Path N Q) (E : D.PaidBits),
        γ ≤ layerGap (fun x => (D.readingProtocol J).value (σ.apply x)) →
          (n : ℝ) ≤ C * ((E.cost : ℝ) + 1) ^ a := by
  obtain ⟨C, hC, H⟩ := H γ h₀ h₁
  refine ⟨C, hC, fun n N _ σ D J E hgap =>
    H n D (fun h => (J h).map (ReadTree.pullback σ)) E ?_⟩
  rw [D.readingProtocol_pullback]
  exact hgap

/-- The encoding `σ` sends the middle layer of weight `⌈n/2⌉` to records with decision `c`, and the
other middle layer to records with the opposite decision. -/
def Separates {n N : ℕ} (σ : Substitution n N) (f : Problem N) (c : Bool) : Prop :=
  (∀ x, weight x = mid n → ∃ h, f.decision ⟨σ.apply x, h⟩ = c) ∧
    ∀ x, weight x = mid n - 1 → ∃ h, f.decision ⟨σ.apply x, h⟩ = !c

/-- A directional guarantee on a decision gives a layer gap of `1 − 2ε` along an encoding that
separates the middle layers. -/
theorem Separates.le_layerGap {n N : ℕ} {σ : Substitution n N} {f : Problem N} {c : Bool}
    (hσ : Separates σ f c) {P : Protocol N} {ε : ℝ} (hf : P.Directional f ε) :
    1 - 2 * ε ≤ layerGap fun x => P.value (σ.apply x) := by
  rw [Protocol.directional_iff_value] at hf
  refine layerGap_of_separated c (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨h, hd⟩ := hσ.1 x hx
    rw [← hd]
    exact hf ⟨σ.apply x, h⟩
  · obtain ⟨h, hd⟩ := hσ.2 x hx
    rw [← hd]
    exact hf ⟨σ.apply x, h⟩

/-- If an encoding sends the two middle layers of the `n`-cube to records with opposite decisions,
then `n` is bounded as in Theorem 3.1. -/
theorem LayerBound.of_encoding {r Q a : ℕ} (H : LayerBound r Q a) {ε : ℝ} (h₀ : 0 ≤ ε)
    (hε : ε < 1 / 2) : ∃ C : ℝ, 0 < C ∧ ∀ (n N : ℕ) (σ : Substitution n N) (f : Problem N)
      (c : Bool), Separates σ f c →
        ∀ (D : PublicDebate r) (J : ReadingJudge D.Path N Q) (E : D.PaidBits),
          (D.readingProtocol J).Directional f ε → (n : ℝ) ≤ C * ((E.cost : ℝ) + 1) ^ a := by
  obtain ⟨C, hC, H⟩ := H.of_layerGap (γ := 1 - 2 * ε) (by linarith) (by linarith)
  refine ⟨C, hC, fun n N σ f c hσ D J E hf => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · push_cast
    positivity
  have : NeZero n := ⟨hn.ne'⟩
  exact H n N σ D J E (hσ.le_layerGap hf)

/-! ### Corollary 3.7 -/

theorem parity_eq_bodd {N : ℕ} (z : Word N) : parity z = (weight z).bodd := by
  classical
  have h (s : Finset (Fin N)) : s.fold xor false z = (∑ j ∈ s, (z j).toNat).bodd := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.fold_insert hj, Finset.sum_insert hj, Nat.bodd_add, ih]
      cases z j <;> rfl
  exact h Finset.univ

/-- "Parity takes opposite values on the two middle layers." -/
theorem separates_parity {N : ℕ} (hN : 1 ≤ N) :
    Separates (fun j : Fin N => .bit j false) (.total parity) (mid N).bodd := by
  have hm : 1 ≤ mid N := by unfold mid; omega
  have hσ (x : Word N) : Substitution.apply (fun j : Fin N => Source.bit j false) x = x :=
    funext fun j => Bool.xor_false _
  refine ⟨fun x hx => ⟨trivial, ?_⟩, fun x hx => ⟨trivial, ?_⟩⟩
  · change parity (_ : Word N) = _
    rw [hσ, parity_eq_bodd, hx]
  · change parity (_ : Word N) = _
    rw [hσ, parity_eq_bodd, hx]
    obtain ⟨k, hk⟩ : ∃ k, mid N = k + 1 := ⟨mid N - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, Nat.bodd_succ, Bool.not_not]

/-- **Corollary 3.7** for parity, derived from Theorem 3.1. -/
theorem LayerBound.parity {r Q a : ℕ} (H : LayerBound r Q a) {ε : ℝ} (h₀ : 0 ≤ ε)
    (hε : ε < 1 / 2) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (D : PublicDebate r)
      (J : ReadingJudge D.Path N Q) (E : D.PaidBits),
        (D.readingProtocol J).Directional (.total parity) ε →
          (N : ℝ) ≤ C * ((E.cost : ℝ) + 1) ^ a := by
  obtain ⟨C, hC, H⟩ := H.of_encoding h₀ hε
  refine ⟨C, hC, fun N D J E hf => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · push_cast
    positivity
  exact H N N _ _ _ (separates_parity hN) D J E hf

/-- "Replace every bit of `x ∈ {0,1}^n` by `g` copies and append `a − (m−1)g` ones and
`N − b − (m−1)g` zeros." The number of ones appended is `p`. -/
def copies (n N g p : ℕ) [NeZero n] : Substitution n N := fun j =>
  if j.val < n * g then .bit (Fin.ofNat n (j.val / g)) false else .const (j.val < n * g + p)

theorem weight_copies {n g p q : ℕ} [NeZero n] (x : Word n) :
    weight ((copies n (n * g + (p + q)) g p).apply x) = g * weight x + p := by
  let F (j : ℕ) : ℕ := if j < n * g then (x (Fin.ofNat n (j / g))).toNat
    else if j < n * g + p then 1 else 0
  have hF : weight ((copies n (n * g + (p + q)) g p).apply x) =
      ∑ j ∈ Finset.range (n * g + (p + q)), F j := by
    rw [weight, Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Substitution.apply, copies, F]
    split_ifs with h₁ h₂ <;> simp [Source.eval, *]
  have hblock (l : ℕ) (hl : l ≤ n) : ∑ j ∈ Finset.range (l * g), F j =
      ∑ i ∈ Finset.range l, g * (x (Fin.ofNat n i)).toNat := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih (by omega), Finset.sum_range_succ]
      congr 1
      rw [Finset.sum_congr rfl (g := fun _ => (x (Fin.ofNat n l)).toNat)]
      · simp
      · intro i hi
        have hi' : i < g := Finset.mem_range.mp hi
        have h₁ : l * g + i < n * g := by nlinarith
        have h₂ : (l * g + i) / g = l := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi', Nat.add_zero]
        simp only [F, h₁, ite_true, h₂]
  rw [hF, Finset.sum_range_add, hblock n le_rfl, Finset.sum_range_add]
  have h₁ : ∑ i ∈ Finset.range p, F (n * g + i) = p := by
    rw [Finset.sum_congr rfl (g := fun _ => 1)]
    · simp
    · intro i hi
      have := Finset.mem_range.mp hi
      simp [F, this]
  have h₂ : ∑ i ∈ Finset.range q, F (n * g + (p + i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [F]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [h₁, h₂, Nat.add_zero, weight, Finset.mul_sum, Finset.sum_range]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show Fin.ofNat n i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)]

/-- "Put `m = 1 + ⌊min(a, N−b)/g⌋`", where `g = b − a` is the threshold gap. -/
def separation (N a b : ℕ) : ℕ := 1 + min a (N - b) / (b - a)

/-- The encoding by copies puts the two middle layers of `m`, or more, bits on the two sides of a
separated threshold. -/
theorem exists_separates_gapThreshold {N a b : ℕ} (hab : a < b) (hbN : b ≤ N) :
    ∃ (n : ℕ) (σ : Substitution n N), separation N a b ≤ n ∧ n ≤ N ∧
      Separates σ (gapThreshold N a b) true := by
  obtain ⟨g, rfl⟩ : ∃ g, b = a + g := ⟨b - a, by omega⟩
  obtain ⟨l, hl⟩ : ∃ l, l = min a (N - (a + g)) / g := ⟨_, rfl⟩
  have hmul : l * g ≤ min a (N - (a + g)) := hl ▸ Nat.div_mul_le_self _ _
  obtain ⟨p, hp⟩ : ∃ p, a = l * g + p := ⟨a - l * g, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, N = (2 * l + 1) * g + (p + q) :=
    ⟨N - (a + g) - l * g, by
      have : (2 * l + 1) * g = l * g + l * g + g := by ring
      omega⟩
  subst hq
  have hmid : mid (2 * l + 1) = l + 1 := by unfold mid; omega
  refine ⟨2 * l + 1, copies (2 * l + 1) _ g p, ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [separation, Nat.add_sub_cancel_left, ← hl]
    omega
  · exact (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_add_right _ _)
  · have hw : weight ((copies (2 * l + 1) ((2 * l + 1) * g + (p + q)) g p).apply x) = a + g := by
      rw [weight_copies, hx, hmid, hp]
      ring
    exact ⟨.inr hw.ge, decide_eq_true hw.ge⟩
  · have hw : weight ((copies (2 * l + 1) ((2 * l + 1) * g + (p + q)) g p).apply x) = a := by
      rw [weight_copies, hx, hmid, Nat.add_sub_cancel, hp]
      ring
    refine ⟨.inl hw.le, decide_eq_false fun h' => ?_⟩
    have : a + g ≤ _ := h'.trans_eq hw
    omega

/-- **Corollary 3.7** for separated thresholds, derived from Theorem 3.1. -/
theorem LayerBound.gapThreshold {r Q e : ℕ} (H : LayerBound r Q e) {ε : ℝ} (h₀ : 0 ≤ ε)
    (hε : ε < 1 / 2) : ∃ C : ℝ, 0 < C ∧ ∀ (N a b : ℕ), a < b → b ≤ N → ∀ (D : PublicDebate r)
      (J : ReadingJudge D.Path N Q) (E : D.PaidBits),
        (D.readingProtocol J).Directional (gapThreshold N a b) ε →
          (separation N a b : ℝ) ≤ C * ((E.cost : ℝ) + 1) ^ e := by
  obtain ⟨C, hC, H⟩ := H.of_encoding h₀ hε
  refine ⟨C, hC, fun N a b hab hbN D J E hf => ?_⟩
  obtain ⟨n, σ, hn, -, hσ⟩ := exists_separates_gapThreshold hab hbN
  exact (Nat.cast_le.mpr hn).trans (H n N σ _ _ hσ D J E hf)

/-- "At a sharp cutoff `t` we have `(a,b) = (t−1,t)` and `m = min(t, N−t+1)`." -/
theorem separation_sharp {N t : ℕ} (ht : 1 ≤ t) (htN : t ≤ N) :
    separation N (t - 1) t = min t (N - t + 1) := by
  rw [separation, show t - (t - 1) = 1 by omega, Nat.div_one]
  omega

/-! ### The public bounds of Theorems 1.1 and 2.6 -/

/-- "Each task gives a game on `n = Θ(N)` bits of gap at least `γ` by the reductions in Corollary
3.7 and Theorem 2.6. For the audit use `n` free purchase bits." -/
theorem Task.exists_separates {T : Task} (hT : T.Interior) : ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 3 ≤ N →
    ∃ (n : ℕ) (σ : Substitution n N) (c : Bool), 1 ≤ n ∧ n ≤ N ∧ (N : ℝ) ≤ K * n ∧
      Separates σ (T.problem N) c := by
  cases T with
  | parity =>
    exact ⟨1, one_pos, fun N hN =>
      ⟨N, _, _, by omega, le_rfl, (one_mul _).ge, separates_parity (by omega)⟩⟩
  | threshold θ =>
    obtain ⟨hθ₀, hθ₁⟩ := hT
    have hθ : 0 < min θ (1 - θ) := lt_min hθ₀ (by linarith)
    refine ⟨1 / min θ (1 - θ), by positivity, fun N hN => ?_⟩
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have ht₁ : 1 ≤ ⌈θ * N⌉₊ := Nat.ceil_pos.mpr (by positivity)
    have htN : ⌈θ * N⌉₊ ≤ N := Nat.ceil_le.mpr (by nlinarith)
    obtain ⟨n, σ, hn, hnN, hσ⟩ := exists_separates_gapThreshold
      (N := N) (a := ⌈θ * N⌉₊ - 1) (b := ⌈θ * N⌉₊) (by omega) htN
    rw [separation_sharp ht₁ htN] at hn
    refine ⟨n, σ, true, by omega, hnN, ?_, fun x hx => ?_, fun x hx => ?_⟩
    · rw [div_mul_eq_mul_div, le_div_iff₀ hθ, one_mul, mul_comm]
      refine le_trans ?_ (Nat.cast_le.mpr hn)
      rw [Nat.cast_min, min_mul_of_nonneg _ _ hNpos.le]
      refine min_le_min (Nat.le_ceil _) ?_
      have := Nat.ceil_lt_add_one (show 0 ≤ θ * (N : ℝ) by positivity)
      rw [Nat.cast_add, Nat.cast_sub htN, Nat.cast_one]
      linarith
    · exact ⟨trivial, (hσ.1 x hx).2⟩
    · exact ⟨trivial, (hσ.2 x hx).2⟩
  | audit =>
    refine ⟨9, by norm_num, fun N hN => ?_⟩
    have hm := auditSize_pos hN
    have hmN := three_mul_auditSize_le hN
    have henc := AuditEncoding.encodes hm hmN
    have hmid : mid (2 * auditSize N - 1) = auditSize N := by unfold mid; omega
    refine ⟨2 * auditSize N - 1, AuditEncoding.encoding (auditSize N) N, true, by omega, by omega,
      ?_, fun x hx => ?_, fun x hx => ?_⟩
    · exact_mod_cast (show N ≤ 9 * (2 * auditSize N - 1) by rw [auditSize]; omega)
    · obtain ⟨hp, hd⟩ := henc ⟨x, trivial⟩
      refine ⟨hp, hd.trans (decide_eq_true ?_)⟩
      change auditSize N ≤ weight x
      omega
    · obtain ⟨hp, hd⟩ := henc ⟨x, trivial⟩
      refine ⟨hp, hd.trans (decide_eq_false ?_)⟩
      change ¬ auditSize N ≤ weight x
      omega

/-- The public bounds of Theorem 1.1 and Theorem 2.6 in polynomial form, derived from
Theorem 3.1. -/
theorem LayerBound.task {r Q a : ℕ} (H : LayerBound r Q a) {T : Task} (hT : T.Interior) {ε : ℝ}
    (h₀ : 0 ≤ ε) (hε : ε < 1 / 2) : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N → ∀ (D : PublicDebate r)
      (J : ReadingJudge D.Path N Q) (E : D.PaidBits),
        (D.readingProtocol J).Directional (T.problem N) ε →
          (N : ℝ) ≤ C * ((E.cost : ℝ) + 1) ^ a := by
  obtain ⟨C, hC, H⟩ := H.of_encoding h₀ hε
  obtain ⟨K, hK, hT⟩ := Task.exists_separates hT
  refine ⟨K * C, by positivity, fun N hN D J E hf => ?_⟩
  obtain ⟨n, σ, c, -, -, hn, hσ⟩ := hT N hN
  rw [mul_assoc]
  exact hn.trans (mul_le_mul_of_nonneg_left (H n N σ _ c hσ D J E hf) hK.le)

/-- From `x ≤ C X^a` to `X = Ω(x^{1/a})`. -/
theorem rpow_le_of_le_mul_pow {C x X : ℝ} (hC : 0 < C) (hx : 0 ≤ x) (hX : 0 ≤ X) {a : ℕ}
    (ha : 1 ≤ a) (h : x ≤ C * X ^ a) : C⁻¹ ^ (1 / a : ℝ) * x ^ (1 / a : ℝ) ≤ X := by
  rw [← mul_rpow (by positivity) hx]
  refine (rpow_le_rpow (by positivity) (show C⁻¹ * x ≤ X ^ a by
    rwa [← div_eq_inv_mul, div_le_iff₀ hC, mul_comm]) (by positivity)).trans_eq ?_
  rw [one_div, pow_rpow_inv_natCast hX (by omega)]

end TrulyConcurrentDebate
