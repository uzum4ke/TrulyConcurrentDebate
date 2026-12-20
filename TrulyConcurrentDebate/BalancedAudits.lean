module

public import TrulyConcurrentDebate.ExponentialWeights
public import TrulyConcurrentDebate.Separation

/-!
# Balanced audits

The second half of Theorem 9.2. On balanced audits a cheap public debate in a fixed number of rounds
ends near error one half when the regrets are small, while the local debates of Theorem 6.4 end near
the correct verdict. Paired sampling inherits the separation under the updates of Proposition E.1.
-/

@[expose] public section

open Asymptotics Filter Real Topology

namespace TrulyConcurrentDebate

variable {N : ℕ}

/-! ### The balanced audit distribution -/

/-- The record of an audit that encodes the word `x` of `n = 2m − 1` free bits. -/
def auditRecord (hN : 3 ≤ N) (x : Word (2 * auditSize N - 1)) : (auditTask N).promise :=
  ⟨(AuditEncoding.encoding (auditSize N) N).apply x,
    (AuditEncoding.encodes (auditSize_pos hN) (three_mul_auditSize_le hN) ⟨x, trivial⟩).choose⟩

theorem decision_auditRecord (hN : 3 ≤ N) (x : Word (2 * auditSize N - 1)) :
    (auditTask N).decision (auditRecord hN x) = threshold (auditSize N) x :=
  (AuditEncoding.encodes (auditSize_pos hN) (three_mul_auditSize_le hN) ⟨x, trivial⟩).choose_spec

theorem mid_auditSize (hN : 3 ≤ N) : mid (2 * auditSize N - 1) = auditSize N := by
  have := auditSize_pos hN
  unfold mid
  omega

/-- The two weights `m` and `m − 1`. -/
def auditWeight (N : ℕ) (c : Bool) : ℕ := if c then auditSize N else auditSize N - 1

theorem auditWeight_le (hN : 3 ≤ N) (c : Bool) : auditWeight N c ≤ 2 * auditSize N - 1 := by
  have := auditSize_pos hN
  cases c <;> simp [auditWeight] <;> omega

/-- The uniform law on a nonempty finite set. -/
noncomputable def uniformOn {α : Type*} (s : Finset α) (hs : s.Nonempty) : PMF α :=
  have := hs.to_subtype
  (uniform s).map Subtype.val

theorem expect_uniformOn {α : Type*} [Finite α] {s : Finset α} (hs : s.Nonempty) (g : α → ℝ) :
    expect (uniformOn s hs) g = (∑ a ∈ s, g a) / s.card := by
  have := hs.to_subtype
  rw [uniformOn, expect_map, expect_uniform, Fintype.card_coe, Finset.sum_coe_sort s g]

/-- **Theorem 9.2**. "For the balanced audit distribution, choose a weight uniformly from
`{m−1, m}`, choose `x` uniformly at that weight and form its history." -/
noncomputable def balanced (hN : 3 ≤ N) : PMF (auditTask N).promise :=
  ((uniform Bool).bind fun c => uniformOn (layer (2 * auditSize N - 1) (auditWeight N c))
    (layer_nonempty (auditWeight_le hN c))).map (auditRecord hN)

theorem expect_balanced (hN : 3 ≤ N) (G : (auditTask N).promise → ℝ) :
    expect (balanced hN) G =
      (layerMean (auditSize N) (fun x => G (auditRecord hN x)) +
        layerMean (auditSize N - 1) fun x => G (auditRecord hN x)) / 2 := by
  rw [balanced, expect_map, expect_bind, expect_uniform, Fintype.sum_bool, Fintype.card_bool]
  simp only [expect_uniformOn, card_layer]
  rfl

/-- "Its mean absolute error is `1/2 + (E_{|x|=m−1} V'(x) − E_{|x|=m} V'(x))/2`." Here `V'` is the
value of the game pulled back to `x`. -/
theorem valueError_balanced (P : Protocol N) (hN : 3 ≤ N) : P.valueError (balanced hN) =
    1 / 2 + (layerMean (auditSize N - 1)
        (fun x => P.value ((AuditEncoding.encoding (auditSize N) N).apply x)) -
      layerMean (auditSize N)
        fun x => P.value ((AuditEncoding.encoding (auditSize N) N).apply x)) / 2 := by
  have hm := auditSize_pos hN
  rw [Protocol.valueError, expect_balanced]
  have h₁ : layerMean (auditSize N) (fun x => |P.value (auditRecord hN x).val -
      bit ((auditTask N).decision (auditRecord hN x))|) = 1 - layerMean (auditSize N)
        fun x => P.value ((AuditEncoding.encoding (auditSize N) N).apply x) := by
    rw [← layerMean_const (show auditSize N ≤ 2 * auditSize N - 1 by omega) (1 : ℝ),
      ← layerMean_sub]
    refine layerMean_congr fun x hx => ?_
    rw [decision_auditRecord, show threshold (auditSize N) x = true from decide_eq_true hx.ge,
      bit_true, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (P.value_le_one _))]
    rfl
  have h₂ : layerMean (auditSize N - 1) (fun x => |P.value (auditRecord hN x).val -
      bit ((auditTask N).decision (auditRecord hN x))|) = layerMean (auditSize N - 1)
        fun x => P.value ((AuditEncoding.encoding (auditSize N) N).apply x) := by
    refine layerMean_congr fun x hx => ?_
    rw [decision_auditRecord, show threshold (auditSize N) x = false from
      decide_eq_false (by omega), bit_false, sub_zero, abs_of_nonneg (P.value_nonneg _)]
    rfl
  rw [h₁, h₂]
  ring

theorem abs_valueError_balanced (P : Protocol N) (hN : 3 ≤ N) :
    |P.valueError (balanced hN) - 1 / 2| =
      layerGap (fun x => P.value ((AuditEncoding.encoding (auditSize N) N).apply x)) / 2 := by
  rw [valueError_balanced, layerGap, mid_auditSize hN, add_sub_cancel_left, abs_div, abs_sub_comm,
    abs_two]

/-! ### Public debates -/

/-- "If the absolute difference were at least `γ > 0` along a subsequence, Theorem 3.1 would give
`B + 1 = Ω_{r,γ}(n^{1/a_r})` there. Since `n = Θ(N)`, this contradicts the cost bound." So the value
of a cheap public debate has mean error tending to one half on balanced audits. -/
theorem tendsto_valueError_balanced (hs : SwitchingLemma 16) {r : ℕ} (hr : 1 ≤ r) {ι : Type*}
    {l : Filter ι} {N : ι → ℕ} (hN : ∀ k, 3 ≤ N k) (hlim : Tendsto N l atTop)
    (D : ι → PublicDebate r) (J : ∀ k, RandomJudge (D k).Path (N k)) (E : ∀ k, (D k).PaidBits)
    (hcost : (fun k => ((E k).cost : ℝ)) =o[l] fun k => (N k : ℝ) ^ (1 / roundExponent r : ℝ)) :
    Tendsto (fun k => |((D k).protocol (J k)).valueError (balanced (hN k)) - 1 / 2|) l (𝓝 0) := by
  have ha : (0 : ℝ) < 1 / roundExponent r := by
    have : (0 : ℝ) < roundExponent r := Nat.cast_pos.mpr (one_le_roundExponent hr)
    positivity
  rw [tendsto_order]
  refine ⟨fun a h => .of_forall fun k => h.trans_le (abs_nonneg _), fun δ hδ => ?_⟩
  obtain ⟨C, hC, hbound⟩ := (hs.layerBound hr 1).of_layerGap (γ := min (2 * δ) 1)
    (lt_min (by linarith) one_pos) (min_le_right _ _)
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (1 / (18 * C)) ^ (1 / roundExponent r : ℝ) := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcdef]; positivity
  have hpow : Tendsto (fun k => (N k : ℝ) ^ (1 / roundExponent r : ℝ)) l atTop :=
    (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop.comp hlim)
  filter_upwards [hcost.def (half_pos hc), hpow.eventually_ge_atTop (2 / c)] with k h₁ h₂
  by_contra hge
  rw [not_lt, abs_valueError_balanced] at hge
  have hk := hN k
  have : NeZero (2 * auditSize (N k) - 1) := ⟨by have := auditSize_pos hk; omega⟩
  have h₃ := hbound _ _ (AuditEncoding.encoding (auditSize (N k)) (N k)) (D k) (J k) (E k)
    ((min_le_left _ _).trans (by
      change 2 * δ ≤ layerGap fun x => ((D k).protocol (J k)).value _
      linarith))
  have hn : (N k : ℝ) ≤ 9 * (2 * auditSize (N k) - 1 : ℕ) := by
    exact_mod_cast (show N k ≤ 9 * (2 * auditSize (N k) - 1) by rw [auditSize]; omega)
  have hN₀ : (0 : ℝ) < N k := by exact_mod_cast (show 0 < N k by omega)
  have hle : ((E k).cost : ℝ) + 1 ≤ (N k / (18 * C)) ^ (1 / roundExponent r : ℝ) := by
    rw [div_eq_mul_one_div, mul_rpow hN₀.le (by positivity), ← hcdef]
    rw [norm_of_nonneg (Nat.cast_nonneg _), norm_of_nonneg (by positivity)] at h₁
    rw [div_le_iff₀ hc] at h₂
    linarith
  have h₄ : (((E k).cost : ℝ) + 1) ^ roundExponent r ≤ N k / (18 * C) := by
    refine (pow_le_pow_left₀ (by positivity) hle _).trans_eq ?_
    have ha₀ := Nat.one_le_iff_ne_zero.mp (one_le_roundExponent hr)
    rw [← rpow_natCast, ← rpow_mul (by positivity), one_div,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr ha₀), rpow_one]
  have h₅ : (N k : ℝ) ≤ 9 * (C * (N k / (18 * C))) :=
    hn.trans (mul_le_mul_of_nonneg_left (h₃.trans (mul_le_mul_of_nonneg_left h₄ hC.le))
      (by norm_num))
  have h₆ : 9 * (C * ((N k : ℝ) / (18 * C))) = N k / 2 := by
    field_simp
    norm_num
  rw [h₆] at h₅
  linarith

open Protocol in
/-- **Theorem 9.2**, public debates on balanced audits. "For fixed `r ≥ 1` and `a_r` as in (3.1),
every family of public `r`-round debates of cost `o(N^{1/a_r})` satisfies
`|ℰ(ū,v̄) − 1/2| ≤ R_+ + R_− + o(1)`." The second bound is the one for paired sampling, "with
`R_+ + R_−` replaced by `E_z max_j r_{j,z}`". The error term depends on the debates and not on the
policies or on the number of checkpoints. -/
theorem public_balanced_audits (hs : SwitchingLemma 16) {r : ℕ} (hr : 1 ≤ r) {ι : Type*}
    {l : Filter ι} {N : ι → ℕ} (hN : ∀ k, 3 ≤ N k) (hlim : Tendsto N l atTop)
    (D : ι → PublicDebate r) (J : ∀ k, RandomJudge (D k).Path (N k)) (E : ∀ k, (D k).PaidBits)
    (hcost : (fun k => ((E k).cost : ℝ)) =o[l] fun k => (N k : ℝ) ^ (1 / roundExponent r : ℝ)) :
    ∃ o : ι → ℝ, Tendsto o l (𝓝 0) ∧ ∀ (k : ι) (H : ℕ) [NeZero H]
      (u : Fin H → ((D k).protocol (J k)).Policy (auditTask (N k)) .pos)
      (v : Fin H → ((D k).protocol (J k)).Policy (auditTask (N k)) .neg),
        |error (balanced (hN k)) (average u) (average v) - 1 / 2| ≤
          meanRegret (balanced (hN k)) u v .pos + meanRegret (balanced (hN k)) u v .neg + o k ∧
        |pairedError (balanced (hN k)) u v - 1 / 2| ≤
          expect (balanced (hN k)) (fun z => max (regret u v z .pos) (regret u v z .neg)) +
            o k := by
  refine ⟨_, tendsto_valueError_balanced hs hr hN hlim D J E hcost, fun k H _ u v => ⟨?_, ?_⟩⟩
  · exact (abs_sub_le _ _ _).trans (add_le_add_left (abs_error_sub_valueError_le _ u v) _)
  · exact (abs_sub_le _ _ _).trans (add_le_add_left (abs_pairedError_sub_valueError_le _ u v) _)

/-! ### Local debates -/

open Protocol in
/-- **Theorem 9.2**, local debates on balanced audits. "The local debates of Theorem 6.4 give
`ℰ(ū,v̄) ≤ ε + R_+ + R_−`", and the same for paired sampling with `E_z max_j r_{j,z}`. The debates
are those of `Task.two_stages`, with their cost `O_ε(log²(N+1))`. -/
theorem local_balanced_audits (hPCPP : StrongCanonicalPCPP) {ε : ℝ} (h₀ : 0 < ε)
    (h₁ : ε < 1 / 2) : ∃ (M : ℕ) (K : ℝ), 1 ≤ M ∧ ∀ {N : ℕ} (hN : 3 ≤ N),
      ∃ (R : twoStageOrder M → Type) (_ : ∀ e, Finite (R e)) (_ : ∀ e, Nonempty (R e))
        (J : Judge (Debate.fullDisclosure (twoStageOrder M) R).Transcript N),
          ((Debate.fullDisclosure (twoStageOrder M) R).protocol J.toRandom).Correct
            (auditTask N) ε ∧
          ((Debate.fullDisclosure (twoStageOrder M) R).fixedFields.cost : ℝ) ≤
            K * logb 2 (N + 1) ^ 2 ∧
          ∀ (H : ℕ) [NeZero H]
            (u : Fin H → ((Debate.fullDisclosure (twoStageOrder M) R).protocol
              J.toRandom).Policy (auditTask N) .pos)
            (v : Fin H → ((Debate.fullDisclosure (twoStageOrder M) R).protocol
              J.toRandom).Policy (auditTask N) .neg),
              error (balanced hN) (average u) (average v) ≤
                ε + meanRegret (balanced hN) u v .pos + meanRegret (balanced hN) u v .neg ∧
              pairedError (balanced hN) u v ≤
                ε + expect (balanced hN) fun z => max (regret u v z .pos) (regret u v z .neg) := by
  obtain ⟨M, K, hM, h⟩ := Task.two_stages hPCPP h₀ h₁
  refine ⟨M, K, hM, fun {N} hN => ?_⟩
  obtain ⟨R, hR, hR', J, hJ, hcost⟩ := h (by omega : 1 ≤ N) .audit
  exact ⟨R, hR, hR', J, hJ, hcost, fun H _ u v =>
    ⟨Directional.error_le _ u v hJ.directional, Directional.pairedError_le _ u v hJ.directional⟩⟩

/-! ### Paired sampling under exponential weights -/

section Weights

open Protocol

/-- **Proposition E.1**, last part, for public debates. "If `max_i d_i → 0`, paired sampling
inherits the separation in Theorem 9.2." The error of a cheap public debate tends to one half. -/
theorem tendsto_pairedError_expWeights (hs : SwitchingLemma 16) {r : ℕ} (hr : 1 ≤ r) {ι : Type*}
    {l : Filter ι} {N : ι → ℕ} (hN : ∀ k, 3 ≤ N k) (hlim : Tendsto N l atTop)
    (D : ι → PublicDebate r) (J : ∀ k, RandomJudge (D k).Path (N k)) (E : ∀ k, (D k).PaidBits)
    (hcost : (fun k => ((E k).cost : ℝ)) =o[l] fun k => (N k : ℝ) ^ (1 / roundExponent r : ℝ))
    (H : ι → ℕ) [∀ k, NeZero (H k)] (ξ : ι → ℝ) (h₀ : ∀ k, 0 < ξ k) (h₁ : ∀ k, ξ k ≤ 1)
    (hd : Tendsto (fun k => max (((D k).protocol (J k)).weightBound (ξ k) (H k) .pos)
      (((D k).protocol (J k)).weightBound (ξ k) (H k) .neg)) l (𝓝 0)) :
    Tendsto (fun k => pairedError (P := (D k).protocol (J k)) (balanced (hN k))
      (fun t : Fin (H k) => learned (expUpdate (ξ k)) (auditTask (N k)) t .pos)
      (fun t => learned (expUpdate (ξ k)) (auditTask (N k)) t .neg)) l (𝓝 (1 / 2)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hsum := hd.add (tendsto_valueError_balanced hs hr hN hlim D J E hcost)
  rw [add_zero] at hsum
  refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) hsum
  rw [Real.dist_eq]
  exact (abs_sub_le _ (((D k).protocol (J k)).valueError (balanced (hN k))) _).trans
    (add_le_add_left (abs_pairedError_expWeights_le _ (h₀ k) (h₁ k)) _)

/-- **Proposition E.1**, last part, for local debates and for every protocol with the directional
guarantee. The error under paired sampling is at most `ε + max_i d_i`. -/
theorem Protocol.Directional.pairedError_expWeights_le {P : Protocol N} {f : Problem N} {ε : ℝ}
    (h : P.Directional f ε) (𝒟 : PMF f.promise) {H : ℕ} [NeZero H] {ξ : ℝ} (h₀ : 0 < ξ)
    (h₁ : ξ ≤ 1) : pairedError (P := P) 𝒟 (fun t : Fin H => learned (expUpdate ξ) f t .pos)
        (fun t => learned (expUpdate ξ) f t .neg) ≤
      ε + max (P.weightBound ξ H .pos) (P.weightBound ξ H .neg) := by
  linarith [(abs_le.mp (abs_pairedError_expWeights_le (P := P) (H := H) 𝒟 h₀ h₁)).2,
    h.valueError_le 𝒟]

end Weights

end TrulyConcurrentDebate
