module

public import TrulyConcurrentDebate.Disclosure
public import TrulyConcurrentDebate.DisputedParities
public import TrulyConcurrentDebate.ExactFormula
public import TrulyConcurrentDebate.ExactPublic
public import TrulyConcurrentDebate.RoundCount

/-!
# Exact rounds and communication

The zero-error parts of Theorem 1.2. At zero error the optimal number of public rounds with
`O(log N)` bits is `Θ(log N)`, and the optimal cost of parity in at most `r` rounds is
`Θ(r N^{1/r})`. The lower bounds assume Rossman's bound on the average sensitivity of formulas,
`FormulaSensitivityBound`.
-/

@[expose] public section

open Asymptotics Filter Real

namespace TrulyConcurrentDebate

variable {N : ℕ}

/-! ### The sensitivity bound on an exact debate -/

/-- "Rossman's formula bound gives `r as(F)^(1/r) = O(r + log(s+1))`", for the formula of an exact
public debate with at most `r` rounds and cost `B`. Here `d` is any number of rounds with `d ≥ r`
and `d ≥ 1`. -/
theorem PublicDebate.sensitivity_le {C : ℝ} (hC : 0 < C)
    (hR : ∀ (n d : ℕ) (φ : WideFormula n) (F : Word n → Bool), φ.Computes F → 1 ≤ d →
      φ.depth ≤ d + 1 →
        d * averageSensitivity F ^ (1 / d : ℝ) ≤ C * (d + logb 2 (φ.size + 1)))
    {r d : ℕ} {D : PublicDebate r} {J : RandomJudge D.Path N} (E : D.PaidBits) {g : Word N → Bool}
    (h : (D.protocol J).Directional (.total g) 0) (hd : 1 ≤ d) (hr : r ≤ d) :
    d * averageSensitivity g ^ (1 / d : ℝ) ≤ C * (2 * d + (E.cost + 1)) := by
  obtain ⟨φ, hdepth, hsize, heval⟩ := PublicDebate.exists_formula E h
  refine (hR N d φ g (fun x => heval ⟨x, trivial⟩) hd (hdepth.trans (by omega))).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have hpow : 1 ≤ 2 ^ (E.cost + 1) := Nat.one_le_two_pow
  have h₁ : φ.size + 1 ≤ 2 ^ d * 2 ^ (E.cost + 1) :=
    calc φ.size + 1 ≤ (r + 1) * (2 ^ (E.cost + 1) - 1) + 1 := by omega
      _ ≤ (r + 1) * (2 ^ (E.cost + 1) - 1) + (r + 1) := by omega
      _ = (r + 1) * 2 ^ (E.cost + 1) := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hpow]
      _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.lt_two_pow_self (n := r)).trans_le
        (Nat.pow_le_pow_right two_pos hr))
  have h₂ : logb 2 (φ.size + 1) ≤ d + (E.cost + 1) := by
    have h₃ : (2 : ℝ) ^ ((d : ℝ) + (E.cost + 1)) = 2 ^ d * 2 ^ (E.cost + 1) := by
      rw [← pow_add, ← Real.rpow_natCast]
      push_cast
      rfl
    rw [Real.logb_le_iff_le_rpow one_lt_two (by positivity), h₃]
    exact_mod_cast h₁
  linarith

/-! ### The cost of parity -/

/-- **Theorem 1.2**, the lower bound for parity at zero error, assuming Rossman's bound. "Parity has
sensitivity `N`, giving `B = Ω(r N^{1/r})`", uniformly for `1 ≤ r ≤ log N`. It allows "public
lotteries and private terminal randomness", and needs only the directional guarantee. -/
theorem parity_exact_le_cost (hF : FormulaSensitivityBound) : ∃ c : ℝ, 0 < c ∧ ∀ (N r : ℕ),
    1 ≤ r → (r : ℝ) ≤ logb 2 N → ∀ (D : PublicDebate r) (J : RandomJudge D.Path N)
      (E : D.PaidBits), (D.protocol J).Directional (.total parity) 0 →
        c * (r * (N : ℝ) ^ (1 / r : ℝ)) ≤ E.cost := by
  obtain ⟨C, hC, hR⟩ := hF
  refine ⟨1 / (6 * C), by positivity, fun N r hr hrN D J E h => ?_⟩
  have hr' : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
  have hN₀ : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h₀
    · simp at hrN
      linarith
    · exact h₀
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN₀
  have hN₂ : (2 : ℝ) ≤ N := by
    have := (Real.le_logb_iff_rpow_le one_lt_two hNpos).mp (hr'.trans hrN)
    rwa [Real.rpow_one] at this
  have hrel := D.relevant_le J E parity h
  rw [ncard_relevant_eq relevant_parity] at hrel
  have hB₁ : (N : ℝ) < 2 ^ (E.cost + 1) := by linarith
  have hlog : logb 2 N ≤ E.cost + 1 := by
    rw [Real.logb_le_iff_le_rpow one_lt_two hNpos, ← Nat.cast_add_one, Real.rpow_natCast]
    exact hB₁.le
  have hB : (1 : ℝ) ≤ E.cost := by
    rcases Nat.eq_zero_or_pos E.cost with h₀ | h₀
    · rw [h₀, zero_add, pow_one] at hB₁
      linarith
    · exact_mod_cast h₀
  have key := PublicDebate.sensitivity_le hC hR E h hr le_rfl
  rw [averageSensitivity_parity] at key
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- "The same count holds for any basic debate of height `r`." By Proposition A.2 the bound also
holds for a debate on any order of height `r`, whatever its queries disclose. -/
theorem Debate.parity_exact_le_cost (hF : FormulaSensitivityBound) : ∃ c : ℝ, 0 < c ∧
    ∀ (N : ℕ) (O : LabelledOrder), 1 ≤ O.height → (O.height : ℝ) ≤ logb 2 N →
      ∀ (D : Debate O) (J : RandomJudge D.Transcript N) (E : Encoding D.Transcript),
        (D.protocol J).Directional (.total parity) 0 →
          c * (O.height * (N : ℝ) ^ (1 / O.height : ℝ)) ≤ E.cost := by
  obtain ⟨c, hc, hbound⟩ := TrulyConcurrentDebate.parity_exact_le_cost hF
  refine ⟨c, hc, fun N O hO hON D J E h => ?_⟩
  obtain ⟨D', J', E', h', hE⟩ := D.exists_public_of_exact J E h
  exact (hbound N O.height hO hON D' J' E' h').trans (Nat.cast_le.mpr hE)

/-- The upper bound for parity, with `b = ⌈N^{1/r}⌉`. -/
theorem publicCost_parity_le_rpow (hN : 1 ≤ N) {r : ℕ} (hr : 1 ≤ r) :
    PublicDebate.publicCost r 0 (.total (parity (N := N))) ≤
      (⌊4 * (r * (N : ℝ) ^ (1 / r : ℝ))⌋₊ : ℕ) := by
  have : NeZero N := ⟨by omega⟩
  have hN' : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hroot : (1 : ℝ) ≤ (N : ℝ) ^ (1 / r : ℝ) := Real.one_le_rpow hN' (by positivity)
  have hb : N ≤ ⌈(N : ℝ) ^ (1 / r : ℝ)⌉₊ ^ r := by
    have h₁ : ((N : ℝ) ^ (1 / r : ℝ)) ^ r = N := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), one_div_mul_cancel hr'.ne',
        Real.rpow_one]
    have h₂ : (N : ℝ) ≤ (⌈(N : ℝ) ^ (1 / r : ℝ)⌉₊ : ℝ) ^ r :=
      h₁.symm.trans_le (pow_le_pow_left₀ (by linarith) (Nat.le_ceil _) _)
    exact_mod_cast h₂
  refine (publicCost_parity_le hr hb).trans (Nat.cast_le.mpr (Nat.le_floor ?_))
  have h₃ := Nat.ceil_lt_add_one (show 0 ≤ (N : ℝ) ^ (1 / r : ℝ) by linarith)
  push_cast
  nlinarith

/-! ### The number of rounds -/

theorem sqrt_le_averageSensitivity_threshold {n k : ℕ} (hn : n = 2 * k + 1) :
    √(n / 2) ≤ averageSensitivity (threshold (N := n) (k + 1)) := by
  subst hn
  exact sqrt_le_averageSensitivity_majority k

/-- "Keep parity on `n = N` bits. For thresholds and audits substitute literals and constants as in
Corollary 3.7 and Theorem 2.6 to obtain majority on odd `n = Θ(N)` bits." The function obtained has
average sensitivity of order at least `√n`. -/
theorem Task.exists_sensitive {T : Task} (hT : T.Interior) : ∃ K : ℝ, 1 ≤ K ∧ ∀ N : ℕ, 3 ≤ N →
    ∃ (n : ℕ) (_ : NeZero n) (σ : Substitution n N) (g : Word n → Bool),
      (T.problem N).Encodes σ.apply (.total g) ∧ (N : ℝ) ≤ K * n ∧
        √(n / 2) ≤ averageSensitivity g := by
  cases T with
  | parity =>
    refine ⟨1, le_rfl, fun N hN => ⟨N, ⟨by omega⟩, fun j => .bit j false,
      TrulyConcurrentDebate.parity, fun x => ?_,
      (one_mul _).ge, ?_⟩⟩
    · have hσ : Substitution.apply (fun j : Fin N => Source.bit j false) x.val = x.val :=
        funext fun j => Bool.xor_false _
      exact ⟨trivial, congrArg TrulyConcurrentDebate.parity hσ⟩
    · have : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      rw [averageSensitivity_parity, Real.sqrt_le_left (by linarith)]
      nlinarith
  | threshold θ =>
    obtain ⟨hθ₀, hθ₁⟩ := hT
    have hθ : 0 < min θ (1 - θ) := lt_min hθ₀ (by linarith)
    refine ⟨1 / min θ (1 - θ), ?_, fun N hN => ?_⟩
    · rw [le_div_iff₀ hθ, one_mul]
      exact (min_le_left _ _).trans hθ₁.le
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have ht₁ : 1 ≤ ⌈θ * N⌉₊ := Nat.ceil_pos.mpr (by positivity)
    have htN : ⌈θ * N⌉₊ ≤ N := Nat.ceil_le.mpr (by nlinarith)
    obtain ⟨t, ht⟩ : ∃ t, t = ⌈θ * N⌉₊ := ⟨_, rfl⟩
    obtain ⟨l, hl⟩ : ∃ l, l = min (t - 1) (N - t) := ⟨_, rfl⟩
    obtain ⟨p, hp⟩ : ∃ p, t = l + 1 + p := ⟨t - 1 - l, by omega⟩
    obtain ⟨q, hq⟩ : ∃ q, N = (2 * l + 1) * 1 + (p + q) := ⟨N - t - l, by omega⟩
    refine ⟨2 * l + 1, inferInstance, copies (2 * l + 1) N 1 p, majority l, fun x => ?_, ?_,
      sqrt_le_averageSensitivity_majority l⟩
    · refine ⟨trivial, ?_⟩
      have hw (N : ℕ) (hq : N = (2 * l + 1) * 1 + (p + q)) :
          weight ((copies (2 * l + 1) N 1 p).apply x.val) = weight x.val + p := by
        subst hq
        rw [weight_copies, one_mul]
      refine decide_eq_decide.mpr ?_
      rw [← ht, hw N hq, hp]
      exact Nat.add_le_add_iff_right
    · have hn : min t (N - t + 1) ≤ 2 * l + 1 := by omega
      rw [div_mul_eq_mul_div, le_div_iff₀ hθ, one_mul, mul_comm]
      refine le_trans ?_ (Nat.cast_le.mpr hn)
      rw [Nat.cast_min, min_mul_of_nonneg _ _ hNpos.le, ht]
      refine min_le_min (Nat.le_ceil _) ?_
      have := Nat.ceil_lt_add_one (show 0 ≤ θ * (N : ℝ) by positivity)
      rw [Nat.cast_add, Nat.cast_sub htN, Nat.cast_one]
      linarith
  | audit =>
    refine ⟨9, by norm_num, fun N hN => ?_⟩
    have hm := auditSize_pos hN
    refine ⟨2 * auditSize N - 1, ⟨by omega⟩, AuditEncoding.encoding (auditSize N) N,
      TrulyConcurrentDebate.threshold (auditSize N),
      AuditEncoding.encodes hm (three_mul_auditSize_le hN), ?_, ?_⟩
    · exact_mod_cast (show N ≤ 9 * (2 * auditSize N - 1) by rw [auditSize]; omega)
    · have h := sqrt_le_averageSensitivity_threshold (n := 2 * auditSize N - 1)
        (k := auditSize N - 1) (by omega)
      rwa [Nat.sub_add_cancel hm] at h

/-- A polynomial bound of the form `2^{x/2} = O(x)` forces `x = O(1)`. -/
theorem le_of_rpow_le_mul {x Q : ℝ} (hx : 0 < x) (h : (2 : ℝ) ^ (x / 2) ≤ Q * x) : x ≤ 32 * Q := by
  have hlog : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h₁ : x / 4 ≤ Real.log 2 * (x / 2) := by nlinarith
  have h₂ := Real.quadratic_le_exp_of_nonneg (show 0 ≤ Real.log 2 * (x / 2) by positivity)
  rw [Real.rpow_def_of_pos two_pos] at h
  have h₃ : x * x ≤ 32 * Q * x := by nlinarith [mul_self_nonneg (Real.log 2 * (x / 2) - x / 4)]
  exact le_of_mul_le_mul_right h₃ hx

/-- **Theorem 1.2**, the round bound at zero error, assuming Rossman's bound. "On all three tasks
`B = O(log N)` forces `2^{x/2} = O(x)` for `x = (log N)/r`, so `x = O(1)`." The budget is `A log N`
for any `A > 0`, and "all lower bounds allow public lotteries and private terminal randomness". -/
theorem Task.exact_le_rounds (hF : FormulaSensitivityBound) {T : Task} (hT : T.Interior) {A : ℝ}
    (hA : 0 < A) : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (r : ℕ) (D : PublicDebate r)
      (J : RandomJudge D.Path N) (E : D.PaidBits), (E.cost : ℝ) ≤ A * logb 2 N →
        (D.protocol J).Directional (T.problem N) 0 → c * logb 2 N ≤ r := by
  obtain ⟨C, hC, hR⟩ := hF
  obtain ⟨K, hK, hsens⟩ := T.exists_sensitive hT
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 * K * (C * (3 + A)) := ⟨_, rfl⟩
  have hQ₀ : 0 < Q := by rw [hQ]; positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (((Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
      (32 * Q + 1))
  refine ⟨1 / (32 * Q + 1), by positivity, max N₀ 3, fun N hN r D J E hB h => ?_⟩
  have hN₃ : 3 ≤ N := (le_max_right _ _).trans hN
  have hl : 32 * Q + 1 < logb 2 N := hN₀ N ((le_max_left _ _).trans hN)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  obtain ⟨n, hn, σ, g, hσ, hNn, hg⟩ := hsens N hN₃
  have h' : (D.protocol (J.pullback σ)).Directional (.total g) 0 := by
    rw [D.protocol_pullback]
    exact h.pullback hσ
  -- The bound for `d = max r 1` rounds.
  have main (d : ℕ) (hd : 1 ≤ d) (hr : r ≤ d) : logb 2 N ≤ (32 * Q + 1) * d := by
    have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    rcases le_or_gt (logb 2 N) d with hld | hld
    · nlinarith
    have key := PublicDebate.sensitivity_le hC hR E h' hd hr
    have hlog : 0 < logb 2 N := by linarith
    have hbudget : d * averageSensitivity g ^ (1 / d : ℝ) ≤ C * (3 + A) * logb 2 N := by
      refine key.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) hC.le
    have hroot : (N : ℝ) ^ (1 / (2 * d) : ℝ) ≤ 2 * K * averageSensitivity g ^ (1 / d : ℝ) := by
      have ha := averageSensitivity_nonneg g
      have h₁ : (N : ℝ) ≤ 2 * K * averageSensitivity g ^ 2 := by
        have := (Real.sqrt_le_left ha).mp hg
        nlinarith
      have h₂ : (averageSensitivity g ^ 2) ^ (1 / (2 * d) : ℝ) =
          averageSensitivity g ^ (1 / d : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
        congr 1
        push_cast
        field_simp
      refine (Real.rpow_le_rpow hNpos.le h₁ (by positivity)).trans ?_
      rw [Real.mul_rpow (by positivity) (by positivity), h₂]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ha _)
      refine Real.rpow_le_self_of_one_le (by linarith) ?_
      rw [div_le_one (by linarith)]
      linarith
    have hx : (2 : ℝ) ^ (logb 2 N / d / 2) ≤ Q * (logb 2 N / d) := by
      have h₁ : (2 : ℝ) ^ (logb 2 N / d / 2) = (N : ℝ) ^ (1 / (2 * d) : ℝ) := by
        rw [show logb 2 N / d / 2 = logb 2 N * (1 / (2 * d)) by field_simp,
          Real.rpow_mul two_pos.le,
          Real.rpow_logb two_pos (by norm_num) hNpos]
      have h₂ : averageSensitivity g ^ (1 / d : ℝ) ≤ C * (3 + A) * (logb 2 N / d) := by
        rw [← mul_div_assoc, le_div_iff₀ (by linarith), mul_comm]
        exact hbudget
      rw [h₁, hQ, mul_assoc (2 * K)]
      exact hroot.trans (mul_le_mul_of_nonneg_left h₂ (by linarith))
    have := le_of_rpow_le_mul (div_pos hlog (by linarith)) hx
    rw [div_le_iff₀ (by linarith)] at this
    linarith
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity), mul_comm]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have := main 1 le_rfl (Nat.zero_le _)
    rw [Nat.cast_one, mul_one] at this
    linarith
  · exact main r hr le_rfl

/-- The same bound for a debate on any order, by Proposition A.2. -/
theorem Task.exact_le_height (hF : FormulaSensitivityBound) {T : Task} (hT : T.Interior) {A : ℝ}
    (hA : 0 < A) : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (O : LabelledOrder) (D : Debate O)
      (J : RandomJudge D.Transcript N) (E : Encoding D.Transcript),
        (E.cost : ℝ) ≤ A * logb 2 N → (D.protocol J).Directional (T.problem N) 0 →
          c * logb 2 N ≤ O.height := by
  obtain ⟨c, hc, N₀, hbound⟩ := T.exact_le_rounds hF hT hA
  refine ⟨c, hc, N₀, fun N hN O D J E hB h => ?_⟩
  obtain ⟨D', J', E', h', hE⟩ := D.exists_public_of_exact J E h
  exact hbound N hN _ D' J' E' ((Nat.cast_le.mpr hE).trans hB) h'

/-! ### The optimal round count -/

/-- The optimal round count of basic public debates for `f` at error `ε` with at most `B` bits. -/
noncomputable def publicRoundCount (B : ℕ) (ε : ℝ) (f : Problem N) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : PublicDebate.publicCost r ε f ≤ B), (r : ℕ∞)

theorem publicRoundCount_le {B r : ℕ} {ε : ℝ} {f : Problem N}
    (h : PublicDebate.publicCost r ε f ≤ B) : publicRoundCount B ε f ≤ r := iInf₂_le r h

/-- The minimum is attained. -/
theorem exists_publicRoundCount_eq {B : ℕ} {ε : ℝ} {f : Problem N}
    (h : publicRoundCount B ε f ≠ ⊤) :
    ∃ r : ℕ, (r : ℕ∞) = publicRoundCount B ε f ∧ PublicDebate.publicCost r ε f ≤ B := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp h
  by_contra hne
  have : ((m + 1 : ℕ) : ℕ∞) ≤ publicRoundCount B ε f := le_iInf₂ fun r hr => by
    refine Nat.cast_le.mpr (Nat.lt_of_le_of_ne ?_ fun hmr => hne ⟨r, hmr ▸ hm, hr⟩)
    exact Nat.cast_le.mp (hm.trans_le (publicRoundCount_le hr))
  rw [← hm, Nat.cast_le] at this
  omega

/-- **Theorem 1.2**, zero error, assuming Rossman's bound. "At zero error the optimal round count
with `O(log N)` bits is `Θ(log N)`." The budget is `A log N` for any constant `A ≥ 31`, which the
exact debates of Proposition 8.4 meet. -/
theorem Task.publicRoundCount_isTheta (hF : FormulaSensitivityBound) {T : Task} (hT : T.Interior)
    {A : ℝ} (hA : 31 ≤ A) :
    (fun N : ℕ => ((publicRoundCount ⌊A * logb 2 N⌋₊ 0 (T.problem N)).toNat : ℝ)) =Θ[atTop]
      fun N : ℕ => logb 2 (N : ℝ) := by
  obtain ⟨c, hc, N₀, hlow⟩ := T.exact_le_rounds hF hT (show 0 < A by linarith)
  have main (N : ℕ) (hN : 2 ≤ N) : 1 ≤ logb 2 (N : ℝ) ∧
      publicRoundCount ⌊A * logb 2 N⌋₊ 0 (T.problem N) ≤ (12 * Nat.clog 2 N + 6 : ℕ) ∧
        ((12 * Nat.clog 2 N + 6 : ℕ) : ℝ) ≤ 30 * logb 2 N := by
    have : NeZero N := ⟨by omega⟩
    have hlog : 1 ≤ logb 2 (N : ℝ) := by
      rw [Real.le_logb_iff_rpow_le one_lt_two (Nat.cast_pos.mpr (by omega)), Real.rpow_one]
      exact_mod_cast hN
    have hclog := clog_le_logb_add_one (show 1 ≤ N by omega)
    obtain ⟨D, J, hD, hJ, E, hE⟩ := T.exists_exact_debate (N := N)
    refine ⟨hlog, publicRoundCount_le ?_, by push_cast; linarith⟩
    refine (PublicDebate.publicCost_le hD hJ E).trans (Nat.cast_le.mpr (Nat.le_floor ?_))
    refine (Nat.cast_le.mpr hE).trans ?_
    push_cast
    nlinarith
  refine ⟨IsBigO.of_bound 30 ?_, IsBigO.of_bound (1 / c) ?_⟩
  · filter_upwards [eventually_ge_atTop 2] with N hN
    obtain ⟨hlog, hle, hbound⟩ := main N hN
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by linarith)]
    exact (Nat.cast_le.mpr (ENat.toNat_le_of_le_natCast hle)).trans hbound
  · filter_upwards [eventually_ge_atTop (max N₀ 2)] with N hN
    obtain ⟨hlog, hle, -⟩ := main N ((le_max_right _ _).trans hN)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by linarith)]
    obtain ⟨r, hr, hcost⟩ :=
      exists_publicRoundCount_eq (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle)
    obtain ⟨D, hD, J, hJ, E, hE⟩ :=
      PublicDebate.exists_cost_eq_publicCost (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hcost)
    have hB : (E.cost : ℝ) ≤ A * logb 2 N := by
      have : E.cost ≤ ⌊A * logb 2 N⌋₊ := Nat.cast_le.mp (hE.trans_le hcost)
      exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by nlinarith))
    have := hlow N ((le_max_left _ _).trans hN) r D J.toRandom E hB hJ.directional
    rw [← hr, ENat.toNat_natCast, one_div_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact this

/-- **Theorem 1.2**, zero error, assuming Rossman's bound. "For parity the minimum cost in at most
`r` rounds is `B^Pub_{r,0}(parity) = Θ(r N^{1/r})` uniformly for `1 ≤ r ≤ log N`." -/
theorem publicCost_parity (hF : FormulaSensitivityBound) : ∃ c : ℝ, 0 < c ∧ ∀ N r : ℕ, 1 ≤ r →
    (r : ℝ) ≤ logb 2 N →
      ((⌈c * (r * (N : ℝ) ^ (1 / r : ℝ))⌉₊ : ℕ) : ℕ∞) ≤
          PublicDebate.publicCost r 0 (.total (parity (N := N))) ∧
        PublicDebate.publicCost r 0 (.total (parity (N := N))) ≤
          (⌊4 * (r * (N : ℝ) ^ (1 / r : ℝ))⌋₊ : ℕ) := by
  obtain ⟨c, hc, h⟩ := parity_exact_le_cost hF
  refine ⟨c, hc, fun N r hr hrN => ⟨?_, publicCost_parity_le_rpow ?_ hr⟩⟩
  · exact PublicDebate.le_publicCost_iff.mpr fun D _ J hJ E =>
      Nat.cast_le.mpr (Nat.ceil_le.mpr (h N r hr hrN D J.toRandom E hJ.directional))
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · have : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
      rw [Nat.cast_zero, Real.logb_zero] at hrN
      linarith
    · exact hN

/-! ### Theorem 1.2 -/

/-- **Theorem 1.2** (public rounds at a polylogarithmic budget), in full, assuming the switching
lemma and Rossman's bound. The parts are, in order, the lower bound at error `ε < 1/2`, the exact
protocols for `C > 1`, the optimal round count at zero error, and the cost of parity at zero error.
The lower bounds are stated here for the basic model. They are proved with "public lotteries and
private terminal randomness" in `Task.le_rounds`, `Task.exact_le_rounds` and
`parity_exact_le_cost`. -/
theorem public_rounds_at_polylogarithmic_budget (hs : SwitchingLemma 16)
    (hF : FormulaSensitivityBound) :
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
          (⌊4 * (r * (N : ℝ) ^ (1 / r : ℝ))⌋₊ : ℕ) := by
  refine ⟨fun T hT ε h₀ hε C hC A hA => ?_, fun T C hC => ?_,
    fun T hT A hA => T.publicRoundCount_isTheta hF hT hA, publicCost_parity hF⟩
  · obtain ⟨c, hc, N₀, h⟩ := T.le_rounds hs hT h₀ hε hC hA
    refine ⟨c, hc, max N₀ 1, fun N hN r hr hcost => ?_⟩
    obtain ⟨D, hD, J, hJ, E, hE⟩ :=
      PublicDebate.exists_cost_eq_publicCost (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hcost)
    refine h N ((le_max_left _ _).trans hN) r D J.toRandom E hr ?_ hJ.directional
    have hlog : 0 ≤ logb 2 (N : ℝ) :=
      Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr ((le_max_right _ _).trans hN))
    have : E.cost ≤ ⌊A * logb 2 N ^ C⌋₊ := Nat.cast_le.mp (hE.trans_le hcost)
    exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by positivity))
  · obtain ⟨K, hK, N₀, h⟩ := T.exists_fast_exact_debate hC
    refine ⟨K, hK, N₀, fun N hN => ?_⟩
    obtain ⟨r, D, J, E, hD, hJ, hr, hE⟩ := h N hN
    exact ⟨r, hr, (PublicDebate.publicCost_le hD hJ E).trans
      (Nat.cast_le.mpr (Nat.le_floor hE))⟩

end TrulyConcurrentDebate
