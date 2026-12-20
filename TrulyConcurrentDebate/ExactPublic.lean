module

public import TrulyConcurrentDebate.AddressCount
public import TrulyConcurrentDebate.Arithmetic
public import TrulyConcurrentDebate.Audit
public import TrulyConcurrentDebate.Descent
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Exact public communication

Proposition 8.4. On the three tasks unrestricted public debate has optimal cost `Θ(log N)`.
-/

@[expose] public section

open Filter Asymptotics

namespace TrulyConcurrentDebate

variable {N : ℕ}

/-! ### The audit circuit -/

/-- "In each audit prefix complement the bits in its `g` grant slots. The new weight is `g` minus
the prefix balance. Test in parallel whether each weight exceeds its own `g`, joining the results
by a balanced OR." -/
theorem hasDepth_overdraft (s : Schedule N) :
    HasDepth (12 * Nat.clog 2 N + 5) s.overdraft := by
  classical
  let grants (k : Fin N) : ℕ := ((Finset.Iic k).filter fun j => s j = .grant).card
  let ℓ (j : Fin N) (z : Word N) : Bool := xor (z j) (decide (s j = .grant))
  have hweight (z : Word N) (k : Fin N) :
      ((∑ j ∈ Finset.Iic k, (ℓ j z).toNat : ℕ) : ℤ) = grants k - s.balance z k := by
    simp only [grants, Schedule.balance, Finset.card_filter]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ℓ]
    cases s j <;> cases z j <;> simp [Slot.sign]
  have hcard (t : Finset (Fin N)) : t.card ≤ 2 ^ Nat.clog 2 N :=
    (Finset.card_le_univ t).trans (by
      rw [Fintype.card_fin]; exact Nat.le_pow_clog one_lt_two N)
  have hprefix (k : Fin N) : HasDepth (0 + 11 * Nat.clog 2 N + 5) fun z =>
      decide (grants k + 1 ≤ ∑ j ∈ Finset.Iic k, (ℓ j z).toNat) :=
    hasDepth_le_sum ℓ (fun j => .lit j _) (hcard _) _
  refine ((hasDepth_exists _ hprefix (Nat.clog 2 N) Finset.univ (hcard _)).mono
    (by omega)).congr fun z => ?_
  refine decide_eq_decide.mpr (exists_congr fun k => ?_)
  have := hweight z k
  simp only [Finset.mem_univ, true_and, decide_eq_true_eq]
  omega

/-! ### The three tasks -/

/-- The three tasks of §1: parity, thresholds at a fixed interior fraction `θ`, and the spending
audits with fixed totals. -/
inductive Task where
  | parity
  | threshold (θ : ℝ)
  | audit

namespace Task

/-- The decision on records of length `N`. -/
noncomputable def problem : Task → (N : ℕ) → Problem N
  | parity, _ => .total TrulyConcurrentDebate.parity
  | threshold θ, N => .total (TrulyConcurrentDebate.threshold ⌈θ * N⌉₊)
  | audit, N => auditTask N

/-- The fraction of a threshold task is strictly between zero and one. -/
def Interior : Task → Prop
  | threshold θ => 0 < θ ∧ θ < 1
  | _ => True

end Task

/-- A function of depth `d` has an exact public debate with `d + 1` rounds and `d + 2` bits. -/
theorem HasDepth.exists_debate [NeZero N] {d : ℕ} {g : Word N → Bool} (hg : HasDepth d g) :
    ∃ (D : PublicDebate (d + 1)) (J : Judge D.Path N), D.IsBasic ∧
      (D.protocol J.toRandom).Correct (.total g) 0 ∧ ∃ E : D.PaidBits, E.cost ≤ d + 2 := by
  obtain ⟨φ, hφ, h⟩ := hg
  obtain rfl : φ.eval = g := funext h
  exact φ.exists_descent hφ

/-- **Proposition 8.4**, upper bound. "The upper bound uses zero error and `O(log N)` rounds." Each
task has an exact basic public debate with at most `12 ⌈log N⌉ + 6` rounds and `12 ⌈log N⌉ + 7`
bits. -/
theorem Task.exists_exact_debate [NeZero N] (T : Task) :
    ∃ (D : PublicDebate (12 * Nat.clog 2 N + 6)) (J : Judge D.Path N), D.IsBasic ∧
      (D.protocol J.toRandom).Correct (T.problem N) 0 ∧
      ∃ E : D.PaidBits, E.cost ≤ 12 * Nat.clog 2 N + 7 := by
  cases T with
  | parity => exact (hasDepth_parity.mono (by omega)).exists_debate
  | threshold θ => exact ((hasDepth_threshold _).mono (by omega)).exists_debate
  | audit =>
    obtain ⟨D, J, hD, hJ, hE⟩ :=
      (hasDepth_overdraft (AuditEncoding.schedule (auditSize N) N)).exists_debate
    exact ⟨D, J, hD, fun z => hJ ⟨z.val, trivial⟩, hE⟩

theorem ncard_relevant_eq {g : Word N → Bool} (h : ∀ j, Relevant g j) :
    {j | Relevant g j}.ncard = N := by
  rw [show {j | Relevant g j} = Set.univ from Set.eq_univ_of_forall h, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **Proposition 8.4**, lower bound. It needs only the directional guarantee, and allows public
lotteries between rounds and private terminal randomness. The constant `1/9` is only needed for
audits, which contain majority on `2m − 1 ≥ N/9` bits. -/
theorem Task.le_two_pow_cost {T : Task} (hT : T.Interior) (hN : 3 ≤ N) {r : ℕ} (D : PublicDebate r)
    (J : RandomJudge D.Path N) (E : D.PaidBits) {ε : ℝ} (hε : ε ≤ 1 / 2)
    (h : (D.protocol J).Directional (T.problem N) ε) :
    (1 - 2 * ε) * (N / 9) ≤ 2 ^ (E.cost + 1) - 1 := by
  have hδ : 0 ≤ 1 - 2 * ε := by linarith
  have hN₀ : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  cases T with
  | parity =>
    have := D.relevant_le J E _ h
    rw [ncard_relevant_eq relevant_parity] at this
    exact (mul_le_mul_of_nonneg_left (by linarith) hδ).trans this
  | threshold θ =>
    obtain ⟨h₀, h₁⟩ := hT
    have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have := D.relevant_le J E _ h
    rw [ncard_relevant_eq (relevant_threshold (Nat.ceil_pos.mpr (by positivity))
      (Nat.ceil_le.mpr (by nlinarith)))] at this
    exact (mul_le_mul_of_nonneg_left (by linarith) hδ).trans this
  | audit =>
    have hm := auditSize_pos hN
    have : NeZero (2 * auditSize N - 1) := ⟨by omega⟩
    have hpull : (D.protocol (J.pullback (AuditEncoding.encoding (auditSize N) N))).Directional
        (.total (TrulyConcurrentDebate.threshold (auditSize N))) ε := by
      rw [D.protocol_pullback]
      exact h.pullback (AuditEncoding.encodes hm (three_mul_auditSize_le hN))
    have := D.relevant_le _ E _ hpull
    rw [ncard_relevant_eq (relevant_threshold hm (by omega))] at this
    have hn : (N : ℝ) ≤ 9 * (2 * auditSize N - 1 : ℕ) := by
      exact_mod_cast (show N ≤ 9 * (2 * auditSize N - 1) by rw [auditSize]; omega)
    exact (mul_le_mul_of_nonneg_left (by linarith) hδ).trans this

/-! ### The optimal cost -/

namespace PublicDebate

/-- The optimal cost of unrestricted public debate, with any number of rounds. -/
noncomputable def optimalCost (ε : ℝ) (f : Problem N) : ℕ∞ := ⨅ r, publicCost r ε f

theorem _root_.TrulyConcurrentDebate.Protocol.Correct.mono {P : Protocol N} {f : Problem N}
    {ε ε' : ℝ} (h : P.Correct f ε) (hε : ε ≤ ε') : P.Correct f ε' := fun z i =>
  (h z i).imp fun _ hμ ν => (hμ ν).trans hε

end PublicDebate

open PublicDebate in
theorem Task.optimalCost_le [NeZero N] (T : Task) {ε : ℝ} (hε : 0 ≤ ε) :
    optimalCost ε (T.problem N) ≤ (12 * Nat.clog 2 N + 7 : ℕ) := by
  obtain ⟨D, J, hD, hJ, E, hE⟩ := T.exists_exact_debate (N := N)
  exact (iInf_le _ _).trans ((publicCost_le hD (hJ.mono hε) E).trans (Nat.cast_le.mpr hE))

open PublicDebate in
theorem Task.le_two_pow_optimalCost {T : Task} (hT : T.Interior) (hN : 3 ≤ N) {ε : ℝ}
    (h₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    (1 - 2 * ε) * (N / 9) ≤ 2 ^ ((optimalCost ε (T.problem N)).toNat + 1) - 1 := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨r, hr⟩ := ciInf_mem fun r => publicCost r ε (T.problem N)
  have hr' : publicCost r ε (T.problem N) = optimalCost ε (T.problem N) := hr
  have hne : publicCost r ε (T.problem N) ≠ ⊤ :=
    hr' ▸ ne_top_of_le_ne_top (ENat.natCast_ne_top _) (T.optimalCost_le h₀)
  obtain ⟨D, -, J, hJ, E, hE⟩ := exists_cost_eq_publicCost hne
  rw [← hr', ← hE, ENat.toNat_natCast]
  exact T.le_two_pow_cost hT hN D J.toRandom E hε hJ.directional

open PublicDebate in
/-- **Proposition 8.4** (exact public communication). "On the three tasks, unrestricted public
debate has optimal cost `Θ(log N)` for every fixed `0 ≤ ε < 1/2`." -/
theorem Task.optimalCost_isTheta {T : Task} (hT : T.Interior) {ε : ℝ} (h₀ : 0 ≤ ε)
    (hε : ε < 1 / 2) :
    (fun N : ℕ => ((optimalCost ε (T.problem N)).toNat : ℝ)) =Θ[atTop]
      fun N : ℕ => Real.logb 2 N := by
  have hlog : Tendsto (fun N : ℕ => Real.logb 2 N) atTop atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  constructor
  · refine IsBigO.of_bound 13 ?_
    filter_upwards [hlog.eventually_ge_atTop 19, eventually_ge_atTop 3] with N h hN
    have : NeZero N := ⟨by omega⟩
    have hub : (optimalCost ε (T.problem N)).toNat ≤ 12 * Nat.clog 2 N + 7 :=
      ENat.toNat_le_of_le_natCast (T.optimalCost_le h₀)
    have hclog : (Nat.clog 2 N : ℝ) < Real.logb 2 N + 1 := by
      have := Nat.ceil_lt_add_one (show 0 ≤ Real.logb 2 N by linarith)
      rwa [show ⌈Real.logb 2 N⌉₊ = Nat.clog 2 N by
        exact_mod_cast Real.natCeil_logb_natCast 2 N] at this
    have hub' : ((optimalCost ε (T.problem N)).toNat : ℝ) ≤ 12 * Nat.clog 2 N + 7 := by
      exact_mod_cast hub
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by linarith)]
    linarith
  · have hδ : 0 < (1 - 2 * ε) / 9 := by linarith
    refine IsBigO.of_bound 2 ?_
    filter_upwards [hlog.eventually_ge_atTop (2 * (1 - Real.logb 2 ((1 - 2 * ε) / 9))),
      hlog.eventually_ge_atTop 0, eventually_ge_atTop 3] with N h h' hN
    have hlb := T.le_two_pow_optimalCost hT hN h₀ hε.le
    have hN₀ : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    set B := (optimalCost ε (T.problem N)).toNat
    have hlb' : (1 - 2 * ε) / 9 * N ≤ 2 ^ ((B : ℝ) + 1) := by
      have : (2 : ℝ) ^ ((B : ℝ) + 1) = 2 ^ (B + 1) := by exact_mod_cast Real.rpow_natCast 2 (B + 1)
      rw [this]
      linarith
    have := Real.logb_le_logb_of_le one_lt_two (by positivity) hlb'
    rw [Real.logb_mul hδ.ne' hN₀.ne', Real.logb_rpow two_pos (by norm_num)] at this
    rw [Real.norm_of_nonneg h', Real.norm_of_nonneg (Nat.cast_nonneg _)]
    linarith

end TrulyConcurrentDebate
