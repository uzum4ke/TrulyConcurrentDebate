module

public import TrulyConcurrentDebate.Regret
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Self-play and audit error

Theorem 9.2, for any finite protocol and any sequence of pairs of policies. The bounds on balanced
audits and for the local debates of Theorem 6.4 are in `BalancedAudits`.
-/

@[expose] public section

open Filter Topology

namespace TrulyConcurrentDebate.Protocol

variable {N : ℕ}

/-- "Policies `u, v` assign distributions on `P_+, P_−`, respectively, to each `z`." -/
abbrev Policy (P : Protocol N) (f : Problem N) (i : Advocate) := f.promise → PMF (P.Plan i)

variable {P : Protocol N} {f : Problem N}

/-! ### A single pair of policies -/

section Pair

variable (𝒟 : PMF f.promise) (u : P.Policy f .pos) (v : P.Policy f .neg)

/-- `A(u, v) = E_z A_z(u, v)`, where `A_z(u, v)` is `P.score z (u z) (v z)`. -/
noncomputable def meanScore : ℝ := expect 𝒟 fun z => P.score z (u z) (v z)

/-- `ℰ(u, v) = E_z |A_z(u, v) − f(z)|`. -/
noncomputable def error : ℝ := expect 𝒟 fun z => |P.score z (u z) (v z) - bit (f.decision z)|

/-- "The last quantity is the probability of a wrong verdict." -/
theorem error_eq_Pr : error 𝒟 u v =
    Pr (𝒟.bind fun z => (P.outcome z .pos (u z) (v z)).map (Prod.mk z))
      {x | x.2 ≠ f.decision x.1} := by
  rw [Pr_bind]
  refine congrArg (expect 𝒟) (funext fun z => ?_)
  rw [Pr_map]
  exact (P.Pr_ne_eq_abs z (u z) (v z) (f.decision z)).symm

/-- `E_V = E_z |V(z) − f(z)|`. -/
noncomputable def valueError (P : Protocol N) (𝒟 : PMF f.promise) : ℝ :=
  expect 𝒟 fun z => |P.value z - bit (f.decision z)|

end Pair

/-! ### Checkpoints -/

section Checkpoints

variable {H : ℕ} [NeZero H]

/-- The average policy `ū = H⁻¹ ∑ₜ uₜ`. A uniform index is drawn, and that checkpoint is played. -/
noncomputable def average {i : Advocate} (u : Fin H → P.Policy f i) : P.Policy f i :=
  fun z => (uniform (Fin H)).bind fun t => u t z

theorem expect_average {i : Advocate} (u : Fin H → P.Policy f i) (z : f.promise)
    (g : P.Plan i → ℝ) : expect (average u z) g = (∑ t, expect (u t z) g) / H := by
  rw [average, expect_bind, expect_uniform, Fintype.card_fin]

variable (𝒟 : PMF f.promise) (u : Fin H → P.Policy f .pos) (v : Fin H → P.Policy f .neg)

/-- `a_z = H⁻¹ ∑ₜ A_z(uₜ, vₜ)`. -/
noncomputable def pairedScore (z : f.promise) : ℝ := (∑ t, P.score z (u t z) (v t z)) / H

/-- `ℰ_pair = E_z |a_z − f(z)|`. -/
noncomputable def pairedError : ℝ := expect 𝒟 fun z => |pairedScore u v z - bit (f.decision z)|

/-- *Paired sampling* "uses one common uniform index". Its expected verdict is `a_z`. -/
theorem pairedScore_eq_expect (z : f.promise) : pairedScore u v z =
    expect ((uniform (Fin H)).bind fun t => P.outcome z .pos (u t z) (v t z)) bit := by
  rw [expect_bind, expect_uniform, Fintype.card_fin]
  rfl

/-- The error `ℰ_pair` is the probability of a wrong verdict under paired sampling. -/
theorem pairedError_eq_Pr : pairedError 𝒟 u v =
    Pr (𝒟.bind fun z => ((uniform (Fin H)).bind fun t =>
      P.outcome z .pos (u t z) (v t z)).map (Prod.mk z)) {x | x.2 ≠ f.decision x.1} := by
  rw [Pr_bind]
  refine congrArg (expect 𝒟) (funext fun z => ?_)
  rw [Pr_map, pairedScore_eq_expect]
  have h (μ : PMF Bool) (b : Bool) : |expect μ bit - bit b| = Pr μ {x | x ≠ b} := by
    have h₀ : 0 ≤ expect μ bit := le_expect μ fun b => by cases b <;> simp
    have h₁ : expect μ bit ≤ 1 := expect_le μ fun b => by cases b <;> simp
    cases b
    · rw [Pr_ne_false, bit_false, sub_zero, abs_of_nonneg h₀]
    · rw [Pr_ne_true, bit_true, abs_sub_comm, abs_of_nonneg (by linarith)]
  exact h _ _

omit [NeZero H] in
theorem pairedScore_nonneg (z : f.promise) : 0 ≤ pairedScore u v z :=
  div_nonneg (Finset.sum_nonneg fun _ _ => P.score_nonneg z _ _) H.cast_nonneg

theorem pairedScore_le_one (z : f.promise) : pairedScore u v z ≤ 1 := by
  rw [pairedScore_eq_expect]
  exact expect_le _ fun b => by cases b <;> simp

/-- "The signed *external regrets* on record `z`",
`r_{+,z} = max_u A_z(u, v̄) − a_z` and `r_{−,z} = a_z − min_v A_z(ū, v)`. The maximum and the
minimum are attained (`isGreatest_best` and `isLeast_worst`). -/
noncomputable def regret (z : f.promise) : Advocate → ℝ
  | .pos => P.best z (average v z) - pairedScore u v z
  | .neg => pairedScore u v z - P.worst z (average u z)

/-- `R_i = E_z r_{i,z}`. -/
noncomputable def meanRegret (i : Advocate) : ℝ := expect 𝒟 fun z => regret u v z i

/-- **Equation (9.1)**, `R_+ = max_u A(u, v̄) − a`. "A comparator is fixed across steps but may
optimise separately on each record." -/
theorem isGreatest_meanRegret_pos :
    IsGreatest (Set.range fun w => meanScore 𝒟 w (average v) - expect 𝒟 (pairedScore u v))
      (meanRegret 𝒟 u v .pos) := by
  have h : meanRegret 𝒟 u v .pos =
      expect 𝒟 (fun z => P.best z (average v z)) - expect 𝒟 (pairedScore u v) := expect_sub 𝒟 _ _
  rw [h]
  choose w hw using fun z : f.promise => (P.isGreatest_best z (average v z)).1
  refine ⟨⟨w, congrArg (expect 𝒟 · - _) (funext hw)⟩, ?_⟩
  rintro _ ⟨w', rfl⟩
  exact sub_le_sub_right (expect_mono 𝒟 fun z => P.score_le_best z _ _) _

/-- **Equation (9.1)**, `R_− = a − min_v A(ū, v)`. -/
theorem isGreatest_meanRegret_neg :
    IsGreatest (Set.range fun w => expect 𝒟 (pairedScore u v) - meanScore 𝒟 (average u) w)
      (meanRegret 𝒟 u v .neg) := by
  have h : meanRegret 𝒟 u v .neg =
      expect 𝒟 (pairedScore u v) - expect 𝒟 (fun z => P.worst z (average u z)) := expect_sub 𝒟 _ _
  rw [h]
  choose w hw using fun z : f.promise => (P.isLeast_worst z (average u z)).1
  refine ⟨⟨w, congrArg (_ - expect 𝒟 ·) (funext hw)⟩, ?_⟩
  rintro _ ⟨w', rfl⟩
  exact sub_le_sub_left (expect_mono 𝒟 fun z => P.worst_le_score z _ _) _

/-! ### Theorem 9.2 -/

theorem best_sub_worst (z : f.promise) : P.best z (average v z) - P.worst z (average u z) =
    regret u v z .pos + regret u v z .neg := by
  simp only [regret]; ring

/-- The two regrets on one record sum to a nonnegative number. -/
theorem regret_add_nonneg (z : f.promise) : 0 ≤ regret u v z .pos + regret u v z .neg := by
  rw [← best_sub_worst]
  linarith [P.value_le_best z (average v z), P.worst_le_value z (average u z)]

/-- **Theorem 9.2**, equation (9.2). `|ℰ(ū, v̄) − E_V| ≤ R_+ + R_−`. -/
theorem abs_error_sub_valueError_le :
    |error 𝒟 (average u) (average v) - P.valueError 𝒟| ≤
      meanRegret 𝒟 u v .pos + meanRegret 𝒟 u v .neg := by
  rw [error, valueError, meanRegret, meanRegret, ← expect_sub, ← expect_add]
  refine (abs_expect_le 𝒟 _).trans (expect_mono 𝒟 fun z => ?_)
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [sub_sub_sub_cancel_right, ← best_sub_worst, abs_le]
  constructor <;> linarith [P.value_le_best z (average v z), P.worst_le_value z (average u z),
    P.score_le_best z (average u z) (average v z), P.worst_le_score z (average u z) (average v z)]

/-- "For paired sampling, `|a_z − f(z)| − |V(z) − f(z)| = (2 f(z) − 1)(V(z) − a_z)`. This lies in
`[−r_{ī,z}, r_{i,z}]`." -/
theorem paired_bounds (z : f.promise) :
    -regret u v z (f.side z).opp ≤
        |pairedScore u v z - bit (f.decision z)| - |P.value z - bit (f.decision z)| ∧
      |pairedScore u v z - bit (f.decision z)| - |P.value z - bit (f.decision z)| ≤
        regret u v z (f.side z) := by
  have h₁ := P.value_le_best z (average v z)
  have h₂ := P.worst_le_value z (average u z)
  rw [Problem.side]
  cases f.decision z
  · rw [bit_false, sub_zero, sub_zero, abs_of_nonneg (pairedScore_nonneg u v z),
      abs_of_nonneg (P.value_nonneg z)]
    change -(_ - _) ≤ _ ∧ _ ≤ _ - _
    constructor <;> linarith
  · rw [bit_true, abs_sub_comm, abs_sub_comm (P.value z),
      abs_of_nonneg (sub_nonneg.mpr (pairedScore_le_one u v z)),
      abs_of_nonneg (sub_nonneg.mpr (P.value_le_one z))]
    change -(_ - _) ≤ _ ∧ _ ≤ _ - _
    constructor <;> linarith

/-- **Theorem 9.2**, equation (9.3), lower bound. `−E_z r_{ī,z} ≤ ℰ_pair − E_V`, where `i = i(z)`
is `+` on positive records and `−` on negative records. -/
theorem neg_le_pairedError_sub_valueError :
    -expect 𝒟 (fun z => regret u v z (f.side z).opp) ≤
      pairedError 𝒟 u v - P.valueError 𝒟 := by
  rw [pairedError, valueError, ← expect_sub, ← neg_one_mul, ← expect_const_mul]
  exact expect_mono 𝒟 fun z => (neg_one_mul _).trans_le (paired_bounds u v z).1

/-- **Theorem 9.2**, equation (9.3), upper bound. `ℰ_pair − E_V ≤ E_z r_{i,z}`. -/
theorem pairedError_sub_valueError_le :
    pairedError 𝒟 u v - P.valueError 𝒟 ≤ expect 𝒟 fun z => regret u v z (f.side z) := by
  rw [pairedError, valueError, ← expect_sub]
  exact expect_mono 𝒟 fun z => (paired_bounds u v z).2

theorem regret_le_max (z : f.promise) (i : Advocate) :
    regret u v z i ≤ max (regret u v z .pos) (regret u v z .neg) := by
  cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- The form of (9.3) in which "`R_+ + R_−` is replaced by `E_z max_j r_{j,z}`". -/
theorem abs_pairedError_sub_valueError_le :
    |pairedError 𝒟 u v - P.valueError 𝒟| ≤
      expect 𝒟 fun z => max (regret u v z .pos) (regret u v z .neg) :=
  abs_le.mpr ⟨(neg_le_neg (expect_mono 𝒟 fun z => regret_le_max u v z _)).trans
      (neg_le_pairedError_sub_valueError 𝒟 u v),
    (pairedError_sub_valueError_le 𝒟 u v).trans (expect_mono 𝒟 fun z => regret_le_max u v z _)⟩

/-- **Theorem 9.2**. "The directional guarantee gives `E_V ≤ ε`." -/
theorem Directional.valueError_le {ε : ℝ} (h : P.Directional f ε) : P.valueError 𝒟 ≤ ε :=
  expect_le 𝒟 fun z => P.directional_iff_value.mp h z

/-- With the directional guarantee, `ℰ(ū, v̄) ≤ ε + R_+ + R_−`. Theorem 9.2 states this for the
local debates of Theorem 6.4, and uses nothing else about them. -/
theorem Directional.error_le {ε : ℝ} (h : P.Directional f ε) :
    error 𝒟 (average u) (average v) ≤ ε + meanRegret 𝒟 u v .pos + meanRegret 𝒟 u v .neg := by
  linarith [(abs_le.mp (abs_error_sub_valueError_le 𝒟 u v)).2, h.valueError_le 𝒟]

/-- The same bound for paired sampling, with `E_z max_j r_{j,z}` in place of `R_+ + R_−`. -/
theorem Directional.pairedError_le {ε : ℝ} (h : P.Directional f ε) :
    pairedError 𝒟 u v ≤
      ε + expect 𝒟 fun z => max (regret u v z .pos) (regret u v z .neg) := by
  linarith [(abs_le.mp (abs_pairedError_sub_valueError_le 𝒟 u v)).2, h.valueError_le 𝒟]

/-! ### Comparing the two sampling rules -/

/-- "The two gains sum to `r_{+,z} + r_{−,z}`." -/
theorem gain_add_gain (z : f.promise) :
    P.gain z (average u z) (average v z) .pos + P.gain z (average u z) (average v z) .neg =
      regret u v z .pos + regret u v z .neg := by
  simp only [gain, regret]; ring

/-- "On a positive record the difference is `A_z(ū, v̄) − a_z = r_{+,z} − ρ_{+,z}`, and on a
negative record it is `a_z − A_z(ū, v̄) = r_{−,z} − ρ_{−,z}`." -/
theorem paired_sub_independent (z : f.promise) :
    |pairedScore u v z - bit (f.decision z)| -
        |P.score z (average u z) (average v z) - bit (f.decision z)| =
      regret u v z (f.side z) - P.gain z (average u z) (average v z) (f.side z) := by
  rw [Problem.side]
  cases f.decision z
  · rw [bit_false, sub_zero, sub_zero, abs_of_nonneg (pairedScore_nonneg u v z),
      abs_of_nonneg (P.score_nonneg z _ _)]
    change _ = (_ - _) - (_ - _)
    ring
  · rw [bit_true, abs_sub_comm, abs_sub_comm (P.score z _ _),
      abs_of_nonneg (sub_nonneg.mpr (pairedScore_le_one u v z)),
      abs_of_nonneg (sub_nonneg.mpr (P.score_le_one z _ _))]
    change _ = (_ - _) - (_ - _)
    ring

/-- "The error difference between the two sampling rules is
`ℰ_pair − ℰ(ū, v̄) = D − E_z ρ_{i(z),z}`", where `D = E_z r_{i(z),z}`. -/
theorem pairedError_sub_error :
    pairedError 𝒟 u v - error 𝒟 (average u) (average v) =
      expect 𝒟 (fun z => regret u v z (f.side z)) -
        expect 𝒟 fun z => P.gain z (average u z) (average v z) (f.side z) := by
  rw [pairedError, error, ← expect_sub, ← expect_sub]
  exact congrArg (expect 𝒟) (funext (paired_sub_independent u v))

/-- "`0 ≤ E_z ρ_{i(z),z} ≤ W`", where `W = R_+ + R_−`. -/
theorem expect_gain_mem :
    0 ≤ expect 𝒟 (fun z => P.gain z (average u z) (average v z) (f.side z)) ∧
      expect 𝒟 (fun z => P.gain z (average u z) (average v z) (f.side z)) ≤
        meanRegret 𝒟 u v .pos + meanRegret 𝒟 u v .neg := by
  refine ⟨expect_nonneg 𝒟 fun z => P.gain_nonneg z _ _ _, ?_⟩
  rw [meanRegret, meanRegret, ← expect_add]
  refine expect_mono 𝒟 fun z => ?_
  rw [← gain_add_gain]
  have h (i : Advocate) := P.gain_nonneg z (average u z) (average v z) i
  cases f.side z <;> linarith [h .pos, h .neg]

end Checkpoints

/-- "Thus when `W → 0`, the two sampling errors converge to each other exactly when `D → 0`." The
games, the records and the checkpoints may all vary along the filter. -/
theorem tendsto_pairedError_sub_error_iff {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    {P : ∀ k, Protocol (N k)} {f : ∀ k, Problem (N k)} {H : ι → ℕ} [∀ k, NeZero (H k)]
    (𝒟 : ∀ k, PMF (f k).promise) (u : ∀ k, Fin (H k) → (P k).Policy (f k) .pos)
    (v : ∀ k, Fin (H k) → (P k).Policy (f k) .neg)
    (hW : Tendsto (fun k => meanRegret (𝒟 k) (u k) (v k) .pos +
      meanRegret (𝒟 k) (u k) (v k) .neg) l (𝓝 0)) :
    Tendsto (fun k => pairedError (𝒟 k) (u k) (v k) -
        error (𝒟 k) (average (u k)) (average (v k))) l (𝓝 0) ↔
      Tendsto (fun k => expect (𝒟 k) fun z => regret (u k) (v k) z ((f k).side z)) l (𝓝 0) := by
  have hρ := squeeze_zero (fun k => (expect_gain_mem (𝒟 k) (u k) (v k)).1)
    (fun k => (expect_gain_mem (𝒟 k) (u k) (v k)).2) hW
  simp only [pairedError_sub_error]
  constructor <;> intro h
  · simpa using h.add hρ
  · simpa using h.sub hρ

end TrulyConcurrentDebate.Protocol
