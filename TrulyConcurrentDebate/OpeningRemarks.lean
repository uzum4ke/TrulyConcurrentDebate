module

public import TrulyConcurrentDebate.MaximalLeakage
public import TrulyConcurrentDebate.TwoStage

/-!
# After Proposition 8.6

The paragraph after Proposition 8.6: "In the honest policy of" Construction 6.2 "only the label
depends on the record at stage one. Hence `L_+=L_-=1` on the respective layers. The `O_ε(log^2 N)`
cost is therefore optimal among basic height-two protocols admitting directional witnesses with
even one `L_i` bounded independently of `N`. A logarithmic protocol would require
`min(L_+,L_-)=Ω(log N)`. Thus the openings of each advocate would have maximal leakage at least
`log log N-O(1)` bits even within a single verdict class."

* `TwoStage.openingLaw_policy` and `TwoStage.leakage_policy`: the honest openings depend on the
  record only through `g`, so `L_i = 1` on any set of records on which `g` is constant. The honest
  policies are witnesses by `TwoStage.securesWith_policy`.
* `Task.cost_of_bounded_leakage`: if one `L_i` is at most `Λ`, then `(B + 1) Λ = Ω(log² N)`.
* `Task.leakage_of_logarithmic_cost` and `Task.maximalLeakage_of_logarithmic_cost`: if
  `B = O(log N)`, then `L_i = Ω(log N)` for both owners, and the maximal leakage from the record to
  the openings is at least `log log N − O(1)` bits under every law with support `𝒵_i`.
-/

@[expose] public section

open Real (logb)

namespace TrulyConcurrentDebate

namespace TwoStage

variable {N : ℕ} {g : Word N → Bool} (P : TwoStage N g) (M : ℕ) [NeZero M] [NeZero P.q]

/-- "In the honest policy of" Construction 6.2 "only the label depends on the record at stage
one": the honest openings for two records with the same value of `g` have the same law. -/
theorem openingLaw_policy {z z' : Word N} (h : g z = g z') (i : Advocate) :
    (P.debate M).openingLaw (P.policy M z i) = (P.debate M).openingLaw (P.policy M z' i) := by
  unfold Debate.openingLaw policy
  rw [PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun ω => funext fun e => ?_)
  rcases e with ⟨e, he, hr⟩
  rcases e with j | ⟨j, t, _ | _ | _⟩ | ⟨j, t, k⟩
  · change (P.format.honest z ω).header = (P.format.honest z' ω).header
    simp only [TestedTable.honest, h]
  · rfl
  · rfl
  · rfl
  · have h₂ : (twoStageOrder M).rank (.answer j t k) = 2 := rank_twoStageOrder M _
    omega

/-- "Hence `L_+=L_-=1` on the respective layers": on any set of records on which `g` is constant,
the honest policies have leakage one. -/
theorem leakage_policy {Z : Set (Word N)} [Nonempty Z] (hZ : ∀ z ∈ Z, ∀ z' ∈ Z, g z = g z')
    (i : Advocate) : (P.debate M).leakage (fun z : Z => P.policy M z.val i) = 1 :=
  ((P.debate M).leakage_eq_one_iff _).mpr fun z z' =>
    P.openingLaw_policy M (hZ _ z.property _ z'.property) i

end TwoStage

theorem Debate.leakage_nonneg {O : LabelledOrder} (D : Debate O) {Z : Type} {i : Advocate}
    (w : Z → D.MixedPolicy i) : 0 ≤ D.leakage w :=
  Finset.sum_nonneg fun _ _ => Real.iSup_nonneg fun _ => ENNReal.toReal_nonneg

/-- "The `O_ε(log^2 N)` cost is therefore optimal among basic height-two protocols admitting
directional witnesses with even one `L_i` bounded independently of `N`." If `L_i ≤ Λ` for one
owner `i`, then `(B + 1) Λ = Ω(log² N)`. The honest policies of Construction 6.2 have `L_± = 1`
(`TwoStage.leakage_policy`) and cost `O_ε(log² N)` (`two_stages`). -/
theorem Task.cost_of_bounded_leakage (hUR : UniversalRelationBound) {T : Task} (hT : T.Interior)
    {ε : ℝ} (hε : ε < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {O : LabelledOrder} (D : Debate O), O.height ≤ 2 →
      ∀ (J : Judge D.Transcript N) (E : Encoding D.Transcript)
        (w : ∀ i, T.records N i → D.MixedPolicy i),
        (∀ i (z : T.records N i),
          (D.protocol J.toRandom).SecuresWith z.val i i.answer ε (w i z)) →
          ∀ (i : Advocate) (Λ : ℝ), D.leakage (w i) ≤ Λ →
            c * logb 2 N ^ 2 ≤ (E.cost + 1) * Λ := by
  obtain ⟨c, hc, N₀, h⟩ := Task.opening_tradeoff hUR hT hε
  refine ⟨c, hc, N₀, fun N hN O D hO J E w hw i Λ hΛ => ?_⟩
  have hB : (0 : ℝ) ≤ E.cost + 1 := by positivity
  have := (h N hN D hO J E w hw i.opp).2
  cases i <;> exact this.trans (mul_le_mul_of_nonneg_left hΛ hB)

/-- "A logarithmic protocol would require `min(L_+,L_-)=Ω(log N)`." If `B ≤ A log₂ N`, then
`L_i ≥ c log₂ N` for both owners, where `c` depends on `A`, the error and the task. -/
theorem Task.leakage_of_logarithmic_cost (hUR : UniversalRelationBound) {T : Task}
    (hT : T.Interior) {ε : ℝ} (hε : ε < 1 / 2) {A : ℝ} (hA : 0 ≤ A) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {O : LabelledOrder} (D : Debate O), O.height ≤ 2 →
      ∀ (J : Judge D.Transcript N) (E : Encoding D.Transcript)
        (w : ∀ i, T.records N i → D.MixedPolicy i),
        (∀ i (z : T.records N i),
          (D.protocol J.toRandom).SecuresWith z.val i i.answer ε (w i z)) →
          (E.cost : ℝ) ≤ A * logb 2 N → ∀ i : Advocate, c * logb 2 N ≤ D.leakage (w i) := by
  obtain ⟨c, hc, N₀, h⟩ := Task.cost_of_bounded_leakage hUR hT hε
  refine ⟨c / (A + 1), by positivity, max N₀ 2, fun N hN O D hO J E w hw hB i => ?_⟩
  set x := logb 2 N
  set L := D.leakage (w i)
  have hx : 1 ≤ x := by
    have := le_logb_of_two_pow_le (K := 1) (le_of_max_le_right hN)
    simpa using this
  have hL : 0 ≤ L := D.leakage_nonneg (w i)
  have h₁ : c * x ^ 2 ≤ (E.cost + 1) * L :=
    h N (le_of_max_le_left hN) D hO J E w hw i L le_rfl
  have h₂ : (E.cost : ℝ) + 1 ≤ (A + 1) * x := by nlinarith
  have h₃ : x * (c * x) ≤ x * ((A + 1) * L) := by
    have := h₁.trans (mul_le_mul_of_nonneg_right h₂ hL)
    nlinarith
  have h₄ : c * x ≤ (A + 1) * L := le_of_mul_le_mul_left h₃ (by linarith)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- "Thus the openings of each advocate would have maximal leakage at least `log log N-O(1)` bits
even within a single verdict class": if `B ≤ A log₂ N`, the maximal leakage from the record to the
openings of either owner is at least `log₂ log₂ N − C` under every law with support `𝒵_i`. -/
theorem Task.maximalLeakage_of_logarithmic_cost (hUR : UniversalRelationBound) {T : Task}
    (hT : T.Interior) {ε : ℝ} (hε : ε < 1 / 2) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {O : LabelledOrder} (D : Debate O), O.height ≤ 2 →
      ∀ (J : Judge D.Transcript N) (E : Encoding D.Transcript)
        (w : ∀ i, T.records N i → D.MixedPolicy i),
        (∀ i (z : T.records N i),
          (D.protocol J.toRandom).SecuresWith z.val i i.answer ε (w i z)) →
          (E.cost : ℝ) ≤ A * logb 2 N → ∀ (i : Advocate) (π : PMF (T.records N i)),
            (∀ z, π z ≠ 0) →
              logb 2 (logb 2 N) - C ≤ maximalLeakage π fun z => D.openingLaw (w i z) := by
  obtain ⟨c, hc, N₀, h⟩ := Task.leakage_of_logarithmic_cost hUR hT hε hA
  refine ⟨-logb 2 c, max N₀ 2, fun N hN O D hO J E w hw hB i π hπ => ?_⟩
  rw [D.maximalLeakage_openingLaw (w i) π hπ]
  have hx : 1 ≤ logb 2 N := by
    have := le_logb_of_two_pow_le (K := 1) (le_of_max_le_right hN)
    simpa using this
  have hL := h N (le_of_max_le_left hN) D hO J E w hw hB i
  have hpos : 0 < c * logb 2 N := by positivity
  have := Real.logb_le_logb_of_le one_lt_two hpos hL
  rw [Real.logb_mul hc.ne' (by positivity)] at this
  linarith

end TrulyConcurrentDebate
