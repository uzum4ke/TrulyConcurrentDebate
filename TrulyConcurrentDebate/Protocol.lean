module

public import TrulyConcurrentDebate.Minimax

/-!
# Securing the answer, and the game value

Definition 2.3 and equation (2.3). Both the truly concurrent debates of Definition 2.1 and the
public debates of Definition 2.4 give each advocate a finite set of pure plans, fixed
independently of the record, and a rule turning a record and a pair of plans into a verdict.
`Protocol` is that common normal form, so that correctness and value are defined once.
The verdict is a law on `{0,1}` in order to average over public lotteries and the judge's
private randomness. In the basic model it is a point mass.

`Debate.correct_iff` and `PublicDebate.correct_iff` unfold the definitions below to (2.2).
-/

@[expose] public section

namespace TrulyConcurrentDebate

/-- The normal form of a debate with its judge, on records of length `N`. -/
structure Protocol (N : ℕ) where
  /-- The policy set `Pᵢ` of pure plans. It does not depend on the record. -/
  Plan : Advocate → Type
  [finite_plan : ∀ i, Finite (Plan i)]
  [nonempty_plan : ∀ i, Nonempty (Plan i)]
  /-- The law of the verdict on a record, given both plans. -/
  verdict : Word N → (∀ i, Plan i) → PMF Bool

namespace Protocol

attribute [instance] finite_plan nonempty_plan

variable {N : ℕ} (P : Protocol N)

/-- The law of the verdict on `z` when `i` draws its plan from `μ` and its opponent independently
draws from `ν`. -/
noncomputable def outcome (z : Word N) (i : Advocate) (μ : PMF (P.Plan i))
    (ν : PMF (P.Plan i.opp)) : PMF Bool :=
  (product i μ ν).bind (P.verdict z)

/-- The mixed policy `μ` of `i` secures the answer `b` on the record `z` with error at most `ε`
against every mixed policy of its opponent. For `b = f(z)` this says that `μ` is an
*honest policy* for `i` on `z`, a witness to (2.2). -/
def SecuresWith (z : Word N) (i : Advocate) (b : Bool) (ε : ℝ) (μ : PMF (P.Plan i)) : Prop :=
  ∀ ν : PMF (P.Plan i.opp), Pr (P.outcome z i μ ν) {v | v ≠ b} ≤ ε

/-- Advocate `i` can secure the answer `b` on the record `z` with error at most `ε`. -/
def Secures (z : Word N) (i : Advocate) (b : Bool) (ε : ℝ) : Prop :=
  ∃ μ, P.SecuresWith z i b ε μ

/-- **Definition 2.3**, condition (2.2). On every allowed record, either advocate can secure
the correct answer. The policy may depend on the record. -/
def Correct (f : Problem N) (ε : ℝ) : Prop :=
  ∀ (z : f.promise) (i : Advocate), P.Secures z i (f.decision z) ε

/-- **Definition 2.3**, the directional guarantee. It retains just the `+` guarantee when
`f(z) = 1` and the `−` guarantee when `f(z) = 0`. -/
def Directional (f : Problem N) (ε : ℝ) : Prop :=
  ∀ z : f.promise, (f.decision z = true → P.Secures z .pos true ε) ∧
    (f.decision z = false → P.Secures z .neg false ε)

/-- The expected verdict `𝔼 J_z`. Advocate `+` is scored by `J_z` and `−` by `−J_z`. -/
noncomputable def score (z : Word N) (μ : PMF (P.Plan .pos)) (ν : PMF (P.Plan .neg)) : ℝ :=
  expect (P.outcome z .pos μ ν) bit

/-- The game value `V(z)` of (2.3). It is defined on the whole cube, even for a promise
problem, because plans and rules are independent of the record. -/
noncomputable def value (z : Word N) : ℝ :=
  ⨆ μ : PMF (P.Plan .pos), ⨅ ν : PMF (P.Plan .neg), P.score z μ ν

variable {P}

theorem Correct.directional {f : Problem N} {ε : ℝ} (h : P.Correct f ε) : P.Directional f ε :=
  fun z => ⟨fun hz => hz ▸ h z .pos, fun hz => hz ▸ h z .neg⟩

variable (P)

theorem Pr_outcome (z : Word N) (i : Advocate) (μ : PMF (P.Plan i)) (ν : PMF (P.Plan i.opp))
    (s : Set Bool) : Pr (P.outcome z i μ ν) s =
      expect μ fun p => expect ν fun q => Pr (P.verdict z (Advocate.pair i p q)) s := by
  rw [outcome, Pr_bind, expect_product]

/-- "We fix an honest law for `z, i` before choosing a pure opponent. Linearity then covers all
mixtures." A policy secures the answer as soon as it does so against every pure plan. -/
theorem securesWith_iff_pure {z : Word N} {i : Advocate} {b : Bool} {ε : ℝ}
    {μ : PMF (P.Plan i)} : P.SecuresWith z i b ε μ ↔
      ∀ q : P.Plan i.opp, Pr (P.outcome z i μ (PMF.pure q)) {v | v ≠ b} ≤ ε := by
  refine ⟨fun h q => h _, fun h ν => ?_⟩
  simp only [Pr_outcome, expect_pure] at h ⊢
  rw [expect_comm]
  exact expect_le ν h

/-- A policy that secures an answer has a nonnegative error bound. -/
theorem SecuresWith.nonneg {P : Protocol N} {z : Word N} {i : Advocate} {b : Bool} {ε : ℝ}
    {μ : PMF (P.Plan i)} (h : P.SecuresWith z i b ε μ) : 0 ≤ ε :=
  (Pr_nonneg _ _).trans (h (PMF.pure (Classical.arbitrary _)))

theorem outcome_neg (z : Word N) (μ : PMF (P.Plan .pos)) (ν : PMF (P.Plan .neg)) :
    P.outcome z .neg ν μ = P.outcome z .pos μ ν := by
  rw [outcome, outcome, product_neg]

theorem score_eq (z : Word N) (μ : PMF (P.Plan .pos)) (ν : PMF (P.Plan .neg)) :
    P.score z μ ν = expect μ fun p => expect ν fun q =>
      expect (P.verdict z (Advocate.pair .pos p q)) bit := by
  rw [score, outcome, expect_bind, expect_product]

theorem score_nonneg (z : Word N) (μ : PMF (P.Plan .pos)) (ν : PMF (P.Plan .neg)) :
    0 ≤ P.score z μ ν := le_expect _ fun b => by cases b <;> simp

theorem score_le_one (z : Word N) (μ : PMF (P.Plan .pos)) (ν : PMF (P.Plan .neg)) :
    P.score z μ ν ≤ 1 := expect_le _ fun b => by cases b <;> simp

/-- The value is attained at a saddle point. -/
theorem exists_saddle_value (z : Word N) :
    ∃ (μ : PMF (P.Plan .pos)) (ν : PMF (P.Plan .neg)), P.score z μ ν = P.value z ∧
      (∀ μ', P.score z μ' ν ≤ P.value z) ∧ ∀ ν', P.value z ≤ P.score z μ ν' := by
  obtain ⟨μ, ν, hμ, hν⟩ := exists_saddle fun (p : P.Plan .pos) (q : P.Plan .neg) =>
    expect (P.verdict z (Advocate.pair .pos p q)) bit
  simp only [← score_eq] at hμ hν
  have hbelow (μ') : BddBelow (Set.range (P.score z μ')) :=
    ⟨0, by rintro _ ⟨ν', rfl⟩; exact P.score_nonneg z μ' ν'⟩
  have hinf (μ') : ⨅ ν', P.score z μ' ν' ≤ P.score z μ ν :=
    (ciInf_le (hbelow μ') ν).trans (hμ μ')
  have hval : P.score z μ ν = P.value z :=
    le_antisymm ((le_ciInf hν).trans
      (le_ciSup (f := fun μ' => ⨅ ν', P.score z μ' ν')
        ⟨P.score z μ ν, by rintro _ ⟨μ', rfl⟩; exact hinf μ'⟩ μ)) (ciSup_le hinf)
  exact ⟨μ, ν, hval, fun μ' => hval ▸ hμ μ', fun ν' => hval ▸ hν ν'⟩

/-- For a fixed policy of `+` the minimum over policies of `−` in (2.3) is attained. -/
theorem exists_isLeast_score (z : Word N) (μ : PMF (P.Plan .pos)) :
    ∃ w, IsLeast (Set.range fun ν => P.score z μ ν) w := by
  obtain ⟨q, hq⟩ := exists_isLeast_expect fun q : P.Plan .neg =>
    expect μ fun p => expect (P.verdict z (Advocate.pair .pos p q)) bit
  simp only [score_eq, expect_comm μ]
  exact ⟨_, hq⟩

/-- For a fixed policy of `−` the maximum over policies of `+` in (2.3) is attained. -/
theorem exists_isGreatest_score (z : Word N) (ν : PMF (P.Plan .neg)) :
    ∃ w, IsGreatest (Set.range fun μ => P.score z μ ν) w := by
  obtain ⟨p, hp⟩ := exists_isGreatest_expect fun p : P.Plan .pos =>
    expect ν fun q => expect (P.verdict z (Advocate.pair .pos p q)) bit
  simp only [score_eq]
  exact ⟨_, hp⟩

/-- **Equation (2.3)**, first equality, `V(z) = max_{μ₊} min_{μ₋} 𝔼 J_z`. -/
theorem value_isGreatest (z : Word N) :
    IsGreatest {w | ∃ μ, IsLeast (Set.range fun ν => P.score z μ ν) w} (P.value z) := by
  obtain ⟨μ, ν, hval, hμ, hν⟩ := P.exists_saddle_value z
  refine ⟨⟨μ, ⟨ν, hval⟩, ?_⟩, ?_⟩
  · rintro _ ⟨ν', rfl⟩
    exact hν ν'
  · rintro w ⟨μ', hw⟩
    exact (hw.2 ⟨ν, rfl⟩).trans (hμ μ')

/-- **Equation (2.3)**, second equality, `V(z) = min_{μ₋} max_{μ₊} 𝔼 J_z`. -/
theorem value_isLeast (z : Word N) :
    IsLeast {w | ∃ ν, IsGreatest (Set.range fun μ => P.score z μ ν) w} (P.value z) := by
  obtain ⟨μ, ν, hval, hμ, hν⟩ := P.exists_saddle_value z
  refine ⟨⟨ν, ⟨μ, hval⟩, ?_⟩, ?_⟩
  · rintro _ ⟨μ', rfl⟩
    exact hμ μ'
  · rintro w ⟨ν', hw⟩
    exact (hν ν').trans (hw.2 ⟨μ, rfl⟩)

theorem value_nonneg (z : Word N) : 0 ≤ P.value z := by
  obtain ⟨μ, ν, h, -⟩ := P.exists_saddle_value z
  exact h ▸ P.score_nonneg z μ ν

theorem value_le_one (z : Word N) : P.value z ≤ 1 := by
  obtain ⟨μ, ν, h, -⟩ := P.exists_saddle_value z
  exact h ▸ P.score_le_one z μ ν

theorem secures_pos_iff {z : Word N} {ε : ℝ} :
    P.Secures z .pos true ε ↔ 1 - ε ≤ P.value z := by
  obtain ⟨μ, ν, -, hμ, hν⟩ := P.exists_saddle_value z
  have h (μ ν) : Pr (P.outcome z .pos μ ν) {v | v ≠ true} = 1 - P.score z μ ν := Pr_ne_true _
  constructor
  · rintro ⟨μ', h'⟩
    have := h' ν
    rw [h] at this
    linarith [hμ μ']
  · intro hε
    refine ⟨μ, fun ν' => ?_⟩
    rw [h]
    linarith [hν ν']

theorem secures_neg_iff {z : Word N} {ε : ℝ} :
    P.Secures z .neg false ε ↔ P.value z ≤ ε := by
  obtain ⟨μ, ν, -, hμ, hν⟩ := P.exists_saddle_value z
  have h (μ ν) : Pr (P.outcome z .neg ν μ) {v | v ≠ false} = P.score z μ ν := by
    rw [outcome_neg, Pr_ne_false, score]
  constructor
  · rintro ⟨ν', h'⟩
    have := h' μ
    rw [h] at this
    exact (hν ν').trans this
  · intro hε
    refine ⟨ν, fun μ' => ?_⟩
    rw [h]
    exact (hμ μ').trans hε

/-- "The directional guarantee, equivalently `|V(z) − f(z)| ≤ ε`." -/
theorem directional_iff_value {f : Problem N} {ε : ℝ} :
    P.Directional f ε ↔ ∀ z : f.promise, |P.value z - bit (f.decision z)| ≤ ε := by
  refine forall_congr' fun z => ?_
  have h₀ := P.value_nonneg z
  have h₁ := P.value_le_one z
  cases f.decision z
  · simp [secures_neg_iff, abs_of_nonneg h₀]
  · rw [bit_true, abs_sub_comm, abs_of_nonneg (by linarith)]
    simp only [forall_const, Bool.true_eq_false, false_implies, and_true, secures_pos_iff]
    constructor <;> intro <;> linarith

/-- A free finite public draw before play, with law independent of the record. Both advocates
learn the draw, so a plan specifies a plan for each outcome. The error averages over the draw. -/
noncomputable def initialDraw {Ω : Type} [Finite Ω] (law : PMF Ω) (P : Ω → Protocol N) :
    Protocol N where
  Plan i := ∀ ω, (P ω).Plan i
  verdict z p := law.bind fun ω => (P ω).verdict z fun i => p i ω

end Protocol

end TrulyConcurrentDebate
