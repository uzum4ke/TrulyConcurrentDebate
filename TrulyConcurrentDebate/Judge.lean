module

public import TrulyConcurrentDebate.Debate
public import TrulyConcurrentDebate.Encoding
public import TrulyConcurrentDebate.Protocol

/-!
# The judge

Definition 2.2. The terminal judge makes one trusted read of the record. The file ends with
Definition 2.3 for a truly concurrent debate, written out in full in `Debate.correct_iff`.
-/

@[expose] public section

namespace TrulyConcurrentDebate

/-- **Definition 2.2**, the terminal judge. It sees the play `m`, chooses an address `j(m) ∈ [N]`
and applies a public unary Boolean function `g_m` to the bit stored there. A constant function
dispenses with the read. Neither choice depends on the record. -/
structure Judge (T : Type*) (N : ℕ) where
  /-- The address `j(m)`. -/
  address : T → Fin N
  /-- The verdict rule `g_m`. -/
  rule : T → Bool → Bool

/-- The verdict `J_z(m) = g_m(z_{j(m)})`. -/
def Judge.verdict {T : Type*} {N : ℕ} (J : Judge T N) (z : Word N) (m : T) : Bool :=
  J.rule m (z (J.address m))

/-- A judge that draws privately after play to choose the address and the verdict rule. The draw
is independent of the record. -/
abbrev RandomJudge (T : Type*) (N : ℕ) := T → PMF (Fin N × (Bool → Bool))

namespace RandomJudge

variable {T : Type*} {N : ℕ}

/-- The law of the verdict on a play. -/
noncomputable def verdict (J : RandomJudge T N) (z : Word N) (m : T) : PMF Bool :=
  (J m).map fun r => r.2 (z r.1)

end RandomJudge

/-- A deterministic judge, as in the basic model. -/
noncomputable def Judge.toRandom {T : Type*} {N : ℕ} (J : Judge T N) : RandomJudge T N :=
  fun m => PMF.pure (J.address m, J.rule m)

@[simp] theorem Judge.verdict_toRandom {T : Type*} {N : ℕ} (J : Judge T N) (z : Word N) (m : T) :
    J.toRandom.verdict z m = PMF.pure (J.verdict z m) := by
  rw [RandomJudge.verdict, toRandom, PMF.pure_map, verdict]

namespace Debate

variable {O : LabelledOrder} {N : ℕ} (D : Debate O)

/-- A truly concurrent debate with its judge. In the basic model the judge is `J.toRandom` for a
deterministic judge `J`. -/
noncomputable def protocol (J : RandomJudge D.Transcript N) : Protocol N where
  Plan := D.Plan
  verdict z p := J.verdict z (transcript p)

/-- The probability of a set of verdicts is the probability of the plans that produce them. -/
theorem Pr_outcome (J : Judge D.Transcript N) (z : Word N) (i : Advocate) (μ : D.MixedPolicy i)
    (ν : D.MixedPolicy i.opp) (s : Set Bool) :
    Pr ((D.protocol J.toRandom).outcome z i μ ν) s =
      Pr (product i μ ν) {p | J.verdict z (transcript p) ∈ s} := by
  classical
  change Pr ((product i μ ν).bind fun p => J.toRandom.verdict z (transcript p)) s = _
  simp only [Pr_bind, Judge.verdict_toRandom, Pr_pure]
  rw [Pr_eq_expect]
  rfl

/-- A policy secures an answer if it does so against every pure plan of the opponent. -/
theorem securesWith_iff (J : Judge D.Transcript N) {z : Word N} {i : Advocate} {b : Bool} {ε : ℝ}
    {μ : D.MixedPolicy i} : (D.protocol J.toRandom).SecuresWith z i b ε μ ↔
      ∀ q : D.Plan i.opp, Pr μ {p | J.verdict z (transcript (Advocate.pair i p q)) ≠ b} ≤ ε := by
  classical
  refine (Protocol.securesWith_iff_pure _).trans ?_
  refine forall_congr' fun (q : D.Plan i.opp) => iff_of_eq (congrArg (· ≤ ε) ?_)
  refine (D.Pr_outcome J z i μ (PMF.pure q) _).trans ?_
  rw [Pr_eq_expect, expect_product, Pr_eq_expect]
  simp only [expect_pure]
  rfl

/-- **Definition 2.3** written out, condition (2.2). For each allowed record and each advocate `i`,
some mixed policy `μᵢ` satisfies `Pr_{μᵢ ⊗ νᵢ̄}[J_z(F(p)) ≠ f(z)] ≤ ε` for all `νᵢ̄`. -/
theorem correct_iff (J : Judge D.Transcript N) (f : Problem N) (ε : ℝ) :
    (D.protocol J.toRandom).Correct f ε ↔
      ∀ (z : f.promise) (i : Advocate), ∃ μ : PMF (D.Plan i), ∀ ν : PMF (D.Plan i.opp),
        Pr (product i μ ν) {p | J.verdict z (transcript p) ≠ f.decision z} ≤ ε := by
  refine forall₂_congr fun z i => exists_congr fun μ => forall_congr' fun ν => ?_
  exact iff_of_eq (congrArg (· ≤ ε) (D.Pr_outcome J z i μ ν _))

/-- The encoding of the transcript by one fixed field for every report. -/
noncomputable abbrev fixedFields : Encoding D.Transcript := Encoding.fixedFields D.Report

end Debate

end TrulyConcurrentDebate
