module

public import TrulyConcurrentDebate.CausalOrder
public import TrulyConcurrentDebate.FiniteLaw
public import Mathlib.Logic.Relation
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Finite.Prod

/-!
# Truly concurrent debates

Definition 2.1, with the recursion (2.1) for the transcript, and Proposition 2.5 (adding waits).
-/

@[expose] public section

namespace TrulyConcurrentDebate

/-- **Definition 2.1**, a truly concurrent debate on the owner-labelled order `O` of its report
events. It consists of the report alphabets and the disclosure rule.

Types live in `Type`, which loses nothing because all the sets involved are finite. -/
structure Debate (O : LabelledOrder) where
  /-- The report alphabet `M_e`. -/
  Report : O → Type
  [finite_report : ∀ e, Finite (Report e)]
  [nonempty_report : ∀ e, Nonempty (Report e)]
  /-- The set `X_e` of values of the query at `e`. -/
  Query : O → Type
  /-- The query `q_e : M(U_e) → X_e`. The family of queries is the disclosure rule. -/
  query : ∀ e, (∀ d : O.past e, Report d) → Query e
  /-- `X_e` is the image of `q_e`. -/
  query_surjective : ∀ e, Function.Surjective (query e)

namespace Debate

attribute [instance] finite_report nonempty_report

variable {O : LabelledOrder} (D : Debate O)

/-- The product `M(U) = ∏_{d ∈ U} M_d` for a set `U` of events. -/
abbrev Reports (U : Set O) := ∀ d : U, D.Report d

/-- A transcript is an element of `M(D)`, one report for each event. -/
abbrev Transcript := ∀ e, D.Report e

/-- The policy set `P_i = ∏_{o(e) = i} M_e ^ X_e`. A *pure policy*, or *plan*, of `i` specifies
one reply function `p_e : X_e → M_e` for every event it owns. -/
abbrev Plan (i : Advocate) := ∀ e : {e : O // O.owner e = i}, D.Query e → D.Report e

/-- A *mixed policy* is a probability distribution on `P_i`. -/
abbrev MixedPolicy (i : Advocate) := PMF (D.Plan i)

/-- The restriction of a transcript to the past of `e`. -/
abbrev before (m : D.Transcript) (e : O) : D.Reports (O.past e) := fun d => m d

instance (e : O) : Finite (D.Query e) := Finite.of_surjective _ (D.query_surjective e)
instance (e : O) : Nonempty (D.Query e) := Nonempty.map (D.query e) inferInstance
instance (i : Advocate) : Finite (D.Plan i) := inferInstance
instance (i : Advocate) : Nonempty (D.Plan i) := inferInstance

/-- The disclosure rule with the identity as every query, *full disclosure of the past*. -/
def fullDisclosure (O : LabelledOrder) (M : O → Type) [∀ e, Finite (M e)]
    [∀ e, Nonempty (M e)] : Debate O where
  Report := M
  Query e := ∀ d : O.past e, M d
  query _ := id
  query_surjective _ := Function.surjective_id

variable {D}

/-- An *opening* is an event with empty past. Its query is constant. -/
theorem query_opening {e : O} (he : IsMin e) (u v : D.Reports (O.past e)) :
    D.query e u = D.query e v :=
  congrArg _ (funext fun d => (he.not_lt d.property).elim)

/-- The reply function used at `e` under a pair of plans. -/
def reply (p : ∀ i, D.Plan i) (e : O) : D.Query e → D.Report e := p (O.owner e) ⟨e, rfl⟩

/-- **Equation (2.1)**. Each coordinate is the owner's reply to its query. -/
def IsPlay (p : ∀ i, D.Plan i) (m : D.Transcript) : Prop :=
  ∀ e, m e = reply p e (D.query e (D.before m e))

/-- The transcript `F_D(p)` of a pair of plans. -/
noncomputable def transcript (p : ∀ i, D.Plan i) : D.Transcript :=
  (wellFounded_lt (α := O)).fix fun e m => reply p e (D.query e fun d => m d d.property)

/-- The transcript satisfies (2.1). -/
theorem isPlay_transcript (p : ∀ i, D.Plan i) : IsPlay p (transcript p) := fun e => by
  rw [transcript, WellFounded.fix_eq]

/-- "Induction on rank forces each coordinate." -/
theorem IsPlay.eq_transcript {p : ∀ i, D.Plan i} {m : D.Transcript} (h : IsPlay p m) :
    m = transcript p := by
  funext e
  induction e using (wellFounded_lt (α := O)).induction with
  | _ e ih =>
    rw [h e, isPlay_transcript p e]
    exact congrArg _ (congrArg _ (funext fun d => ih d d.property))

/-- **Proposition 2.5**, first part. Every pair of pure policies gives a unique transcript. -/
theorem existsUnique_isPlay (p : ∀ i, D.Plan i) : ∃! m, IsPlay p m :=
  ⟨transcript p, isPlay_transcript p, fun _ h => h.eq_transcript⟩

/-! ### Evaluating the events one at a time -/

/-- One step of an asynchronous evaluation. An event that has not yet been evaluated is
*available* once its whole past has been, and is then evaluated from its query. -/
inductive Step (p : ∀ i, D.Plan i) :
    (∀ e, Option (D.Report e)) → (∀ e, Option (D.Report e)) → Prop
  | eval [DecidableEq O] (s : ∀ e, Option (D.Report e)) (e : O) (u : D.Reports (O.past e))
      (new : s e = none) (available : ∀ d : O.past e, s d = some (u d)) :
      Step p s (Function.update s e (some (reply p e (D.query e u))))

/-- Every report produced by a partial evaluation agrees with the transcript. -/
theorem eq_transcript_of_steps {p : ∀ i, D.Plan i} {s : ∀ e, Option (D.Report e)}
    (h : Relation.ReflTransGen (Step p) (fun _ => none) s) (e : O) (x : D.Report e)
    (hx : s e = some x) : x = transcript p e := by
  induction h generalizing e with
  | refl => cases hx
  | tail _ hstep ih =>
    cases hstep with
    | eval s e' u new available =>
      by_cases he : e = e'
      · subst he
        rw [Function.update_self, Option.some_inj] at hx
        rw [← hx, isPlay_transcript p e]
        exact congrArg _ (congrArg _ (funext fun d => ih d _ (available d)))
      · rw [Function.update_of_ne he] at hx
        exact ih e x hx

/-- **Proposition 2.5**, "independently of the order in which available events are evaluated".
An evaluation that can no longer be continued has produced the whole transcript. -/
theorem complete_of_steps {p : ∀ i, D.Plan i} {s : ∀ e, Option (D.Report e)}
    (h : Relation.ReflTransGen (Step p) (fun _ => none) s) (hmax : ∀ s', ¬Step p s s') :
    s = fun e => some (transcript p e) := by
  classical
  funext e
  induction e using (wellFounded_lt (α := O)).induction with
  | _ e ih =>
    cases hs : s e with
    | none =>
      exact (hmax _ (.eval s e (D.before (transcript p) e) hs fun d => ih d d.property)).elim
    | some x => rw [eq_transcript_of_steps h e x hs]

/-- Every evaluation stops. Each step evaluates one more event. -/
theorem wellFounded_step (p : ∀ i, D.Plan i) : WellFounded (flip (Step p)) := by
  classical
  refine Subrelation.wf (r := InvImage (· < ·) fun s => {e | s e = none}) ?_
    (InvImage.wf _ (wellFounded_lt (α := Set O)))
  intro s' s hstep
  cases hstep with
  | eval _ e u new available =>
    refine ⟨fun d hd => ?_, fun hs => ?_⟩
    · by_cases h : d = e
      · exact h ▸ new
      · rwa [Set.mem_ofPred_eq, Function.update_of_ne h] at hd
    · have := hs (show e ∈ {e | s e = none} from new)
      rw [Set.mem_ofPred_eq, Function.update_self] at this
      cases this

/-! ### Policies -/

/-- Constant reply functions realise every tuple of reports. -/
theorem exists_transcript_eq (m : D.Transcript) : ∃ p : ∀ i, D.Plan i, transcript p = m :=
  ⟨fun _ e _ => m e, (IsPlay.eq_transcript fun _ => rfl).symm⟩

variable (D) in
/-- "The information sets at `e` group histories by `q_e`, so pure team strategies are precisely
`P_i`." Reply functions on `X_e` correspond to functions of the past that are constant on the
fibres of `q_e`. -/
noncomputable def replyEquiv (e : O) : (D.Query e → D.Report e) ≃
    {g : D.Reports (O.past e) → D.Report e // Function.FactorsThrough g (D.query e)} where
  toFun p := ⟨p ∘ D.query e, fun _ _ h => congrArg p h⟩
  invFun g := g.val ∘ Function.surjInv (D.query_surjective e)
  left_inv p := funext fun x => congrArg p (Function.surjInv_eq (D.query_surjective e) x)
  right_inv g := Subtype.ext
    (funext fun _ => g.property (Function.surjInv_eq (D.query_surjective e) _))

/-! ### Adding waits -/

variable (D) in
/-- The debate on the extended order `D'`, with each query composed with restriction to its old
past. The plan sets are unchanged. -/
def wait (w : O.Waits) : Debate (O.wait w) where
  Report := D.Report
  finite_report := D.finite_report
  nonempty_report := D.nonempty_report
  Query := D.Query
  query e u := D.query e fun d => u ⟨d.val, w.extends_lt d.property⟩
  query_surjective e x := by
    classical
    obtain ⟨u, rfl⟩ := D.query_surjective e x
    refine ⟨fun d => if h : O.order.lt d.val e then u ⟨d.val, h⟩ else
      Classical.choice (D.nonempty_report d.val), congrArg _ (funext fun d => ?_)⟩
    exact dite_eq_left d.property

/-- **Proposition 2.5**, second part. Adding waits preserves the transcript for every pair of
pure policies. -/
theorem transcript_wait (w : O.Waits) (p : ∀ i, D.Plan i) :
    transcript (D := D.wait w) p = transcript p :=
  (IsPlay.eq_transcript (D := D.wait w) (p := p) (isPlay_transcript (D := D) p)).symm

/-- **Proposition 2.5**, last part. Adding waits preserves the law of the transcript for every
pair of mixed policies. -/
theorem law_transcript_wait (w : O.Waits) (i : Advocate) (μ : D.MixedPolicy i)
    (ν : D.MixedPolicy i.opp) :
    (product (P := (D.wait w).Plan) i μ ν).map (transcript (D := D.wait w)) =
      (product i μ ν).map transcript :=
  congrArg (fun F => (product (P := D.Plan) i μ ν).map F) (funext (transcript_wait w))

end Debate

end TrulyConcurrentDebate
