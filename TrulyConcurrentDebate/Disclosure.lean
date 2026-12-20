module

public import TrulyConcurrentDebate.Replay

/-!
# Disclosure rules on a fixed order

§8 of the paper compares two disclosure rules on one owner-labelled order. A rule names the earlier
reports delivered to each event. The designer is then free to choose the alphabets, the judge and
the encoding, and `Disclosure.cost` is the least cost over all these choices.

Two rules matter. `Disclosure.full` delivers every earlier report. `Disclosure.ofWaits` delivers
what each event saw before some waits were added.
-/

@[expose] public section

namespace TrulyConcurrentDebate

open Debate

variable {O : LabelledOrder} {N : ℕ}

/-! ### Changing the queries -/

namespace Debate

variable (D : Debate O) (X : O → Type) (q : ∀ e, D.Reports (O.past e) → X e)
  (hq : ∀ e, Function.Surjective (q e))

/-- The debate with the same order and report alphabets and the queries `q`. -/
def requery : Debate O where
  Report := D.Report
  Query := X
  query := q
  query_surjective := hq

variable {D X q hq}

theorem transcript_requery (φ : ∀ e, X e → D.Query e) (hφ : ∀ e u, φ e (q e u) = D.query e u)
    (p : ∀ i, D.Plan i) :
    transcript (D := D.requery X q hq) (fun i e x => p i e (φ e x)) = transcript p := by
  refine (IsPlay.eq_transcript (D := D.requery X q hq) fun e => ?_).symm
  refine (isPlay_transcript p e).trans ?_
  exact congrArg (p (O.owner e) ⟨e, rfl⟩) (hφ e _).symm

/-- Queries that carry the same information give equivalent debates. -/
theorem secures_requery (φ : ∀ e, X e → D.Query e) (hφ : ∀ e u, φ e (q e u) = D.query e u)
    (ψ : ∀ e, D.Query e → X e) (hψ : ∀ e u, ψ e (D.query e u) = q e u)
    (J : RandomJudge D.Transcript N) {z : Word N} {i : Advocate} {b : Bool} {ε : ℝ}
    (h : (D.protocol J).Secures z i b ε) :
    ((D.requery X q hq).protocol J).Secures z i b ε := by
  obtain ⟨μ, hμ⟩ := h
  refine ⟨_, hμ.map (P' := (D.requery X q hq).protocol J) (fun p e x => p e (φ e x))
    fun τ => ⟨fun e x => τ e (ψ e x), fun p => ?_⟩⟩
  refine congrArg (J.verdict z) (Eq.trans ?_ (transcript_requery (hq := hq) φ hφ _))
  refine congrArg transcript ?_
  funext i' e x
  obtain ⟨u, rfl⟩ := hq e x
  cases i <;> cases i' <;> simp [Advocate.pair, hφ, hψ] <;> rfl

end Debate

/-! ### Disclosure rules -/

/-- A disclosure rule on the order `O`. It names the earlier reports that are delivered to each
event. -/
def Disclosure (O : LabelledOrder) : Type := ∀ e : O, Set (O.past e)

namespace Disclosure

/-- Every event sees its whole past. -/
def full (O : LabelledOrder) : Disclosure O := fun _ => Set.univ

/-- After waits are added, every event sees what it saw before. "Under `q^Loc` project the past of
each reply to its original opening." -/
def ofWaits (w : O.Waits) : Disclosure (O.wait w) := fun e => {d | O.order.lt d.val e}

section Debate

variable (v : Disclosure O) (M : O → Type) [∀ e, Finite (M e)] [∀ e, Nonempty (M e)]

open scoped Classical in
/-- The debate with the alphabets `M` under the rule `v`. -/
def debate : Debate O :=
  (fullDisclosure O M).requery (fun e => ∀ d : v e, M d.val) (fun _ u d => u d.val) fun e x =>
    ⟨fun d => if h : d ∈ v e then x ⟨d, h⟩ else Classical.arbitrary _,
      funext fun d => dite_eq_left d.property⟩

variable {M} in
theorem secures_full_iff (J : RandomJudge (∀ e, M e) N) {z : Word N} {i : Advocate} {b : Bool}
    {ε : ℝ} : (((full O).debate M).protocol J).Secures z i b ε ↔
      ((fullDisclosure O M).protocol J).Secures z i b ε := by
  constructor
  · exact secures_requery (D := (full O).debate M) (X := fun e => ∀ d : O.past e, M d)
      (q := fun _ u => u) (hq := fun _ => Function.surjective_id) (fun _ x d => x d.val)
      (fun _ _ => rfl) (fun _ x d => x ⟨d, trivial⟩) (fun _ _ => rfl) J
  · exact secures_requery (D := fullDisclosure O M)
      (X := fun e => ∀ d : full O e, M d.val) (q := fun _ u d => u d.val)
      (fun _ x d => x ⟨d, trivial⟩) (fun _ _ => rfl) (fun _ x d => x d.val) (fun _ _ => rfl) J

end Debate

/-- **Theorem 8.2**, first step. "Proposition 2.5 preserves the distribution of the entire
transcript", so a guarantee survives the waits if every event keeps its old query. -/
theorem secures_ofWaits (w : O.Waits) (M : O → Type) [hf : ∀ e, Finite (M e)]
    [hn : ∀ e, Nonempty (M e)] (J : RandomJudge (∀ e, M e) N) {z : Word N} {i : Advocate}
    {b : Bool} {ε : ℝ} (h : ((fullDisclosure O M).protocol J).Secures z i b ε) :
    ((@debate (O.wait w) (ofWaits w) M hf hn).protocol J).Secures z i b ε := by
  have h' : (((fullDisclosure O M).wait w).protocol J).Secures z i b ε := by
    obtain ⟨μ, hμ⟩ := h
    have := hμ.map (P' := ((fullDisclosure O M).wait w).protocol J) id
      fun τ => ⟨τ, fun p => congrArg (J.verdict z) (transcript_wait w _)⟩
    exact ⟨_, this⟩
  have : ∀ e : O.wait w, Finite (M e) := hf
  have : ∀ e : O.wait w, Nonempty (M e) := hn
  let M' : O.wait w → Type := M
  exact secures_requery (D := (fullDisclosure O M).wait w)
    (X := fun e => ∀ d : ofWaits w e, M' d.val) (q := fun _ u d => u d.val)
    (fun e x d => x ⟨⟨d.val, w.extends_lt d.property⟩, d.property⟩) (fun _ _ => rfl)
    (fun e x d => x ⟨d.val.val, d.property⟩) (fun _ _ => rfl) J h'

/-! ### The optimal cost under a rule -/

/-- The optimal cost of deciding `f` at error `ε` on the order `O` under the rule `v`. The minimum
is over the alphabets, the judges with at most one read and the encodings, as in **Theorem 8.2**,
"The protocol designer may optimise the alphabets, encodings and judge separately under the two
rules." It is `⊤` if no choice works. -/
noncomputable def cost (v : Disclosure O) (ε : ℝ) (f : Problem N) : ℕ∞ :=
  ⨅ (M : O → Type) (_ : ∀ e, Finite (M e)) (_ : ∀ e, Nonempty (M e))
    (J : Judge (v.debate M).Transcript N) (_ : ((v.debate M).protocol J.toRandom).Correct f ε)
    (E : Encoding (v.debate M).Transcript), (E.cost : ℕ∞)

theorem cost_le {v : Disclosure O} {ε : ℝ} {f : Problem N} {M : O → Type}
    [hf : ∀ e, Finite (M e)] [hn : ∀ e, Nonempty (M e)] {J : Judge (v.debate M).Transcript N}
    (hJ : ((v.debate M).protocol J.toRandom).Correct f ε) (E : Encoding (v.debate M).Transcript) :
    v.cost ε f ≤ E.cost :=
  iInf_le_of_le M <| iInf_le_of_le hf <| iInf_le_of_le hn <| iInf_le_of_le J <|
    iInf_le_of_le hJ <| iInf_le _ E

theorem le_cost_iff {v : Disclosure O} {ε : ℝ} {f : Problem N} {B : ℕ∞} :
    B ≤ v.cost ε f ↔ ∀ (M : O → Type) [∀ e, Finite (M e)] [∀ e, Nonempty (M e)]
      (J : Judge (v.debate M).Transcript N), ((v.debate M).protocol J.toRandom).Correct f ε →
        ∀ E : Encoding (v.debate M).Transcript, B ≤ E.cost := by
  simp only [cost, le_iInf_iff]

/-! ### Transfer to public rounds -/

variable {M : O → Type} [∀ e, Finite (M e)] [∀ e, Nonempty (M e)]

/-- **Theorem 8.2**, second step. On a round order, "grouping each owner's reports in each layer"
turns full disclosure into public rounds, one for each rank, at no additional cost. The judge may be
random and only the directional guarantee is needed. -/
theorem exists_public_of_full (hround : ∀ d e : O, O.rank d < O.rank e → d < e) {f : Problem N}
    {ε : ℝ} (J : RandomJudge ((full O).debate M).Transcript N)
    (E : Encoding ((full O).debate M).Transcript)
    (h : (((full O).debate M).protocol J).Directional f ε) :
    ∃ (D : PublicDebate O.height) (J' : RandomJudge D.Path N) (E' : D.PaidBits),
      (D.protocol J').Directional f ε ∧ E'.cost ≤ E.cost := by
  have h' : ((fullDisclosure O M).protocol J).Directional f ε := fun z =>
    ⟨fun hz => (secures_full_iff J).mp ((h z).1 hz), fun hz => (secures_full_iff J).mp ((h z).2 hz)⟩
  exact ⟨_, _, (fullDisclosure O M).publicBits E, directional_publicRounds hround h',
    (fullDisclosure O M).cost_publicBits_le E⟩

/-- **Proposition A.2** with its cost. At zero error every debate has a public simulation with as
many rounds as the order has ranks, whatever its queries disclose. -/
theorem _root_.TrulyConcurrentDebate.Debate.exists_public_of_exact (D : Debate O) {f : Problem N}
    (J : RandomJudge D.Transcript N) (E : Encoding D.Transcript)
    (h : (D.protocol J).Directional f 0) :
    ∃ (D' : PublicDebate O.height) (J' : RandomJudge D'.Path N) (E' : D'.PaidBits),
      (D'.protocol J').Directional f 0 ∧ E'.cost ≤ E.cost :=
  ⟨_, _, D.publicBits E, directional_publicRounds_of_exact h, D.cost_publicBits_le E⟩

end Disclosure

end TrulyConcurrentDebate
