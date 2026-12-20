module

public import TrulyConcurrentDebate.Judge
public import Mathlib.Order.Sum.Order
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# From the directional guarantee to full correctness

The reduction described at the end of the discussion of Definition 2.4. A directional debate of
positive height in the basic model yields (2.2) at the same height and error. Two disjoint copies
are run, with the owners exchanged in the second, and in an isolated opening each advocate reports
a label, its claimed value of `f(z)`.
-/

@[expose] public section

namespace TrulyConcurrentDebate

/-! ### The order -/

namespace LabelledOrder

/-- The same events with the owners exchanged. -/
def exchange (O : LabelledOrder) : LabelledOrder where
  Event := O.Event
  owner e := (O.owner e).opp

/-- Two orders side by side. Events of different parts are concurrent. -/
def disjoint (O₁ O₂ : LabelledOrder) : LabelledOrder where
  Event := O₁.Event ⊕ O₂.Event
  owner := Sum.elim O₁.owner O₂.owner

/-- One isolated opening for each advocate. -/
def openings : LabelledOrder where
  Event := Advocate
  order :=
    { le := Eq
      le_refl := Eq.refl
      le_trans := fun _ _ _ => Eq.trans
      le_antisymm := fun _ _ h _ => h }
  owner := id

/-- Two disjoint copies, with the owners exchanged in the second, and two isolated openings. -/
def bothWays (O : LabelledOrder) : LabelledOrder := (O.disjoint O.exchange).disjoint openings

variable {O O₁ O₂ : LabelledOrder}

theorem rank_inl (e : O₁) : (O₁.disjoint O₂).rank (.inl e) = O₁.rank e := by
  refine rank_map (O' := O₁.disjoint O₂) Sum.inl (fun e d' => ?_) e
  constructor
  · intro h
    match d', h with
    | .inl d, h => exact ⟨d, Sum.inl_lt_inl_iff.mp h, rfl⟩
    | .inr d, h => exact (Sum.not_inr_lt_inl h).elim
  · rintro ⟨d, h, rfl⟩
    exact Sum.inl_lt_inl_iff.mpr h

theorem rank_inr (e : O₂) : (O₁.disjoint O₂).rank (.inr e) = O₂.rank e := by
  refine rank_map (O' := O₁.disjoint O₂) Sum.inr (fun e d' => ?_) e
  constructor
  · intro h
    match d', h with
    | .inl d, h => exact (Sum.not_inl_lt_inr h).elim
    | .inr d, h => exact ⟨d, Sum.inr_lt_inr_iff.mp h, rfl⟩
  · rintro ⟨d, h, rfl⟩
    exact Sum.inr_lt_inr_iff.mpr h

theorem height_disjoint : (O₁.disjoint O₂).height = max O₁.height O₂.height := by
  refine eq_of_forall_ge_iff fun c => ?_
  rw [max_le_iff, height_le_iff, height_le_iff, height_le_iff]
  refine Sum.forall.trans (and_congr ?_ ?_)
  · exact forall_congr' fun e => by rw [rank_inl]
  · exact forall_congr' fun e => by rw [rank_inr]

theorem height_exchange : O.exchange.height = O.height := rfl

theorem height_openings : openings.height = 1 := by
  have h (i : openings) : openings.rank i ≤ 0 + 1 :=
    rank_le_succ_iff.mpr fun _ hd => (hd.ne hd.le).elim
  have hpos : 0 < openings.rank Advocate.pos := rank_pos (O := openings) Advocate.pos
  exact le_antisymm (height_le_iff.mpr h) (hpos.trans_le (rank_le_height (O := openings) _))

/-- The reduction keeps the height, provided it is positive. -/
theorem height_bothWays (h : 0 < O.height) : O.bothWays.height = O.height := by
  rw [bothWays, height_disjoint, height_disjoint, height_exchange, height_openings, max_self]
  exact max_eq_left h

end LabelledOrder

/-! ### The debate -/

namespace Debate

variable {O O₁ O₂ : LabelledOrder}

/-- The same alphabets and queries with the owners exchanged. -/
def exchange (D : Debate O) : Debate O.exchange where
  Report := D.Report
  finite_report := D.finite_report
  nonempty_report := D.nonempty_report
  Query := D.Query
  query := D.query
  query_surjective := D.query_surjective

/-- Two debates side by side. No query crosses from one to the other. -/
def disjoint (D₁ : Debate O₁) (D₂ : Debate O₂) : Debate (O₁.disjoint O₂) where
  Report := Sum.elim D₁.Report D₂.Report
  finite_report := Sum.rec D₁.finite_report D₂.finite_report
  nonempty_report := Sum.rec D₁.nonempty_report D₂.nonempty_report
  Query := Sum.elim D₁.Query D₂.Query
  query
    | .inl e => fun u => D₁.query e fun d => u ⟨.inl d.val, Sum.inl_lt_inl_iff.mpr d.property⟩
    | .inr e => fun u => D₂.query e fun d => u ⟨.inr d.val, Sum.inr_lt_inr_iff.mpr d.property⟩
  query_surjective
    | .inl e => fun x => by
      obtain ⟨u, rfl⟩ := D₁.query_surjective e x
      exact ⟨fun
        | ⟨.inl d, h⟩ => u ⟨d, Sum.inl_lt_inl_iff.mp h⟩
        | ⟨.inr _, h⟩ => (Sum.not_inr_lt_inl h).elim, rfl⟩
    | .inr e => fun x => by
      obtain ⟨u, rfl⟩ := D₂.query_surjective e x
      exact ⟨fun
        | ⟨.inl _, h⟩ => (Sum.not_inl_lt_inr h).elim
        | ⟨.inr d, h⟩ => u ⟨d, Sum.inr_lt_inr_iff.mp h⟩, rfl⟩

/-- Each advocate reports a bit in an isolated opening. -/
def labels : Debate .openings where
  Report _ := Bool
  Query _ := Unit
  query _ _ := ()
  query_surjective _ _ := ⟨fun _ => false, rfl⟩

/-- The debate of the reduction. -/
def bothWays (D : Debate O) : Debate O.bothWays := (D.disjoint D.exchange).disjoint labels

variable {D : Debate O} {N : ℕ}

/-- The transcript of the first copy. -/
def firstCopy (m : D.bothWays.Transcript) : D.Transcript := fun e => m (.inl (.inl e))

/-- The transcript of the second copy, where the owners are exchanged. -/
def secondCopy (m : D.bothWays.Transcript) : D.Transcript := fun e => m (.inl (.inr e))

/-- The label reported by `i`. -/
def label (m : D.bothWays.Transcript) (i : Advocate) : Bool := m (.inr i)

/-- The judge of the reduction. "Return the common label on agreement. Otherwise use only the copy
in which the claimant of one plays the original `+` role." It makes one read. -/
def _root_.TrulyConcurrentDebate.Judge.bothWays (J : Judge D.Transcript N) :
    Judge D.bothWays.Transcript N where
  address m := if label m .pos then J.address (firstCopy m) else J.address (secondCopy m)
  rule m v :=
    if label m .pos = label m .neg then label m .pos
    else if label m .pos then J.rule (firstCopy m) v else J.rule (secondCopy m) v

theorem verdict_bothWays (J : Judge D.Transcript N) (z : Word N) (m : D.bothWays.Transcript) :
    J.bothWays.verdict z m =
      if label m .pos = label m .neg then label m .pos
      else if label m .pos then J.verdict z (firstCopy m) else J.verdict z (secondCopy m) := by
  simp only [Judge.verdict, Judge.bothWays]
  split_ifs <;> rfl

/-! ### Policies -/

/-- The plans that a pair of advocates uses in the first copy. -/
def firstPlans (p : ∀ i, D.bothWays.Plan i) (i : Advocate) : D.Plan i :=
  fun e => p i ⟨.inl (.inl e.val), e.property⟩

/-- The plans used in the second copy. The original role of `i` is played by its opponent. -/
def secondPlans (p : ∀ i, D.bothWays.Plan i) (i : Advocate) : D.Plan i :=
  fun e => p i.opp ⟨.inl (.inr e.val), congrArg Advocate.opp e.property⟩

theorem firstCopy_transcript (p : ∀ i, D.bothWays.Plan i) :
    firstCopy (transcript p) = transcript (firstPlans p) :=
  IsPlay.eq_transcript fun e => isPlay_transcript p (.inl (.inl e))

theorem secondCopy_transcript (p : ∀ i, D.bothWays.Plan i) :
    secondCopy (transcript p) = transcript (secondPlans p) :=
  IsPlay.eq_transcript fun e => isPlay_transcript p (.inl (.inr e))

/-- The label that a plan of `i` reports. Its query is constant, so this is fixed in advance. -/
def planLabel {i : Advocate} (p : D.bothWays.Plan i) : Bool := p ⟨.inr i, rfl⟩ ()

theorem label_transcript (p : ∀ i, D.bothWays.Plan i) (i : Advocate) :
    label (transcript p) i = planLabel (p i) :=
  isPlay_transcript p (.inr i)

/-- The original role covered by the directional guarantee when the answer is `b`. It is `+` for
the answer one and `−` for the answer zero. -/
@[reducible] def _root_.TrulyConcurrentDebate.Advocate.claiming : Bool → Advocate
  | true => .pos
  | false => .neg

/-- An honest advocate `i` reports the correct label `b`. "Its identity and label determine which
copy to play honestly in case of disagreement." There it plays the plan `p` in the original role
covered by the directional guarantee. Its moves in the other copy are arbitrary. -/
noncomputable def honestPlan (i : Advocate) (b : Bool) (p : D.Plan (.claiming b)) :
    D.bothWays.Plan i
  | ⟨.inl (.inl e), h⟩ => if hi : i = .claiming b then p ⟨e, h.trans hi⟩ else
      fun _ => Classical.choice (D.nonempty_report e)
  | ⟨.inl (.inr e), h⟩ => if hi : i.opp = .claiming b then
      p ⟨e, (Advocate.opp_eq_iff.mp h).trans hi⟩ else
      fun _ => Classical.choice (D.nonempty_report e)
  | ⟨.inr _, _⟩ => fun _ => b

/-- "Against a pure opponent the other label is fixed and the opponent restricts to a legal plan in
that copy." If the labels disagree, the verdict is that of the original debate against a plan `q'`
that depends only on the opponent's plan `q`. -/
theorem verdict_honestPlan (J : Judge D.Transcript N) (z : Word N) (i : Advocate) (b : Bool)
    (q : D.bothWays.Plan i.opp) :
    (∀ p, J.bothWays.verdict z (transcript (Advocate.pair i (honestPlan i b p) q)) = b) ∨
      ∃ q' : D.Plan (Advocate.claiming b).opp, ∀ p,
        J.bothWays.verdict z (transcript (Advocate.pair i (honestPlan i b p) q)) =
          J.verdict z (transcript (Advocate.pair (.claiming b) p q')) := by
  have hi (p) : label (transcript (Advocate.pair i (honestPlan i b p) q)) i = b :=
    (label_transcript _ i).trans (by rw [Advocate.pair_self]; rfl)
  have ho (p) : label (transcript (Advocate.pair i (honestPlan i b p) q)) i.opp =
      planLabel q := (label_transcript _ i.opp).trans (by rw [Advocate.pair_opp])
  by_cases hq : planLabel q = b
  · refine .inl fun p => ?_
    rw [verdict_bothWays]
    cases i <;> simp_all
  · right
    replace hq : planLabel q = !b := Bool.eq_not.mpr hq
    cases i <;> cases b
    · refine ⟨fun e => q ⟨.inl (.inr e.val), congrArg Advocate.opp e.property⟩, fun p => ?_⟩
      rw [verdict_bothWays, hi, ho, hq, secondCopy_transcript]
      refine congrArg (J.verdict z) (congrArg transcript ?_)
      funext j e
      cases j <;> rfl
    · refine ⟨fun e => q ⟨.inl (.inl e.val), e.property⟩, fun p => ?_⟩
      rw [verdict_bothWays, hi, ho, hq, firstCopy_transcript]
      refine congrArg (J.verdict z) (congrArg transcript ?_)
      funext j e
      cases j <;> rfl
    · refine ⟨fun e => q ⟨.inl (.inl e.val), e.property⟩, fun p => ?_⟩
      rw [verdict_bothWays, hi, ho, hq, firstCopy_transcript]
      refine congrArg (J.verdict z) (congrArg transcript ?_)
      funext j e
      cases j <;> rfl
    · refine ⟨fun e => q ⟨.inl (.inr e.val), congrArg Advocate.opp e.property⟩, fun p => ?_⟩
      rw [verdict_bothWays, hi, ho, hq, secondCopy_transcript]
      refine congrArg (J.verdict z) (congrArg transcript ?_)
      funext j e
      cases j <;> rfl

/-! ### The reduction -/

/-- A directional debate in the basic model secures every answer from both sides once it is run
both ways, with the same error. -/
theorem correct_bothWays {J : Judge D.Transcript N} {f : Problem N} {ε : ℝ}
    (h : (D.protocol J.toRandom).Directional f ε) :
    (D.bothWays.protocol J.bothWays.toRandom).Correct f ε := by
  intro z i
  have hb : (D.protocol J.toRandom).Secures z (.claiming (f.decision z)) (f.decision z) ε := by
    have := h z
    cases hz : f.decision z
    · exact this.2 hz
    · exact this.1 hz
  generalize f.decision z = b at hb ⊢
  obtain ⟨μ, hμ⟩ := hb
  refine ⟨μ.map (honestPlan (D := D) i b), (D.bothWays.securesWith_iff J.bothWays).mpr fun q => ?_⟩
  refine (Pr_map (α := D.Plan (.claiming b)) μ (honestPlan i b) _).trans_le ?_
  rcases verdict_honestPlan J z i b q with H | ⟨q', H⟩
  · refine le_trans (le_of_eq ?_) hμ.nonneg
    refine (congrArg (Pr μ) ?_).trans (Pr_empty μ)
    exact Set.eq_empty_of_forall_notMem fun p hp => hp (H p)
  · simpa [H] using (D.securesWith_iff J).mp hμ q'

/-- The cost is `2B + 2` for fixed fields. -/
theorem cost_fixedFields_bothWays (D : Debate O) :
    D.bothWays.fixedFields.cost = 2 * D.fixedFields.cost + 2 := by
  let := Fintype.ofFinite O.Event
  let : Fintype O.bothWays.Event := inferInstanceAs (Fintype ((O.Event ⊕ O.Event) ⊕ Advocate))
  have h : D.fixedFields.cost = ∑ e : O.Event, fieldWidth (D.Report e) :=
    Encoding.cost_fixedFields _
  have h' : D.bothWays.fixedFields.cost =
      ∑ e : (O.Event ⊕ O.Event) ⊕ Advocate, fieldWidth (D.bothWays.Report e) :=
    Encoding.cost_fixedFields _
  have hlabel : ∑ _i : Advocate, fieldWidth Bool = 2 := by
    rw [fieldWidth_bool]
    rfl
  rw [h', h, Fintype.sum_sum_type, Fintype.sum_sum_type, two_mul]
  exact congrArg _ hlabel

/-- The cost is `O(B + 1)` with framing. If the debate has any encoding of cost `B`, then
`2B + 4` bits suffice. -/
theorem exists_encoding_bothWays (D : Debate O) (E : Encoding D.Transcript) :
    ∃ E' : Encoding D.bothWays.Transcript, E'.cost ≤ 2 * E.cost + 4 := by
  have hwidth : fieldWidth D.Transcript ≤ E.cost + 1 :=
    Nat.clog_le_of_le_pow (E.card_le.trans (Nat.sub_le _ _))
  refine ⟨⟨fun m => field (firstCopy m) ++ (field (secondCopy m) ++
    (field (label m .pos) ++ field (label m .neg))), fun m m' h => ?_⟩, maxLength_le fun m => ?_⟩
  · obtain ⟨h₁, h⟩ := field_append_inj h
    obtain ⟨h₂, h⟩ := field_append_inj h
    obtain ⟨h₃, h⟩ := field_append_inj h
    have h₄ := field_injective h
    funext e
    match e with
    | .inl (.inl e) => exact congrFun h₁ e
    | .inl (.inr e) => exact congrFun h₂ e
    | .inr .pos => exact h₃
    | .inr .neg => exact h₄
  · simp only [List.length_append, length_field, fieldWidth_bool]
    omega

/-- **The reduction at the end of §2.** "If we may change the order, a directional debate of
positive height in the basic model yields (2.2) at the same height and error." The cost is `2B + 2`
for fixed fields and `O(B + 1)` with framing. -/
theorem exists_correct_of_directional (D : Debate O) (hO : 0 < O.height)
    (J : Judge D.Transcript N) (f : Problem N) (ε : ℝ)
    (h : (D.protocol J.toRandom).Directional f ε) :
    ∃ (O' : LabelledOrder) (D' : Debate O') (J' : Judge D'.Transcript N),
      O'.height = O.height ∧ (D'.protocol J'.toRandom).Correct f ε ∧
      D'.fixedFields.cost = 2 * D.fixedFields.cost + 2 ∧
      ∀ E : Encoding D.Transcript, ∃ E' : Encoding D'.Transcript, E'.cost ≤ 2 * E.cost + 4 :=
  ⟨O.bothWays, D.bothWays, J.bothWays, LabelledOrder.height_bothWays hO, correct_bothWays h,
    D.cost_fixedFields_bothWays, D.exists_encoding_bothWays⟩

end Debate

end TrulyConcurrentDebate
