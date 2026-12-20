module

public import TrulyConcurrentDebate.Directional

/-!
# The examples of §2

* Figure 1. With two separate exchanges a reply guesses the question of the other exchange with
  probability `1/2`, and imposing waits changes nothing. Once both questions are disclosed it
  returns that question with certainty.
* The example after (2.3). The value equals the decision at every record, but `−` cannot secure
  the answer one.
-/

@[expose] public section

namespace TrulyConcurrentDebate

/-! ### Figure 1, waiting and disclosure -/

namespace WaitingExample

/-- Two questions `a`, `b` of `+` and the replies `a'`, `b'` of `−`. -/
inductive Event where
  | a | b | a' | b'
  deriving DecidableEq, Fintype

open Event Debate

/-- The owners in Figure 1. -/
def owner : Event → Advocate
  | a | b => .pos
  | a' | b' => .neg

/-- The arrows on the left of Figure 1, `a < a'` and `b < b'`. -/
def Separate : Event → Event → Bool
  | a, a' | b, b' => true
  | _, _ => false

/-- The arrows and waits in the other two panels, where both replies follow both questions. -/
def Both : Event → Event → Bool
  | a, a' | b, b' | a, b' | b, a' => true
  | _, _ => false

/-- The partial order with a given strict part. -/
@[reducible] def orderOf (r : Event → Event → Bool) (irrefl : ∀ x, r x x = false)
    (trans : ∀ x y z, r x y = true → r y z = true → r x z = true) : PartialOrder Event where
  le x y := x = y ∨ r x y = true
  lt x y := r x y = true
  le_refl _ := .inl rfl
  le_trans := by
    rintro x y z (rfl | h) (rfl | h')
    exacts [.inl rfl, .inr h', .inr h, .inr (trans _ _ _ h h')]
  lt_iff_le_not_ge x y := by
    constructor
    · refine fun h => ⟨.inr h, ?_⟩
      rintro (rfl | h')
      · simp [irrefl] at h
      · simpa [irrefl] using trans _ _ _ h h'
    · rintro ⟨rfl | h, h'⟩
      exacts [(h' (.inl rfl)).elim, h]
  le_antisymm := by
    rintro x y (h | h) (h' | h')
    exacts [h, h, h'.symm, by simpa [irrefl] using trans _ _ _ h h']

/-- Separate exchanges, the order on the left of Figure 1. -/
def separate : LabelledOrder where
  Event := Event
  order := orderOf Separate (by decide) (by decide)
  owner := owner

/-- The waits in the middle of Figure 1. -/
def both : separate.Waits where
  order := orderOf Both (by decide) (by decide)
  extends_lt := (by decide : ∀ x y, Separate x y = true → Both x y = true)

/-- No public schedule has exactly the causal pasts of two separate exchanges. -/
theorem not_isRoundOrder_separate : ¬IsRoundOrder separate :=
  not_isRoundOrder_of_concurrent (E := separate) (a := a) (a' := a') (b := b)
    (show Separate a a' = true from rfl)
    ⟨show ¬Separate a b = true by decide, show ¬Separate b a = true by decide⟩
    ⟨show ¬Separate b a' = true by decide, show ¬Separate a' b = true by decide⟩

/-- Every report is a bit, and each reply sees its own question. -/
def exchanges : Debate separate := .fullDisclosure separate fun _ => Bool

/-- The same order as `exchanges.wait both`, but each reply sees both questions. -/
def disclosed : Debate (separate.wait both) := .fullDisclosure _ fun _ => Bool

/-- Two independent fair bits. -/
noncomputable def fairBits : PMF (Bool × Bool) :=
  PMF.ofFintype (fun _ => 4⁻¹) (by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp) (by simp))

theorem expect_fairBits (g : Bool × Bool → ℝ) : expect fairBits g =
    (g (false, false) + g (false, true) + g (true, false) + g (true, true)) / 4 := by
  rw [expect_eq_sum, Fintype.sum_prod_type]
  simp only [fairBits, PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    Fintype.sum_bool]
  ring

/-- The plan of `+` that asks the question `x.1` at `a` and `x.2` at `b`. -/
def ask (x : Bool × Bool) : exchanges.Plan .pos :=
  fun e _ => match e.val with
    | a => x.1
    | _ => x.2

theorem transcript_a (x : Bool × Bool) (q : exchanges.Plan .neg) :
    transcript (D := exchanges) (Advocate.pair .pos (ask x) q) a = x.1 :=
  isPlay_transcript (D := exchanges) _ a

theorem transcript_b (x : Bool × Bool) (q : exchanges.Plan .neg) :
    transcript (D := exchanges) (Advocate.pair .pos (ask x) q) b = x.2 :=
  isPlay_transcript (D := exchanges) _ b

/-- The reply at `a'` "depends only on `a` and an independent team plan". -/
theorem transcript_a' (x : Bool × Bool) (q : exchanges.Plan .neg) :
    transcript (D := exchanges) (Advocate.pair .pos (ask x) q) a' =
      q ⟨a', rfl⟩ fun _ => x.1 := by
  refine (isPlay_transcript (D := exchanges) _ a').trans ?_
  refine congrArg (q ⟨a', rfl⟩) (funext fun d => ?_)
  match d with
  | ⟨a, _⟩ => exact transcript_a x q
  | ⟨b, h⟩ => cases h
  | ⟨a', h⟩ => cases h
  | ⟨b', h⟩ => cases h

private theorem fair_count (x y : Bool) (_ : Decidable (x = false)) (_ : Decidable (x = true))
    (_ : Decidable (y = false)) (_ : Decidable (y = true)) :
    ((if x = false then 1 else 0) + (if x = true then 1 else 0) + (if y = false then 1 else 0) +
      if y = true then 1 else 0 : ℝ) / 4 = 1 / 2 := by
  cases x <;> cases y <;> simp <;> norm_num

/-- **Figure 1**, left. "With separate questions the first reply guesses `b` with probability
`1/2`." This holds for every mixed policy of `−`. -/
theorem separate_guess (ν : exchanges.MixedPolicy .neg) :
    Pr (product (P := exchanges.Plan) .pos (fairBits.map ask) ν)
      {p | transcript (D := exchanges) p a' = transcript (D := exchanges) p b} = 1 / 2 := by
  classical
  rw [Pr_eq_expect, expect_product, expect_map, expect_comm]
  refine (congrArg (expect ν) (funext fun q => ?_)).trans (expect_const ν _)
  simp only [Set.mem_ofPred_eq, transcript_a', transcript_b, expect_fairBits]
  exact fair_count _ _ _ _ _ _

/-- **Figure 1**, middle. Waiting for both questions without disclosing them changes nothing. -/
theorem wait_guess (ν : exchanges.MixedPolicy .neg) :
    Pr (product (P := exchanges.Plan) .pos (fairBits.map ask) ν)
      {p | transcript (D := exchanges.wait both) p a' =
        transcript (D := exchanges.wait both) p b} = 1 / 2 := by
  have h (p : ∀ i, exchanges.Plan i) : transcript (D := exchanges.wait both) p = transcript p :=
    transcript_wait both p
  simp only [h]
  exact separate_guess ν

/-- **Figure 1**, right. "On the right it can return `b` with certainty", whatever `+` asks. -/
theorem disclosed_guess : ∃ q : disclosed.Plan .neg, ∀ p : disclosed.Plan .pos,
    transcript (D := disclosed) (Advocate.pair .pos p q) a' =
      transcript (D := disclosed) (Advocate.pair .pos p q) b := by
  refine ⟨fun e u => if h : Both b e.val = true then u ⟨b, h⟩ else false, fun p => ?_⟩
  exact isPlay_transcript (D := disclosed) _ a'

end WaitingExample

/-! ### The value does not decide (2.2) -/

namespace ValueExample

open Debate

/-- "On one bit let `f(z) = z`." Every record is allowed. -/
def identity : Problem 1 where
  promise := Set.univ
  decision z := z.val 0

/-- "Let `+` send `a ∈ {0,1}`, force the other move." -/
def debate : Debate .openings where
  Report
    | .pos => Bool
    | .neg => Unit
  finite_report := by rintro (_ | _) <;> infer_instance
  nonempty_report := by rintro (_ | _) <;> infer_instance
  Query _ := Unit
  query _ _ := ()
  query_surjective _ _ := ⟨fun
    | ⟨Advocate.pos, _⟩ => false
    | ⟨Advocate.neg, _⟩ => (), rfl⟩

/-- "Return `a z`." -/
def judge : Judge debate.Transcript 1 where
  address _ := 0
  rule m v := m .pos && v

/-- The verdict is `a z`, where `a` is the bit that the plan of `+` sends. -/
theorem verdict_eq (z : Word 1) (p : ∀ i, debate.Plan i) :
    judge.verdict z (transcript p) = (p .pos ⟨Advocate.pos, rfl⟩ () && z 0) :=
  congrArg (· && z 0) (isPlay_transcript p Advocate.pos)

/-- The plan of `+` that sends the bit `x`. -/
def send (x : Bool) : debate.Plan .pos
  | ⟨Advocate.pos, _⟩ => fun _ => x

/-- The directional guarantee holds without error. At `z = 1` advocate `+` sends one, and at
`z = 0` every verdict is zero. -/
theorem directional : (debate.protocol judge.toRandom).Directional identity 0 := by
  classical
  intro z
  constructor <;> intro (hz : z.val 0 = _)
  · refine ⟨PMF.pure (send true), (debate.securesWith_iff judge).mpr fun q => ?_⟩
    refine le_of_eq ((Pr_pure (α := debate.Plan .pos) _ _).trans (ite_eq_right (not_not.mpr ?_)))
    rw [verdict_eq, hz]
    rfl
  · refine ⟨PMF.pure (Classical.arbitrary _), (debate.securesWith_iff judge).mpr fun q => ?_⟩
    refine le_of_eq ((Pr_pure (α := debate.Plan .neg) _ _).trans (ite_eq_right (not_not.mpr ?_)))
    rw [verdict_eq, hz]
    exact Bool.and_false _

/-- "Then `V(z) = z`." -/
theorem value_eq (z : Word 1) : (debate.protocol judge.toRandom).value z = bit (z 0) := by
  have := (Protocol.directional_iff_value _).mp directional ⟨z, trivial⟩
  exact sub_eq_zero.mp (abs_nonpos_iff.mp this)

/-- "Yet `−` cannot secure one at `z = 1`", with any error below one. -/
theorem not_secures {ε : ℝ} (hε : ε < 1) :
    ¬(debate.protocol judge.toRandom).Secures (fun _ => true) .neg true ε := by
  rintro ⟨μ, hμ⟩
  have h := (debate.securesWith_iff judge).mp hμ (send false)
  have huniv : {p : debate.Plan .neg |
      judge.verdict (fun _ => true) (transcript (Advocate.pair .neg p (send false))) ≠ true} =
        Set.univ := Set.eq_univ_of_forall fun p => by
    rw [Set.mem_ofPred_eq, verdict_eq]
    exact Bool.false_ne_true
  rw [huniv] at h
  exact hε.not_ge ((Pr_univ (α := debate.Plan .neg) μ).symm.trans_le h)

/-- "Even `V = f` need not give (2.2)." -/
theorem not_correct {ε : ℝ} (hε : ε < 1) :
    ¬(debate.protocol judge.toRandom).Correct identity ε :=
  fun h => not_secures hε (h ⟨fun _ => true, trivial⟩ .neg)

end ValueExample

end TrulyConcurrentDebate
