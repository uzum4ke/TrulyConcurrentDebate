module

public import TrulyConcurrentDebate.Inspection

/-!
# A batch of private questions

Definition 8.7. In Theorem 6.4 "the advocates generate the challenges. A referee can generate
them independently of the input, but then its questions and the answers form a single unit of
interaction."

A protocol with `k` batches has fresh copies of the two teams, each in one batch, and a referee with
an independent random tape. The referee sends each copy one question. The question depends on the
tape and on the questions and answers of earlier batches only. Each copy answers with its team's
plan, and after the last batch the referee authenticates one bit of the record. Plans and the
verdict give a `Protocol` in the normal form of Definition 2.3, so correctness is (2.2) with the
referee's tape averaged.

The set of copies is fixed. An answer may depend on the question, so a copy that a referee does not
need can be sent a question with only one possible answer.
-/

@[expose] public section

namespace TrulyConcurrentDebate

/-- **Definition 8.7** (a batch of private questions). "The two teams know `z` and draw independent
classical plans as in" Definition 2.1. "In a batch, a random referee sends one private question to
each of finitely many fresh copies. Each copy sees only its own question and replies once, using
its team's plan. All questions in a batch are determined before any of its replies. The first batch
depends only on the rules and the referee's independent tape. A later batch may also use earlier
answers. The referee receives every answer and can authenticate one original bit after the last
batch."

`Batches N k` has `k` batches and records of length `N`. -/
structure Batches (N k : ℕ) where
  /-- The referee's independent tape. -/
  Tape : Type
  [finite_tape : Finite Tape]
  /-- The law of the tape. It does not depend on the record. -/
  law : PMF Tape
  /-- The fresh copies of both teams. -/
  Copy : Type
  [finite_copy : Finite Copy]
  /-- The batch of each copy. -/
  batch : Copy → Fin k
  /-- The team of each copy. -/
  owner : Copy → Advocate
  /-- The questions that a copy may be sent. -/
  Question : Copy → Type
  [finite_question : ∀ c, Finite (Question c)]
  /-- The answers to a question. -/
  Answer : ∀ c, Question c → Type
  [finite_answer : ∀ c q, Finite (Answer c q)]
  [nonempty_answer : ∀ c q, Nonempty (Answer c q)]
  /-- The question sent to a copy, from the tape and the questions and answers of earlier
  batches. -/
  ask : Tape → ∀ c, (∀ d : {d // batch d < batch c}, Σ q : Question d.val, Answer d.val q) →
    Question c
  /-- The address of the bit authenticated after the last batch. -/
  address : Tape → (∀ c, Σ q : Question c, Answer c q) → Fin N
  /-- The verdict as a function of the authenticated bit. -/
  rule : Tape → (∀ c, Σ q : Question c, Answer c q) → Bool → Bool

namespace Batches

attribute [instance] finite_tape finite_copy finite_question finite_answer nonempty_answer

variable {N k : ℕ} (P : Batches N k)

/-- The interaction, every question and its answer. -/
abbrev Interaction := ∀ c, Σ q : P.Question c, P.Answer c q

/-- A plan of team `i`, a reply function for each of its copies. -/
abbrev Plan (i : Advocate) :=
  ∀ c : {c // P.owner c = i}, ∀ q : P.Question c.val, P.Answer c.val q

/-- The reply of a copy under a pair of plans. -/
def reply (p : ∀ i, P.Plan i) (c : P.Copy) (q : P.Question c) : P.Answer c q :=
  p (P.owner c) ⟨c, rfl⟩ q

/-- A copy replies with the plan of its owner. -/
theorem reply_of_owner (p : ∀ i, P.Plan i) {i : Advocate} (c : {c // P.owner c = i})
    (q : P.Question c.val) : P.reply p c.val q = p i c q := by
  obtain ⟨c, rfl⟩ := c
  rfl

/-- A copy of team `i` replies with `i`'s plan. -/
theorem reply_pair_self {i : Advocate} (p : P.Plan i) (q : P.Plan i.opp) (c : {c // P.owner c = i})
    (x : P.Question c.val) : P.reply (Advocate.pair i p q) c.val x = p c x := by
  rw [reply_of_owner, Advocate.pair_self]

/-- A copy of the opponent of `i` replies with the opponent's plan. -/
theorem reply_pair_opp {i : Advocate} (p : P.Plan i) (q : P.Plan i.opp)
    (c : {c // P.owner c = i.opp}) (x : P.Question c.val) :
    P.reply (Advocate.pair i p q) c.val x = q c x := by
  rw [reply_of_owner, Advocate.pair_opp]

/-- The interaction at the tape `ω` under the plans `p`, computed batch by batch. -/
noncomputable def run (ω : P.Tape) (p : ∀ i, P.Plan i) : P.Interaction :=
  (InvImage.wf P.batch wellFounded_lt).fix fun c rec =>
    ⟨P.ask ω c fun d => rec d.val d.property, P.reply p c _⟩

/-- Each copy is asked its question and answers it with its team's plan. -/
theorem run_apply (ω : P.Tape) (p : ∀ i, P.Plan i) (c : P.Copy) :
    P.run ω p c = ⟨P.ask ω c fun d => P.run ω p d.val, P.reply p c _⟩ :=
  WellFounded.fix_eq _ _ _

/-- The question to a copy depends on the tape and the earlier batches. -/
theorem run_fst (ω : P.Tape) (p : ∀ i, P.Plan i) (c : P.Copy) :
    (P.run ω p c).1 = P.ask ω c fun d => P.run ω p d.val := by
  rw [run_apply]

/-- Each copy answers its question with its team's plan. -/
theorem run_snd (ω : P.Tape) (p : ∀ i, P.Plan i) (c : P.Copy) :
    (P.run ω p c).2 = P.reply p c (P.run ω p c).1 := by
  rw [run_apply]

/-- A copy of the first batch is asked a question that depends on the tape alone. -/
theorem run_apply_of_minimal (ω : P.Tape) (p : ∀ i, P.Plan i) (c : P.Copy)
    (hc : ∀ d, ¬P.batch d < P.batch c) :
    P.run ω p c = ⟨P.ask ω c fun d => (hc d.val d.property).elim, P.reply p c _⟩ := by
  rw [run_apply]
  have : (fun d : {d // P.batch d < P.batch c} => P.run ω p d.val) =
      fun d => (hc d.val d.property).elim := funext fun d => (hc d.val d.property).elim
  rw [this]

/-- With one batch no batch comes before another. -/
theorem not_batch_lt (P : Batches N 1) (c d : P.Copy) : ¬P.batch d < P.batch c := by
  rw [Subsingleton.elim (P.batch d) (P.batch c)]
  exact lt_irrefl _

/-- With one batch every question depends on the tape alone. -/
def firstQuestion (P : Batches N 1) (ω : P.Tape) (c : P.Copy) : P.Question c :=
  P.ask ω c fun d => (P.not_batch_lt c d.val d.property).elim

/-- With one batch the interaction consists of the questions fixed by the tape and the replies of
the two teams to them. -/
theorem run_one (P : Batches N 1) (ω : P.Tape) (p : ∀ i, P.Plan i) :
    P.run ω p = fun c => ⟨P.firstQuestion ω c, P.reply p c _⟩ :=
  funext fun c => P.run_apply_of_minimal ω p c fun d => P.not_batch_lt c d

/-- The answers of team `i` under its plan `p` to the questions that the tape `ω` fixes, with one
batch. -/
def teamAnswers (P : Batches N 1) (ω : P.Tape) {i : Advocate} (p : P.Plan i) :
    ∀ c : {c // P.owner c = i}, P.Answer c.val (P.firstQuestion ω c.val) :=
  fun c => p c _

/-- "For fixed questions the answer menus factor across teams." With one batch the interaction at a
tape consists of the questions that the tape fixes and the answers of each team, which depend on
its own plan alone. -/
theorem run_one_eq_teamAnswers (P : Batches N 1) (ω : P.Tape) (p : ∀ i, P.Plan i) :
    P.run ω p = fun c => ⟨P.firstQuestion ω c, P.teamAnswers ω (p (P.owner c)) ⟨c, rfl⟩⟩ :=
  P.run_one ω p

/-- Every tuple of answers of a team to the questions that a tape fixes comes from one of its plans.
-/
theorem teamAnswers_surjective (P : Batches N 1) (ω : P.Tape) (i : Advocate) :
    Function.Surjective (P.teamAnswers ω (i := i)) := by
  classical
  intro a
  refine ⟨fun c q => if h : q = P.firstQuestion ω c.val then h ▸ a c else Classical.arbitrary _,
    funext fun c => ?_⟩
  change (if h : P.firstQuestion ω c.val = P.firstQuestion ω c.val then h ▸ a c
    else Classical.arbitrary _) = a c
  simp only [↓reduceDIte]

/-- The verdict at the tape `ω`, `g_m(z_{j(m)})` for the interaction `m`. -/
noncomputable def verdict (z : Word N) (p : ∀ i, P.Plan i) (ω : P.Tape) : Bool :=
  P.rule ω (P.run ω p) (z (P.address ω (P.run ω p)))

/-- The protocol in normal form. "The correctness condition is (2.2), averaging also over the
referee's tape." -/
noncomputable def protocol : Protocol N where
  Plan := P.Plan
  verdict z p := P.law.map (P.verdict z p)

/-- "We count all question and answer bits, including framing." The interaction sent in fixed
fields, one for each copy. -/
noncomputable abbrev fixedFields : Encoding P.Interaction :=
  Encoding.fixedFields fun c => Σ q : P.Question c, P.Answer c q

/-- The probability of a set of verdicts. -/
theorem Pr_outcome (z : Word N) (i : Advocate) (μ : PMF (P.Plan i)) (ν : PMF (P.Plan i.opp))
    (s : Set Bool) : Pr (P.protocol.outcome z i μ ν) s =
      expect μ fun p => expect ν fun q => Pr P.law {ω | P.verdict z (Advocate.pair i p q) ω ∈ s} :=
  (P.protocol.Pr_outcome z i μ ν s).trans (congrArg (expect μ) (funext fun _ =>
    congrArg (expect ν) (funext fun _ => Pr_map _ _ _)))

/-- A pure plan secures an answer if against every opposing plan the verdict is wrong on a set of
tapes of probability at most `ε`. -/
theorem securesWith_pure_iff {z : Word N} {i : Advocate} {b : Bool} {ε : ℝ} {p : P.Plan i} :
    P.protocol.SecuresWith z i b ε (PMF.pure p) ↔
      ∀ q : P.Plan i.opp, Pr P.law {ω | P.verdict z (Advocate.pair i p q) ω ≠ b} ≤ ε := by
  refine (Protocol.securesWith_iff_pure _).trans
    (forall_congr' fun q => iff_of_eq (congrArg (· ≤ ε) ?_))
  exact (P.Pr_outcome z i (PMF.pure p) (PMF.pure q) _).trans
    ((expect_pure _ _).trans (expect_pure _ _))

/-! ### The addresses that can be inspected -/

/-- The weight of an address, the expected number of interactions at the tape after which the
referee authenticates it. -/
noncomputable def addressWeight (j : Fin N) : ℝ :=
  have := Fintype.ofFinite P.Interaction
  expect P.law fun ω => ((Finset.univ.filter fun m : P.Interaction => P.address ω m = j).card : ℝ)

/-- The referee makes at most one read, and whatever the plans it reads `j` with probability at
most the weight of `j`. -/
theorem inspects : P.protocol.Inspects P.addressWeight := by
  classical
  let := Fintype.ofFinite P.Interaction
  refine ⟨fun p => P.law.map fun ω => (P.address ω (P.run ω p), P.rule ω (P.run ω p)),
    fun z p => ?_, fun p j => ?_⟩
  · change P.law.map (P.verdict z p) = _
    rw [PMF.map_comp]
    rfl
  · rw [Pr_map, Pr_eq_expect, addressWeight]
    refine expect_mono _ fun ω => ?_
    split_ifs with h
    · exact_mod_cast Finset.card_pos.mpr ⟨P.run ω p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    · exact Nat.cast_nonneg _

/-- "For each fixed tape it gives fewer than `2^(B+1)` possible addresses." -/
theorem sum_addressWeight_le (E : Encoding P.Interaction) :
    ∑ j, P.addressWeight j ≤ 2 ^ (E.cost + 1) - 1 := by
  classical
  let := Fintype.ofFinite P.Interaction
  have h : ∑ j, P.addressWeight j = Nat.card P.Interaction := by
    simp only [addressWeight]
    rw [← expect_finset_sum]
    refine (congrArg (expect P.law) (funext fun ω => ?_)).trans (expect_const _ _)
    rw [← Nat.cast_sum, Nat.card_eq_fintype_card, ← Finset.card_eq_sum_card_fiberwise
      (fun m _ => Finset.mem_univ (P.address ω m))]
    rfl
  exact h.trans_le (natCast_le_two_pow_sub_one E.card_le)

end Batches

end TrulyConcurrentDebate
