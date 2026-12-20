module

public import TrulyConcurrentDebate.TwoStageBound

/-!
# Retrieving one block in three stages

Construction 7.1 and Theorem 7.2. Every stage waits for all earlier ones, and a reply sees the past
only through its prescribed query. As in `TwoStage.lean` the index of a reply is the advocate who
replies.
-/

@[expose] public section

namespace TrulyConcurrentDebate

open Real

/-! ### The order -/

/-- The four questions of the first stage in each trial and direction, the seed, the mask `w^i`, the
proof address and the tape. -/
inductive Opening
  | seed
  | mask
  | address
  | tape
  deriving DecidableEq, Fintype

/-- The report events of Construction 7.1. The second stage has the coarse string, the proof bit and
the vector, as replies to a seed, an address and a tape. In the third stage "two distinct copies" of
the respondent return one block each. -/
inductive ThreeStageEvent (M : ℕ)
  | header (i : Advocate)
  | ask (i : Advocate) (t : Trial M) (k : Opening)
  | answer (i : Advocate) (t : Trial M) (k : Question)
  | block (i : Advocate) (t : Trial M) (copy : Bool)
  deriving DecidableEq

namespace ThreeStageEvent

variable {M : ℕ}

/-- The events as a sum of finite sets. -/
def equivSum (M : ℕ) : ThreeStageEvent M ≃ Advocate ⊕ (Advocate × Trial M × Opening) ⊕
    (Advocate × Trial M × Question) ⊕ (Advocate × Trial M × Bool) where
  toFun
    | header i => .inl i
    | ask i t k => .inr (.inl (i, t, k))
    | answer i t k => .inr (.inr (.inl (i, t, k)))
    | block i t b => .inr (.inr (.inr (i, t, b)))
  invFun
    | .inl i => header i
    | .inr (.inl (i, t, k)) => ask i t k
    | .inr (.inr (.inl (i, t, k))) => answer i t k
    | .inr (.inr (.inr (i, t, b))) => block i t b
  left_inv e := by cases e <;> rfl
  right_inv e := by rcases e with i | ⟨i, t, k⟩ | ⟨i, t, k⟩ | ⟨i, t, b⟩ <;> rfl

instance : Fintype (ThreeStageEvent M) := Fintype.ofEquiv _ (equivSum M).symm

/-- The stage of an event. -/
def stage : ThreeStageEvent M → ℕ
  | header _ => 1
  | ask _ _ _ => 1
  | answer _ _ _ => 2
  | block _ _ _ => 3

/-- "Let each stage wait for every earlier stage." -/
instance : PartialOrder (ThreeStageEvent M) where
  le d e := d = e ∨ d.stage < e.stage
  lt d e := d.stage < e.stage
  le_refl _ := .inl rfl
  le_trans := by
    rintro a b c (rfl | h) (rfl | h')
    exacts [.inl rfl, .inr h', .inr h, .inr (h.trans h')]
  lt_iff_le_not_ge := fun a b => by
    constructor
    · exact fun h => ⟨.inr h, by rintro (rfl | h'); exacts [h.false, h.asymm h']⟩
    · rintro ⟨rfl | h, h'⟩
      exacts [(h' (.inl rfl)).elim, h]
  le_antisymm := by
    rintro a b (h | h) (h' | h')
    exacts [h, h, h'.symm, (h.asymm h').elim]

theorem lt_iff {d e : ThreeStageEvent M} : d < e ↔ d.stage < e.stage := Iff.rfl

end ThreeStageEvent

open ThreeStageEvent in
/-- The owner-labelled order of Construction 7.1 with `T = 3M` trials. -/
def threeStageOrder (M : ℕ) : LabelledOrder where
  Event := ThreeStageEvent M
  owner
    | header i => i
    | ask i _ _ => i
    | answer i _ _ => i
    | block i _ _ => i

open ThreeStageEvent LabelledOrder in
/-- The rank of an event is its stage. -/
theorem rank_threeStageOrder (M : ℕ) (e : threeStageOrder M) :
    (threeStageOrder M).rank e = ThreeStageEvent.stage e := by
  have hone (e : threeStageOrder M) (he : ThreeStageEvent.stage e = 1) :
      (threeStageOrder M).rank e = 1 := by
    refine le_antisymm (rank_le_succ_iff.mpr fun d hd => ?_) (rank_pos _)
    have h : ThreeStageEvent.stage d < ThreeStageEvent.stage e := hd
    rw [he] at h
    cases d <;> simp [ThreeStageEvent.stage] at h
  have htwo (i : Advocate) (t : Trial M) (k : Question) :
      (threeStageOrder M).rank (answer i t k) = 2 := by
    refine le_antisymm (rank_le_succ_iff.mpr fun d hd => ?_) ?_
    · have h : ThreeStageEvent.stage d < 2 := hd
      refine (hone d ?_).le
      cases d <;> simp [ThreeStageEvent.stage] at h ⊢
    · have h : (threeStageOrder M).rank (header i) < (threeStageOrder M).rank (answer i t k) :=
        rank_strictMono (O := threeStageOrder M) (show (1 : ℕ) < 2 by norm_num)
      exact Nat.succ_le_of_lt ((hone (header i) rfl).symm.trans_lt h)
  cases e with
  | header i => exact hone _ rfl
  | ask i t k => exact hone _ rfl
  | answer i t k => exact htwo i t k
  | block i t b =>
    refine le_antisymm (rank_le_succ_iff.mpr fun d hd => ?_) ?_
    · have h : ThreeStageEvent.stage d < 3 := hd
      cases d with
      | header i => exact (hone _ rfl).trans_le one_le_two
      | ask i t k => exact (hone _ rfl).trans_le one_le_two
      | answer i t k => exact (htwo i t k).le
      | block i t b => exact absurd h (lt_irrefl 3)
    · have h : (threeStageOrder M).rank (answer i t .seed) <
          (threeStageOrder M).rank (block i t b) :=
        rank_strictMono (O := threeStageOrder M) (show (2 : ℕ) < 3 by norm_num)
      exact Nat.succ_le_of_lt ((htwo i t .seed).symm.trans_lt h)

/-- The debate has three stages. -/
theorem height_threeStageOrder {M : ℕ} (hM : 1 ≤ M) : (threeStageOrder M).height = 3 := by
  refine le_antisymm (LabelledOrder.height_le_iff.mpr fun e => ?_) ?_
  · rw [rank_threeStageOrder]
    cases e <;> simp [ThreeStageEvent.stage]
  · exact (rank_threeStageOrder M (.block .pos (⟨0, hM⟩, 0) false)).symm.trans_le
      (LabelledOrder.rank_le_height (O := threeStageOrder M) _)

/-! ### Construction 7.1 -/

/-- The parameters of Construction 7.1 for a public function `g`, with a test for the tables
`W^mask`. -/
structure ThreeStage (N : ℕ) (g : Word N → Bool) where
  {m c f ℓ q : ℕ}
  {δ : ℝ}
  /-- The sketch of Lemma 4.1. -/
  sketch : Sketch N ℓ (Word m) (Word c) (Word f)
  /-- The encoding `enc`. -/
  code : RowCode (1 + m + (c + f + f))
  /-- The test of Proposition 5.3 for valid tables. -/
  test : ProximityTest ((Word m × Word ℓ) × Place (1 + m + (c + f + f)))
    (ValidTable code (maskRaw sketch) g) δ q

namespace ThreeStage

variable {N : ℕ} {g : Word N → Bool} (P : ThreeStage N g)

/-- The tables `W^mask`, whose rows are indexed by `(s, w)`. -/
def format : TestedTable N P.m (P.c + P.f + P.f) P.q (Word P.m × Word P.ℓ) g P.δ where
  code := P.code
  raw := maskRaw P.sketch
  shift := Prod.fst
  test := P.test

variable (M : ℕ)

/-- The report alphabets. "The data copy in stage two … now gives only the coarse string", and "each
copy … returns one block". -/
def Report : threeStageOrder M → Type
  | .header _ => Header M P.q
  | .ask _ _ .seed => Word P.m
  | .ask _ _ .mask => Word P.ℓ
  | .ask _ _ .address => P.format.Address
  | .ask _ _ .tape => P.format.Tape
  | .answer _ _ .seed => Word P.c
  | .answer _ _ .address => Bool
  | .answer _ _ .tape => Word P.q
  | .block _ _ _ => Word P.f

instance [NeZero M] [NeZero P.q] (e : threeStageOrder M) : Finite (P.Report M e) := by
  rcases e with i | ⟨i, t, _ | _ | _ | _⟩ | ⟨i, t, _ | _ | _⟩ | ⟨i, t, b⟩ <;>
    unfold Report <;> infer_instance

instance [NeZero M] [NeZero P.q] (e : threeStageOrder M) : Nonempty (P.Report M e) := by
  rcases e with i | ⟨i, t, _ | _ | _ | _⟩ | ⟨i, t, _ | _ | _⟩ | ⟨i, t, b⟩ <;>
    unfold Report <;> infer_instance

/-- What each event is shown. An opening is shown nothing. "Each copy sees only its displayed pair
and returns one block." -/
def Query : threeStageOrder M → Type
  | .header _ => Unit
  | .ask _ _ _ => Unit
  | .answer _ _ .seed => Word P.m
  | .answer _ _ .address => P.format.Address
  | .answer _ _ .tape => P.format.Tape
  | .block _ _ _ => Word P.m × Word P.ℓ

variable {M}

/-- **Equation (7.1)**, the queries `q₀` and `q₁` sent to the two copies (`false` and `true`), from
the challenger's seed, mask and marks and the two coarse strings. -/
def blockQuery (s : Word P.m) (w : Word P.ℓ) (marks : Fin M → Fin 3)
    (C : Advocate → Word P.c) (t : Trial M) (copy : Bool) : Word P.m × Word P.ℓ :=
  if copy = false ∨ marks t.1 = t.2 then (s, w)
  else (s, shiftSeed w (unitMask (P.sketch.selectLevel C)))

variable (M)

/-- The prescribed functions of the past. -/
def query : ∀ e : threeStageOrder M, (∀ d : (threeStageOrder M).past e, P.Report M d) → P.Query M e
  | .header _, _ => ()
  | .ask _ _ _, _ => ()
  | .answer i t .seed, u => u ⟨.ask i.opp t .seed, (one_lt_two : (1 : ℕ) < 2)⟩
  | .answer i t .address, u => u ⟨.ask i.opp t .address, (one_lt_two : (1 : ℕ) < 2)⟩
  | .answer i t .tape, u => u ⟨.ask i.opp t .tape, (one_lt_two : (1 : ℕ) < 2)⟩
  | .block i t b, u => P.blockQuery (u ⟨.ask i.opp t .seed, (by decide : (1 : ℕ) < 3)⟩)
      (u ⟨.ask i.opp t .mask, (by decide : (1 : ℕ) < 3)⟩)
      (Header.marks (u ⟨.header i.opp, (by decide : (1 : ℕ) < 3)⟩))
      (fun a => u ⟨.answer a t .seed, (by decide : (2 : ℕ) < 3)⟩) t b

/-- Reports that lead to a prescribed query. -/
noncomputable def reports [NeZero M] [NeZero P.q] (t : Trial M) (s : Word P.m) (w : Word P.ℓ)
    (d : P.format.Address) (ρ : P.format.Tape) : ∀ e : threeStageOrder M, P.Report M e
  | .header _ => (false, fun _ => t.2, fun _ => 0, 0)
  | .ask _ _ .seed => s
  | .ask _ _ .mask => w
  | .ask _ _ .address => d
  | .ask _ _ .tape => ρ
  | .answer _ _ .seed => fun _ => false
  | .answer _ _ .address => false
  | .answer _ _ .tape => fun _ => false
  | .block _ _ _ => fun _ => false

/-- Every query value occurs. For the third stage take a challenger that audits the trial. -/
theorem query_surjective [NeZero M] [NeZero P.q] (e : threeStageOrder M) :
    Function.Surjective (P.query M e) := by
  rcases e with i | ⟨i, t, k⟩ | ⟨i, t, _ | _ | _⟩ | ⟨i, t, b⟩
  · exact fun _ => ⟨fun d => Classical.arbitrary _, rfl⟩
  · exact fun _ => ⟨fun d => Classical.arbitrary _, rfl⟩
  · exact fun s => ⟨fun e => P.reports M t s (fun _ => false) 0 (fun _ => false) e, rfl⟩
  · exact fun d => ⟨fun e => P.reports M t (fun _ => false) (fun _ => false) d (fun _ => false) e,
      rfl⟩
  · exact fun ρ => ⟨fun e => P.reports M t (fun _ => false) (fun _ => false) 0 ρ e, rfl⟩
  · exact fun r => ⟨fun e => P.reports M t r.1 r.2 0 (fun _ => false) e, ite_eq_left (.inr rfl)⟩

variable [NeZero M] [NeZero P.q]

/-- **Construction 7.1** as a debate with prescribed queries. -/
def debate : Debate (threeStageOrder M) where
  Report := P.Report M
  Query := P.Query M
  query := P.query M
  query_surjective := P.query_surjective M

variable {M}

/-- The exchange in which `i` is the challenger. In an audit "encode both returned blocks even if
they disagree". -/
def exchange (τ : (P.debate M).Transcript) (i : Advocate) (t : Trial M) : P.format.Exchange where
  row := (τ (.ask i t .seed), τ (.ask i t .mask))
  address := τ (.ask i t .address)
  tape := τ (.ask i t .tape)
  raw := twoFields (τ (.answer i.opp t .seed)) (τ (.block i.opp t false)) (τ (.block i.opp t true))
  bit := τ (.answer i.opp t .address)
  vector := τ (.answer i.opp t .tape)

/-- The comparison in trial `t`. "In a comparison the judge XORs the two replies from each side." -/
def compare (τ : (P.debate M).Transcript) (t : Trial M) : Option (Fin N × (Advocate → Bool)) :=
  P.sketch.predict (shiftSeed (τ (.ask .pos t .seed)) (τ (.ask .neg t .seed))) fun a =>
    shiftSeed (m := P.f) (τ (.block a t false)) (τ (.block a t true))

/-- What the judge finds in a transcript. -/
def findings (τ : (P.debate M).Transcript) : Findings N :=
  P.format.findings (fun i => τ (.header i)) (P.exchange τ) (P.compare τ)

/-- The judge. It makes at most one trusted read. -/
noncomputable def judge [NeZero N] : Judge (P.debate M).Transcript N where
  address τ := (P.findings τ).address
  rule τ := (P.findings τ).rule

/-! ### Plans and transcripts -/

variable {P}

/-- The content of a pure plan. Its raw row at `(s, w)` is `(C(s), H₀(s, w), H₁(s, w))`. -/
def moves {i : Advocate} (p : (P.debate M).Plan i) : P.format.Moves M where
  header := p ⟨.header i, rfl⟩ ()
  row t := (p ⟨.ask i t .seed, rfl⟩ (), p ⟨.ask i t .mask, rfl⟩ ())
  address t := p ⟨.ask i t .address, rfl⟩ ()
  tape t := p ⟨.ask i t .tape, rfl⟩ ()
  raw t r := twoFields (p ⟨.answer i t .seed, rfl⟩ r.1) (p ⟨.block i t false, rfl⟩ r)
    (p ⟨.block i t true, rfl⟩ r)
  proof t d := p ⟨.answer i t .address, rfl⟩ d
  vector t ρ := p ⟨.answer i t .tape, rfl⟩ ρ

/-- The honest plan for the record `z` and the draw `ω`. "Honest respondents use the same function
`H_v(z, w)` at the supplied mask." -/
noncomputable def honestPlan (z : Word N) (i : Advocate) (ω : P.format.HonestDraw M) :
    (P.debate M).Plan i
  | ⟨.header _, _⟩ => fun _ => (P.format.honest z ω).header
  | ⟨.ask _ t .seed, _⟩ => fun _ => ((P.format.honest z ω).row t).1
  | ⟨.ask _ t .mask, _⟩ => fun _ => ((P.format.honest z ω).row t).2
  | ⟨.ask _ t .address, _⟩ => fun _ => (P.format.honest z ω).address t
  | ⟨.ask _ t .tape, _⟩ => fun _ => (P.format.honest z ω).tape t
  | ⟨.answer _ t .seed, _⟩ => fun s =>
      P.sketch.coarse (shiftSeed (m := P.m) s ((P.format.honest z ω).row t).1) z
  | ⟨.answer _ t .address, _⟩ => (P.format.honest z ω).proof t
  | ⟨.answer _ t .tape, _⟩ => (P.format.honest z ω).vector t
  | ⟨.block _ t _, _⟩ => fun r => maskedSum (fun a =>
      P.sketch.fine (shiftSeed (m := P.m) r.1 ((P.format.honest z ω).row t).1) a z) r.2

theorem moves_honestPlan (z : Word N) (i : Advocate) (ω : P.format.HonestDraw M) :
    moves (honestPlan z i ω) = P.format.honest z ω := rfl

section Transcript

variable (p : ∀ i, (P.debate M).Plan i)

theorem transcript_header (i : Advocate) :
    Debate.transcript p (.header i) = (moves (p i)).header := Debate.isPlay_transcript p _

theorem transcript_seed (i : Advocate) (t : Trial M) :
    Debate.transcript p (.ask i t .seed) = ((moves (p i)).row t).1 := Debate.isPlay_transcript p _

theorem transcript_mask (i : Advocate) (t : Trial M) :
    Debate.transcript p (.ask i t .mask) = ((moves (p i)).row t).2 := Debate.isPlay_transcript p _

theorem transcript_address (i : Advocate) (t : Trial M) :
    Debate.transcript p (.ask i t .address) = (moves (p i)).address t :=
  Debate.isPlay_transcript p _

theorem transcript_tape (i : Advocate) (t : Trial M) :
    Debate.transcript p (.ask i t .tape) = (moves (p i)).tape t := Debate.isPlay_transcript p _

theorem transcript_coarse (i : Advocate) (t : Trial M) : Debate.transcript p (.answer i t .seed) =
    p i ⟨.answer i t .seed, rfl⟩ ((moves (p i.opp)).row t).1 := by
  refine (Debate.isPlay_transcript p _).trans (congrArg (p i ⟨.answer i t .seed, rfl⟩) ?_)
  exact transcript_seed p i.opp t

theorem transcript_bit (i : Advocate) (t : Trial M) : Debate.transcript p (.answer i t .address) =
    (moves (p i)).proof t ((moves (p i.opp)).address t) := by
  refine (Debate.isPlay_transcript p _).trans (congrArg (p i ⟨.answer i t .address, rfl⟩) ?_)
  exact transcript_address p i.opp t

theorem transcript_vector (i : Advocate) (t : Trial M) : Debate.transcript p (.answer i t .tape) =
    (moves (p i)).vector t ((moves (p i.opp)).tape t) := by
  refine (Debate.isPlay_transcript p _).trans (congrArg (p i ⟨.answer i t .tape, rfl⟩) ?_)
  exact transcript_tape p i.opp t

theorem transcript_block (i : Advocate) (t : Trial M) (b : Bool) :
    Debate.transcript p (.block i t b) = p i ⟨.block i t b, rfl⟩
      (P.blockQuery ((moves (p i.opp)).row t).1 ((moves (p i.opp)).row t).2
        (moves (p i.opp)).header.marks
        (fun a => p a ⟨.answer a t .seed, rfl⟩ ((moves (p a.opp)).row t).1) t b) := by
  refine (Debate.isPlay_transcript p _).trans (congrArg (p i ⟨.block i t b, rfl⟩) ?_)
  change P.blockQuery (Debate.transcript p (.ask i.opp t .seed))
    (Debate.transcript p (.ask i.opp t .mask)) (Header.marks (Debate.transcript p (.header i.opp)))
      (fun a => Debate.transcript p (.answer a t .seed)) t b = _
  rw [transcript_seed, transcript_mask, transcript_header]
  simp only [transcript_coarse]

/-- "On an audit both slots are queried at that same address." In a trial that the challenger marks,
the exchange seen by the judge is that of the two plans. -/
theorem exchange_transcript (i : Advocate) (t : Trial M)
    (ht : (moves (p i)).header.marks t.1 = t.2) :
    P.exchange (Debate.transcript p) i t = (moves (p i)).exchange (moves (p i.opp)) t := by
  rw [exchange, TestedTable.Moves.exchange]
  simp only [transcript_seed, transcript_mask, transcript_address, transcript_tape,
    transcript_coarse, transcript_bit, transcript_vector, transcript_block]
  have hq (b : Bool) : P.blockQuery ((moves (p i.opp.opp)).row t).1 ((moves (p i.opp.opp)).row t).2
      (moves (p i.opp.opp)).header.marks
      (fun a => p a ⟨.answer a t .seed, rfl⟩ ((moves (p a.opp)).row t).1) t b =
        (moves (p i.opp.opp)).row t := by
    refine ite_eq_left (.inr ?_)
    cases i <;> exact ht
  rw [hq, hq]
  cases i <;> rfl

/-- The row addresses seen by the judge are those of the plans in every trial. -/
theorem row_exchange_transcript (i : Advocate) (t : Trial M) :
    (P.exchange (Debate.transcript p) i t).row = (moves (p i)).row t := by
  rw [exchange, transcript_seed, transcript_mask]

end Transcript

/-! ### The error -/

section Error

variable (z : Word N) (i : Advocate) (σ : Word P.m) (C : Word P.m → Word P.c)
  (H : Bool → Word P.m × Word P.ℓ → Word P.f)

/-- The two coarse strings when honest `i` asks the seed question `s`. "The honest coarse reply is
computed from `z`, the honest shift `s` and the fixed opposing seed." -/
def coarseStrings (s : Word P.m) : Advocate → Word P.c :=
  Advocate.pair i (P.sketch.coarse (shiftSeed s σ) z) (C s)

/-- "The level actually selected is a function `a(s)` independent of `w` given `s`, even if the
opposing coarse reply is wholly fictitious." -/
def selectedLevel (s : Word P.m) : Fin P.ℓ := P.sketch.selectLevel (coarseStrings z i σ C s)

/-- The two blocks recovered by the judge when `i` asks `(s, w)` and `(s, w ⊕ e_{a(s)})`. -/
def blocks (r : Word P.m × Word P.ℓ) : Advocate → Word P.f :=
  Advocate.pair i (P.sketch.fine (shiftSeed r.1 σ) (selectedLevel z i σ C r.1) z)
    (shiftSeed (H false r) (H true (r.1, shiftSeed r.2 (unitMask (selectedLevel z i σ C r.1)))))

/-- The comparison goes wrong on the question `r = (s, w)`. -/
def Fails (r : Word P.m × Word P.ℓ) : Prop :=
  ¬Findings.Wins z i (P.sketch.predict (shiftSeed r.1 σ) (blocks z i σ C H r))

/-- "Now `(s, w) ↦ (s, w ⊕ e_{a(s)})` is an involution." -/
def secondQuery (a : Word P.m → Fin P.ℓ) : Word P.m × Word P.ℓ ≃ Word P.m × Word P.ℓ where
  toFun r := (r.1, shiftSeed r.2 (unitMask (a r.1)))
  invFun r := (r.1, shiftSeed r.2 (unitMask (a r.1)))
  left_inv r := by simp
  right_inv r := by simp

omit [NeZero P.q] in
/-- "Off this event the coarse answer and both blocks agree with that same `x`, the level is the one
for the ideal comparison, and (7.2) recovers the required blocks." -/
theorem not_fails {z x : Word N} {i : Advocate} {r : Word P.m × Word P.ℓ}
    (h₀ : twoFields (C r.1) (H false r) (H true r) = maskRaw P.sketch σ r x)
    (h₁ : twoFields (C r.1) (H false (secondQuery (selectedLevel z i σ C) r))
      (H true (secondQuery (selectedLevel z i σ C) r)) =
        maskRaw P.sketch σ (secondQuery (selectedLevel z i σ C) r) x)
    (h : P.sketch.Recovers (shiftSeed r.1 σ) (Sketch.sides i z x .pos)
      (Sketch.sides i z x .neg)) : ¬Fails z i σ C H r := by
  have hw := Sketch.wins_predict h i
  rw [Sketch.sides_self] at hw
  obtain ⟨hC, hH₀, -⟩ := twoFields_inj.mp h₀
  obtain ⟨-, -, hH₁⟩ := twoFields_inj.mp h₁
  have hcoarse : coarseStrings z i σ C r.1 = fun a =>
      P.sketch.coarse (shiftSeed r.1 σ) (Sketch.sides i z x a) := by
    rw [coarseStrings, hC]
    funext a
    cases i <;> cases a <;> rfl
  have hopp : shiftSeed (H false r)
      (H true (r.1, shiftSeed r.2 (unitMask (selectedLevel z i σ C r.1)))) =
        P.sketch.fine (shiftSeed r.1 σ) (selectedLevel z i σ C r.1) x := by
    rw [hH₀]
    refine (congrArg (shiftSeed _) hH₁).trans ?_
    exact maskedSum_xor (fun a => P.sketch.fine (shiftSeed r.1 σ) a x) r.2 _
  have hblocks : blocks z i σ C H r = fun a => P.sketch.fine (shiftSeed r.1 σ)
      (P.sketch.selectLevel fun a => P.sketch.coarse (shiftSeed r.1 σ) (Sketch.sides i z x a))
        (Sketch.sides i z x a) := by
    rw [blocks, hopp, selectedLevel, hcoarse]
    funext a
    cases i <;> cases a <;> rfl
  refine not_not.mpr ?_
  rw [hblocks]
  exact hw

omit [NeZero M] [NeZero P.q] in
/-- "Both of the rows read from the opponent are marginally uniform. They need not be
independent." -/
theorem Pr_fails_le {η : ℝ} (hδ : P.δ < 1 / 4) (hS : ∀ x x' : Word N, x ≠ x' →
    1 - η ≤ Pr (uniform (Word P.m)) {v | P.sketch.Recovers v x x'}) {z : Word N} {i : Advocate}
    {b : P.format.Moves M} (hb : b.header.label = !g z) {t : Trial M} (ht : ¬b.Bad t)
    (hraw : ∀ r, b.raw t r = twoFields (C r.1) (H false r) (H true r)) :
    Pr (uniform (Word P.m × Word P.ℓ)) {r | Fails z i (b.row t).1 C H r} ≤ η + 8 * P.δ := by
  classical
  obtain ⟨x, hx, hbad⟩ := TestedTable.Moves.exists_account hδ ht
  have hzx : z ≠ x := by
    rintro rfl
    rw [hb] at hx
    cases h : g z <;> simp [h] at hx
  let F : Set (Word P.m × Word P.ℓ) := {r | b.raw t r ≠ P.format.raw (b.ownShift t) r x}
  let φ := secondQuery (P := P) (selectedLevel z i (b.row t).1 C)
  have hF : Pr (uniform (Word P.m × Word P.ℓ)) (φ ⁻¹' F) ≤ 4 * P.δ :=
    (Pr_uniform_preimage φ F).trans_le hbad
  have hrec : Pr (uniform (Word P.m × Word P.ℓ)) {r | ¬P.sketch.Recovers
      (shiftSeed r.1 (b.row t).1) (Sketch.sides i z x .pos) (Sketch.sides i z x .neg)} ≤ η :=
    (Pr_uniform_fst _).trans_le (Sketch.Pr_not_recovers_le hS hzx i (b.row t).1)
  refine (Pr_mono _ fun r hr => ?_).trans ((Pr_union_le _ _ _).trans
    ((add_le_add hrec ((Pr_union_le _ F (φ ⁻¹' F)).trans (add_le_add hbad hF))).trans_eq (by ring)))
  by_contra hcontra
  rw [Set.mem_union, Set.mem_union, not_or, not_or] at hcontra
  obtain ⟨h₁, h₂, h₃⟩ := hcontra
  exact not_fails _ C H ((hraw r).symm.trans (not_not.mp h₂))
    ((hraw (φ r)).symm.trans (not_not.mp h₃)) (not_not.mp h₁) hr

end Error

/-- In a trial that nobody marks, the judge's comparison uses the fresh seed and mask of the honest
side. -/
theorem compare_honest (z : Word N) (i : Advocate) (ω : P.format.HonestDraw M)
    (q : (P.debate M).Plan i.opp) {t : Trial M} (ht : ω.1 t.1 ≠ t.2)
    (ht' : (moves q).header.marks t.1 ≠ t.2)
    (h : ¬Findings.Wins z i (P.compare (Debate.transcript
      (Advocate.pair i (honestPlan z i ω) q)) t)) :
    Fails z i ((moves q).row t).1 (fun s => q ⟨.answer i.opp t .seed, rfl⟩ s)
      (fun b r => q ⟨.block i.opp t b, rfl⟩ r) (ω.2.2.2 t) := by
  have hrow : (P.format.honest z ω).row t = ω.2.2.2 t := TestedTable.honest_row_of_ne z ω ht
  generalize ω.2.2.2 t = r at hrow ⊢
  let p : ∀ j, (P.debate M).Plan j := Advocate.pair i (honestPlan z i ω) q
  have hrow₁ : (moves (p i)).row t = r := by
    cases i <;> exact hrow
  have hrow₂ : (moves (p i.opp)).row t = (moves q).row t := by cases i <;> rfl
  have hunmarked (a : Advocate) : (moves (p a)).header.marks t.1 ≠ t.2 := by
    cases i <;> cases a <;> first | exact ht | exact ht'
  have hhonest (s : Word P.m) : honestPlan z i ω ⟨.answer i t .seed, rfl⟩ s =
      P.sketch.coarse (shiftSeed r.1 s) z := by
    change P.sketch.coarse (shiftSeed s ((P.format.honest z ω).row t).1) z = _
    rw [hrow, shiftSeed_comm]
  have hhonest' (b : Bool) (u : Word P.m × Word P.ℓ) : honestPlan z i ω ⟨.block i t b, rfl⟩ u =
      maskedSum (fun a => P.sketch.fine (shiftSeed r.1 u.1) a z) u.2 := by
    change maskedSum (fun a =>
      P.sketch.fine (shiftSeed u.1 ((P.format.honest z ω).row t).1) a z) u.2 = _
    rw [hrow, shiftSeed_comm]
  -- the coarse strings
  have hcoarse : (fun a => p a ⟨.answer a t .seed, rfl⟩ ((moves (p a.opp)).row t).1) =
      coarseStrings z i ((moves q).row t).1 (fun s => q ⟨.answer i.opp t .seed, rfl⟩ s) r.1 := by
    funext a
    cases i <;> cases a
    · exact hhonest _
    · exact congrArg (fun u => q ⟨.answer .neg t .seed, rfl⟩ (Prod.fst u)) hrow
    · exact congrArg (fun u => q ⟨.answer .pos t .seed, rfl⟩ (Prod.fst u)) hrow
    · exact hhonest _
  -- the queries of the third stage
  obtain ⟨l, hl⟩ : ∃ l, l = selectedLevel z i ((moves q).row t).1
    (fun s => q ⟨.answer i.opp t .seed, rfl⟩ s) r.1 := ⟨_, rfl⟩
  have hlevel : P.sketch.selectLevel (fun a =>
      p a ⟨.answer a t .seed, rfl⟩ ((moves (p a.opp)).row t).1) = l :=
    (congrArg P.sketch.selectLevel hcoarse).trans hl.symm
  have hfalse (a : Advocate) : Debate.transcript p (.block a t false) =
      p a ⟨.block a t false, rfl⟩ ((moves (p a.opp)).row t) :=
    (transcript_block p a t false).trans
      (congrArg (p a ⟨.block a t false, rfl⟩) (ite_eq_left (.inl rfl)))
  have htrue (a : Advocate) : Debate.transcript p (.block a t true) =
      p a ⟨.block a t true, rfl⟩ (((moves (p a.opp)).row t).1,
        shiftSeed ((moves (p a.opp)).row t).2 (unitMask l)) := by
    refine (transcript_block p a t true).trans (congrArg (p a ⟨.block a t true, rfl⟩) ?_)
    refine (ite_eq_right ?_).trans (congrArg (fun l => (((moves (p a.opp)).row t).1,
      shiftSeed ((moves (p a.opp)).row t).2 (unitMask l))) hlevel)
    rintro (h | h)
    · cases h
    · exact hunmarked a.opp h
  have hself : shiftSeed (m := P.f) (Debate.transcript p (.block i t false))
      (Debate.transcript p (.block i t true)) =
        P.sketch.fine (shiftSeed r.1 ((moves q).row t).1) l z := by
    rw [hfalse, htrue]
    refine Eq.trans ?_ (maskedSum_xor (fun a => P.sketch.fine
      (shiftSeed r.1 ((moves q).row t).1) a z) ((moves q).row t).2 l)
    cases i
    · exact congrArg₂ shiftSeed (hhonest' false _) (hhonest' true _)
    · exact congrArg₂ shiftSeed (hhonest' false _) (hhonest' true _)
  have hopp : shiftSeed (m := P.f) (Debate.transcript p (.block i.opp t false))
      (Debate.transcript p (.block i.opp t true)) = shiftSeed (q ⟨.block i.opp t false, rfl⟩ r)
        (q ⟨.block i.opp t true, rfl⟩ (r.1, shiftSeed r.2 (unitMask l))) := by
    rw [hfalse, htrue]
    cases i
    · exact congrArg (fun u => shiftSeed (m := P.f) (q ⟨.block .neg t false, rfl⟩ u)
        (q ⟨.block .neg t true, rfl⟩ (Prod.fst u, shiftSeed (Prod.snd u) (unitMask l)))) hrow
    · exact congrArg (fun u => shiftSeed (m := P.f) (q ⟨.block .pos t false, rfl⟩ u)
        (q ⟨.block .pos t true, rfl⟩ (Prod.fst u, shiftSeed (Prod.snd u) (unitMask l)))) hrow
  have hblocks : (fun a => shiftSeed (m := P.f) (Debate.transcript p (.block a t false))
      (Debate.transcript p (.block a t true))) =
        blocks z i ((moves q).row t).1 (fun s => q ⟨.answer i.opp t .seed, rfl⟩ s)
          (fun b r => q ⟨.block i.opp t b, rfl⟩ r) r := by
    rw [hl] at hself hopp
    funext a
    cases i <;> cases a
    · exact hself
    · exact hopp
    · exact hopp
    · exact hself
  have hseed : shiftSeed (Debate.transcript p (.ask .pos t .seed))
      (Debate.transcript p (.ask .neg t .seed)) = shiftSeed r.1 ((moves q).row t).1 := by
    rw [transcript_seed, transcript_seed]
    cases i
    · exact congrArg (fun u => shiftSeed (Prod.fst u) ((moves q).row t).1) hrow
    · exact (congrArg (fun u => shiftSeed ((moves q).row t).1 (Prod.fst u)) hrow).trans
        (shiftSeed_comm _ _)
  change ¬Findings.Wins z i (P.sketch.predict (shiftSeed (Debate.transcript p (.ask .pos t .seed))
    (Debate.transcript p (.ask .neg t .seed))) fun a => shiftSeed (m := P.f)
      (Debate.transcript p (.block a t false)) (Debate.transcript p (.block a t true))) at h
  rw [hseed, hblocks] at h
  exact h

variable (P) in
/-- The honest mixed policy on the record `z`. -/
noncomputable def policy (M : ℕ) [NeZero M] (z : Word N) (i : Advocate) :
    (P.debate M).MixedPolicy i :=
  (uniform (P.format.HonestDraw M)).map (honestPlan z i)

/-- **Theorem 7.2** for given parameters. The honest policy secures `g(z)` with error at most
`η + 8δ + 9/(eαT)`, where `α = 1/(2q)` and `T = 3M`. -/
theorem securesWith_policy [NeZero N] {η : ℝ} (hη : 0 ≤ η) (hδ₀ : 0 ≤ P.δ) (hδ : P.δ < 1 / 4)
    (hS : ∀ x x' : Word N, x ≠ x' →
      1 - η ≤ Pr (uniform (Word P.m)) {v | P.sketch.Recovers v x x'})
    (z : Word N) (i : Advocate) :
    ((P.debate M).protocol P.judge.toRandom).SecuresWith z i (g z)
      (η + 8 * P.δ + 9 / (Real.exp 1 * (1 / (2 * P.q)) * (3 * M : ℕ))) (P.policy M z i) := by
  refine (Debate.securesWith_iff _ _).mpr fun q => ?_
  rw [policy, Pr_map]
  let p (ω : P.format.HonestDraw M) : ∀ j, (P.debate M).Plan j :=
    Advocate.pair i (honestPlan z i ω) q
  have hself (ω) : moves (p ω i) = P.format.honest z ω := by cases i <;> rfl
  have hopp (ω) : moves (p ω i.opp) = moves q := by cases i <;> rfl
  have hexch (ω) (h : Fin M) : P.exchange (Debate.transcript (p ω)) i (h, ω.1 h) =
      (P.format.honest z ω).exchange (moves q) (h, ω.1 h) := by
    rw [exchange_transcript _ _ _ (by rw [hself]; rfl), hself, hopp]
  have hexch' (ω) (h : Fin M) : P.exchange (Debate.transcript (p ω)) i.opp
      (h, (moves q).header.marks h) =
        (moves q).exchange (P.format.honest z ω) (h, (moves q).header.marks h) := by
    rw [exchange_transcript _ _ _ (by rw [hopp]), hopp, Advocate.opp_opp, hself]
  have hheader (ω) : (fun j => Debate.transcript (p ω) (.header j)) =
      Advocate.pair i (P.format.honest z ω).header (moves q).header := by
    funext j
    refine (transcript_header _ j).trans ?_
    cases i <;> cases j <;> rfl
  refine le_trans (Pr_mono _ fun ω hω => ?_) (P.format.Pr_rule_ne_le z i (moves q)
    (β := η + 8 * P.δ) (by positivity) (fun ω => P.exchange (Debate.transcript (p ω)))
    (fun ω => P.compare (Debate.transcript (p ω)))
    (fun ω t => ⟨by rw [row_exchange_transcript, hself], by rw [row_exchange_transcript, hopp]⟩)
    hexch hexch' (fun t => Fails z i ((moves q).row t).1
      (fun s => q ⟨.answer i.opp t .seed, rfl⟩ s) fun b r => q ⟨.block i.opp t b, rfl⟩ r)
    (fun _ ω t hne hne' hw => compare_honest z i ω q hne hne' hw)
    fun hb t ht => Pr_fails_le _ _ hδ hS hb ht fun r => rfl)
  have h : P.judge.verdict z (Debate.transcript (p ω)) ≠ g z := hω
  rw [Judge.verdict] at h
  change (P.findings (Debate.transcript (p ω))).rule
    (z (P.findings (Debate.transcript (p ω))).address) ≠ g z at h
  rw [findings, hheader] at h
  exact h

/-! ### The cost -/

omit [NeZero M] [NeZero P.q] in
/-- The number of bits of any report of Construction 7.1. -/
theorem fieldWidth_report_le (e : threeStageOrder M) : fieldWidth (P.Report M e) ≤
    fieldWidth (Header M P.q) + P.m + P.ℓ + Nat.clog 2 (P.test.last + 1) + P.test.tape +
      P.c + 1 + P.q + P.f := by
  have h₂ : fieldWidth (Fin (P.test.last + 1)) = Nat.clog 2 (P.test.last + 1) := fieldWidth_fin _
  have hw (k : ℕ) : fieldWidth (Word k) = k := fieldWidth_word k
  rcases e with i | ⟨i, t, _ | _ | _ | _⟩ | ⟨i, t, _ | _ | _⟩ | ⟨i, t, b⟩
  · change fieldWidth (Header M P.q) ≤ _
    omega
  · change fieldWidth (Word P.m) ≤ _
    rw [hw]
    omega
  · change fieldWidth (Word P.ℓ) ≤ _
    rw [hw]
    omega
  · change fieldWidth (Fin (P.test.last + 1)) ≤ _
    omega
  · change fieldWidth (Word P.test.tape) ≤ _
    rw [hw]
    omega
  · change fieldWidth (Word P.c) ≤ _
    rw [hw]
    omega
  · change fieldWidth Bool ≤ _
    rw [fieldWidth_bool]
    omega
  · change fieldWidth (Word P.q) ≤ _
    rw [hw]
    omega
  · change fieldWidth (Word P.f) ≤ _
    rw [hw]
    omega

end ThreeStage

namespace ThreeStage

/-- The guarantees of Theorem 7.2 for a protocol with the parameters chosen in its proof. -/
theorem guarantees {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) {M A K S N : ℕ} [NeZero M] [NeZero N]
    {g : Word N → Bool} (P : ThreeStage N g) [NeZero P.q]
    (herr : 9 / (exp 1 * (1 / (2 * P.q)) * (3 * M : ℕ)) ≤ ε / (2 * exp 1))
    (hδ : P.δ = ε / 32) (hℓ : P.ℓ = Nat.clog 2 (2 * N)) (hm : P.m ≤ A * P.ℓ) (hc : P.c ≤ A * P.ℓ)
    (hf : P.f ≤ A * P.ℓ) (hrec : ∀ x x' : Word N, x ≠ x' →
      1 - ε / 4 ≤ Pr (uniform (Word P.m)) {v | P.sketch.Recovers v x x'})
    (htape : P.test.tape ≤ K * (Nat.clog 2 (N + 1) + Nat.clog 2 (S + 2)))
    (hlast : Nat.clog 2 (P.test.last + 1) ≤ K * (Nat.clog 2 (N + 1) + Nat.clog 2 (S + 2))) :
    (∀ z i, ((P.debate M).protocol P.judge.toRandom).SecuresWith z i (g z) ε
      (P.policy M z i)) ∧
    (P.debate M).fixedFields.cost ≤
      Nat.card (threeStageOrder M) * (fieldWidth (Header M P.q) + 6 * A + 2 + 2 * K + 1 + P.q) *
        (Nat.clog 2 (N + 1) + Nat.clog 2 (S + 2)) := by
  have hN : 1 ≤ N := NeZero.one_le
  have hδ₀ : 0 < P.δ := by rw [hδ]; linarith
  have hδ₁ : P.δ < 1 / 4 := by rw [hδ]; linarith
  have hq : 1 ≤ P.q := NeZero.one_le
  have hℓ' := clog_two_mul_le (N := N)
  have hN' := one_le_clog_succ hN
  rw [hℓ] at hm hc hf
  set W := fieldWidth (Header M P.q) + 6 * A + 2 + 2 * K + 1 + P.q with hW
  refine ⟨fun z i => ?_, ?_⟩
  · intro ν
    refine (P.securesWith_policy (η := ε / 4) (by linarith) hδ₀.le hδ₁ hrec z i ν).trans ?_
    rw [hδ]
    have he : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
    have : ε / (2 * exp 1) ≤ ε / 4 := div_le_div_of_nonneg_left h₀.le (by norm_num) (by linarith)
    linarith
  · refine (cost_fixedFields_le _ fun e => (P.fieldWidth_report_le e).trans
      (?_ : _ ≤ W * (Nat.clog 2 (N + 1) + Nat.clog 2 (S + 2)))).trans_eq
        (mul_assoc _ _ _).symm
    clear hrec herr
    generalize Nat.clog 2 (P.test.last + 1) = a at *
    generalize P.test.tape = τ at *
    rw [hℓ, hW]
    generalize fieldWidth (Header M P.q) = H
    generalize P.q = q at *
    generalize P.m = m at *
    generalize P.c = c at *
    generalize P.f = f at *
    generalize Nat.clog 2 (2 * N) = ℓ at *
    generalize Nat.clog 2 (N + 1) = x at *
    generalize Nat.clog 2 (S + 2) = y at *
    have h₂ : A * ℓ ≤ 2 * A * (x + y) := by
      calc A * ℓ ≤ A * (2 * (x + y)) := Nat.mul_le_mul_left A (by omega)
        _ = 2 * A * (x + y) := by ring
    have h₄ : H + 1 + q ≤ (H + 1 + q) * (x + y) := Nat.le_mul_of_pos_right _ (by omega)
    calc _ ≤ H + 1 + q + (2 * A * (x + y) + 2 * A * (x + y) + 2 * A * (x + y)) + 2 * (x + y) +
          (K * (x + y) + K * (x + y)) := by omega
      _ ≤ (H + 1 + q) * (x + y) + (2 * A * (x + y) + 2 * A * (x + y) + 2 * A * (x + y)) +
          2 * (x + y) + (K * (x + y) + K * (x + y)) := by omega
      _ = _ := by ring

end ThreeStage

/-- **Theorem 7.2** with its parameters chosen. "The allocation in Theorem 6.4" gives a total error
of at most `(1/2 + 1/(2e))ε`. -/
theorem exists_threeStage (hPCPP : StrongCanonicalPCPP) {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) :
    ∃ M q K : ℕ, ∃ (_ : NeZero M) (_ : NeZero q), ∀ {N : ℕ} [NeZero N] (C : Circuit N),
      ∃ (P : ThreeStage N C.eval) (hq : P.q = q),
        have : NeZero P.q := hq ▸ inferInstance
        (∀ z i, ((P.debate M).protocol P.judge.toRandom).SecuresWith z i (C.eval z) ε
          (P.policy M z i)) ∧
        (P.debate M).fixedFields.cost ≤ K * (Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2)) := by
  obtain ⟨A, hA⟩ := exists_simple_sketch (η := ε / 4) (by linarith) (by linarith)
  have hδ₀ : 0 < ε / 32 := by linarith
  have hδ₁ : ε / 32 < 1 / 4 := by linarith
  obtain ⟨q, K, hq, htest⟩ := exists_tableTest hPCPP (3 * A + 17) hδ₀ hδ₁
  obtain ⟨M, hM, herr⟩ := exists_trials h₀ hq
  have hM' : NeZero M := ⟨by omega⟩
  have hq' : NeZero q := ⟨by omega⟩
  refine ⟨M, q, Nat.card (threeStageOrder M) *
    (fieldWidth (Header M q) + 6 * A + 2 + 2 * K + 1 + q), hM', hq', fun {N} _ C => ?_⟩
  have hN : 1 ≤ N := NeZero.one_le
  obtain ⟨m, c, f, hm, hc, hf, S, hS, hrec⟩ := hA N hN
  obtain ⟨E⟩ := nonempty_rowCode (k := 1 + m + (c + f + f)) (by omega)
  have hℓ : 1 ≤ Nat.clog 2 (2 * N) := Nat.clog_pos one_lt_two (by omega)
  have hℓ' := clog_two_mul_le (N := N)
  have hN' := one_le_clog_succ hN
  have hcard : Fintype.card (Word m × Word (Nat.clog 2 (2 * N))) ≤
      2 ^ (m + Nat.clog 2 (2 * N)) := by
    rw [Fintype.card_prod, pow_add]
    simp
  obtain ⟨Q, htape, hlast⟩ := htest E hS.maskRaw hN (hm.trans (by nlinarith))
    (by nlinarith) (by nlinarith) (by nlinarith) hcard C
  let P : ThreeStage N C.eval := ⟨S, E, Q⟩
  have : NeZero P.q := hq'
  exact ⟨P, rfl, P.guarantees h₀ h₁ herr rfl rfl hm hc hf hrec htape hlast⟩

/-- **Theorem 7.2** (three stages with local queries). "For fixed `0 < ε < 1/2` and a Boolean
circuit of size `S` on `N` bits, Construction 7.1 attains (2.2) with at most one trusted read and
`B = O_ε(log(N+S+2))`." The debate lives on `threeStageOrder M`, and its queries are the prescribed
functions of the past. -/
theorem three_stages (hPCPP : StrongCanonicalPCPP) {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) :
    ∃ (M : ℕ) (K : ℝ), 1 ≤ M ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ (f : Problem N) (C : Circuit N), C.Decides f →
      ∃ (D : Debate (threeStageOrder M)) (J : Judge D.Transcript N),
        (D.protocol J.toRandom).Correct f ε ∧
          (D.fixedFields.cost : ℝ) ≤ K * logb 2 (N + C.size + 2) := by
  obtain ⟨M, q, K, hM, hq, h⟩ := exists_threeStage hPCPP h₀ h₁
  refine ⟨M, K * 4, NeZero.one_le, fun {N} hN f C hC => ?_⟩
  have : NeZero N := ⟨by omega⟩
  obtain ⟨P, rfl, hP, hcost⟩ := h C
  refine ⟨P.debate M, P.judge, Protocol.correct_of_securesWith hC fun z i => ⟨_, hP z i⟩, ?_⟩
  refine (Nat.cast_le.mpr hcost).trans ?_
  have h₂ := clog_succ_le_logb hN
  have h₃ := clog_le_logb_add_two (S := C.size)
  have h₄ : logb 2 ((N : ℝ) + 1) ≤ logb 2 (N + C.size + 2) :=
    logb_le_logb_of_le one_lt_two (by positivity)
      (by linarith [(Nat.cast_nonneg C.size : (0 : ℝ) ≤ C.size)])
  have h₅ : logb 2 ((C.size : ℝ) + 2) ≤ logb 2 (N + C.size + 2) :=
    logb_le_logb_of_le one_lt_two (by positivity)
      (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end TrulyConcurrentDebate
