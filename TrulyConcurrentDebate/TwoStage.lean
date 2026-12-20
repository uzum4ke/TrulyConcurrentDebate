module

public import TrulyConcurrentDebate.Trials

/-!
# Two stages of separate exchanges

Constructions 6.1 and 6.2 and the proof of Theorem 6.4 for given parameters.
`TwoStageBound.lean` chooses the parameters and counts the bits.

In `TwoStageEvent.answer i t k` the index `i` is the advocate who replies. So the exchange in which
`i` is the challenger consists of `ask i t k` and `answer i.opp t k`.
-/

@[expose] public section

namespace TrulyConcurrentDebate

/-! ### The order -/

/-- The three openings of a trial are "a seed question `s^i ∈ {0,1}^m`, a proof address `d^i` and a
test tape `ρ^i`". -/
inductive Question
  | seed
  | address
  | tape
  deriving DecidableEq, Fintype

/-- The report events of Construction 6.2, the two headers and, in each trial and direction, three
openings and three replies. -/
inductive TwoStageEvent (M : ℕ)
  | header (i : Advocate)
  | ask (i : Advocate) (t : Trial M) (k : Question)
  | answer (i : Advocate) (t : Trial M) (k : Question)
  deriving DecidableEq

namespace TwoStageEvent

variable {M : ℕ}

/-- The events as a sum of finite sets. -/
def equivSum (M : ℕ) : TwoStageEvent M ≃
    Advocate ⊕ (Advocate × Trial M × Question) ⊕ (Advocate × Trial M × Question) where
  toFun
    | header i => .inl i
    | ask i t k => .inr (.inl (i, t, k))
    | answer i t k => .inr (.inr (i, t, k))
  invFun
    | .inl i => header i
    | .inr (.inl (i, t, k)) => ask i t k
    | .inr (.inr (i, t, k)) => answer i t k
  left_inv e := by cases e <;> rfl
  right_inv e := by rcases e with i | ⟨i, t, k⟩ | ⟨i, t, k⟩ <;> rfl

instance : Fintype (TwoStageEvent M) := Fintype.ofEquiv _ (equivSum M).symm

/-- "Each reply has precisely its own opening as its past." -/
instance : PartialOrder (TwoStageEvent M) where
  le d e := d = e ∨ ∃ i t k, d = ask i.opp t k ∧ e = answer i t k
  lt d e := ∃ i t k, d = ask i.opp t k ∧ e = answer i t k
  le_refl _ := .inl rfl
  le_trans := by
    rintro a b c (rfl | ⟨i, t, k, rfl, rfl⟩) (rfl | ⟨i', t', k', h, rfl⟩)
    · exact .inl rfl
    · exact .inr ⟨i', t', k', h, rfl⟩
    · exact .inr ⟨i, t, k, rfl, rfl⟩
    · cases h
  lt_iff_le_not_ge := by
    intro a b
    constructor
    · rintro ⟨i, t, k, rfl, rfl⟩
      refine ⟨.inr ⟨i, t, k, rfl, rfl⟩, ?_⟩
      rintro (h | ⟨i', t', k', h, h'⟩)
      · cases h
      · cases h
    · rintro ⟨rfl | h, h'⟩
      · exact (h' (.inl rfl)).elim
      · exact h
  le_antisymm := by
    rintro a b (rfl | ⟨i, t, k, rfl, rfl⟩) (h | ⟨i', t', k', h, h'⟩)
    · rfl
    · rfl
    · cases h
    · cases h

theorem lt_iff {d e : TwoStageEvent M} :
    d < e ↔ ∃ i t k, d = ask i.opp t k ∧ e = answer i t k := Iff.rfl

theorem lt_answer {d : TwoStageEvent M} {i : Advocate} {t : Trial M} {k : Question} :
    d < answer i t k ↔ d = ask i.opp t k := by
  rw [lt_iff]
  refine ⟨?_, fun h => ⟨i, t, k, h, rfl⟩⟩
  rintro ⟨i', t', k', rfl, h⟩
  cases h
  rfl

theorem not_lt_header (d : TwoStageEvent M) (i : Advocate) : ¬d < header i := by
  rintro ⟨_, _, _, _, h⟩
  cases h

theorem not_lt_ask (d : TwoStageEvent M) (i : Advocate) (t : Trial M) (k : Question) :
    ¬d < ask i t k := by
  rintro ⟨_, _, _, _, h⟩
  cases h

end TwoStageEvent

open TwoStageEvent in
/-- The owner-labelled order of Construction 6.2 with `T = 3M` trials. It depends on `M` alone. "It
uses `6T` two-event chains and two isolated headers". -/
def twoStageOrder (M : ℕ) : LabelledOrder where
  Event := TwoStageEvent M
  owner
    | header i => i
    | ask i _ _ => i
    | answer i _ _ => i

/-- The number of events is `2 + 12T`, two headers and `6T` chains. -/
theorem card_twoStageOrder (M : ℕ) : Nat.card (twoStageOrder M) = 2 + 2 * (6 * (3 * M)) := by
  have hA : Fintype.card Advocate = 2 := rfl
  have hQ : Fintype.card Question = 3 := rfl
  refine (Nat.card_congr (TwoStageEvent.equivSum M)).trans ?_
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hA, hQ]
  ring

open TwoStageEvent LabelledOrder in
/-- The headers and openings form stage one and the replies form stage two. -/
theorem rank_twoStageOrder (M : ℕ) (e : twoStageOrder M) :
    (twoStageOrder M).rank e = match e with
      | header _ => 1
      | ask _ _ _ => 1
      | answer _ _ _ => 2 := by
  have hask (i : Advocate) (t : Trial M) (k : Question) :
      (twoStageOrder M).rank (ask i t k) = 1 := by
    refine le_antisymm (rank_le_succ_iff.mpr fun d hd => ?_) (rank_pos _)
    exact (not_lt_ask d i t k hd).elim
  cases e with
  | header i =>
    refine le_antisymm (rank_le_succ_iff.mpr fun d hd => ?_) (rank_pos _)
    exact (not_lt_header d i hd).elim
  | ask i t k => exact hask i t k
  | answer i t k =>
    refine le_antisymm (rank_le_succ_iff.mpr fun d hd => ?_) ?_
    · obtain rfl := lt_answer.mp hd
      exact (hask _ _ _).le
    · have h : (twoStageOrder M).rank (ask i.opp t k) < (twoStageOrder M).rank (answer i t k) :=
        rank_strictMono (O := twoStageOrder M) (lt_answer.mpr rfl)
      rw [hask] at h
      exact h

/-- The debate has two stages. -/
theorem height_twoStageOrder {M : ℕ} (hM : 1 ≤ M) : (twoStageOrder M).height = 2 := by
  refine le_antisymm (LabelledOrder.height_le_iff.mpr fun e => ?_) ?_
  · rw [rank_twoStageOrder]
    cases e <;> simp
  · exact (rank_twoStageOrder M (.answer .pos (⟨0, hM⟩, 0) .seed)).symm.trans_le
      (LabelledOrder.rank_le_height (O := twoStageOrder M) _)

/-! ### Recovering a disagreement from the replies -/

namespace Sketch

variable {N ℓ : ℕ} {V C H : Type}

/-- The decoder applied to the blocks of the two advocates. -/
def predict (S : Sketch N ℓ V C H) (v : V) (B : Advocate → H) :
    Option (Fin N × (Advocate → Bool)) :=
  (S.decode v (B .pos) (B .neg)).map fun r => (r.1, Advocate.pair .pos r.2.1 r.2.2)

/-- "Select the level `a` from the two coarse strings." -/
def selectLevel (S : Sketch N ℓ V C H) (c : Advocate → C) : Fin ℓ := S.level (c .pos) (c .neg)

/-- If the sketch recovers a disagreement between the words of the two advocates, then the advocate
whose word is the record wins the trusted check. -/
theorem wins_predict {S : Sketch N ℓ V C H} {v : V} {X : Advocate → Word N}
    (h : S.Recovers v (X .pos) (X .neg)) (i : Advocate) :
    Findings.Wins (X i) i (S.predict v fun a =>
      S.fine v (S.selectLevel fun a => S.coarse v (X a)) (X a)) := by
  obtain ⟨j, hj, hout⟩ := h
  refine ⟨j, Advocate.pair .pos (X .pos j) (X .neg j), ?_, ?_, ?_⟩
  · change (S.output v (X .pos) (X .neg)).map _ = _
    rw [hout]
    rfl
  · cases i <;> rfl
  · cases i
    · exact hj.symm
    · exact hj

/-- The words held by the two advocates when `i` holds `z` and its opponent holds `x`. -/
def sides (i : Advocate) (z x : Word N) : Advocate → Word N := Advocate.pair i z x

@[simp] theorem sides_self (i : Advocate) (z x : Word N) : sides i z x i = z :=
  Advocate.pair_self (P := fun _ => Word N) i z x

@[simp] theorem sides_opp (i : Advocate) (z x : Word N) : sides i z x i.opp = x :=
  Advocate.pair_opp (P := fun _ => Word N) i z x

/-- The success probability of Lemma 4.1 at "the common seed `v`", which "is uniform" because the
opposing shift is fixed. -/
theorem Pr_not_recovers_le {m : ℕ} {S : Sketch N ℓ (Word m) C H} {η : ℝ}
    (hS : ∀ x x' : Word N, x ≠ x' → 1 - η ≤ Pr (uniform (Word m)) {v | S.Recovers v x x'})
    {z x : Word N} (hzx : z ≠ x) (i : Advocate) (σ : Word m) :
    Pr (uniform (Word m))
      {y | ¬S.Recovers (shiftSeed y σ) (sides i z x .pos) (sides i z x .neg)} ≤ η := by
  classical
  have hne : sides i z x .pos ≠ sides i z x .neg := by
    cases i
    · exact hzx
    · exact hzx.symm
  have h := hS _ _ hne
  have heq : Pr (uniform (Word m))
      {y | ¬S.Recovers (shiftSeed y σ) (sides i z x .pos) (sides i z x .neg)} =
        Pr (uniform (Word m)) {v | S.Recovers v (sides i z x .pos) (sides i z x .neg)}ᶜ := by
    rw [Pr_eq_expect, Pr_eq_expect]
    exact expect_uniform_equiv (shiftEquiv σ) fun v => if v ∈ {v | S.Recovers v
      (sides i z x .pos) (sides i z x .neg)}ᶜ then (1 : ℝ) else 0
  rw [heq, Pr_compl]
  linarith

end Sketch

/-- The uniform probability of a set is its density. -/
theorem Pr_uniform {α : Type*} [Fintype α] [Nonempty α] (p : α → Prop) [DecidablePred p] :
    Pr (uniform α) {a | p a} = (Finset.univ.filter p).card / Fintype.card α := by
  rw [Pr_eq_expect, expect_uniform]
  refine congrArg (· / _) ?_
  simp only [Set.mem_ofPred_eq, Finset.sum_boole]

/-- A bijection preserves the uniform law. -/
theorem Pr_uniform_preimage {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (e : α ≃ β) (s : Set β) : Pr (uniform α) (e ⁻¹' s) = Pr (uniform β) s := by
  classical
  rw [Pr_eq_expect, Pr_eq_expect]
  refine Eq.trans ?_ (expect_uniform_equiv e fun b => if b ∈ s then (1 : ℝ) else 0)
  exact congrArg (expect _) (funext fun a => if_congr Iff.rfl rfl rfl)

/-- The first of two independent uniform draws is uniform. -/
theorem Pr_uniform_fst {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (s : Set α) : Pr (uniform (α × β)) {r | r.1 ∈ s} = Pr (uniform α) s := by
  classical
  rw [Pr_eq_expect, Pr_eq_expect, expect_uniform_prod]
  refine congrArg (expect _) (funext fun a => Eq.trans ?_
    (expect_const (uniform β) (if a ∈ s then (1 : ℝ) else 0)))
  exact congrArg (expect _) (funext fun b => if_congr Iff.rfl rfl rfl)

/-- A good trial has an account of most replies. "By Lemma 5.2, for a fixed `x` of the opposing
label the opposing sketch is precisely that of `x` … outside a fraction `4δ` of the seeds." -/
theorem TestedTable.Moves.exists_account {N m n q M : ℕ} {Row : Type} [Fintype Row] [Nonempty Row]
    {g : Word N → Bool} {δ : ℝ} {G : TestedTable N m n q Row g δ} (hδ : δ < 1 / 4)
    {b : G.Moves M} {t : Trial M} (ht : ¬b.Bad t) : ∃ x, g x = b.header.label ∧
      Pr (uniform Row) {r | b.raw t r ≠ G.raw (b.ownShift t) r x} ≤ 4 * δ := by
  classical
  rw [TestedTable.Moves.Bad] at ht
  push Not at ht
  obtain ⟨W, hW, hd⟩ := ht
  obtain ⟨x, hx, hcard⟩ := TrulyConcurrentDebate.exists_account G.code G.raw g hW hδ hd
  refine ⟨x, hx, ?_⟩
  rw [Pr_uniform, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  exact hcard

/-! ### Construction 6.1 -/

/-- The inverse of `allFields`. -/
def ofAllFields {c ℓ f : ℕ} (u : Word (c + ℓ * f)) : Word c × (Fin ℓ → Word f) :=
  (fun i => u (Fin.castAdd _ i), fun a i => u (Fin.natAdd c (finProdFinEquiv (a, i))))

@[simp] theorem ofAllFields_allFields {c ℓ f : ℕ} (C : Word c) (H : Fin ℓ → Word f) :
    ofAllFields (allFields C H) = (C, H) := by
  refine Prod.ext (funext fun i => ?_) (funext fun a => funext fun i => allFields_block C H a i)
  simp only [ofAllFields, allFields, Fin.append_left]

@[simp] theorem allFields_ofAllFields {c ℓ f : ℕ} (u : Word (c + ℓ * f)) :
    allFields (ofAllFields u).1 (ofAllFields u).2 = u := by
  funext i
  induction i using Fin.addCases with
  | left i => exact Fin.append_left _ _ i
  | right i =>
    obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective i
    exact allFields_block _ _ a i

/-- The parameters of Construction 6.1 for a public function `g`. They are a sketch written in bits,
an encoding of the rows, and a test for the tables `W^all`. -/
structure TwoStage (N : ℕ) (g : Word N → Bool) where
  {m c f ℓ q : ℕ}
  {δ : ℝ}
  /-- The sketch of Lemma 4.1. -/
  sketch : Sketch N ℓ (Word m) (Word c) (Word f)
  /-- The encoding `enc`. -/
  code : RowCode (1 + m + (c + ℓ * f))
  /-- The test of Proposition 5.3 for valid tables. -/
  test : ProximityTest (Word m × Place (1 + m + (c + ℓ * f)))
    (ValidTable code (allRaw sketch) g) δ q

namespace TwoStage

variable {N : ℕ} {g : Word N → Bool} (P : TwoStage N g)

/-- The tables `W^all`, whose rows are indexed by seed questions. -/
def format : TestedTable N P.m (P.c + P.ℓ * P.f) P.q (Word P.m) g P.δ where
  code := P.code
  raw := allRaw P.sketch
  shift := id
  test := P.test

variable (M : ℕ)

/-- The report alphabets. "The corresponding replies are the complete sketch `R(s^i)`, a proof bit
`P(d^i)` and a vector `D(ρ^i)` of `q` bits." -/
def Report : twoStageOrder M → Type
  | .header _ => Header M P.q
  | .ask _ _ .seed => Word P.m
  | .ask _ _ .address => P.format.Address
  | .ask _ _ .tape => P.format.Tape
  | .answer _ _ .seed => Word P.c × (Fin P.ℓ → Word P.f)
  | .answer _ _ .address => Bool
  | .answer _ _ .tape => Word P.q

instance [NeZero M] [NeZero P.q] (e : twoStageOrder M) : Finite (P.Report M e) := by
  rcases e with i | ⟨i, t, _ | _ | _⟩ | ⟨i, t, _ | _ | _⟩ <;> unfold Report <;> infer_instance

instance [NeZero M] [NeZero P.q] (e : twoStageOrder M) : Nonempty (P.Report M e) := by
  rcases e with i | ⟨i, t, _ | _ | _⟩ | ⟨i, t, _ | _ | _⟩ <;> unfold Report <;> infer_instance

variable [NeZero M] [NeZero P.q]

/-- **Construction 6.2** as a debate with full disclosure of the past. -/
abbrev debate : Debate (twoStageOrder M) := Debate.fullDisclosure (twoStageOrder M) (P.Report M)

variable {M}

/-- The exchange in which `i` is the challenger, read from the transcript. -/
def exchange (τ : (P.debate M).Transcript) (i : Advocate) (t : Trial M) : P.format.Exchange where
  row := τ (.ask i t .seed)
  address := τ (.ask i t .address)
  tape := τ (.ask i t .tape)
  raw := allFields (τ (.answer i.opp t .seed)).1 (τ (.answer i.opp t .seed)).2
  bit := τ (.answer i.opp t .address)
  vector := τ (.answer i.opp t .tape)

/-- The comparison in trial `t`. "The judge applies Lemma 4.1 at this seed", the common seed
`v = s⁺ ⊕ s⁻`. -/
def compare (τ : (P.debate M).Transcript) (t : Trial M) : Option (Fin N × (Advocate → Bool)) :=
  P.sketch.predict (shiftSeed (τ (.ask .pos t .seed)) (τ (.ask .neg t .seed))) fun a =>
    (τ (.answer a t .seed)).2 (P.sketch.selectLevel fun a => (τ (.answer a t .seed)).1)

/-- What the judge finds in a transcript. -/
def findings (τ : (P.debate M).Transcript) : Findings N :=
  P.format.findings (fun i => τ (.header i)) (P.exchange τ) (P.compare τ)

/-- The judge of Construction 6.2. It makes at most one trusted read. -/
noncomputable def judge [NeZero N] : Judge (P.debate M).Transcript N where
  address τ := (P.findings τ).address
  rule τ := (P.findings τ).rule

/-! ### Plans and transcripts -/

variable {P}

/-- The query at a reply, from the question that it answers. -/
def single {i : Advocate} {t : Trial M} {k : Question} (r : P.Report M (.ask i.opp t k)) :
    (P.debate M).Query (.answer i t k) := fun d =>
  (TwoStageEvent.lt_answer.mp d.property).symm ▸ r

theorem single_before (τ : (P.debate M).Transcript) (i : Advocate) (t : Trial M) (k : Question) :
    (P.debate M).query (.answer i t k) ((P.debate M).before τ (.answer i t k)) =
      single (τ (.ask i.opp t k)) := by
  funext ⟨d, hd⟩
  obtain rfl := TwoStageEvent.lt_answer.mp hd
  rfl

/-- The content of a pure plan. -/
def moves {i : Advocate} (p : (P.debate M).Plan i) : P.format.Moves M where
  header := p ⟨.header i, rfl⟩ fun d => (TwoStageEvent.not_lt_header _ _ d.property).elim
  row t := p ⟨.ask i t .seed, rfl⟩ fun d => (TwoStageEvent.not_lt_ask _ _ _ _ d.property).elim
  address t := p ⟨.ask i t .address, rfl⟩
    fun d => (TwoStageEvent.not_lt_ask _ _ _ _ d.property).elim
  tape t := p ⟨.ask i t .tape, rfl⟩ fun d => (TwoStageEvent.not_lt_ask _ _ _ _ d.property).elim
  raw t s := allFields (p ⟨.answer i t .seed, rfl⟩ (single s)).1
    (p ⟨.answer i t .seed, rfl⟩ (single s)).2
  proof t d := p ⟨.answer i t .address, rfl⟩ (single d)
  vector t ρ := p ⟨.answer i t .tape, rfl⟩ (single ρ)

variable (P) in
/-- The pure plan with given content. "This fixes one tuple of reply functions before any opposing
question arrives." -/
def plan (i : Advocate) (μ : P.format.Moves M) : (P.debate M).Plan i
  | ⟨.header _, _⟩ => fun _ => μ.header
  | ⟨.ask _ t .seed, _⟩ => fun _ => μ.row t
  | ⟨.ask _ t .address, _⟩ => fun _ => μ.address t
  | ⟨.ask _ t .tape, _⟩ => fun _ => μ.tape t
  | ⟨.answer j t .seed, _⟩ => fun u =>
      ofAllFields (μ.raw t (u ⟨.ask j.opp t .seed, TwoStageEvent.lt_answer.mpr rfl⟩))
  | ⟨.answer j t .address, _⟩ => fun u =>
      μ.proof t (u ⟨.ask j.opp t .address, TwoStageEvent.lt_answer.mpr rfl⟩)
  | ⟨.answer j t .tape, _⟩ => fun u =>
      μ.vector t (u ⟨.ask j.opp t .tape, TwoStageEvent.lt_answer.mpr rfl⟩)

theorem moves_plan (i : Advocate) (μ : P.format.Moves M) : moves (P.plan i μ) = μ := by
  have h : moves (P.plan i μ) = { μ with
      raw := fun t s => allFields (ofAllFields (μ.raw t s)).1 (ofAllFields (μ.raw t s)).2 } := rfl
  rw [h]
  simp only [allFields_ofAllFields]

section Transcript

variable (p : ∀ i, (P.debate M).Plan i)

theorem transcript_header (i : Advocate) :
    Debate.transcript p (.header i) = (moves (p i)).header := by
  refine (Debate.isPlay_transcript p _).trans (congrArg (p i ⟨.header i, rfl⟩) (funext fun d => ?_))
  exact (TwoStageEvent.not_lt_header _ _ d.property).elim

theorem transcript_seed (i : Advocate) (t : Trial M) :
    Debate.transcript p (.ask i t .seed) = (moves (p i)).row t := by
  refine (Debate.isPlay_transcript p _).trans
    (congrArg (p i ⟨.ask i t .seed, rfl⟩) (funext fun d => ?_))
  exact (TwoStageEvent.not_lt_ask _ _ _ _ d.property).elim

theorem transcript_address (i : Advocate) (t : Trial M) :
    Debate.transcript p (.ask i t .address) = (moves (p i)).address t := by
  refine (Debate.isPlay_transcript p _).trans
    (congrArg (p i ⟨.ask i t .address, rfl⟩) (funext fun d => ?_))
  exact (TwoStageEvent.not_lt_ask _ _ _ _ d.property).elim

theorem transcript_tape (i : Advocate) (t : Trial M) :
    Debate.transcript p (.ask i t .tape) = (moves (p i)).tape t := by
  refine (Debate.isPlay_transcript p _).trans
    (congrArg (p i ⟨.ask i t .tape, rfl⟩) (funext fun d => ?_))
  exact (TwoStageEvent.not_lt_ask _ _ _ _ d.property).elim

theorem transcript_answer (i : Advocate) (t : Trial M) (k : Question) :
    Debate.transcript p (.answer i t k) =
      p i ⟨.answer i t k, rfl⟩ (single (Debate.transcript p (.ask i.opp t k))) := by
  refine (Debate.isPlay_transcript p _).trans (congrArg (p i ⟨.answer i t k, rfl⟩) ?_)
  exact single_before _ i t k

/-- The exchanges seen by the judge are those of the two plans. -/
theorem exchange_transcript (i : Advocate) (t : Trial M) :
    P.exchange (Debate.transcript p) i t = (moves (p i)).exchange (moves (p i.opp)) t := by
  rw [exchange, TestedTable.Moves.exchange]
  simp only [transcript_answer, transcript_seed, transcript_address, transcript_tape]
  cases i <;> rfl

/-- The comparison depends on the two questions and the replies to them. -/
theorem compare_transcript (t : Trial M) :
    P.compare (Debate.transcript p) t =
      P.sketch.predict (shiftSeed ((moves (p .pos)).row t) ((moves (p .neg)).row t)) fun a =>
        (ofAllFields ((moves (p a)).raw t ((moves (p a.opp)).row t))).2
          (P.sketch.selectLevel fun a =>
            (ofAllFields ((moves (p a)).raw t ((moves (p a.opp)).row t))).1) := by
  rw [compare]
  simp only [transcript_answer, transcript_seed, moves, ofAllFields_allFields]

end Transcript

/-! ### The error -/

variable (P) in
/-- The honest mixed policy on the record `z`. -/
noncomputable def policy (M : ℕ) [NeZero M] (z : Word N) (i : Advocate) :
    (P.debate M).MixedPolicy i :=
  (uniform (P.format.HonestDraw M)).map fun ω => P.plan i (P.format.honest z ω)

/-- The two sketches compared when the honest side `i` with record `z` asks the question `y`. The
opposing plan has outgoing seed `σ` and replies `R`, and the honest reply uses the shift `y`. -/
def sketches (z : Word N) (i : Advocate) (σ : Word P.m) (R : Word P.m → Word (P.c + P.ℓ * P.f))
    (y : Word P.m) : Advocate → Word P.c × (Fin P.ℓ → Word P.f) :=
  Advocate.pair i (P.sketch.coarse (shiftSeed y σ) z, fun a => P.sketch.fine (shiftSeed y σ) a z)
    (ofAllFields (R y))

/-- The comparison goes wrong on the question `y`. -/
def Fails (z : Word N) (i : Advocate) (σ : Word P.m) (R : Word P.m → Word (P.c + P.ℓ * P.f))
    (y : Word P.m) : Prop :=
  ¬Findings.Wins z i (P.sketch.predict (shiftSeed y σ) fun a =>
    (sketches z i σ R y a).2 (P.sketch.selectLevel fun a => (sketches z i σ R y a).1))

omit [NeZero P.q] in
/-- "On success the honest owner wins the trusted check." -/
theorem not_fails {z x : Word N} {i : Advocate} {y σ : Word P.m}
    {R : Word P.m → Word (P.c + P.ℓ * P.f)} (hR : R y = allRaw P.sketch σ y x)
    (h : P.sketch.Recovers (shiftSeed y σ) (Sketch.sides i z x .pos) (Sketch.sides i z x .neg)) :
    ¬Fails z i σ R y := by
  have hw := Sketch.wins_predict h i
  rw [Sketch.sides_self] at hw
  have hs : sketches z i σ R y = fun a => (P.sketch.coarse (shiftSeed y σ) (Sketch.sides i z x a),
      fun l => P.sketch.fine (shiftSeed y σ) l (Sketch.sides i z x a)) := by
    rw [sketches, hR, allRaw, ofAllFields_allFields]
    funext a
    cases i <;> cases a <;> rfl
  refine not_not.mpr ?_
  rw [hs]
  exact hw

omit [NeZero M] [NeZero P.q] in
/-- "Analyse a good comparison. … A union bound" over the exceptional rows and the failure of the
sketch. -/
theorem Pr_fails_le {η : ℝ} (hδ : P.δ < 1 / 4) (hS : ∀ x x' : Word N, x ≠ x' →
    1 - η ≤ Pr (uniform (Word P.m)) {v | P.sketch.Recovers v x x'}) {z : Word N} {i : Advocate}
    {b : P.format.Moves M} (hb : b.header.label = !g z) {t : Trial M} (ht : ¬b.Bad t) :
    Pr (uniform (Word P.m)) {y | Fails z i (b.row t) (b.raw t) y} ≤ η + 4 * P.δ := by
  obtain ⟨x, hx, hbad⟩ := TestedTable.Moves.exists_account hδ ht
  have hzx : z ≠ x := by
    rintro rfl
    rw [hb] at hx
    cases h : g z <;> simp [h] at hx
  refine (Pr_mono _ fun y hy => ?_).trans ((Pr_union_le _ _ _).trans
    (add_le_add (Sketch.Pr_not_recovers_le hS hzx i (b.row t)) hbad))
  by_contra hcontra
  rw [Set.mem_union, not_or] at hcontra
  exact not_fails (not_not.mp hcontra.2) (not_not.mp hcontra.1) hy

/-- In a trial that nobody marks, the judge's comparison uses the fresh seed of the honest side. -/
theorem compare_honest (z : Word N) (i : Advocate) (ω : P.format.HonestDraw M)
    (q : (P.debate M).Plan i.opp) {t : Trial M} (ht : ω.1 t.1 ≠ t.2)
    (h : ¬Findings.Wins z i (P.compare (Debate.transcript
      (Advocate.pair i (P.plan i (P.format.honest z ω)) q)) t)) :
    Fails z i ((moves q).row t) ((moves q).raw t) (ω.2.2.2 t) := by
  have hrow : (P.format.honest z ω).row t = ω.2.2.2 t := TestedTable.honest_row_of_ne z ω ht
  have hraw : ofAllFields ((P.format.honest z ω).raw t ((moves q).row t)) =
      (P.sketch.coarse (shiftSeed (ω.2.2.2 t) ((moves q).row t)) z,
        fun a => P.sketch.fine (shiftSeed (ω.2.2.2 t) ((moves q).row t)) a z) := by
    change ofAllFields (allRaw P.sketch ((P.format.honest z ω).row t) ((moves q).row t) z) = _
    rw [allRaw, ofAllFields_allFields, hrow, shiftSeed_comm]
  let p : ∀ j, (P.debate M).Plan j := Advocate.pair i (P.plan i (P.format.honest z ω)) q
  have hreply (a : Advocate) : ofAllFields ((moves (p a)).raw t ((moves (p a.opp)).row t)) =
      sketches z i ((moves q).row t) ((moves q).raw t) (ω.2.2.2 t) a := by
    rw [sketches, ← hraw, ← hrow]
    cases i <;> cases a <;> simp only [p, Advocate.pair, moves_plan]
  have hseed : shiftSeed ((moves (p .pos)).row t) ((moves (p .neg)).row t) =
      shiftSeed (ω.2.2.2 t) ((moves q).row t) := by
    rw [← hrow]
    cases i
    · simp only [p, Advocate.pair, moves_plan]
    · simp only [p, Advocate.pair, moves_plan]
      exact shiftSeed_comm _ _
  rw [compare_transcript] at h
  change ¬Findings.Wins z i (P.sketch.predict (shiftSeed ((moves (p .pos)).row t)
    ((moves (p .neg)).row t)) fun a => (ofAllFields ((moves (p a)).raw t
      ((moves (p a.opp)).row t))).2 (P.sketch.selectLevel fun a =>
        (ofAllFields ((moves (p a)).raw t ((moves (p a.opp)).row t))).1)) at h
  rw [hseed] at h
  simp only [hreply] at h
  exact h

/-- **Theorem 6.4** for given parameters, equation (6.3). The honest policy secures `g(z)` with
error at most `η + 4δ + 9/(eαT)`, where `α = 1/(2q)` and `T = 3M`. -/
theorem securesWith_policy [NeZero N] {η : ℝ} (hη : 0 ≤ η) (hδ₀ : 0 ≤ P.δ) (hδ : P.δ < 1 / 4)
    (hS : ∀ x x' : Word N, x ≠ x' →
      1 - η ≤ Pr (uniform (Word P.m)) {v | P.sketch.Recovers v x x'})
    (z : Word N) (i : Advocate) :
    ((P.debate M).protocol P.judge.toRandom).SecuresWith z i (g z)
      (η + 4 * P.δ + 9 / (Real.exp 1 * (1 / (2 * P.q)) * (3 * M : ℕ))) (P.policy M z i) := by
  refine (Debate.securesWith_iff _ _).mpr fun q => ?_
  rw [policy, Pr_map]
  let τ (ω : P.format.HonestDraw M) : (P.debate M).Transcript :=
    Debate.transcript (Advocate.pair i (P.plan i (P.format.honest z ω)) q)
  have hself (ω) : moves (Advocate.pair (P := (P.debate M).Plan) i
      (P.plan i (P.format.honest z ω)) q i) = P.format.honest z ω := by
    rw [Advocate.pair_self, moves_plan]
  have hopp (ω) : moves (Advocate.pair (P := (P.debate M).Plan) i
      (P.plan i (P.format.honest z ω)) q i.opp) = moves q := by rw [Advocate.pair_opp]
  have hexch (ω t) : P.exchange (τ ω) i t = (P.format.honest z ω).exchange (moves q) t := by
    rw [exchange_transcript, hself, hopp]
  have hexch' (ω t) : P.exchange (τ ω) i.opp t = (moves q).exchange (P.format.honest z ω) t := by
    rw [exchange_transcript, hopp, Advocate.opp_opp, hself]
  have hheader (ω) : (fun j => τ ω (.header j)) =
      Advocate.pair i (P.format.honest z ω).header (moves q).header := by
    funext j
    refine (transcript_header _ j).trans ?_
    cases i <;> cases j <;> simp only [Advocate.pair, moves_plan] <;> rfl
  refine le_trans (Pr_mono _ fun ω hω => ?_) (P.format.Pr_rule_ne_le z i (moves q)
    (β := η + 4 * P.δ) (by positivity) (fun ω => P.exchange (τ ω)) (fun ω => P.compare (τ ω))
    (fun ω t => ⟨by rw [hexch]; rfl, by rw [hexch']; rfl⟩) (fun ω h => hexch ω _)
    (fun ω h => hexch' ω _) (fun t => Fails z i ((moves q).row t) ((moves q).raw t))
    (fun _ ω t hne _ hw => ?_) fun hb t ht => Pr_fails_le hδ hS hb ht)
  · have h : P.judge.verdict z (τ ω) ≠ g z := hω
    rw [Judge.verdict] at h
    change (P.findings (τ ω)).rule (z (P.findings (τ ω)).address) ≠ g z at h
    rw [findings, hheader] at h
    exact h
  · exact compare_honest z i ω q hne hw

end TwoStage

end TrulyConcurrentDebate
