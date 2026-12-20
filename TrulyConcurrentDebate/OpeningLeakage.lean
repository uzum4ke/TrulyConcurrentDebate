module

public import TrulyConcurrentDebate.Rejection
public import TrulyConcurrentDebate.LayerRelation
public import TrulyConcurrentDebate.Judge
public import TrulyConcurrentDebate.Substitution
public import TrulyConcurrentDebate.ExactPublic
public import TrulyConcurrentDebate.Audit
public import TrulyConcurrentDebate.PublicBound

/-!
# Openings and communication at height two

Proposition 8.6. In a debate of height at most two the reports of each owner are grouped by rank,
into a first tuple in `A_i` and a second tuple in `C_i`. The *opening law* `p_{i,z}` is the law of
`i`'s first tuple under a witnessing policy for the record `z`, and
`L_i = ∑_a max_z p_{i,z}(a)`.

* The second-rank queries are determined by the openings (`transcript_pair`).
* `L_i ≥ 1`, with equality exactly for a constant opening law (`one_le_leakage`,
  `leakage_eq_one_iff`).
* `toOneWay` is the one-way protocol of the proof. The sender sends its opening and its replies
  for `K = ⌈L⌉` public proposals of the receiver's opening, and the receiver keeps a proposal by
  rejection sampling (`Rejection`). It finds a differing coordinate with probability at least
  `(1 − e^{-1})(1 − 2ε)` (`toOneWay_success`) and sends at most `1 + log|A_i| + K log|C_i|`
  bits (`bits_toOneWay`).
* Lemma 8.5 then gives the bounds on adjacent layers (`opening_tradeoff_layers`), and the three
  tasks place such layers in their records (`Task.opening_tradeoff`).
-/

@[expose] public section

open Real (logb)

namespace TrulyConcurrentDebate

namespace LabelledOrder

variable {O : LabelledOrder}

theorem not_lt_of_rank_eq_one {e : O} (he : O.rank e = 1) (d : O) : ¬d < e := fun h => by
  have := rank_strictMono h
  have := rank_pos d
  omega

theorem rank_eq_one_of_lt {d e : O} (h : d < e) (he : O.rank e = 2) : O.rank d = 1 := by
  have := rank_strictMono h
  have := rank_pos d
  omega

theorem rank_eq_one_or_two (hO : O.height ≤ 2) (e : O) : O.rank e = 1 ∨ O.rank e = 2 := by
  have := rank_le_height e
  have := rank_pos e
  omega

end LabelledOrder

theorem Advocate.eq_opp_of_ne {i j : Advocate} (h : j ≠ i) : j = i.opp := by
  cases i <;> cases j <;> simp_all

namespace Debate

variable {O : LabelledOrder} (D : Debate O)

/-! ### The two tuples of each owner -/

/-- The tuple alphabet `A_i`: the reports of owner `i` at rank one, "including isolated reports in
rank one". With no such reports it has one element, the empty tuple. -/
abbrev FirstTuple (i : Advocate) := ∀ e : {e : O // O.owner e = i ∧ O.rank e = 1}, D.Report e.val

/-- The tuple alphabet `C_i`: the reports of owner `i` at rank two. -/
abbrev SecondTuple (i : Advocate) :=
  ∀ e : {e : O // O.owner e = i ∧ O.rank e = 2}, D.Report e.val

/-- All reports at rank one. -/
abbrev FirstLayer := ∀ e : {e : O // O.rank e = 1}, D.Report e.val

/-- All reports at rank two. -/
abbrev SecondLayer := ∀ e : {e : O // O.rank e = 2}, D.Report e.val

noncomputable instance (i : Advocate) : Fintype (D.FirstTuple i) := Fintype.ofFinite _

noncomputable instance (i : Advocate) : Fintype (D.SecondTuple i) := Fintype.ofFinite _

/-- The constant query at an event of rank one. -/
def openingQuery (e : O) (he : O.rank e = 1) : D.Query e :=
  D.query e fun d => absurd d.property (LabelledOrder.not_lt_of_rank_eq_one he d)

/-- The *opening* of a plan: "`i`'s entire first tuple". -/
def opening {i : Advocate} (p : D.Plan i) : D.FirstTuple i :=
  fun e => p ⟨e.val, e.property.1⟩ (D.openingQuery e.val e.property.2)

/-- The query at an event of rank two. Its past lies in rank one, so "every rank-two query is
determined by the openings". -/
def secondQuery (F : D.FirstLayer) (e : O) (he : O.rank e = 2) : D.Query e :=
  D.query e fun d => F ⟨d.val, LabelledOrder.rank_eq_one_of_lt d.property he⟩

/-- The tuple of replies of a plan at rank two, given all reports at rank one. -/
def replies {i : Advocate} (p : D.Plan i) (F : D.FirstLayer) : D.SecondTuple i :=
  fun e => p ⟨e.val, e.property.1⟩ (D.secondQuery F e.val e.property.2)

/-- The reports at rank one, from the first tuples of `i` and of its opponent. -/
def join (i : Advocate) (a : D.FirstTuple i) (b : D.FirstTuple i.opp) : D.FirstLayer := fun e =>
  if h : O.owner e.val = i then a ⟨e.val, h, e.property⟩
  else b ⟨e.val, Advocate.eq_opp_of_ne h, e.property⟩

/-- The reports at rank two, from the second tuples of `i` and of its opponent. -/
def join₂ (i : Advocate) (c : D.SecondTuple i) (c' : D.SecondTuple i.opp) : D.SecondLayer :=
  fun e => if h : O.owner e.val = i then c ⟨e.val, h, e.property⟩
    else c' ⟨e.val, Advocate.eq_opp_of_ne h, e.property⟩

/-- A transcript from its two stages. Events of other ranks do not occur at height two. -/
noncomputable def fill (F : D.FirstLayer) (S : D.SecondLayer) : D.Transcript := fun e =>
  if h₁ : O.rank e = 1 then F ⟨e, h₁⟩ else if h₂ : O.rank e = 2 then S ⟨e, h₂⟩
  else Classical.arbitrary _

theorem fill_of_rank_one {F : D.FirstLayer} {S : D.SecondLayer} {e : O} (h : O.rank e = 1) :
    D.fill F S e = F ⟨e, h⟩ := by
  simp [fill, h]

theorem fill_of_rank_two {F : D.FirstLayer} {S : D.SecondLayer} {e : O} (h : O.rank e = 2) :
    D.fill F S e = S ⟨e, h⟩ := by
  simp [fill, h]

/-- The transcript computed by the receiver of the proof of Proposition 8.6, from the sender's
opening `a`, the receiver's opening `b`, the sender's replies `c` and the receiver's plan `q`. -/
noncomputable def assemble (i : Advocate) (a : D.FirstTuple i) (b : D.FirstTuple i.opp)
    (c : D.SecondTuple i) (q : D.Plan i.opp) : D.Transcript :=
  D.fill (D.join i a b) (D.join₂ i c (D.replies q (D.join i a b)))

theorem plan_apply (p : ∀ j, D.Plan j) {e : O} {j : Advocate} (h : O.owner e = j)
    (x : D.Query e) : p j ⟨e, h⟩ x = D.reply p e x := by
  subst h
  rfl

theorem join_eq (i : Advocate) (p : ∀ j, D.Plan j) :
    D.join i (D.opening (p i)) (D.opening (p i.opp)) =
      fun e : {e : O // O.rank e = 1} => D.reply p e.val (D.openingQuery e.val e.property) := by
  funext e
  unfold join opening
  split_ifs with h
  · exact D.plan_apply p h _
  · exact D.plan_apply p _ _

theorem join₂_eq (i : Advocate) (p : ∀ j, D.Plan j) (F : D.FirstLayer) :
    D.join₂ i (D.replies (p i) F) (D.replies (p i.opp) F) =
      fun e : {e : O // O.rank e = 2} => D.reply p e.val (D.secondQuery F e.val e.property) := by
  funext e
  unfold join₂ replies
  split_ifs with h
  · exact D.plan_apply p h _
  · exact D.plan_apply p _ _

/-- At height two the transcript is assembled from the openings and the replies to them. -/
theorem transcript_eq_fill (hO : O.height ≤ 2) (p : ∀ j, D.Plan j) :
    D.transcript p = D.fill
      (fun e : {e : O // O.rank e = 1} => D.reply p e.val (D.openingQuery e.val e.property))
      (fun e : {e : O // O.rank e = 2} => D.reply p e.val (D.secondQuery
        (fun e : {e : O // O.rank e = 1} => D.reply p e.val (D.openingQuery e.val e.property))
          e.val e.property)) := by
  symm
  apply IsPlay.eq_transcript
  intro e
  rcases LabelledOrder.rank_eq_one_or_two hO e with h | h
  · rw [D.fill_of_rank_one h]
    exact congrArg _ (query_opening
      (isMin_iff_forall_not_lt.mpr (LabelledOrder.not_lt_of_rank_eq_one h)) _ _)
  · rw [D.fill_of_rank_two h]
    dsimp only [secondQuery]
    refine congrArg (D.reply p e) (congrArg (D.query e) (funext fun d => ?_))
    exact (D.fill_of_rank_one (F := fun e : {e : O // O.rank e = 1} =>
      D.reply p e.val (D.openingQuery e.val e.property))
        (LabelledOrder.rank_eq_one_of_lt d.property h)).symm

/-- "This is possible because every rank-two query is determined by the openings." The play of
`s` against `q` is what the receiver assembles from `s`'s opening, its own opening, `s`'s replies
to the two openings and its own plan. -/
theorem transcript_pair (hO : O.height ≤ 2) (i : Advocate) (s : D.Plan i) (q : D.Plan i.opp) :
    D.transcript (Advocate.pair i s q) = D.assemble i (D.opening s) (D.opening q)
      (D.replies s (D.join i (D.opening s) (D.opening q))) q := by
  have h₁ := D.join_eq i (Advocate.pair i s q)
  rw [Advocate.pair_self, Advocate.pair_opp] at h₁
  have h₂ := D.join₂_eq i (Advocate.pair i s q) (D.join i (D.opening s) (D.opening q))
  rw [Advocate.pair_self, Advocate.pair_opp] at h₂
  rw [assemble, h₂, h₁, D.transcript_eq_fill hO]

/-- "Every tuple of reports is attainable by constant local functions, so
`|A_i||C_i| ≤ 2^{B+1} − 1`." -/
theorem card_mul_card_le (E : Encoding D.Transcript) (i : Advocate) :
    Nat.card (D.FirstTuple i) * Nat.card (D.SecondTuple i) ≤ 2 ^ (E.cost + 1) - 1 := by
  classical
  let b₀ : D.FirstTuple i.opp := fun _ => Classical.arbitrary _
  let c₀ : D.SecondTuple i.opp := fun _ => Classical.arbitrary _
  let f : D.FirstTuple i × D.SecondTuple i → D.Transcript :=
    fun ac => D.fill (D.join i ac.1 b₀) (D.join₂ i ac.2 c₀)
  have hf : Function.Injective f := by
    rintro ⟨a, c⟩ ⟨a', c'⟩ h
    refine Prod.ext (funext fun e => ?_) (funext fun e => ?_)
    · have := congrFun h e.val
      simpa [f, D.fill_of_rank_one e.property.2, join, e.property.1] using this
    · have := congrFun h e.val
      simpa [f, D.fill_of_rank_two e.property.2, join₂, e.property.1] using this
  rw [← Nat.card_prod]
  exact (Nat.card_le_card_of_injective f hf).trans E.card_le

/-! ### The opening law and its leakage -/

/-- The *opening law* `p_{i,z}`, the law of `i`'s first tuple under the mixed policy `μ`. -/
noncomputable def openingLaw {i : Advocate} (μ : D.MixedPolicy i) : PMF (D.FirstTuple i) :=
  μ.map D.opening

variable {Z : Type}

/-- `max_z p_{i,z}(a)` for a family of policies indexed by the records `z`. -/
noncomputable def maxOpening {i : Advocate} (w : Z → D.MixedPolicy i) (a : D.FirstTuple i) : ℝ :=
  ⨆ z, (D.openingLaw (w z) a).toReal

/-- `L_i = ∑_{a ∈ A_i} max_{z ∈ 𝒵_i} p_{i,z}(a)`. -/
noncomputable def leakage {i : Advocate} (w : Z → D.MixedPolicy i) : ℝ :=
  ∑ a, D.maxOpening w a

theorem le_maxOpening [Finite Z] {i : Advocate} (w : Z → D.MixedPolicy i) (z : Z)
    (a : D.FirstTuple i) : (D.openingLaw (w z) a).toReal ≤ D.maxOpening w a :=
  le_ciSup (f := fun z => (D.openingLaw (w z) a).toReal) (Set.finite_range _).bddAbove z

theorem maxOpening_nonneg [Finite Z] [Nonempty Z] {i : Advocate} (w : Z → D.MixedPolicy i)
    (a : D.FirstTuple i) : 0 ≤ D.maxOpening w a :=
  ENNReal.toReal_nonneg.trans (D.le_maxOpening w (Classical.arbitrary Z) a)

/-- "Then `L_i ≥ 1`." "Each maximum dominates the mass at any one record." -/
theorem one_le_leakage [Finite Z] [Nonempty Z] {i : Advocate} (w : Z → D.MixedPolicy i) :
    1 ≤ D.leakage w := by
  obtain ⟨z⟩ := ‹Nonempty Z›
  rw [← sum_toReal (D.openingLaw (w z))]
  exact Finset.sum_le_sum fun a _ => D.le_maxOpening w z a

/-- "`L_i ≥ 1`, with equality exactly for a constant opening law on `𝒵_i`", since each maximum
dominates the mass at any one record, "with equality throughout if their sums agree". -/
theorem leakage_eq_one_iff [Finite Z] [Nonempty Z] {i : Advocate} (w : Z → D.MixedPolicy i) :
    D.leakage w = 1 ↔ ∀ z z', D.openingLaw (w z) = D.openingLaw (w z') := by
  constructor
  · intro h
    have key (z : Z) (a : D.FirstTuple i) :
        (D.openingLaw (w z) a).toReal = D.maxOpening w a := by
      have hsum : ∑ a, (D.maxOpening w a - (D.openingLaw (w z) a).toReal) = 0 := by
        rw [Finset.sum_sub_distrib, sum_toReal, ← leakage, h, sub_self]
      exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        sub_nonneg.mpr (D.le_maxOpening w z a)).mp hsum a (Finset.mem_univ _))).symm
    intro z z'
    refine PMF.ext fun a => ?_
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), key z a,
      key z' a]
  · intro h
    obtain ⟨z⟩ := ‹Nonempty Z›
    have hmax (a : D.FirstTuple i) : D.maxOpening w a = (D.openingLaw (w z) a).toReal :=
      le_antisymm (ciSup_le fun z' => by rw [h z' z]) (D.le_maxOpening w z a)
    simp only [leakage, hmax, sum_toReal]

theorem leakage_pos [Finite Z] [Nonempty Z] {i : Advocate} (w : Z → D.MixedPolicy i) :
    0 < D.leakage w :=
  one_pos.trans_le (D.one_le_leakage w)

/-- The leakage only depends on the set of opening laws. -/
theorem leakage_comp {Z' : Type} {i : Advocate} (w : Z → D.MixedPolicy i) {f : Z' → Z}
    (hf : Function.Surjective f) : D.leakage (w ∘ f) = D.leakage w := by
  unfold leakage maxOpening
  exact Finset.sum_congr rfl fun a _ => hf.iSup_comp fun z => (D.openingLaw (w z) a).toReal

/-- The law `m / L` of the proposals. -/
noncomputable def proposalLaw [Finite Z] [Nonempty Z] {i : Advocate} (w : Z → D.MixedPolicy i) :
    PMF (D.FirstTuple i) :=
  PMF.ofFintype (fun a => ENNReal.ofReal (D.maxOpening w a / D.leakage w)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ =>
      div_nonneg (D.maxOpening_nonneg w a) (D.leakage_pos w).le, ← Finset.sum_div, ← leakage,
      div_self (D.leakage_pos w).ne', ENNReal.ofReal_one])

theorem toReal_proposalLaw [Finite Z] [Nonempty Z] {i : Advocate} (w : Z → D.MixedPolicy i)
    (a : D.FirstTuple i) : (D.proposalLaw w a).toReal * D.leakage w = D.maxOpening w a := by
  rw [proposalLaw, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (div_nonneg (D.maxOpening_nonneg w a) (D.leakage_pos w).le),
    div_mul_cancel₀ _ (D.leakage_pos w).ne']


/-- "With probability at least `1 − 2ε` the two verdicts differ, so the judge's address is a
differing coordinate." Here `+` holds a positive record and `−` a negative one. -/
theorem disagree_pos {N : ℕ} (J : Judge D.Transcript N) {x y : Word N} {ε : ℝ}
    {μ : D.MixedPolicy .pos} {ν : D.MixedPolicy .neg}
    (hμ : (D.protocol J.toRandom).SecuresWith x .pos true ε μ)
    (hν : (D.protocol J.toRandom).SecuresWith y .neg false ε ν) :
    1 - 2 * ε ≤ expect μ fun s => expect ν fun q =>
      if x (J.address (D.transcript (Advocate.pair .pos s q))) ≠
        y (J.address (D.transcript (Advocate.pair .pos s q))) then 1 else 0 := by
  classical
  have h₁ : (expect μ fun s => expect ν fun q =>
      Pr ((D.protocol J.toRandom).verdict x (Advocate.pair .pos s q)) {v | v ≠ true}) ≤ ε :=
    (Protocol.Pr_outcome (P := D.protocol J.toRandom) x .pos μ ν _).symm.trans_le (hμ ν)
  have h₂ : (expect μ fun s => expect ν fun q =>
      Pr ((D.protocol J.toRandom).verdict y (Advocate.pair .pos s q)) {v | v ≠ false}) ≤ ε :=
    ((Protocol.Pr_outcome (P := D.protocol J.toRandom) y .pos μ ν _).symm.trans
      (congrArg (Pr · {v | v ≠ false})
        (Protocol.outcome_neg (P := D.protocol J.toRandom) y μ ν).symm)).trans_le (hν μ)
  have aux (r : Bool → Bool) (a b : Bool) :
      1 - (Pr (PMF.pure (r a)) {v | v ≠ true} + Pr (PMF.pure (r b)) {v | v ≠ false}) ≤
        if a ≠ b then 1 else 0 := by
    cases a <;> cases b <;> cases h₁ : r true <;> cases h₂ : r false <;> simp [*]
  have key (s : D.Plan .pos) (q : D.Plan .neg) :
      1 - (Pr ((D.protocol J.toRandom).verdict x (Advocate.pair .pos s q)) {v | v ≠ true} +
        Pr ((D.protocol J.toRandom).verdict y (Advocate.pair .pos s q)) {v | v ≠ false}) ≤
          if x (J.address (D.transcript (Advocate.pair .pos s q))) ≠
            y (J.address (D.transcript (Advocate.pair .pos s q))) then 1 else 0 := by
    change 1 - (Pr (J.toRandom.verdict x (D.transcript _)) _ +
      Pr (J.toRandom.verdict y (D.transcript _)) _) ≤ _
    rw [Judge.verdict_toRandom, Judge.verdict_toRandom]
    exact aux _ _ _
  calc 1 - 2 * ε ≤ 1 - ((expect μ fun s => expect ν fun q =>
          Pr ((D.protocol J.toRandom).verdict x (Advocate.pair .pos s q)) {v | v ≠ true}) +
        expect μ fun s => expect ν fun q =>
          Pr ((D.protocol J.toRandom).verdict y (Advocate.pair .pos s q)) {v | v ≠ false}) := by
        linarith
    _ = expect μ fun s => expect ν fun q =>
        1 - (Pr ((D.protocol J.toRandom).verdict x (Advocate.pair .pos s q)) {v | v ≠ true} +
          Pr ((D.protocol J.toRandom).verdict y (Advocate.pair .pos s q)) {v | v ≠ false}) := by
      simp only [expect_const_sub, expect_add]
    _ ≤ _ := expect_mono _ fun s => expect_mono _ fun q => key s q

/-- The same for either sender: `i` holds a record on which it secures its answer, and its
opponent one on which it secures the other answer. -/
theorem disagree {N : ℕ} (J : Judge D.Transcript N) {i : Advocate} {x y : Word N} {ε : ℝ}
    {μ : D.MixedPolicy i} {ν : D.MixedPolicy i.opp}
    (hμ : (D.protocol J.toRandom).SecuresWith x i i.answer ε μ)
    (hν : (D.protocol J.toRandom).SecuresWith y i.opp i.opp.answer ε ν) :
    1 - 2 * ε ≤ expect μ fun s => expect ν fun q =>
      if x (J.address (D.transcript (Advocate.pair i s q))) ≠
        y (J.address (D.transcript (Advocate.pair i s q))) then 1 else 0 := by
  cases i with
  | pos => exact D.disagree_pos J hμ hν
  | neg =>
    refine (D.disagree_pos J hν hμ).trans_eq ?_
    rw [expect_comm]
    simp only [Advocate.pair_neg, ne_comm]

theorem clog_le_one_add_logb (M : ℕ) : (Nat.clog 2 M : ℝ) ≤ 1 + logb 2 M := by
  rcases Nat.lt_or_ge 1 M with hM | hM
  · have h := Nat.pow_pred_clog_lt_self 2 hM
    have hpos := Nat.clog_pos one_lt_two hM
    have := le_logb_of_two_pow_le h.le
    have hc : ((Nat.clog 2 M).pred : ℝ) = Nat.clog 2 M - 1 := by
      rw [Nat.pred_eq_sub_one, Nat.cast_sub hpos, Nat.cast_one]
    linarith
  · rw [Nat.clog_of_right_le_one hM]
    interval_cases M <;> simp

/-! ### The one-way protocol of the proof -/

/-- The number of proposals `K = ⌈L⌉`. -/
noncomputable def numProposals {i : Advocate} (w : Z → D.MixedPolicy i) : ℕ := ⌈D.leakage w⌉₊

section OneWay

variable {N n : ℕ} [NeZero n] (J : Judge D.Transcript N) (i : Advocate) {X Y : Type} [Finite Y]
  [Nonempty Y] (wx : X → D.MixedPolicy i) (wy : Y → D.MixedPolicy i.opp) (dec : Fin N → Fin n)

/-- The protocol in the proof of Proposition 8.6, from the sender's record in `𝒵_i` to the
receiver's in `𝒵_ī`.

1. "Using public coins draw `K` independent proposals `b_j` from `m/L`. The sender independently
   draws one pure plan from its witnessing mixture for `x`. Send its opening `a` once and its tuple
   of replies for each proposed pair `(a, b_j)`."
2. "The receiver accepts each proposal independently, given the proposals, with probability
   `p_y(b_j)/m(b_j)`, using the first one accepted." It "draws its own plan from the witnessing
   mixture for `y` conditional on that opening and computes its replies".
3. It outputs the judge's address on the resulting transcript, read through `dec`. If no
   proposal is accepted it outputs a fixed coordinate. -/
noncomputable def toOneWay : OneWay X Y n where
  Coins := Fin (D.numProposals wy) → D.FirstTuple i.opp
  law := Rejection.iid (D.proposalLaw wy) _
  Msg := D.FirstTuple i × (Fin (D.numProposals wy) → D.SecondTuple i)
  send v x := (wx x).map fun s => (D.opening s, fun j => D.replies s (D.join i (D.opening s) (v j)))
  out v msg y := (Rejection.select (Rejection.accept (wy y) D.opening (D.maxOpening wy))
      (Rejection.accept_nonneg (D.le_maxOpening wy y)) (Rejection.accept_le_one
        (D.le_maxOpening wy y)) _ fun j => (v j, msg.2 j)).bind fun r =>
    match r with
    | none => PMF.pure 0
    | some bc => (Rejection.cond (wy y) D.opening bc.1).map fun q =>
        dec (J.address (D.assemble i msg.1 bc.1 bc.2 q))

/-- "A single index for the resulting list costs at most `1 + log|A_i| + K log|C_i|` bits." -/
theorem bits_toOneWay : ((D.toOneWay J i wx wy dec).bits : ℝ) ≤
    1 + logb 2 (Nat.card (D.FirstTuple i)) +
      D.numProposals wy * logb 2 (Nat.card (D.SecondTuple i)) := by
  have hA : (Nat.card (D.FirstTuple i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hC : (Nat.card (D.SecondTuple i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hcard : Fintype.card (D.toOneWay J i wx wy dec).Msg =
      Nat.card (D.FirstTuple i) * Nat.card (D.SecondTuple i) ^ D.numProposals wy := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (D.FirstTuple i × (Fin (D.numProposals wy) → D.SecondTuple i)) = _
    rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin]
  refine (clog_le_one_add_logb _).trans_eq ?_
  rw [hcard, Nat.cast_mul, Nat.cast_pow, Real.logb_mul hA (pow_ne_zero _ hC),
    Real.logb_pow]
  ring

/-- Steps 1 to 3 of the proof of Proposition 8.6. If the sender's policy secures its answer on
`zx` and the receiver's secures the other answer on `zy`, the receiver outputs a coordinate in `S`
with probability at least `(1 − e^{-1})(1 − 2ε)`, where `S` contains `dec j` whenever `zx` and `zy`
differ at `j`. -/
theorem toOneWay_success (hO : O.height ≤ 2) {ε : ℝ} (x : X) (y : Y) {zx zy : Word N}
    (hx : (D.protocol J.toRandom).SecuresWith zx i i.answer ε (wx x))
    (hy : (D.protocol J.toRandom).SecuresWith zy i.opp i.opp.answer ε (wy y)) {S : Set (Fin n)}
    (hS : ∀ j, zx j ≠ zy j → dec j ∈ S) :
    (1 - Real.exp (-1)) * (1 - 2 * ε) ≤ Pr ((D.toOneWay J i wx wy dec).output x y) S := by
  classical
  set K := D.numProposals wy
  have he : 0 ≤ 1 - Real.exp (-1) := by
    have := Real.exp_le_exp.mpr (show (-1 : ℝ) ≤ 0 by norm_num)
    rw [Real.exp_zero] at this
    linarith
  have hL1 := D.one_le_leakage wy
  have hK : D.leakage wy ≤ K := Nat.le_ceil _
  have hstep (s : D.Plan i) : (1 - Real.exp (-1)) * (expect (wy y) fun q =>
      if zx (J.address (D.transcript (Advocate.pair i s q))) ≠
        zy (J.address (D.transcript (Advocate.pair i s q))) then 1 else 0) ≤
      expect (Rejection.iid (D.proposalLaw wy) K) fun v =>
        Pr ((D.toOneWay J i wx wy dec).out v
          (D.opening s, fun j => D.replies s (D.join i (D.opening s) (v j))) y) S := by
    let R : D.FirstTuple i.opp → D.SecondTuple i := fun b => D.replies s (D.join i (D.opening s) b)
    let k : Option (D.FirstTuple i.opp × D.SecondTuple i) → PMF (Fin n) := fun r =>
      match r with
      | none => PMF.pure 0
      | some bc => (Rejection.cond (wy y) D.opening bc.1).map fun q =>
          dec (J.address (D.assemble i (D.opening s) bc.1 bc.2 q))
    let G : D.Plan i.opp → ℝ := fun q =>
      if dec (J.address (D.transcript (Advocate.pair i s q))) ∈ S then 1 else 0
    have hout (v : Fin K → D.FirstTuple i.opp) :
        Pr ((D.toOneWay J i wx wy dec).out v
          (D.opening s, fun j => D.replies s (D.join i (D.opening s) (v j))) y) S =
        expect (Rejection.select (Rejection.accept (wy y) D.opening (D.maxOpening wy))
          (Rejection.accept_nonneg (D.le_maxOpening wy y))
          (Rejection.accept_le_one (D.le_maxOpening wy y)) K fun j => (v j, R (v j)))
            fun r => Pr (k r) S := by
      rw [← Pr_bind]
      rfl
    have hg (b : D.FirstTuple i.opp) (hb : (wy y).map D.opening b ≠ 0) :
        Pr (k (some (b, R b))) S = expect (Rejection.cond (wy y) D.opening b) G := by
      simp only [k]
      rw [Pr_map, Pr_eq_expect]
      refine Rejection.expect_congr_support _ fun q hq => ?_
      obtain rfl := Rejection.eq_of_mem_support_cond hb hq
      simp only [Set.mem_preimage, G, R, D.transcript_pair hO]
    simp only [hout]
    rw [Rejection.rejection (wy y) D.opening (D.le_maxOpening wy y) rfl (D.proposalLaw wy)
      (D.toReal_proposalLaw wy) R (fun r => Pr (k r) S) G hg K]
    have hind : (expect (wy y) fun q =>
        if zx (J.address (D.transcript (Advocate.pair i s q))) ≠
          zy (J.address (D.transcript (Advocate.pair i s q))) then 1 else 0) ≤
          expect (wy y) G := by
      refine expect_mono _ fun q => ?_
      simp only [G]
      split_ifs with h₁ h₂ <;> first | exact absurd (hS _ h₁) h₂ | norm_num
    have hG0 : 0 ≤ expect (wy y) G :=
      expect_nonneg _ fun q => by simp only [G]; split_ifs <;> norm_num
    have hq0 : 0 ≤ 1 - 1 / D.leakage wy := by
      rw [sub_nonneg, div_le_one (by linarith)]
      exact hL1
    have hrest : 0 ≤ (1 - 1 / D.leakage wy) ^ K * Pr (k none) S :=
      mul_nonneg (pow_nonneg hq0 _) (Pr_nonneg _ _)
    have hexp := Rejection.one_sub_exp_le hL1 hK
    calc (1 - Real.exp (-1)) * _ ≤ (1 - Real.exp (-1)) * expect (wy y) G :=
          mul_le_mul_of_nonneg_left hind he
      _ ≤ (1 - (1 - 1 / D.leakage wy) ^ K) * expect (wy y) G :=
          mul_le_mul_of_nonneg_right hexp hG0
      _ ≤ _ := le_add_of_nonneg_right hrest
  have hPr : Pr ((D.toOneWay J i wx wy dec).output x y) S =
      expect (wx x) fun s => expect (Rejection.iid (D.proposalLaw wy) K) fun v =>
        Pr ((D.toOneWay J i wx wy dec).out v
          (D.opening s, fun j => D.replies s (D.join i (D.opening s) (v j))) y) S := by
    rw [OneWay.output, Pr_bind]
    simp only [Pr_bind]
    change (expect (Rejection.iid (D.proposalLaw wy) K) fun v =>
      expect ((wx x).map fun s =>
        (D.opening s, fun j => D.replies s (D.join i (D.opening s) (v j)))) fun m =>
          Pr ((D.toOneWay J i wx wy dec).out v m y) S) = _
    simp only [expect_map]
    rw [expect_comm]
  rw [hPr]
  calc (1 - Real.exp (-1)) * (1 - 2 * ε) ≤ (1 - Real.exp (-1)) * (expect (wx x) fun s =>
        expect (wy y) fun q => if zx (J.address (D.transcript (Advocate.pair i s q))) ≠
          zy (J.address (D.transcript (Advocate.pair i s q))) then 1 else 0) :=
        mul_le_mul_of_nonneg_left (D.disagree J hx hy) he
    _ = expect (wx x) fun s => (1 - Real.exp (-1)) * expect (wy y) fun q =>
          if zx (J.address (D.transcript (Advocate.pair i s q))) ≠
            zy (J.address (D.transcript (Advocate.pair i s q))) then 1 else 0 :=
        (expect_const_mul _ _ _).symm
    _ ≤ _ := expect_mono _ hstep

end OneWay

end Debate


/-! ### Two adjacent layers -/

theorem exists_weight_eq {n t : ℕ} (ht : t ≤ n) : ∃ x : Word n, weight x = t := by
  refine ⟨fun j => decide (j.val < t), ?_⟩
  unfold weight
  rw [Fin.sum_univ_eq_sum_range (fun j => (decide (j < t)).toNat) n]
  have : (Finset.range n).filter (· < t) = Finset.range t := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  calc ∑ j ∈ Finset.range n, (decide (j < t)).toNat
        = ∑ j ∈ Finset.range n, if j < t then 1 else 0 :=
          Finset.sum_congr rfl fun j _ => by by_cases h : j < t <;> simp [h]
    _ = ((Finset.range n).filter (· < t)).card := (Finset.card_filter _ _).symm
    _ = t := by rw [this, Finset.card_range]

theorem Substitution.ne_of_apply_ne {n N : ℕ} [NeZero n] (σ : Substitution n N) {x y : Word n}
    {j : Fin N} (h : σ.apply x j ≠ σ.apply y j) :
    x (σ.inspection (j, id)).1 ≠ y (σ.inspection (j, id)).1 := fun hxy => h <|
  calc σ.apply x j = (σ.inspection (j, id)).2 (x (σ.inspection (j, id)).1) :=
        (σ.inspection_eval (j, id) x).symm
    _ = (σ.inspection (j, id)).2 (y (σ.inspection (j, id)).1) := by rw [hxy]
    _ = σ.apply y j := σ.inspection_eval (j, id) y

/-- The records of Proposition 8.6 on two adjacent layers `t` and `t − 1` of `{0,1}^n`, placed in
records of length `N` by a substitution. The positive records are the images of the upper
layer. -/
def layerRecords {n N : ℕ} (σ : Substitution n N) (t : ℕ) : Advocate → Set (Word N)
  | .pos => σ.apply '' {x | weight x = t}
  | .neg => σ.apply '' {x | weight x = t - 1}

/-- The record of a word in a layer. -/
def toRecord {n N : ℕ} (σ : Substitution n N) {t : ℕ} (i : Advocate) {s : ℕ}
    (hs : s = if i = .pos then t else t - 1) (x : Layer n s) : layerRecords σ t i :=
  ⟨σ.apply x.val, by
    cases i <;> simp only [layerRecords] <;>
      exact ⟨x.val, (by simpa using x.property.trans hs), rfl⟩⟩

theorem toRecord_surjective {n N : ℕ} (σ : Substitution n N) {t : ℕ} (i : Advocate) {s : ℕ}
    (hs : s = if i = .pos then t else t - 1) : Function.Surjective (toRecord σ i hs) := by
  rintro ⟨z, hz⟩
  have : ∃ x : Word n, weight x = s ∧ σ.apply x = z := by
    cases i <;> simp only [layerRecords] at hz <;> obtain ⟨x, hx, rfl⟩ := hz <;>
      exact ⟨x, by simpa [hs] using hx, rfl⟩
  obtain ⟨x, hx, rfl⟩ := this
  exact ⟨⟨x, hx⟩, rfl⟩

theorem nonempty_layerRecords {n N : ℕ} (σ : Substitution n N) {t : ℕ} (ht : t ≤ n)
    (i : Advocate) : Nonempty (layerRecords σ t i) := by
  have hs : (if i = .pos then t else t - 1) ≤ n := by split_ifs <;> omega
  obtain ⟨x, hx⟩ := exists_weight_eq hs
  exact ⟨toRecord σ i rfl ⟨x, hx⟩⟩

namespace Debate

variable {O : LabelledOrder} (D : Debate O)

/-- "Since `K ≤ 2L`, the second bound follows" from the first and `|A_i||C_i| ≤ 2^{B+1} − 1`. -/
theorem second_bound (E : Encoding D.Transcript) (i : Advocate) {L c X : ℝ} (hL : 1 ≤ L)
    (h : c * X ≤ logb 2 (Nat.card (D.FirstTuple i)) +
      ⌈L⌉₊ * logb 2 (Nat.card (D.SecondTuple i)) + 1) :
    c / 3 * X ≤ (E.cost + 1) * L := by
  set a := logb 2 (Nat.card (D.FirstTuple i))
  set γ := logb 2 (Nat.card (D.SecondTuple i))
  have hA : (1 : ℝ) ≤ Nat.card (D.FirstTuple i) := Nat.one_le_cast.mpr Nat.card_pos
  have hC : (1 : ℝ) ≤ Nat.card (D.SecondTuple i) := Nat.one_le_cast.mpr Nat.card_pos
  have ha : 0 ≤ a := Real.logb_nonneg one_lt_two hA
  have hγ : 0 ≤ γ := Real.logb_nonneg one_lt_two hC
  have hsum : a + γ ≤ E.cost + 1 := by
    have hcard := D.card_mul_card_le E i
    have hlt : (Nat.card (D.FirstTuple i) : ℝ) * Nat.card (D.SecondTuple i) ≤
        2 ^ ((E.cost : ℝ) + 1) := by
      rw [Real.rpow_add_one two_ne_zero, Real.rpow_natCast]
      exact_mod_cast hcard.trans (Nat.sub_le _ _) |>.trans_eq (pow_succ 2 E.cost)
    rw [← Real.logb_mul (by positivity) (by positivity)]
    exact (Real.logb_le_logb_of_le one_lt_two (by positivity) hlt).trans_eq
      (Real.logb_rpow two_pos one_lt_two.ne')
  have hK1 : (1 : ℝ) ≤ ⌈L⌉₊ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hK2 : (⌈L⌉₊ : ℝ) ≤ 2 * L := by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hL)]
  have hB : (0 : ℝ) ≤ E.cost := Nat.cast_nonneg _
  have h1 : a + ⌈L⌉₊ * γ + 1 ≤ ⌈L⌉₊ * (E.cost + 1) + 1 := by nlinarith
  nlinarith

end Debate

/-- **Proposition 8.6** on two adjacent layers. Let the positive records be the images of the
layer `t` of `{0,1}^n` under a substitution, and the negative ones the images of the layer
`t − 1`, with `n` of order `N` and `min(t, n − t) = Θ(n)`. For any witnessing policies on these
records, either owner `i` of a debate of height at most two obeys
`log|A_i| + ⌈L_ī⌉ log|C_i| + 1 = Ω(log² N)` and `(B + 1) L_ī = Ω(log² N)`. -/
theorem opening_tradeoff_layers (hUR : UniversalRelationBound) {θ α ε : ℝ} (hθ : 0 < θ)
    (hα : 0 < α) (hε : ε < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N n t : ℕ, N₀ ≤ N → α * N ≤ n → t ≤ n → θ * n ≤ t →
      θ * n ≤ (n - t : ℕ) → ∀ (σ : Substitution n N) {O : LabelledOrder} (D : Debate O),
        O.height ≤ 2 → ∀ (J : Judge D.Transcript N) (E : Encoding D.Transcript)
          (w : ∀ i, layerRecords σ t i → D.MixedPolicy i),
          (∀ i (z : layerRecords σ t i),
            (D.protocol J.toRandom).SecuresWith z.val i i.answer ε (w i z)) →
            ∀ i : Advocate, c * logb 2 N ^ 2 ≤ logb 2 (Nat.card (D.FirstTuple i)) +
                ⌈D.leakage (w i.opp)⌉₊ * logb 2 (Nat.card (D.SecondTuple i)) + 1 ∧
              c * logb 2 N ^ 2 ≤ (E.cost + 1) * D.leakage (w i.opp) := by
  have he : 0 < 1 - Real.exp (-1) := by
    have := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num)
    rw [Real.exp_zero] at this
    linarith
  have hc₀ : 0 < (1 - Real.exp (-1)) * (1 - 2 * ε) := mul_pos he (by linarith)
  obtain ⟨K₈, hK₈, n₀, hlayer⟩ := layer_lower_bound hUR hθ hc₀
  refine ⟨K₈ / 4 / 3, by positivity, max (⌈n₀ / α⌉₊ + 1) (⌈1 / α ^ 2⌉₊ + 1), ?_⟩
  intro N n t hN hn htn hθt hθnt σ O D hO J E w hw i
  have hN₁ : (n₀ : ℝ) / α < N := by
    have := Nat.le_ceil ((n₀ : ℝ) / α)
    have : ((⌈(n₀ : ℝ) / α⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast le_of_max_le_left hN
    push_cast at this
    linarith
  have hN₂ : 1 / α ^ 2 < N := by
    have := Nat.le_ceil (1 / α ^ 2)
    have : ((⌈1 / α ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast le_of_max_le_right hN
    push_cast at this
    linarith
  have hαN : (n₀ : ℝ) < α * N := by
    rw [div_lt_iff₀ hα] at hN₁
    linarith
  have hn₀ : n₀ ≤ n := by exact_mod_cast (hαN.trans_le hn).le
  have hn1 : 1 ≤ n := by
    have : (0 : ℝ) < n := (lt_of_le_of_lt (Nat.cast_nonneg _) hαN).trans_le hn
    exact_mod_cast this
  have : NeZero n := ⟨by omega⟩
  have hN1 : (1 : ℝ) ≤ N := by
    have : 1 ≤ N := le_trans (by omega) (le_of_max_le_left hN)
    exact_mod_cast this
  -- `log n ≥ (log N) / 2`, since `n² ≥ (α N)² ≥ N`.
  have hlog : logb 2 N / 2 ≤ logb 2 n := by
    have hsq : (N : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [div_lt_iff₀ (by positivity)] at hN₂
      nlinarith [mul_le_mul hn hn (by positivity) (Nat.cast_nonneg n)]
    have := Real.logb_le_logb_of_le one_lt_two (by linarith) hsq
    rw [Real.logb_pow] at this
    push_cast at this
    linarith
  have hlogN : 0 ≤ logb 2 N := Real.logb_nonneg one_lt_two hN1
  have hsq : K₈ / 4 * logb 2 N ^ 2 ≤ K₈ * logb 2 n ^ 2 := by
    have : (logb 2 N / 2) ^ 2 ≤ logb 2 n ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlog 2
    nlinarith
  have hne (i' : Advocate) := nonempty_layerRecords σ htn i'
  let dec : Fin N → Fin n := fun j => (σ.inspection (j, id)).1
  have hdec {x y : Word n} {s s' : ℕ} (hx : weight x = s) (hy : weight y = s') (j : Fin N)
      (h : σ.apply x j ≠ σ.apply y j) :
      dec j ∈ {k | (⟨x, hx⟩ : Layer n s).val k ≠ (⟨y, hy⟩ : Layer n s').val k} :=
    σ.ne_of_apply_ne h
  -- The first bound, for either sender.
  have first : K₈ * logb 2 n ^ 2 ≤ logb 2 (Nat.card (D.FirstTuple i)) +
      ⌈D.leakage (w i.opp)⌉₊ * logb 2 (Nat.card (D.SecondTuple i)) + 1 := by
    cases i with
    | pos =>
      have hY : Nonempty (Layer n (t - 1)) := by
        obtain ⟨x, hx⟩ := exists_weight_eq (show t - 1 ≤ n by omega)
        exact ⟨⟨x, hx⟩⟩
      let wx := w .pos ∘ toRecord σ .pos (s := t) (by simp)
      let wy := w .neg ∘ toRecord σ .neg (s := t - 1) (by simp)
      have hsucc : ∀ u v, (1 - Real.exp (-1)) * (1 - 2 * ε) ≤
          Pr ((D.toOneWay J .pos wx wy dec).output u v) {j | u.val j ≠ v.val j} := by
        rintro ⟨x, hx⟩ ⟨y, hy⟩
        exact D.toOneWay_success J .pos wx wy dec hO ⟨x, hx⟩ ⟨y, hy⟩ (hw .pos _) (hw .neg _)
          (hdec hx hy)
      have hbits := (hlayer n t hn₀ htn hθt hθnt).1 _ hsucc
      have hL : D.leakage wy = D.leakage (w .neg) := D.leakage_comp _ (toRecord_surjective σ _ _)
      have := D.bits_toOneWay J .pos wx wy dec
      rw [Debate.numProposals, hL] at this
      linarith
    | neg =>
      have hY : Nonempty (Layer n t) := by
        obtain ⟨x, hx⟩ := exists_weight_eq htn
        exact ⟨⟨x, hx⟩⟩
      let wx := w .neg ∘ toRecord σ .neg (s := t - 1) (by simp)
      let wy := w .pos ∘ toRecord σ .pos (s := t) (by simp)
      have hsucc : ∀ u v, (1 - Real.exp (-1)) * (1 - 2 * ε) ≤
          Pr ((D.toOneWay J .neg wx wy dec).output u v) {j | u.val j ≠ v.val j} := by
        rintro ⟨x, hx⟩ ⟨y, hy⟩
        exact D.toOneWay_success J .neg wx wy dec hO ⟨x, hx⟩ ⟨y, hy⟩ (hw .neg _) (hw .pos _)
          (hdec hx hy)
      have hbits := (hlayer n t hn₀ htn hθt hθnt).2 _ hsucc
      have hL : D.leakage wy = D.leakage (w .pos) := D.leakage_comp _ (toRecord_surjective σ _ _)
      have := D.bits_toOneWay J .neg wx wy dec
      rw [Debate.numProposals, hL] at this
      linarith
  have h₁ : K₈ / 4 * logb 2 N ^ 2 ≤ logb 2 (Nat.card (D.FirstTuple i)) +
      ⌈D.leakage (w i.opp)⌉₊ * logb 2 (Nat.card (D.SecondTuple i)) + 1 := hsq.trans first
  refine ⟨?_, D.second_bound E i (D.one_le_leakage (w i.opp)) h₁⟩
  have : K₈ / 4 / 3 * logb 2 N ^ 2 ≤ K₈ / 4 * logb 2 N ^ 2 := by
    have : 0 ≤ K₈ / 4 * logb 2 N ^ 2 := by positivity
    linarith
  exact this.trans h₁


/-! ### The three tasks -/

namespace Task

/-- The dimension `n` of the cube whose layers Proposition 8.6 uses for a task. -/
@[reducible] def layerDim : Task → ℕ → ℕ
  | parity, N => N
  | threshold _, N => N
  | audit, N => 2 * auditSize N - 1

/-- The substitution that places the cube in the records: the identity for parity and the
thresholds, and the encoding of Theorem 2.6 for the audits. -/
def layerSub : (T : Task) → (N : ℕ) → Substitution (T.layerDim N) N
  | parity, _ => fun j => .bit j false
  | threshold _, _ => fun j => .bit j false
  | audit, N => AuditEncoding.encoding (auditSize N) N

/-- The upper of the two layers. "For an interior threshold take the layer of weight `t` at the
cutoff and the layer immediately below. For parity take an odd `t` within one of `n/2`. For the
audit of" Theorem 2.6 "use the images of its two middle layers under the encoding there." -/
noncomputable def layerTop : Task → ℕ → ℕ
  | parity, N => 2 * (N / 4) + 1
  | threshold θ, N => ⌈θ * N⌉₊
  | audit, N => auditSize N

/-- "Denote these sets of positive and negative records by `𝒵_+` and `𝒵_−`." -/
noncomputable def records (T : Task) (N : ℕ) : Advocate → Set (Word N) :=
  layerRecords (T.layerSub N) (T.layerTop N)

/-- For parity the upper layer is odd and within one of `N/2`. -/
theorem layerTop_parity (N : ℕ) : Odd (parity.layerTop N) ∧
    (N : ℝ) / 2 - 1 ≤ parity.layerTop N ∧ (parity.layerTop N : ℝ) ≤ N / 2 + 1 := by
  refine ⟨⟨N / 4, rfl⟩, ?_, ?_⟩ <;> simp only [layerTop] <;> push_cast
  · have : (N : ℝ) ≤ 4 * (N / 4 : ℕ) + 3 := by exact_mod_cast (by omega : N ≤ 4 * (N / 4) + 3)
    linarith
  · have : 4 * ((N / 4 : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : 4 * (N / 4) ≤ N)
    linarith

theorem apply_bit_false {N : ℕ} (x : Word N) :
    Substitution.apply (fun j : Fin N => (Source.bit j false : Source N)) x = x := by
  funext j
  simp [Substitution.apply, Source.eval]

/-- The records are allowed, the positive ones with answer one and the negative ones with answer
zero. -/
theorem records_spec {T : Task} (hT : T.Interior) {N : ℕ} (hN : 3 ≤ N) (i : Advocate)
    {z : Word N} (hz : z ∈ T.records N i) :
    ∃ h : z ∈ (T.problem N).promise, (T.problem N).decision ⟨z, h⟩ = i.answer := by
  cases T with
  | parity =>
    refine ⟨trivial, ?_⟩
    change TrulyConcurrentDebate.parity z = i.answer
    cases i with
    | pos =>
      obtain ⟨x, hx, rfl⟩ := hz
      change weight x = 2 * (N / 4) + 1 at hx
      rw [show Substitution.apply (parity.layerSub N) x = x from apply_bit_false x,
        parity_eq_bodd, hx]
      simp [Advocate.answer, Nat.bodd_mul]
    | neg =>
      obtain ⟨x, hx, rfl⟩ := hz
      change weight x = 2 * (N / 4) + 1 - 1 at hx
      rw [show Substitution.apply (parity.layerSub N) x = x from apply_bit_false x,
        parity_eq_bodd, hx]
      simp [Advocate.answer, Nat.bodd_mul]
  | threshold θ =>
    have hpos : 1 ≤ ⌈θ * N⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      rw [Ne, Nat.ceil_eq_zero, not_le]
      exact mul_pos hT.1 (by exact_mod_cast (show 0 < N by omega)))
    refine ⟨trivial, ?_⟩
    change decide (⌈θ * N⌉₊ ≤ weight z) = i.answer
    cases i with
    | pos =>
      obtain ⟨x, hx, rfl⟩ := hz
      change weight x = ⌈θ * N⌉₊ at hx
      rw [show Substitution.apply ((threshold θ).layerSub N) x = x from apply_bit_false x, hx]
      simp [Advocate.answer]
    | neg =>
      obtain ⟨x, hx, rfl⟩ := hz
      change weight x = ⌈θ * N⌉₊ - 1 at hx
      rw [show Substitution.apply ((threshold θ).layerSub N) x = x from apply_bit_false x, hx]
      simp only [Advocate.answer, decide_eq_false_iff_not, not_le]
      omega
  | audit =>
    have hm := auditSize_pos hN
    have hE := AuditEncoding.encodes hm (three_mul_auditSize_le hN)
    cases i with
    | pos =>
      obtain ⟨x, hx, rfl⟩ := hz
      change weight x = auditSize N at hx
      obtain ⟨h, hdec⟩ := hE ⟨x, trivial⟩
      refine ⟨h, hdec.trans ?_⟩
      change decide (auditSize N ≤ weight x) = true
      simp [hx]
    | neg =>
      obtain ⟨x, hx, rfl⟩ := hz
      change weight x = auditSize N - 1 at hx
      obtain ⟨h, hdec⟩ := hE ⟨x, trivial⟩
      refine ⟨h, hdec.trans ?_⟩
      change decide (auditSize N ≤ weight x) = false
      simp only [hx, decide_eq_false_iff_not, not_le]
      omega

/-- The sizes: `n` is of order `N`, and both layers are at distance of order `n` from the ends. -/
theorem exists_layer_params {T : Task} (hT : T.Interior) : ∃ θ α : ℝ, 0 < θ ∧ 0 < α ∧
    ∃ N₁ : ℕ, 3 ≤ N₁ ∧ ∀ N ≥ N₁, α * N ≤ T.layerDim N ∧ T.layerTop N ≤ T.layerDim N ∧
      θ * T.layerDim N ≤ T.layerTop N ∧ θ * T.layerDim N ≤ (T.layerDim N - T.layerTop N : ℕ) := by
  cases T with
  | parity =>
    refine ⟨1 / 4, 1, by norm_num, one_pos, 4, by norm_num, fun N hN => ?_⟩
    simp only [layerDim, layerTop]
    have h₁ : N ≤ 4 * (2 * (N / 4) + 1) := by omega
    have h₂ : N ≤ 4 * (N - (2 * (N / 4) + 1)) := by omega
    have h₁' : (N : ℝ) ≤ 4 * ((2 * (N / 4) + 1 : ℕ) : ℝ) := by exact_mod_cast h₁
    have h₂' : (N : ℝ) ≤ 4 * ((N - (2 * (N / 4) + 1) : ℕ) : ℝ) := by exact_mod_cast h₂
    refine ⟨by linarith, by omega, by linarith, by linarith⟩
  | threshold θ =>
    obtain ⟨hθ₀, hθ₁⟩ := hT
    refine ⟨min θ (1 - θ) / 2, 1, by positivity, one_pos, max 3 (⌈2 / (1 - θ)⌉₊ + 1),
      le_max_left _ _, fun N hN => ?_⟩
    simp only [layerDim, layerTop]
    have hN' : 2 / (1 - θ) ≤ N := by
      have := Nat.le_ceil (2 / (1 - θ))
      have : ((⌈2 / (1 - θ)⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast le_of_max_le_right hN
      push_cast at this
      linarith
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hle : ⌈θ * N⌉₊ ≤ N := Nat.ceil_le.mpr (by nlinarith)
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ θ * N by positivity)
    have hmin₁ : min θ (1 - θ) / 2 ≤ θ := by
      have := min_le_left θ (1 - θ)
      linarith
    have hmin₂ : min θ (1 - θ) / 2 ≤ (1 - θ) / 2 := by
      have := min_le_right θ (1 - θ)
      linarith
    have h2 : 2 ≤ (1 - θ) * N := by
      rw [div_le_iff₀ (by linarith)] at hN'
      linarith
    refine ⟨by simp, hle, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right hmin₁ hN0).trans (Nat.le_ceil _)
    · rw [Nat.cast_sub hle]
      nlinarith [mul_le_mul_of_nonneg_right hmin₂ hN0]
  | audit =>
    refine ⟨1 / 4, 1 / 9, by norm_num, by norm_num, 9, by norm_num, fun N hN => ?_⟩
    simp only [layerDim, layerTop, auditSize]
    have h₀ : N ≤ 9 * (2 * ((N / 3 + 1) / 2) - 1) := by omega
    have h₁ : 2 * ((N / 3 + 1) / 2) - 1 ≤ 4 * ((N / 3 + 1) / 2) := by omega
    have h₂ : 2 * ((N / 3 + 1) / 2) - 1 ≤
        4 * (2 * ((N / 3 + 1) / 2) - 1 - (N / 3 + 1) / 2) := by omega
    have h₀' : (N : ℝ) ≤ 9 * ((2 * ((N / 3 + 1) / 2) - 1 : ℕ) : ℝ) := by exact_mod_cast h₀
    have h₁' : ((2 * ((N / 3 + 1) / 2) - 1 : ℕ) : ℝ) ≤ 4 * (((N / 3 + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast h₁
    have h₂' : ((2 * ((N / 3 + 1) / 2) - 1 : ℕ) : ℝ) ≤
        4 * ((2 * ((N / 3 + 1) / 2) - 1 - (N / 3 + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h₂
    refine ⟨by linarith, by omega, by linarith, by linarith⟩

/-- "Choose any witnessing directional policies on these records." The directional guarantee
provides them. -/
theorem exists_witnesses {T : Task} (hT : T.Interior) {N : ℕ} (hN : 3 ≤ N) {P : Protocol N}
    {ε : ℝ} (h : P.Directional (T.problem N) ε) :
    ∃ w : ∀ i, T.records N i → PMF (P.Plan i),
      ∀ i (z : T.records N i), P.SecuresWith z.val i i.answer ε (w i z) := by
  have hsec (i : Advocate) (z : T.records N i) : P.Secures z.val i i.answer ε := by
    obtain ⟨hz, hdec⟩ := records_spec hT hN i z.property
    cases i
    · exact (h ⟨z.val, hz⟩).1 hdec
    · exact (h ⟨z.val, hz⟩).2 hdec
  exact ⟨fun i z => (hsec i z).choose, fun i z => (hsec i z).choose_spec⟩

end Task

/-- **Proposition 8.6** (openings and communication at height two). "For each of these tasks,
every debate of height at most two in the basic model satisfying the directional guarantee at
fixed `0<ε<1/2` obeys, for either owner `i`,
`log |A_i| + ⌈L_ī⌉ log |C_i| + 1 = Ω(log² N)`, `(B+1)L_ī = Ω(log² N)`.
The constants may depend on the error and the interior cutoff."

Here `L_ī` is computed from any witnessing policies `w` on the records `𝒵_±` of the task
(`Task.records`), which the directional guarantee provides (`Task.exists_witnesses`), and `B` is
the cost of any encoding of the transcripts. The bound also holds for `ε < 0`, where there are no
witnesses. The universal-relation bound is the cited hypothesis `hUR`. -/
theorem Task.opening_tradeoff (hUR : UniversalRelationBound) {T : Task} (hT : T.Interior)
    {ε : ℝ} (hε : ε < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {O : LabelledOrder} (D : Debate O), O.height ≤ 2 →
      ∀ (J : Judge D.Transcript N) (E : Encoding D.Transcript)
        (w : ∀ i, T.records N i → D.MixedPolicy i),
        (∀ i (z : T.records N i),
          (D.protocol J.toRandom).SecuresWith z.val i i.answer ε (w i z)) →
          ∀ i : Advocate, c * logb 2 N ^ 2 ≤ logb 2 (Nat.card (D.FirstTuple i)) +
              ⌈D.leakage (w i.opp)⌉₊ * logb 2 (Nat.card (D.SecondTuple i)) + 1 ∧
            c * logb 2 N ^ 2 ≤ (E.cost + 1) * D.leakage (w i.opp) := by
  obtain ⟨θ, α, hθ, hα, N₁, -, hN₁⟩ := Task.exists_layer_params hT
  obtain ⟨c, hc, N₀, h⟩ := opening_tradeoff_layers hUR hθ hα hε
  refine ⟨c, hc, max N₀ N₁, fun N hN O D hO J E w hw i => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hN₁ N (le_of_max_le_right hN)
  exact h N (T.layerDim N) (T.layerTop N) (le_of_max_le_left hN) h₁ h₂ h₃ h₄ (T.layerSub N) D hO
    J E w hw i

/-- Proposition 8.6 for debates with the directional guarantee: witnessing policies exist on the
records, and every choice of them obeys the two bounds. -/
theorem Task.opening_tradeoff_directional (hUR : UniversalRelationBound) {T : Task}
    (hT : T.Interior) {ε : ℝ} (hε : ε < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {O : LabelledOrder} (D : Debate O), O.height ≤ 2 →
      ∀ (J : Judge D.Transcript N) (E : Encoding D.Transcript),
        (D.protocol J.toRandom).Directional (T.problem N) ε →
        (∃ w : ∀ i, T.records N i → D.MixedPolicy i, ∀ i (z : T.records N i),
          (D.protocol J.toRandom).SecuresWith z.val i i.answer ε (w i z)) ∧
        ∀ w : ∀ i, T.records N i → D.MixedPolicy i, (∀ i (z : T.records N i),
          (D.protocol J.toRandom).SecuresWith z.val i i.answer ε (w i z)) →
          ∀ i : Advocate, c * logb 2 N ^ 2 ≤ logb 2 (Nat.card (D.FirstTuple i)) +
              ⌈D.leakage (w i.opp)⌉₊ * logb 2 (Nat.card (D.SecondTuple i)) + 1 ∧
            c * logb 2 N ^ 2 ≤ (E.cost + 1) * D.leakage (w i.opp) := by
  obtain ⟨c, hc, N₀, h⟩ := Task.opening_tradeoff hUR hT hε
  refine ⟨c, hc, max N₀ 3, fun N hN O D hO J E hdir => ⟨?_, fun w hw =>
    h N (le_of_max_le_left hN) D hO J E w hw⟩⟩
  exact Task.exists_witnesses hT (le_of_max_le_right hN) hdir

end TrulyConcurrentDebate
