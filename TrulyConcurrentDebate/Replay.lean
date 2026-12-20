module

public import TrulyConcurrentDebate.PublicDebate

/-!
# Public replay

Proposition A.2, and the observation in the proof of Theorem 8.2 that full disclosure on a round
order is a public debate. Both play a causal debate "by ranks". In round `k` each advocate chooses
at once the tuple of its reports at the events of rank `k`.
-/

@[expose] public section

namespace TrulyConcurrentDebate

namespace Debate

open PublicDebate

variable {O : LabelledOrder} (D : Debate O)

/-- "The tuple alphabet for owner `i` at rank `j`", here called `A_{i,j}`. -/
abbrev Tuple (i : Advocate) (k : ℕ) : Type :=
  ∀ e : {e : O // O.owner e = i ∧ O.rank e = k}, D.Report e

/-- The public debate whose next `n` rounds are the ranks `k, k + 1, …`. -/
def rounds : (n k : ℕ) → PublicDebate n
  | 0, _ => .stop
  | n + 1, k => .round (D.Tuple .pos k) (D.Tuple .neg k) fun _ _ => rounds n (k + 1)

/-- The public simultaneous debate obtained by playing `D` by ranks. "Grouping each owner's reports
in each layer gives exactly" one round for each rank. -/
noncomputable def publicRounds : PublicDebate O.height := D.rounds O.height 1

theorem isBasic_rounds : (n k : ℕ) → (D.rounds n k).IsBasic
  | 0, _ => trivial
  | n + 1, k => fun _ _ => isBasic_rounds n (k + 1)

theorem isBasic_publicRounds : D.publicRounds.IsBasic := D.isBasic_rounds _ _

/-- The tuple chosen by `i` at a round. -/
def tuple {k : ℕ} : (i : Advocate) → Menu (D.Tuple .pos k) (D.Tuple .neg k) i → D.Tuple i k
  | .pos, a => a
  | .neg, a => a

/-- The message that carries a tuple. -/
def message {k : ℕ} : (i : Advocate) → D.Tuple i k → Menu (D.Tuple .pos k) (D.Tuple .neg k) i
  | .pos, a => a
  | .neg, a => a

@[simp] theorem tuple_message {k : ℕ} (i : Advocate) (a : D.Tuple i k) :
    D.tuple i (D.message i a) = a := by cases i <;> rfl

/-- The tuple of `i` at rank `k` in a transcript. -/
def restrict (m : D.Transcript) (i : Advocate) (k : ℕ) : D.Tuple i k := fun e => m e

open scoped Classical in
/-- Replace the reports of rank `k`. -/
noncomputable def record (m : D.Transcript) (k : ℕ) (a : ∀ i, D.Tuple i k) : D.Transcript :=
  fun e => if h : O.rank e = k then a (O.owner e) ⟨e, rfl, h⟩ else m e

variable {D}

theorem record_of_rank {m : D.Transcript} {k : ℕ} {a : ∀ i, D.Tuple i k} {e : O}
    (h : O.rank e = k) : D.record m k a e = a (O.owner e) ⟨e, rfl, h⟩ := dite_eq_left h

theorem record_of_ne {m : D.Transcript} {k : ℕ} {a : ∀ i, D.Tuple i k} {e : O}
    (h : O.rank e ≠ k) : D.record m k a e = m e := dite_eq_right h

variable (D)

/-- The pair of tuples sent in a round. -/
def both {k : ℕ} (a : D.Tuple .pos k) (c : D.Tuple .neg k) : ∀ i, D.Tuple i k
  | .pos => a
  | .neg => c

/-- The transcript after a play, starting from the reports `m`. -/
noncomputable def overlay : (n k : ℕ) → (D.rounds n k).Path → D.Transcript → D.Transcript
  | 0, _, _, m => m
  | n + 1, k, h, m => overlay n (k + 1) h.2.2 (D.record m k (D.both h.1 h.2.1))

/-- The play determined by two public plans. -/
def run : (n k : ℕ) → (∀ i, (D.rounds n k).Plan i) → (D.rounds n k).Path
  | 0, _, _ => ()
  | n + 1, k, P => ⟨(P .pos).1, (P .neg).1,
      run n (k + 1) fun i => (P i).2 (P .pos).1 (P .neg).1⟩

theorem play_rounds : (n k : ℕ) → (P : ∀ i, (D.rounds n k).Plan i) →
    (D.rounds n k).play P = PMF.pure (D.run n k P)
  | 0, _, _ => rfl
  | n + 1, k, P =>
    (congrArg (PMF.map _) (play_rounds n (k + 1) fun i => (P i).2 (P .pos).1 (P .neg).1)).trans
      (PMF.pure_map _ _)

/-- Ranks outside the rounds played keep their reports. -/
theorem overlay_of_rank : (n k : ℕ) → (h : (D.rounds n k).Path) → (m : D.Transcript) → {e : O} →
    (O.rank e < k ∨ k + n ≤ O.rank e) → D.overlay n k h m e = m e
  | 0, _, _, _, _, _ => rfl
  | n + 1, k, h, m, e, he => by
    refine (overlay_of_rank n (k + 1) h.2.2 _ (e := e) (by omega)).trans ?_
    exact record_of_ne (by omega)

/-- The reports of the first round are found in the transcript. -/
theorem restrict_overlay (n k : ℕ) (h : (D.rounds (n + 1) k).Path) (m : D.Transcript)
    (i : Advocate) : D.restrict (D.overlay (n + 1) k h m) i k = D.both h.1 h.2.1 i := by
  funext ⟨e, he, hk⟩
  subst he
  refine (D.overlay_of_rank n (k + 1) h.2.2 _ (e := e) (by omega)).trans ?_
  exact record_of_rank hk

theorem overlay_injective : (n k : ℕ) → (m : D.Transcript) →
    Function.Injective fun h => D.overlay n k h m
  | 0, _, _, _, _, _ => rfl
  | n + 1, k, m, h, h', heq => by
    obtain ⟨a, c, h⟩ := h
    obtain ⟨a', c', h'⟩ := h'
    have key (i) := (D.restrict_overlay n k ⟨a, c, h⟩ m i).symm.trans
      ((congrArg (D.restrict · i k) heq).trans (D.restrict_overlay n k ⟨a', c', h'⟩ m i))
    obtain rfl : a = a' := key .pos
    obtain rfl : c = c' := key .neg
    obtain rfl : h = h' := overlay_injective n (k + 1) _ heq
    rfl

/-- The transcript produced by a play of the public debate. Its values at the start are irrelevant
because every event has a rank between one and the height. -/
noncomputable def ofPath (h : D.publicRounds.Path) : D.Transcript :=
  D.overlay O.height 1 h fun _ => Classical.arbitrary _

theorem ofPath_injective : Function.Injective D.ofPath := D.overlay_injective _ _ _

/-! ### Playing a local plan by ranks -/

/-- "Play by ranks using the old queries." The public plan that answers at round `k` with the
replies of `p` to its original queries. -/
noncomputable def publicPlan {i : Advocate} (p : D.Plan i) : (n k : ℕ) → D.Transcript →
    (D.rounds n k).Plan i
  | 0, _, _ => ()
  | n + 1, k, m => (D.message i fun e => p ⟨e, e.property.1⟩ (D.query e (D.before m e)),
      fun a c => publicPlan p n (k + 1) (D.record m k (D.both a c)))

/-- The reports of the side that plays `publicPlan p` are the replies of `p`. -/
theorem overlay_publicPlan {i : Advocate} (p : D.Plan i) : (n k : ℕ) → (m : D.Transcript) →
    (P : ∀ i, (D.rounds n k).Plan i) → P i = D.publicPlan p n k m → ∀ (e : O) (he : O.owner e = i),
      k ≤ O.rank e → O.rank e < k + n → D.overlay n k (D.run n k P) m e =
        p ⟨e, he⟩ (D.query e (D.before (D.overlay n k (D.run n k P) m) e))
  | 0, _, _, _, _, _, _, h₁, h₂ => by omega
  | n + 1, k, m, P, hP, e, he, h₁, h₂ => by
    have hself : D.both (P .pos).1 (P .neg).1 i = fun e : {e : O // O.owner e = i ∧
        O.rank e = k} => p ⟨e, e.property.1⟩ (D.query e (D.before m e)) := by
      have h : D.tuple i (P i).1 = fun e : {e : O // O.owner e = i ∧ O.rank e = k} =>
          p ⟨e, e.property.1⟩ (D.query e (D.before m e)) := by
        rw [hP]
        exact D.tuple_message i _
      rw [← h]
      cases i <;> rfl
    by_cases hk : O.rank e = k
    · have hbefore : D.before (D.overlay (n + 1) k (D.run (n + 1) k P) m) e = D.before m e :=
        funext fun d => D.overlay_of_rank (n + 1) k _ m
          (.inl ((LabelledOrder.rank_strictMono d.property).trans_eq hk))
      rw [hbefore]
      refine (D.overlay_of_rank n (k + 1) _ _ (e := e) (by omega)).trans
        ((record_of_rank hk).trans ?_)
      subst he
      exact congrFun hself ⟨e, rfl, hk⟩
    · refine overlay_publicPlan p n (k + 1) (D.record m k (D.both (P .pos).1 (P .neg).1)) _ ?_ e he
        (by omega) (by omega)
      rw [hP]
      rfl

/-- The local plan replayed against a public opponent produces a transcript in which the replying
side follows its plan. -/
theorem ofPath_publicPlan {i : Advocate} (p : D.Plan i) (P : ∀ i, D.publicRounds.Plan i)
    (hP : P i = D.publicPlan p O.height 1 fun _ => Classical.arbitrary _) (e : O)
    (he : O.owner e = i) : D.ofPath (D.run _ _ P) e =
      p ⟨e, he⟩ (D.query e (D.before (D.ofPath (D.run _ _ P)) e)) :=
  D.overlay_publicPlan p _ _ _ P hP e he (LabelledOrder.rank_pos e)
    (Nat.lt_one_add_iff.mpr (LabelledOrder.rank_le_height e))

/-! ### A local opponent that reproduces a public one -/

open scoped Classical in
/-- The reports prescribed by a public plan along a transcript. At an event of rank `k` this is an
entry of the tuple that the plan sends in round `k`, after the earlier tuples in `m`. -/
noncomputable def follow {i : Advocate} : (n k : ℕ) → (D.rounds n k).Plan i → D.Transcript →
    ∀ e : {e : O // O.owner e = i}, D.Report e
  | 0, _, _, _, _ => Classical.arbitrary _
  | n + 1, k, τ, m, e =>
    if h : O.rank e = k then D.tuple i τ.1 ⟨e, e.property, h⟩
    else follow n (k + 1) (τ.2 (D.restrict m .pos k) (D.restrict m .neg k)) m e

/-- The reply at an event depends on the transcript only through the reports of smaller rank. -/
theorem follow_congr {i : Advocate} {m m' : D.Transcript} {e : {e : O // O.owner e = i}}
    (hm : ∀ d : O, O.rank d < O.rank e → m d = m' d) : (n k : ℕ) →
      (τ : (D.rounds n k).Plan i) → k ≤ O.rank e → D.follow n k τ m e = D.follow n k τ m' e
  | 0, _, _, _ => rfl
  | n + 1, k, τ, hk => by
    rw [follow, follow]
    by_cases h : O.rank e = k
    · rw [dite_eq_left h, dite_eq_left h]
    · rw [dite_eq_right h, dite_eq_right h]
      have hr (j : Advocate) : D.restrict m j k = D.restrict m' j k :=
        funext fun d => hm d (by rw [d.property.2]; omega)
      rw [hr, hr]
      exact follow_congr hm n (k + 1) _ (by omega)

/-- Along a play both public plans are followed. -/
theorem overlay_run : (n k : ℕ) → (m : D.Transcript) → (P : ∀ i, (D.rounds n k).Plan i) →
    ∀ (i : Advocate) (e : {e : O // O.owner e = i}), k ≤ O.rank e → O.rank e < k + n →
      D.overlay n k (D.run n k P) m e = D.follow n k (P i) (D.overlay n k (D.run n k P) m) e
  | 0, _, _, _, _, _, h₁, h₂ => by omega
  | n + 1, k, m, P, i, ⟨e, he⟩, h₁, h₂ => by
    have h₁ : k ≤ O.rank e := h₁
    have h₂ : O.rank e < k + (n + 1) := h₂
    rw [follow]
    by_cases hk : O.rank e = k
    · rw [dite_eq_left hk]
      have h := congrFun (D.restrict_overlay n k (D.run (n + 1) k P) m i) ⟨e, he, hk⟩
      refine h.trans ?_
      cases i <;> rfl
    · rw [dite_eq_right hk, restrict_overlay, restrict_overlay]
      exact overlay_run n (k + 1) (D.record m k (D.both (P .pos).1 (P .neg).1)) _ i ⟨e, he⟩
        (show k + 1 ≤ O.rank e by omega) (show O.rank e < k + 1 + n by omega)

theorem ofPath_run (P : ∀ i, D.publicRounds.Plan i) (i : Advocate)
    (e : {e : O // O.owner e = i}) : D.ofPath (D.run _ _ P) e =
      D.follow _ _ (P i) (D.ofPath (D.run _ _ P)) e :=
  D.overlay_run _ _ _ P i e (LabelledOrder.rank_pos _)
    (Nat.lt_one_add_iff.mpr (LabelledOrder.rank_le_height _))

/-! ### The judge and the cost -/

variable {N : ℕ}

/-- The same judge, applied to the transcript that a public play spells out. -/
noncomputable def publicJudge (J : RandomJudge D.Transcript N) :
    RandomJudge D.publicRounds.Path N := fun h => J (D.ofPath h)

/-- The verdict of the public debate on a pair of public plans. -/
theorem verdict_publicRounds (J : RandomJudge D.Transcript N) (z : Word N)
    (P : ∀ i, D.publicRounds.Plan i) :
    (D.publicRounds.protocol (D.publicJudge J)).verdict z P =
      J.verdict z (D.ofPath (D.run _ _ P)) := by
  exact (congrArg (PMF.bind · _) (D.play_rounds _ _ P)).trans (PMF.pure_bind _ _)

/-- Any encoding of the transcripts also encodes the plays of the public debate. -/
noncomputable def publicBits (E : Encoding D.Transcript) : D.publicRounds.PaidBits :=
  .ofEncoding ⟨fun h => E.bits (D.ofPath h), E.injective.comp D.ofPath_injective⟩

theorem cost_publicBits_le (E : Encoding D.Transcript) : (D.publicBits E).cost ≤ E.cost :=
  maxLength_le fun _ => E.length_le_cost _

/-- The product of the sizes of the tuple alphabets in the rounds played. -/
theorem card_path_rounds : (n k : ℕ) → Nat.card (D.rounds n k).Path =
    ∏ j ∈ Finset.range n, Nat.card (D.Tuple .pos (k + j)) * Nat.card (D.Tuple .neg (k + j))
  | 0, _ => by simp [rounds]
  | n + 1, k => by
    have h := card_path_rounds n (k + 1)
    have hsplit : Nat.card (D.rounds (n + 1) k).Path = Nat.card (D.Tuple .pos k) *
        (Nat.card (D.Tuple .neg k) * Nat.card (D.rounds n (k + 1)).Path) := by
      rw [← Nat.card_prod, ← Nat.card_prod]
      exact Nat.card_congr ((Equiv.sigmaCongrRight fun _ => Equiv.sigmaEquivProd _ _).trans
        (Equiv.sigmaEquivProd _ _))
    rw [hsplit, h, Finset.prod_range_succ']
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
    ring

/-- "Sending one index per tuple costs `∑_{i,j} ⌈log |A_{i,j}|⌉`." -/
theorem length_fieldBits_rounds : (n k : ℕ) → (h : (D.rounds n k).Path) →
    ((D.rounds n k).fieldBits h).length =
      ∑ j ∈ Finset.range n, (fieldWidth (D.Tuple .pos (k + j)) + fieldWidth (D.Tuple .neg (k + j)))
  | 0, _, _ => rfl
  | n + 1, k, h => by
    have ih := length_fieldBits_rounds n (k + 1) h.2.2
    change (field h.1 ++ (field h.2.1 ++ (D.rounds n (k + 1)).fieldBits h.2.2)).length = _
    rw [List.length_append, List.length_append, length_field, length_field, ih,
      Finset.sum_range_succ']
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
    omega

theorem two_pow_fieldWidth_lt {α : Type*} [Finite α] [Nonempty α] :
    2 ^ fieldWidth α < 2 * Nat.card α := by
  have h₁ : 0 < Nat.card α := Nat.card_pos
  rcases Nat.lt_or_ge 1 (Nat.card α) with h | h
  · have hlt := Nat.pow_pred_clog_lt_self 2 h
    have hpos : 1 ≤ Nat.clog 2 (Nat.card α) := Nat.clog_pos one_lt_two h
    have h₂ : 2 ^ fieldWidth α = 2 * 2 ^ (Nat.clog 2 (Nat.card α)).pred := by
      rw [← pow_succ', Nat.pred_eq_sub_one]
      exact congrArg (2 ^ ·) (Nat.sub_add_cancel hpos).symm
    omega
  · have : fieldWidth α = 0 := by rw [fieldWidth]; exact Nat.clog_of_right_le_one h 2
    rw [this]
    omega

/-- "`∏_{i,j} |A_{i,j}| < 2^(B+1)`. Sending one index per tuple costs `∑_{i,j} ⌈log |A_{i,j}|⌉ <
B+1+2r`." The inequality is weak here in order to allow `r = 0`. -/
theorem cost_fixedFields_publicRounds_le (E : Encoding D.Transcript) :
    D.publicRounds.fixedFields.cost ≤ E.cost + 1 + 2 * O.height := by
  refine maxLength_le fun h => ?_
  refine (D.length_fieldBits_rounds _ _ h).trans_le ?_
  have hcard : ∏ j ∈ Finset.range O.height,
      Nat.card (D.Tuple .pos (1 + j)) * Nat.card (D.Tuple .neg (1 + j)) ≤ 2 ^ (E.cost + 1) := by
    rw [← D.card_path_rounds]
    refine (Nat.card_le_card_of_injective _ D.ofPath_injective).trans ?_
    exact E.card_le.trans (Nat.sub_le _ _)
  refine (Nat.pow_le_pow_iff_right one_lt_two).mp ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  calc ∏ j ∈ Finset.range O.height, 2 ^ (fieldWidth (D.Tuple .pos (1 + j)) +
        fieldWidth (D.Tuple .neg (1 + j)))
      ≤ ∏ j ∈ Finset.range O.height, 4 * (Nat.card (D.Tuple .pos (1 + j)) *
          Nat.card (D.Tuple .neg (1 + j))) := by
        refine Finset.prod_le_prod fun j _ => ?_
        rw [pow_add]
        refine (Nat.mul_le_mul two_pow_fieldWidth_lt.le two_pow_fieldWidth_lt.le).trans_eq ?_
        ring
    _ = 4 ^ O.height * ∏ j ∈ Finset.range O.height, (Nat.card (D.Tuple .pos (1 + j)) *
          Nat.card (D.Tuple .neg (1 + j))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    _ ≤ 4 ^ O.height * 2 ^ (E.cost + 1) := Nat.mul_le_mul_left _ hcard
    _ = 2 ^ (E.cost + 1 + 2 * O.height) := by
        rw [show 4 = 2 ^ 2 from rfl, ← pow_mul, ← pow_add, Nat.add_comm]

/-! ### Proposition A.2 and full disclosure on a round order -/

/-- The public plan that carries out a local plan. -/
noncomputable def toPublic {i : Advocate} (p : D.Plan i) : D.publicRounds.Plan i :=
  D.publicPlan p O.height 1 fun _ => Classical.arbitrary _

/-- "This defines a local opponent `R(p, τ)` reproducing the transcript by induction on rank." It
depends on the plan `p` that it plays against. -/
theorem exists_replay {i : Advocate} (p : D.Plan i) (τ : D.publicRounds.Plan i.opp) :
    ∃ q : D.Plan i.opp, transcript (Advocate.pair i p q) =
      D.ofPath (D.run _ _ (Advocate.pair (P := fun i => D.publicRounds.Plan i) i
        (D.toPublic p) τ)) := by
  let P : ∀ i, D.publicRounds.Plan i :=
    Advocate.pair (P := fun i => D.publicRounds.Plan i) i (D.toPublic p) τ
  have hP : P i = D.toPublic p := Advocate.pair_self (P := fun i => D.publicRounds.Plan i) i _ _
  let q : D.Plan i.opp := fun e _ => D.ofPath (D.run _ _ P) e
  refine ⟨q, (IsPlay.eq_transcript fun e => ?_).symm⟩
  have hother (j : Advocate) (hj : j ≠ i) (e : {e : O // O.owner e = j}) (u : D.Query e) :
      Advocate.pair i p q j e u = D.ofPath (D.run _ _ P) e := by
    cases i <;> cases j <;> first | exact absurd rfl hj | rfl
  by_cases he : O.owner e = i
  · subst he
    refine (D.ofPath_publicPlan p P hP e rfl).trans ?_
    exact (congrFun (congrFun (Advocate.pair_self (P := D.Plan) _ p q) _) _).symm
  · exact (hother _ he ⟨e, rfl⟩ _).symm

end Debate

/-- A policy carried to another protocol keeps its guarantee if every pure opponent there is matched
by a pure opponent here, whatever the plan drawn. -/
theorem Protocol.SecuresWith.map {N : ℕ} {P P' : Protocol N} {z : Word N} {i : Advocate} {b : Bool}
    {ε : ℝ} {μ : PMF (P.Plan i)} (h : P.SecuresWith z i b ε μ) (φ : P.Plan i → P'.Plan i)
    (hφ : ∀ q' : P'.Plan i.opp, ∃ q : P.Plan i.opp, ∀ p,
      P'.verdict z (Advocate.pair i (φ p) q') = P.verdict z (Advocate.pair i p q)) :
    P'.SecuresWith z i b ε (μ.map φ) := by
  rw [Protocol.securesWith_iff_pure] at h ⊢
  intro q'
  obtain ⟨q, hq⟩ := hφ q'
  refine le_trans (le_of_eq ?_) (h q)
  rw [Protocol.Pr_outcome, Protocol.Pr_outcome, expect_map]
  simp only [expect_pure, hq]

/-- "At zero error each support point of an honest mixture beats every pure opponent, since any
failure there has positive mass." -/
theorem Protocol.SecuresWith.of_mem_support {N : ℕ} {P : Protocol N} {z : Word N} {i : Advocate}
    {b : Bool} {μ : PMF (P.Plan i)} (h : P.SecuresWith z i b 0 μ) {p : P.Plan i}
    (hp : p ∈ μ.support) (q : P.Plan i.opp) :
    Pr (P.verdict z (Advocate.pair i p q)) {v | v ≠ b} = 0 := by
  have := Fintype.ofFinite (P.Plan i)
  have hq := (Protocol.securesWith_iff_pure P).mp h q
  rw [Protocol.Pr_outcome, expect_eq_sum] at hq
  simp only [expect_pure] at hq
  have hterm := Finset.single_le_sum (f := fun p => (μ p).toReal *
    Pr (P.verdict z (Advocate.pair i p q)) {v | v ≠ b})
    (fun p _ => mul_nonneg ENNReal.toReal_nonneg (Pr_nonneg _ _)) (Finset.mem_univ p)
  have hpos : 0 < (μ p).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hp) (μ.apply_ne_top p)
  have := hterm.trans hq
  exact le_antisymm (nonpos_of_mul_nonpos_right this hpos) (Pr_nonneg _ _)

namespace Debate

open PublicDebate

variable {O : LabelledOrder} {D : Debate O} {N : ℕ}

/-- **Proposition A.2** (replay against a fixed plan), the simulation. "At zero error a debate of
height `r` has a public simultaneous simulation in `r` rounds." The judge is the same, applied to
the transcript. Costs are treated in `cost_publicBits_le` and `cost_fixedFields_publicRounds_le`. -/
theorem secures_publicRounds_of_exact (J : RandomJudge D.Transcript N) {z : Word N} {i : Advocate}
    {b : Bool} (h : (D.protocol J).Secures z i b 0) :
    (D.publicRounds.protocol (D.publicJudge J)).Secures z i b 0 := by
  obtain ⟨μ, hμ⟩ := h
  obtain ⟨p, hp⟩ := μ.support_nonempty
  refine ⟨PMF.pure (D.toPublic p), (Protocol.securesWith_iff_pure _).mpr fun τ => le_of_eq ?_⟩
  rw [Protocol.Pr_outcome]
  refine (expect_pure _ _).trans ((expect_pure _ _).trans ?_)
  obtain ⟨q, hq⟩ := D.exists_replay p τ
  have h := hμ.of_mem_support hp q
  refine Eq.trans ?_ h
  refine congrArg (Pr · _) ((D.verdict_publicRounds J z _).trans ?_)
  exact (congrArg (J.verdict z) hq).symm

/-- **Proposition A.2** for either notion of correctness with `ε = 0`. -/
theorem correct_publicRounds_of_exact {J : RandomJudge D.Transcript N} {f : Problem N}
    (h : (D.protocol J).Correct f 0) :
    (D.publicRounds.protocol (D.publicJudge J)).Correct f 0 :=
  fun z i => secures_publicRounds_of_exact J (h z i)

theorem directional_publicRounds_of_exact {J : RandomJudge D.Transcript N} {f : Problem N}
    (h : (D.protocol J).Directional f 0) :
    (D.publicRounds.protocol (D.publicJudge J)).Directional f 0 :=
  fun z => ⟨fun hz => secures_publicRounds_of_exact J ((h z).1 hz),
    fun hz => secures_publicRounds_of_exact J ((h z).2 hz)⟩

/-! ### Full disclosure on a round order -/

open scoped Classical in
/-- Extend the reports in the past of `e` to a transcript. -/
noncomputable def extend (D : Debate O) (e : O) (u : D.Reports (O.past e)) : D.Transcript :=
  fun d => if h : d < e then u ⟨d, h⟩ else Classical.arbitrary _

theorem extend_before (m : D.Transcript) {d e : O} (h : d < e) :
    D.extend e (D.before m e) d = m d := dite_eq_left h

section FullDisclosure

variable {M : O → Type} [∀ e, Finite (M e)] [∀ e, Nonempty (M e)]

/-- "A function to a product is a tuple of functions with common domain." A public plan as a local
plan when every event sees all reports of smaller rank. -/
noncomputable def localPlan {i : Advocate} (τ : (fullDisclosure O M).publicRounds.Plan i) :
    (fullDisclosure O M).Plan i := fun e u =>
  (fullDisclosure O M).follow O.height 1 τ ((fullDisclosure O M).extend e u) e

/-- "Under `q^Pub`, grouping each owner's reports in each layer gives exactly" the public debate of
the ranks. The local plan obtained from a public plan does not depend on the plan it meets. -/
theorem transcript_localPlan (hround : ∀ d e : O, O.rank d < O.rank e → d < e) {i : Advocate}
    (p : (fullDisclosure O M).Plan i) (τ : (fullDisclosure O M).publicRounds.Plan i.opp) :
    transcript (Advocate.pair i p (localPlan τ)) = (fullDisclosure O M).ofPath
      ((fullDisclosure O M).run _ _ (Advocate.pair
        (P := fun i => (fullDisclosure O M).publicRounds.Plan i) i
          ((fullDisclosure O M).toPublic p) τ)) := by
  let D := fullDisclosure O M
  let P : ∀ i, D.publicRounds.Plan i :=
    Advocate.pair (P := fun i => D.publicRounds.Plan i) i (D.toPublic p) τ
  have hP : P i = D.toPublic p := Advocate.pair_self (P := fun i => D.publicRounds.Plan i) i _ _
  have hP' : P i.opp = τ := Advocate.pair_opp (P := fun i => D.publicRounds.Plan i) i _ _
  refine (IsPlay.eq_transcript fun e => ?_).symm
  have hopp (e : {e : O // O.owner e = i.opp}) : D.ofPath (D.run _ _ P) e =
      localPlan τ e (D.query e (D.before (D.ofPath (D.run _ _ P)) e)) := by
    refine (D.ofPath_run P i.opp e).trans ?_
    rw [hP']
    exact D.follow_congr (fun d hd => (extend_before _ (hround _ _ hd)).symm) _ _ τ
      (LabelledOrder.rank_pos _)
  have hother (j : Advocate) (hj : j ≠ i) (e : {e : O // O.owner e = j}) :
      D.ofPath (D.run _ _ P) e = Advocate.pair (P := D.Plan) i p (localPlan τ) j e
        (D.query e (D.before (D.ofPath (D.run _ _ P)) e)) := by
    cases i <;> cases j <;> first | exact absurd rfl hj | exact hopp e
  by_cases he : O.owner e = i
  · subst he
    refine (D.ofPath_publicPlan p P hP e rfl).trans ?_
    exact (congrFun (congrFun (Advocate.pair_self (P := D.Plan) _ p (localPlan τ)) _) _).symm
  · exact hother _ he ⟨e, rfl⟩

/-- A debate with full disclosure of the past on a round order transfers to the public debate of its
ranks, at any error. -/
theorem secures_publicRounds (hround : ∀ d e : O, O.rank d < O.rank e → d < e)
    (J : RandomJudge (fullDisclosure O M).Transcript N) {z : Word N} {i : Advocate} {b : Bool}
    {ε : ℝ} (h : ((fullDisclosure O M).protocol J).Secures z i b ε) :
    ((fullDisclosure O M).publicRounds.protocol ((fullDisclosure O M).publicJudge J)).Secures
      z i b ε := by
  obtain ⟨μ, hμ⟩ := h
  refine ⟨_, hμ.map (P' := (fullDisclosure O M).publicRounds.protocol
    ((fullDisclosure O M).publicJudge J)) (fullDisclosure O M).toPublic
      fun τ => ⟨localPlan τ, fun p => ?_⟩⟩
  refine ((fullDisclosure O M).verdict_publicRounds J z _).trans ?_
  exact congrArg (J.verdict z) (transcript_localPlan hround p τ).symm

theorem directional_publicRounds (hround : ∀ d e : O, O.rank d < O.rank e → d < e)
    {J : RandomJudge (fullDisclosure O M).Transcript N} {f : Problem N} {ε : ℝ}
    (h : ((fullDisclosure O M).protocol J).Directional f ε) :
    ((fullDisclosure O M).publicRounds.protocol ((fullDisclosure O M).publicJudge J)).Directional
      f ε :=
  fun z => ⟨fun hz => secures_publicRounds hround J ((h z).1 hz),
    fun hz => secures_publicRounds hround J ((h z).2 hz)⟩

end FullDisclosure

end Debate

end TrulyConcurrentDebate
