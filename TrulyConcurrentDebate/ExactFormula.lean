module

public import TrulyConcurrentDebate.Replay
public import TrulyConcurrentDebate.Sensitivity

/-!
# From an exact public debate to a formula

The first step of the zero-error proof in Appendix A. "Replay `r` rounds in `r + 1` speeches." At
zero error the two messages of a round can be sent one after the other. Odd rounds are played in the
order `+, −` and even rounds in the order `−, +`, so that successive moves of the same speaker at a
round boundary merge. Choices of `+` become ORs and choices of `−` become ANDs.
-/

@[expose] public section

namespace TrulyConcurrentDebate

namespace Source

variable {n : ℕ}

/-- The literal or constant that returns the verdict of one read at `j` with the rule `g`. -/
def ofRule (r : Fin n × (Bool → Bool)) : Source n :=
  if r.2 true = r.2 false then const (r.2 true) else bit r.1 (r.2 false)

theorem eval_ofRule (r : Fin n × (Bool → Bool)) (z : Word n) :
    (ofRule r).eval z = r.2 (z r.1) := by
  rw [ofRule]
  split_ifs with h
  · cases hz : z r.1
    · exact h
    · rfl
  · cases hz : z r.1 <;> cases h₀ : r.2 false <;> cases h₁ : r.2 true <;>
      simp_all [eval]

end Source

namespace PublicDebate

/-! ### A table of public draws -/

/-- Every draw in the table has positive probability. -/
def Drawn : {r : ℕ} → (D : PublicDebate r) → D.Table → Prop
  | _, stop, _ => True
  | _, round _ _ next, t => ∀ a b, Drawn (next a b) (t a b)
  | _, lottery _ law next, t => t.1 ∈ law.support ∧ ∀ ω, Drawn (next ω) (t.2 ω)

/-- "Pre-sample a public draw at each history." -/
theorem exists_drawn : {r : ℕ} → (D : PublicDebate r) → ∃ t, D.Drawn t
  | _, stop => ⟨(), by simp only [Drawn]⟩
  | _, round _ _ next => by
    choose t ht using fun a b => exists_drawn (next a b)
    exact ⟨t, by simpa only [Drawn] using ht⟩
  | _, lottery _ law next => by
    choose t ht using fun ω => exists_drawn (next ω)
    obtain ⟨ω, hω⟩ := law.support_nonempty
    exact ⟨⟨ω, t⟩, by simpa only [Drawn] using ⟨hω, ht⟩⟩

/-! ### Moves made in turn -/

/-- The game in which the two messages of each round are sent one after the other, with the draws
of the table. Advocate `i` speaks first in the first round, and the order alternates. The choices of
`+` are ORs and those of `−` are ANDs. -/
def InTurn : (i : Advocate) → {r : ℕ} → (D : PublicDebate r) → D.Table → (D.Path → Prop) → Prop
  | _, _, stop, _, S => S ()
  | i, _, round A C next, t, S =>
    Gate i.answer fun m : Menu A C i => Gate i.opp.answer fun m' : Menu A C i.opp =>
      InTurn i.opp (next (Advocate.pair (P := Menu A C) i m m' .pos)
        (Advocate.pair (P := Menu A C) i m m' .neg)) (t _ _) fun h => S ⟨_, _, h⟩
  | i, _, lottery _ _ next, t, S => InTurn i (next t.1) (t.2 t.1) fun h => S ⟨t.1, h⟩

theorem exists_extension {A C : Type} {P : A → C → Type} [∀ a b, Nonempty (P a b)] (a : A) (b : C)
    (x : P a b) : ∃ f : ∀ a b, P a b, f a b = x := by
  classical
  refine ⟨Function.update (fun a b => Classical.arbitrary (P a b)) a
    (Function.update (fun b => Classical.arbitrary (P a b)) b x), ?_⟩
  simp

theorem mem_support_play_round {r : ℕ} {A C : Type} [Finite A] [Nonempty A] [Finite C] [Nonempty C]
    {next : A → C → PublicDebate r} {p : ∀ i, Plan i (round A C next)} {a : A} {b : C}
    {h : (next a b).Path} (ha : (p .pos).1 = a) (hb : (p .neg).1 = b)
    (hh : h ∈ (play (next a b) fun i => (p i).2 a b).support) :
    (⟨a, b, h⟩ : (round A C next).Path) ∈ (play (round A C next) p).support := by
  subst ha hb
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨h, hh, rfl⟩

/-- "The honest plan ignores the extra information." A plan of `j` that wins against every plan of
the opponent also wins when the messages are sent in turn. -/
theorem inTurn_iff (j : Advocate) : {r : ℕ} → (D : PublicDebate r) → {t : D.Table} → D.Drawn t →
    {S : D.Path → Prop} → (p : D.Plan j) →
    (∀ q : D.Plan j.opp, ∀ h ∈ (D.play (Advocate.pair (P := fun i => D.Plan i) j p q)).support,
      S h ↔ j.answer = true) → ∀ i, D.InTurn i t S ↔ j.answer = true
  | _, stop, _, _, S, _, h, i => by
    simpa only [InTurn] using h () () (by simp [play])
  | _, round A C next, t, ht, S, p, h, i => by
    simp only [Drawn] at ht
    have key (m' : Menu A C j.opp) (i : Advocate) :
        InTurn i (next (Advocate.pair (P := Menu A C) j p.1 m' .pos)
          (Advocate.pair (P := Menu A C) j p.1 m' .neg)) (t _ _) (fun h => S ⟨_, _, h⟩) ↔
            j.answer = true := by
      refine inTurn_iff j _ (ht _ _) (p.2 _ _) (fun q h' hh' => ?_) i
      obtain ⟨q', hq'⟩ := exists_extension (P := fun a b => Plan j.opp (next a b)) _ _ q
      refine h (m', q') ⟨_, _, h'⟩ (mem_support_play_round ?_ ?_ ?_)
      · cases j <;> rfl
      · cases j <;> rfl
      · refine (congrArg (fun p => h' ∈ (play _ p).support) (funext fun k => ?_)).mpr hh'
        cases j <;> cases k <;> first | rfl | exact hq'
    simp only [InTurn]
    cases j <;> cases i
    · exact iff_of_true (gate_true.mpr ⟨p.1, gate_false.mpr fun m' => (key m' .neg).mpr rfl⟩) rfl
    · exact iff_of_true (gate_false.mpr fun m' => gate_true.mpr ⟨p.1, (key m' .pos).mpr rfl⟩) rfl
    · refine iff_of_false (fun h' => ?_) Bool.false_ne_true
      obtain ⟨m', hm'⟩ := gate_true.mp h'
      exact Bool.false_ne_true ((key m' .neg).mp (gate_false.mp hm' p.1))
    · refine iff_of_false (fun h' => ?_) Bool.false_ne_true
      obtain ⟨m', hm'⟩ := gate_true.mp (gate_false.mp h' p.1)
      exact Bool.false_ne_true ((key m' .pos).mp hm')
  | _, lottery _ law next, t, ht, S, p, h, i => by
    simp only [Drawn] at ht
    simp only [InTurn]
    refine inTurn_iff j _ (ht.2 t.1) (p t.1) (fun q h' hh' => ?_) i
    classical
    obtain ⟨q', hq'⟩ : ∃ f : ∀ ω, Plan j.opp (next ω), f t.1 = q :=
      ⟨Function.update (fun ω => Classical.arbitrary _) t.1 q, Function.update_self _ _ _⟩
    refine h q' ⟨t.1, h'⟩ ?_
    refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨t.1, ht.1, ?_⟩
    refine (PMF.mem_support_map_iff _ _ _).mpr ⟨h', ?_, rfl⟩
    refine (congrArg (fun p => h' ∈ (play _ p).support) (funext fun k => ?_)).mpr hh'
    cases j <;> cases k <;> first | rfl | exact hq'

/-! ### Counting the gates -/

/-- "The leaves are literals or constants indexed by distinct paid transcripts." -/
theorem ncard_agrees_round {r : ℕ} {A C : Type} [Fintype A] [Nonempty A] [Fintype C] [Nonempty C]
    (next : A → C → PublicDebate r) (t : (round A C next).Table) :
    {h | (round A C next).Agrees t h}.ncard =
      ∑ a, ∑ b, {h | (next a b).Agrees (t a b) h}.ncard := by
  let e : {h | (round A C next).Agrees t h} ≃
      Σ (a : A) (b : C), {h | (next a b).Agrees (t a b) h} :=
    { toFun h := ⟨h.val.1, h.val.2.1, h.val.2.2, h.property⟩
      invFun h := ⟨⟨h.1, h.2.1, h.2.2.val⟩, h.2.2.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_sigma]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Nat.card_sigma]
  rfl

theorem ncard_agrees_lottery {r : ℕ} {Ω : Type} [Finite Ω] (law : PMF Ω)
    (next : Ω → PublicDebate r) (t : (lottery Ω law next).Table) :
    {h | (lottery Ω law next).Agrees t h}.ncard =
      {h | (next t.1).Agrees (t.2 t.1) h}.ncard := by
  let e : {h | (next t.1).Agrees (t.2 t.1) h} → {h | (lottery Ω law next).Agrees t h} :=
    fun h => ⟨⟨t.1, h.val⟩, rfl, h.property⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine (Nat.card_eq_of_bijective e ⟨fun h h' hh => ?_, ?_⟩).symm
  · have := congrArg Subtype.val hh
    simp only [e, Sigma.mk.injEq, heq_eq_eq, true_and] at this
    exact Subtype.ext this
  · rintro ⟨⟨ω, h⟩, hω, hh⟩
    cases hω
    exact ⟨⟨h, hh⟩, rfl⟩

theorem ncard_agrees_pos : {r : ℕ} → (D : PublicDebate r) → (t : D.Table) →
    1 ≤ {h | D.Agrees t h}.ncard
  | _, stop, _ => by
    refine (Set.ncard_pos (Set.toFinite _)).mpr ⟨(), ?_⟩
    simp only [Set.mem_ofPred_eq, Agrees]
  | _, round A C next, t => by
    have := Fintype.ofFinite A
    have := Fintype.ofFinite C
    obtain ⟨a⟩ := ‹Nonempty A›
    obtain ⟨b⟩ := ‹Nonempty C›
    rw [ncard_agrees_round]
    refine (ncard_agrees_pos (next a b) (t a b)).trans ?_
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
    exact Finset.single_le_sum (f := fun b => {h | (next a b).Agrees (t a b) h}.ncard)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  | _, lottery _ law next, t => by
    rw [ncard_agrees_lottery]
    exact ncard_agrees_pos _ _

/-- The inputs of the top gate of the formula. "Merge the two successive moves of the same speaker
at each round boundary into one choice of a legal pair." -/
theorem exists_inputs {N : ℕ} (i : Advocate) : {r : ℕ} → (D : PublicDebate r) → (t : D.Table) →
    (G : D.Path → Source N) → ∃ (ι : Type) (_ : Fintype ι) (φ : ι → WideFormula N),
      (∀ k, (φ k).depth ≤ r) ∧ ∑ k, (φ k).size ≤ r * {h | D.Agrees t h}.ncard ∧
        ∀ z, (Gate i.answer fun k => (φ k).Eval z) ↔ D.InTurn i t fun h => (G h).eval z = true
  | r, stop, t, G => by
    refine ⟨Unit, inferInstance, fun _ => .leaf (G ()), fun _ => Nat.zero_le _, ?_, fun z => ?_⟩
    · simp [WideFormula.size]
    · simp only [WideFormula.Eval, InTurn]
      exact gate_unit _
  | r + 1, round A C next, t, G => by
    have := Fintype.ofFinite A
    have := Fintype.ofFinite C
    have (i : Advocate) : Fintype (Menu A C i) := by cases i <;> assumption
    let a (m : Menu A C i) (m' : Menu A C i.opp) : A := Advocate.pair (P := Menu A C) i m m' .pos
    let b (m : Menu A C i) (m' : Menu A C i.opp) : C := Advocate.pair (P := Menu A C) i m m' .neg
    let L (m : Menu A C i) (m' : Menu A C i.opp) : ℕ :=
      {h | (next (a m m') (b m m')).Agrees (t _ _) h}.ncard
    have hL : ∑ m, ∑ m', L m m' = {h | (round A C next).Agrees t h}.ncard := by
      rw [ncard_agrees_round]
      cases i
      · exact Finset.sum_congr (by ext; simp) fun a _ =>
          Finset.sum_congr (by ext; simp) fun b _ => rfl
      · refine Eq.trans ?_ Finset.sum_comm
        exact Finset.sum_congr (by ext; simp) fun a _ =>
          Finset.sum_congr (by ext; simp) fun b _ => rfl
    choose κ hκ φ hdepth hsize heval using fun m m' =>
      exists_inputs i.opp (next (a m m') (b m m')) (t _ _) fun h => G ⟨_, _, h⟩
    refine ⟨Menu A C i, inferInstance, fun m => .gate i.opp.answer (Σ m', κ m m')
      fun x => φ m x.1 x.2, fun m => ?_, ?_, fun z => ?_⟩
    · rw [WideFormula.depth, add_comm]
      exact Nat.add_le_add_right (Finset.sup_le fun x _ => hdepth m x.1 x.2) 1
    · rw [← hL, Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [WideFormula.size, Fintype.sum_sigma, add_comm, Nat.succ_mul]
      refine Nat.add_le_add ?_ ?_
      · rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun m' _ => hsize m m'
      · obtain ⟨m'⟩ : Nonempty (Menu A C i.opp) := by cases i <;> infer_instance
        exact (ncard_agrees_pos _ _).trans
          (Finset.single_le_sum (f := L m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ m'))
    · simp only [WideFormula.Eval, InTurn]
      refine gate_congr fun m => ?_
      refine (gate_sigma fun m' k => (φ m m' k).Eval z).trans ?_
      exact gate_congr fun m' => heval m m' z
  | r, lottery _ _ next, t, G => by
    obtain ⟨ι, hι, φ, hdepth, hsize, heval⟩ :=
      exists_inputs i (next t.1) (t.2 t.1) fun h => G ⟨t.1, h⟩
    refine ⟨ι, hι, φ, hdepth, ?_, heval⟩
    rw [ncard_agrees_lottery]
    exact hsize

/-- An event that contains a possible outcome has positive probability. -/
theorem _root_.TrulyConcurrentDebate.Pr_pos {α : Type*} {μ : PMF α} {s : Set α} {a : α}
    (ha : a ∈ μ.support) (hs : a ∈ s) : 0 < Pr μ s := by
  have huniv : μ.toOuterMeasure Set.univ = 1 :=
    (μ.toOuterMeasure_apply_eq_one_iff _).mpr (Set.subset_univ _)
  have hle : μ.toOuterMeasure s ≤ 1 :=
    (MeasureTheory.measure_mono (Set.subset_univ s)).trans_eq huniv
  refine ENNReal.toReal_pos (fun h => ?_) (ne_top_of_le_ne_top ENNReal.one_ne_top hle)
  exact Set.disjoint_left.mp ((μ.toOuterMeasure_apply_eq_zero_iff s).mp h) ha hs

variable {r N : ℕ} {D : PublicDebate r} {J : RandomJudge D.Path N} {f : Problem N}

/-- "At zero error each support plan of a directional witness wins against every pure opponent on
every positive-probability table. A single failure would have positive mass." Here `G` is a choice
of one terminal address and rule at each leaf. -/
theorem exists_winning_plan {z : Word N} {j : Advocate} {b : Bool}
    (h : (D.protocol J).Secures z j b 0) {G : D.Path → Fin N × (Bool → Bool)}
    (hG : ∀ h, G h ∈ (J h).support) : ∃ p : D.Plan j, ∀ q : D.Plan j.opp,
      ∀ h ∈ (D.play (Advocate.pair (P := fun i => D.Plan i) j p q)).support,
        (G h).2 (z (G h).1) = b := by
  obtain ⟨μ, hμ⟩ := h
  obtain ⟨p, hp⟩ := μ.support_nonempty
  refine ⟨p, fun q h hh => ?_⟩
  have hzero := Protocol.SecuresWith.of_mem_support (P := D.protocol J) hμ hp q
  by_contra hne
  refine (Pr_pos (a := (G h).2 (z (G h).1)) ?_ hne).ne' hzero
  refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨h, ?_, ?_⟩
  · exact hh
  · exact (PMF.mem_support_map_iff _ _ _).mpr ⟨G h, hG h, rfl⟩

/-- **The replay step of the zero-error proof.** An exact public debate with at most `r` rounds and
cost `B` gives a formula that "computes `f` on the promise". "The formula has depth at most `r+1`
and at most `s = (r+1)(2^(B+1) − 1)` gates." Public lotteries and private terminal randomness are
allowed, and only the directional guarantee is needed. -/
theorem exists_formula (E : D.PaidBits) (h : (D.protocol J).Directional f 0) :
    ∃ φ : WideFormula N, φ.depth ≤ r + 1 ∧ φ.size ≤ (r + 1) * (2 ^ (E.cost + 1) - 1) ∧
      ∀ z : f.promise, φ.Eval z.val ↔ f.decision z = true := by
  obtain ⟨t, ht⟩ := D.exists_drawn
  choose G hG using fun h => (J h).support_nonempty
  obtain ⟨ι, hι, φ, hdepth, hsize, heval⟩ := D.exists_inputs .pos t fun h => Source.ofRule (G h)
  refine ⟨.gate true ι φ, ?_, ?_, fun z => ?_⟩
  · rw [WideFormula.depth, add_comm]
    exact Nat.add_le_add_right (Finset.sup_le fun k _ => hdepth k) 1
  · have h₁ := D.ncard_agrees_pos t
    have h₂ := E.ncard_le t
    calc 1 + ∑ k, (φ k).size ≤ {h | D.Agrees t h}.ncard + r * {h | D.Agrees t h}.ncard :=
          Nat.add_le_add h₁ hsize
      _ = (r + 1) * {h | D.Agrees t h}.ncard := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h₂
  · refine (heval z.val).trans ?_
    simp only [Source.eval_ofRule]
    cases hz : f.decision z with
    | true =>
      obtain ⟨p, hp⟩ := exists_winning_plan ((h z).1 hz) hG
      exact inTurn_iff .pos D ht p (fun q h hh => iff_of_true (hp q h hh) rfl) .pos
    | false =>
      obtain ⟨p, hp⟩ := exists_winning_plan ((h z).2 hz) hG
      exact inTurn_iff .neg D ht p (fun q h hh => by rw [hp q h hh]; rfl) .pos

end PublicDebate

end TrulyConcurrentDebate
