module

public import TrulyConcurrentDebate.Judge
public import Mathlib.Data.ENat.Lattice

/-!
# Public simultaneous debates

Definition 2.4, with the public lotteries described after it. A debate is given as a tree whose
nodes are the public histories, so that menus and draws may depend on the history. A plan answers
at every history and a play is a path to a leaf.
-/

@[expose] public section

namespace TrulyConcurrentDebate

/-- **Definition 2.4**. A public simultaneous debate with at most `r` rounds. Each node is a public
history `h`, and the subtree above it is what remains to be played. -/
inductive PublicDebate : ℕ → Type 1
  /-- Play is over and the judge decides. -/
  | stop {r : ℕ} : PublicDebate r
  /-- The advocates simultaneously choose `a` and `b` from the menus `A_h` of `+` and `C_h` of `−`.
  Play continues from the history `hab`. -/
  | round {r : ℕ} (A C : Type) [Finite A] [Nonempty A] [Finite C] [Nonempty C]
      (next : A → C → PublicDebate r) : PublicDebate (r + 1)
  /-- A free finite public draw, with law determined by the public history. The basic model has
  none (`PublicDebate.IsBasic`). -/
  | lottery {r : ℕ} (Ω : Type) [Finite Ω] (law : PMF Ω) (next : Ω → PublicDebate r) :
      PublicDebate r

namespace PublicDebate

/-- The basic model has no public lotteries. The only random choices are the private draws of
plans. -/
def IsBasic : {r : ℕ} → PublicDebate r → Prop
  | _, stop => True
  | _, round _ _ next => ∀ a b, IsBasic (next a b)
  | _, lottery _ _ _ => False

/-- The complete public histories, including the public draws. -/
@[reducible] def Path : {r : ℕ} → PublicDebate r → Type
  | _, stop => Unit
  | _, round A C next => Σ (a : A) (b : C), Path (next a b)
  | _, lottery Ω _ next => Σ ω : Ω, Path (next ω)

/-- The menu of advocate `i` at a history with menus `A` for `+` and `C` for `−`. -/
@[reducible] def Menu (A C : Type) : Advocate → Type
  | .pos => A
  | .neg => C

/-- A pure policy of `i` prescribes a message at every history. It sees the earlier messages and
draws, but not the other's present choice. -/
def Plan (i : Advocate) : {r : ℕ} → PublicDebate r → Type
  | _, stop => Unit
  | _, round A C next => Menu A C i × ∀ a b, Plan i (next a b)
  | _, lottery Ω _ next => ∀ ω : Ω, Plan i (next ω)

instance finite_path : {r : ℕ} → (D : PublicDebate r) → Finite D.Path
  | _, stop => inferInstanceAs (Finite Unit)
  | _, round A C next =>
    have := fun a b => finite_path (next a b)
    inferInstanceAs (Finite (Σ (a : A) (b : C), Path (next a b)))
  | _, lottery Ω _ next =>
    have := fun ω => finite_path (next ω)
    inferInstanceAs (Finite (Σ ω : Ω, Path (next ω)))

instance finite_plan (i : Advocate) : {r : ℕ} → (D : PublicDebate r) → Finite (D.Plan i)
  | _, stop => inferInstanceAs (Finite Unit)
  | _, round A C next =>
    have := fun a b => finite_plan i (next a b)
    have : Finite (Menu A C i) := by cases i <;> infer_instance
    inferInstanceAs (Finite (Menu A C i × ∀ a b, Plan i (next a b)))
  | _, lottery Ω _ next =>
    have := fun ω => finite_plan i (next ω)
    inferInstanceAs (Finite (∀ ω : Ω, Plan i (next ω)))

instance nonempty_plan (i : Advocate) : {r : ℕ} → (D : PublicDebate r) → Nonempty (D.Plan i)
  | _, stop => inferInstanceAs (Nonempty Unit)
  | _, round A C next =>
    have := fun a b => nonempty_plan i (next a b)
    have : Nonempty (Menu A C i) := by cases i <;> infer_instance
    inferInstanceAs (Nonempty (Menu A C i × ∀ a b, Plan i (next a b)))
  | _, lottery Ω _ next =>
    have := fun ω => nonempty_plan i (next ω)
    inferInstanceAs (Nonempty (∀ ω : Ω, Plan i (next ω)))

/-- The law of the play under a pair of plans. Only the lotteries are random. -/
noncomputable def play : {r : ℕ} → (D : PublicDebate r) → (∀ i, D.Plan i) → PMF D.Path
  | _, stop, _ => PMF.pure ()
  | _, round _ _ next, p =>
    (play (next (p .pos).1 (p .neg).1) fun i => (p i).2 (p .pos).1 (p .neg).1).map
      fun h => ⟨(p .pos).1, (p .neg).1, h⟩
  | _, lottery _ law next, p => law.bind fun ω => (play (next ω) fun i => p i ω).map fun h => ⟨ω, h⟩

/-- In the basic model a pair of plans determines the play. -/
theorem IsBasic.exists_play_eq : {r : ℕ} → (D : PublicDebate r) → D.IsBasic →
    ∀ p : ∀ i, D.Plan i, ∃ h, D.play p = PMF.pure h
  | _, stop, _, _ => ⟨(), rfl⟩
  | _, round _ _ next, hD, p => by
    obtain ⟨h, hh⟩ := exists_play_eq (next (p .pos).1 (p .neg).1) (hD _ _)
      fun i => (p i).2 (p .pos).1 (p .neg).1
    exact ⟨⟨(p .pos).1, (p .neg).1, h⟩, (congrArg (PMF.map _) hh).trans (PMF.pure_map _ _)⟩
  | _, lottery _ _ _, hD, _ => hD.elim

/-! ### Communication cost -/

/-- A choice of "one draw at each possible public history". -/
@[reducible] def Table : {r : ℕ} → PublicDebate r → Type
  | _, stop => Unit
  | _, round _ _ next => ∀ a b, Table (next a b)
  | _, lottery Ω _ next => Ω × ∀ ω, Table (next ω)

/-- The public draws along a play are those in the table. -/
def Agrees : {r : ℕ} → (D : PublicDebate r) → D.Table → D.Path → Prop
  | _, stop, _, _ => True
  | _, round _ _ next, t, h => Agrees (next h.1 h.2.1) (t h.1 h.2.1) h.2.2
  | _, lottery _ _ next, t, h => t.1 = h.1 ∧ Agrees (next h.1) (t.2 h.1) h.2

theorem nonempty_table : {r : ℕ} → (D : PublicDebate r) → Nonempty D.Table
  | _, stop => ⟨()⟩
  | _, round _ _ next => ⟨fun a b => Classical.choice (nonempty_table (next a b))⟩
  | _, lottery _ law next =>
    ⟨law.support_nonempty.some, fun ω => Classical.choice (nonempty_table (next ω))⟩

/-- Every play agrees with some table. -/
theorem exists_agrees : {r : ℕ} → (D : PublicDebate r) → ∀ h : D.Path, ∃ t, D.Agrees t h
  | _, stop, _ => ⟨(), by simp only [Agrees]⟩
  | _, round _ _ next, h => by
    classical
    obtain ⟨a, b, h⟩ := h
    have hne (a b) : Nonempty (next a b).Table := nonempty_table _
    obtain ⟨t, ht⟩ := exists_agrees (next a b) h
    refine ⟨fun a' b' => if hab : a' = a ∧ b' = b then hab.1 ▸ hab.2 ▸ t else
      Classical.choice (hne a' b'), ?_⟩
    simpa [Agrees] using ht
  | _, lottery _ _ next, h => by
    classical
    obtain ⟨ω, h⟩ := h
    have hne (ω) : Nonempty (next ω).Table := nonempty_table _
    obtain ⟨t, ht⟩ := exists_agrees (next ω) h
    refine ⟨⟨ω, fun ω' => if hω : ω' = ω then hω ▸ t else Classical.choice (hne ω')⟩, rfl, ?_⟩
    simpa using ht

/-- In the basic model every play agrees with every table. -/
theorem IsBasic.agrees : {r : ℕ} → (D : PublicDebate r) → D.IsBasic →
    ∀ (t : D.Table) (h : D.Path), D.Agrees t h
  | _, stop, _, _, _ => by simp only [Agrees]
  | _, round _ _ next, hD, t, h => agrees (next h.1 h.2.1) (hD _ _) (t _ _) h.2.2
  | _, lottery _ _ _, hD, _, _ => hD.elim

/-- The bits sent on each play of a public debate. Public draws are free, so the bits need only
tell apart plays with the same draws. "With this table fixed, the paid bits determine the play." -/
structure PaidBits {r : ℕ} (D : PublicDebate r) where
  /-- The bits sent on a play, including any framing. -/
  bits : D.Path → List Bool
  /-- Once the draws are fixed, the bits determine the play. -/
  injOn : ∀ t : D.Table, Set.InjOn bits {h | D.Agrees t h}

namespace PaidBits

variable {r : ℕ} {D : PublicDebate r}

/-- The communication cost. "The cost bound holds on every realisation", so the maximum is over
all plays, with whatever draws. -/
noncomputable def cost (E : D.PaidBits) : ℕ := maxLength E.bits

theorem length_le_cost (E : D.PaidBits) (h : D.Path) : (E.bits h).length ≤ E.cost :=
  length_le_maxLength E.bits h

/-- "The bound `2^(B+1) − 1` applies separately to each table." -/
theorem ncard_le (E : D.PaidBits) (t : D.Table) :
    {h | D.Agrees t h}.ncard ≤ 2 ^ (E.cost + 1) - 1 :=
  ncard_le_of_injOn (E.injOn t) fun h _ => E.length_le_cost h

/-- In the basic model the bits are an injective encoding of the play. -/
theorem injective_of_isBasic (hD : D.IsBasic) (E : D.PaidBits) : Function.Injective E.bits := by
  intro h h' hh
  obtain ⟨t, -⟩ := D.exists_agrees h
  exact E.injOn t (hD.agrees D t h) (hD.agrees D t h') hh

/-- An injective encoding of the plays, as in Definition 2.2. -/
def ofEncoding (E : Encoding D.Path) : D.PaidBits := ⟨E.bits, fun _ => E.injective.injOn⟩

end PaidBits

/-- Each message is sent as a fixed field for the menu at the current history. -/
noncomputable def fieldBits : {r : ℕ} → (D : PublicDebate r) → D.Path → List Bool
  | _, stop, _ => []
  | _, round _ _ next, h => field h.1 ++ (field h.2.1 ++ fieldBits (next h.1 h.2.1) h.2.2)
  | _, lottery _ _ next, h => fieldBits (next h.1) h.2

theorem injOn_fieldBits : {r : ℕ} → (D : PublicDebate r) → (t : D.Table) →
    Set.InjOn D.fieldBits {h | D.Agrees t h}
  | _, stop, _ => fun _ _ _ _ _ => rfl
  | _, round _ _ next, t => by
    rintro ⟨a, b, h⟩ hh ⟨a', b', h'⟩ hh' heq
    simp only [fieldBits] at heq
    obtain ⟨rfl, heq⟩ := field_append_inj heq
    obtain ⟨rfl, heq⟩ := field_append_inj heq
    cases injOn_fieldBits (next a b) (t a b) hh hh' heq
    rfl
  | _, lottery _ _ next, t => by
    rintro ⟨ω, h⟩ ⟨hω, hh⟩ ⟨ω', h'⟩ ⟨hω', hh'⟩ heq
    cases hω.symm.trans hω'
    cases injOn_fieldBits (next ω) (t.2 ω) hh hh' heq
    rfl

/-- The paid bits when every message is a fixed field for the menu at its history. -/
noncomputable def fixedFields {r : ℕ} (D : PublicDebate r) : D.PaidBits :=
  ⟨D.fieldBits, D.injOn_fieldBits⟩

/-! ### Correctness -/

variable {r N : ℕ} (D : PublicDebate r)

/-- A public debate with its judge, who sees the whole public history. In the basic model the
judge is `J.toRandom` for a deterministic judge `J`. -/
noncomputable def protocol (J : RandomJudge D.Path N) : Protocol N where
  Plan i := D.Plan i
  verdict z p := (D.play p).bind (J.verdict z)

/-- The law of the play when both advocates draw their plans independently. -/
noncomputable def law (i : Advocate) (μ : PMF (D.Plan i)) (ν : PMF (D.Plan i.opp)) : PMF D.Path :=
  (product (P := fun i => D.Plan i) i μ ν).bind D.play

/-- **Definition 2.3** written out for a public debate with a deterministic judge. The error
averages over the public draws as well as the plans. -/
theorem correct_iff (J : Judge D.Path N) (f : Problem N) (ε : ℝ) :
    (D.protocol J.toRandom).Correct f ε ↔
      ∀ (z : f.promise) (i : Advocate), ∃ μ : PMF (D.Plan i), ∀ ν : PMF (D.Plan i.opp),
        Pr (D.law i μ ν) {h | J.verdict z h ≠ f.decision z} ≤ ε := by
  classical
  refine forall₂_congr fun z i => exists_congr fun μ => forall_congr' fun ν => ?_
  have h : (D.protocol J.toRandom).outcome z i μ ν = (D.law i μ ν).map (J.verdict z) := by
    change (product (P := fun i => D.Plan i) i μ ν).bind
      (fun p => (D.play p).bind (J.toRandom.verdict z)) = _
    have hJ : J.toRandom.verdict (z : Word N) = PMF.pure ∘ J.verdict z :=
      funext fun h => J.verdict_toRandom z h
    rw [hJ]
    exact (PMF.bind_bind _ _ _).symm
  rw [h, Pr_map]
  rfl

/-- **Definition 2.4**, the quantity `B^Pub_{r,ε}(f)`. It is the minimum worst-case communication
of a basic public debate with at most `r` rounds and a deterministic judge that satisfies (2.2).
It is `⊤` if there is no such debate. -/
noncomputable def publicCost (r : ℕ) (ε : ℝ) {N : ℕ} (f : Problem N) : ℕ∞ :=
  ⨅ (D : PublicDebate r) (_ : D.IsBasic) (J : Judge D.Path N)
    (_ : (D.protocol J.toRandom).Correct f ε) (E : D.PaidBits), (E.cost : ℕ∞)

variable {D}

theorem publicCost_le {f : Problem N} {ε : ℝ} (hD : D.IsBasic) {J : Judge D.Path N}
    (hJ : (D.protocol J.toRandom).Correct f ε) (E : D.PaidBits) :
    publicCost r ε f ≤ E.cost :=
  (iInf₂_le D hD).trans ((iInf₂_le J hJ).trans (iInf_le _ E))

theorem le_publicCost_iff {f : Problem N} {ε : ℝ} {B : ℕ∞} :
    B ≤ publicCost r ε f ↔ ∀ D : PublicDebate r, D.IsBasic → ∀ J : Judge D.Path N,
      (D.protocol J.toRandom).Correct f ε → ∀ E : D.PaidBits, B ≤ E.cost := by
  simp only [publicCost, le_iInf_iff]

/-- The minimum defining `B^Pub_{r,ε}(f)` is attained if some debate qualifies. -/
theorem exists_cost_eq_publicCost {f : Problem N} {ε : ℝ} (h : publicCost r ε f ≠ ⊤) :
    ∃ D : PublicDebate r, D.IsBasic ∧ ∃ J : Judge D.Path N,
      (D.protocol J.toRandom).Correct f ε ∧ ∃ E : D.PaidBits, (E.cost : ℕ∞) = publicCost r ε f := by
  obtain ⟨B, hB⟩ := ENat.ne_top_iff_exists.mp h
  by_contra hne
  have : ((B + 1 : ℕ) : ℕ∞) ≤ publicCost r ε f := le_publicCost_iff.mpr fun D hD J hJ E => by
    refine Nat.cast_le.mpr (Nat.lt_of_le_of_ne ?_ fun hBE => hne ⟨D, hD, J, hJ, E, ?_⟩)
    · exact Nat.cast_le.mp (hB.trans_le (publicCost_le hD hJ E))
    · rw [← hB, hBE]
  rw [← hB, Nat.cast_le] at this
  omega

end PublicDebate

end TrulyConcurrentDebate
