module

public import TrulyConcurrentDebate.Proximity
public import TrulyConcurrentDebate.Selection
public import TrulyConcurrentDebate.Judge

/-!
# Trials, audits and the judge

The parts of §6 that Construction 6.1 and Construction 7.1 have in common. These are the audit of a
trial, the rules of Construction 6.2, the honest policy, and the bound on the error of Theorem 6.4
in terms of the error `β` of a comparison in a good trial.

A *trial* consists of one *exchange* in each direction. What the judge sees of the exchange in which
`i` is the challenger is an `Exchange`. The two constructions differ in what a row address is, in
the fields of a raw reply, and in how a comparison recovers the two fine blocks.
-/

@[expose] public section

namespace TrulyConcurrentDebate

/-! ### Construction 6.2, the rules of the judge -/

/-- What the judge has found when it applies the rules of Construction 6.2. -/
structure Findings (N : ℕ) where
  /-- The announced labels. -/
  label : Advocate → Bool
  /-- "If one challenger misroutes". -/
  misrouted : Advocate → Prop
  /-- "If just one advocate fails as a respondent". -/
  failed : Advocate → Prop
  /-- The address and the two predictions decoded from the comparison trial, unless the decoder
  fails. -/
  dispute : Option (Fin N × (Advocate → Bool))

namespace Findings

variable {N : ℕ} (F : Findings N)

/-- The address of the only trusted read. It is fixed when no dispute was decoded. -/
def address [NeZero N] : Fin N := (F.dispute.map Prod.fst).getD 0

open scoped Classical in
/-- **Construction 6.2**. The verdict, given the bit `v` at the address inspected.

1. "If one challenger misroutes, return the other advocate's label. If both misroute, return zero.
If routing is correct and the labels agree, return their common label."
2. "If just one advocate fails as a respondent, give the other advocate's label. If both fail
return zero."
3. "For a valid address and opposite predictions, inspect that entry and return the label of the
advocate whose prediction agrees. On decoder failure return zero." -/
noncomputable def rule (v : Bool) : Bool :=
  if F.misrouted .pos ∧ F.misrouted .neg then false
  else if F.misrouted .pos then F.label .neg
  else if F.misrouted .neg then F.label .pos
  else if F.label .pos = F.label .neg then F.label .pos
  else if F.failed .pos ∧ F.failed .neg then false
  else if F.failed .pos then F.label .neg
  else if F.failed .neg then F.label .pos
  else match F.dispute with
    | none => false
    | some (_, p) => if p .pos = p .neg then false
        else if v = p .pos then F.label .pos else F.label .neg

/-- The dispute names an entry of `z` that `i` predicts correctly and its opponent wrongly. -/
def Wins (z : Word N) (i : Advocate) (d : Option (Fin N × (Advocate → Bool))) : Prop :=
  ∃ j p, d = some (j, p) ∧ p i = z j ∧ p i.opp ≠ z j

/-- "The honest party never misroutes an audit, and passes every properly routed audit. … Hence a
routing fault, a common label or a failed audit cannot give an incorrect verdict." An incorrect
verdict also requires a comparison that the honest side does not win. -/
theorem of_rule_ne [NeZero N] {z : Word N} {i : Advocate} {b : Bool} (hb : F.label i = b)
    (hroute : ¬F.misrouted i) (hpass : ¬F.misrouted i.opp → ¬F.failed i)
    (h : F.rule (z F.address) ≠ b) :
    F.label i.opp = !b ∧ ¬F.misrouted i.opp ∧ ¬F.failed i.opp ∧ ¬Wins z i F.dispute := by
  subst hb
  have hroute' : ¬F.misrouted i.opp := by
    intro hopp
    refine h ?_
    cases i <;> simp [rule, hroute, hopp]
  have hpass := hpass hroute'
  have hlabel : F.label i ≠ F.label i.opp := by
    intro heq
    refine h ?_
    cases i <;> simp [rule, hroute, hroute', heq]
  have hfail : ¬F.failed i.opp := by
    intro hopp
    refine h ?_
    cases i <;> simp [rule, hroute, hroute', hpass, hopp, hlabel, hlabel.symm]
  refine ⟨?_, hroute', hfail, ?_⟩
  · revert hlabel
    cases F.label i <;> cases F.label i.opp <;> simp
  · rintro ⟨j, p, hd, hi, hopp⟩
    refine h ?_
    have haddr : F.address = j := by rw [address, hd]; rfl
    rw [haddr]
    cases i <;>
      simp [rule, hroute, hroute', hpass, hfail, hlabel, hlabel.symm, hd, hi, hopp, hopp.symm]

end Findings

/-! ### Headers and exchanges -/

/-- An advocate's header, "an isolated report to the judge". It contains the claimed label, the
marks, one per triple, "one hidden coordinate per mark and a selector". -/
abbrev Header (M q : ℕ) := Bool × (Fin M → Fin 3) × (Fin M → Fin q) × Fin M

namespace Header

variable {M q : ℕ}

/-- The claimed label `b_i`. -/
abbrev label (H : Header M q) : Bool := H.1

/-- The trial marked in each triple, which gives the set `I_i`. -/
abbrev marks (H : Header M q) : Fin M → Fin 3 := H.2.1

/-- The hidden coordinate for the mark in each triple. -/
abbrev coord (H : Header M q) : Fin M → Fin q := H.2.2.1

/-- The selector `λ_i`. -/
abbrev sel (H : Header M q) : Fin M := H.2.2.2

end Header

/-- A table format for records of length `N` with its test. `Row` is the set of row addresses, `n`
the number of raw fields, and the label of a word is its value under `g`, the function of the
public circuit. -/
structure TestedTable (N m n q : ℕ) (Row : Type) [Fintype Row] (g : Word N → Bool) (δ : ℝ) where
  /-- The encoding of the rows. -/
  code : RowCode (1 + m + n)
  /-- The raw fields at a shift, a row and a word. -/
  raw : Word m → Row → Word N → Word n
  /-- The seed question in a row address. "Advocate `i`'s own outgoing seed `s^i` also serves as the
  shift for its incoming questions." -/
  shift : Row → Word m
  /-- The test of Proposition 5.3 for "the union over all labels and shifts". -/
  test : ProximityTest (Row × Place (1 + m + n)) (ValidTable code raw g) δ q

section Trials

variable {N m n q : ℕ} {Row : Type} [Fintype Row] {g : Word N → Bool} {δ : ℝ}

namespace TestedTable

variable (G : TestedTable N m n q Row g δ)

/-- The proof addresses. -/
abbrev Address := Fin (G.test.last + 1)

/-- The tapes. -/
abbrev Tape := Word G.test.tape

/-- What the judge sees of the exchange from a challenger to its respondent in one trial. The three
questions are a row address, a proof address and a tape. The replies are the raw fields, a proof bit
and a vector of `q` bits. -/
structure Exchange where
  row : Row
  address : G.Address
  tape : G.Tape
  raw : Word n
  bit : Bool
  vector : Word q

namespace Exchange

variable {G}

/-- The *routing check*. "For probe `k` in the header, require `s^i = s` for a data bit `(s, h)`, or
`d^i = d` for a proof bit `d`." -/
def Routed (x : G.Exchange) (k : Fin q) : Prop :=
  match G.test.probe x.tape k with
  | .inl w => x.row = w.1
  | .inr d => x.address = d

/-- The answer to probe `k` computed from the replies of a respondent with label `b` and shift `σ`,
either the data bit `enc(b, σ, R(s^i))_h` or the proof bit `P(d^i)`. -/
def answer (x : G.Exchange) (b : Bool) (σ : Word m) (k : Fin q) : Bool :=
  match G.test.probe x.tape k with
  | .inl w => G.code.enc (rowBits b σ x.raw) w.2
  | .inr _ => x.bit

/-- "Otherwise test acceptance of `D(ρ^i)` and compare its `k`-th entry with" the data bit or the
proof bit. -/
def Passes (x : G.Exchange) (b : Bool) (σ : Word m) (k : Fin q) : Prop :=
  G.test.accept x.tape x.vector = true ∧ x.vector k = x.answer b σ k

end Exchange

/-- The findings of the judge, from both headers, the exchanges with each side as the challenger,
and the decoder's output in each trial. "Decode the sketches in trial `J` only." -/
def findings {M : ℕ} (H : Advocate → Header M q) (x : Advocate → Trial M → G.Exchange)
    (d : Trial M → Option (Fin N × (Advocate → Bool))) : Findings N where
  label i := (H i).label
  misrouted i := ∃ h, ¬(x i (h, (H i).marks h)).Routed ((H i).coord h)
  failed i := ∃ h, ¬(x i.opp (h, (H i.opp).marks h)).Passes (H i).label
    (G.shift (x i (h, (H i.opp).marks h)).row) ((H i.opp).coord h)
  dispute := d (selectTrial (H .pos).marks (H .neg).marks (H .pos).sel (H .neg).sel)

/-! ### Plans -/

/-- The content of a pure plan. It consists of the header, the questions asked in each trial and the
functions `R, P, D` that answer the opponent's questions. "The functions `R, P, D` belong to `ī` and
may vary between trials." -/
structure Moves (M : ℕ) where
  header : Header M q
  row : Trial M → Row
  address : Trial M → G.Address
  tape : Trial M → G.Tape
  raw : Trial M → Row → Word n
  proof : Trial M → G.Address → Bool
  vector : Trial M → G.Tape → Word q

namespace Moves

variable {G} {M : ℕ}

/-- The exchange in which `a` asks and `b` answers. -/
def exchange (a b : G.Moves M) (t : Trial M) : G.Exchange where
  row := a.row t
  address := a.address t
  tape := a.tape t
  raw := b.raw t (a.row t)
  bit := b.proof t (a.address t)
  vector := b.vector t (a.tape t)

/-- The shift of a respondent in a trial, its own outgoing seed. -/
def ownShift (b : G.Moves M) (t : Trial M) : Word m := G.shift (b.row t)

/-- The table of encoded replies induced by a plan in a trial. -/
def replyTable (b : G.Moves M) (t : Trial M) : Row × Place (1 + m + n) → Bool :=
  table G.code b.header.label (b.ownShift t) (b.raw t)

/-- "A *bad trial* is one in which the induced opposing table is farther than `δ` from every valid
table." -/
def Bad (b : G.Moves M) (t : Trial M) : Prop :=
  ∀ W, ValidTable G.code G.raw g W → δ < relDist (b.replyTable t) W

/-- In a correctly routed audit the judge compares with the actual answer to the probe. -/
theorem answer_exchange {a b : G.Moves M} {t : Trial M} {k : Fin q}
    (h : (a.exchange b t).Routed k) :
    (a.exchange b t).answer b.header.label (b.ownShift t) k =
      Sum.elim (b.replyTable t) (b.proof t) (G.test.probe (a.tape t) k) := by
  change (a.exchange b t).Routed k at h
  rw [Exchange.Routed] at h
  rw [Exchange.answer]
  change (match G.test.probe (a.tape t) k with
    | .inl w => G.code.enc (rowBits b.header.label (b.ownShift t) (b.raw t (a.row t))) w.2
    | .inr _ => b.proof t (a.address t)) = _
  change (match G.test.probe (a.tape t) k with
    | .inl w => a.row t = w.1
    | .inr d => a.address t = d) at h
  cases hp : G.test.probe (a.tape t) k with
  | inl w =>
    simp only [hp] at h
    simp only [h]
    rfl
  | inr d =>
    simp only [hp] at h
    simp only [h]
    rfl

/-- "Failure of acceptance or agreement is the respondent's fault." A correctly routed audit fails
exactly when the test of Lemma 5.4 catches the respondent. -/
theorem passes_iff {a b : G.Moves M} {t : Trial M} {k : Fin q} (h : (a.exchange b t).Routed k) :
    (a.exchange b t).Passes b.header.label (b.ownShift t) k ↔
      ¬G.test.Catches (b.replyTable t) (b.proof t) (b.vector t) (a.tape t) k := by
  rw [Exchange.Passes, answer_exchange h, ProximityTest.Catches, not_or, Bool.not_eq_false, not_not]
  rfl

end Moves

/-! ### The honest policy -/

variable [Inhabited Row] {M : ℕ}

/-- The draws of the honest policy. The audit of a trial uses a tape and a coordinate, and a
comparison uses a row address. -/
abbrev HonestDraw (M : ℕ) := Draw M (G.Tape × Fin q) Row

/-- "Route the selected probe, using fixed defaults for the other fields. In each trial outside
`I_i` draw a fresh uniform seed". -/
noncomputable def honestRow (ω : G.HonestDraw M) (t : Trial M) : Row :=
  if t.2 = ω.1 t.1 then
    match G.test.probe (ω.2.2.1 t).1 (ω.2.2.1 t).2 with
    | .inl w => w.1
    | .inr _ => default
  else ω.2.2.2 t

/-- The valid table for `z` that honest `i` prepares in trial `t`, with its own shift. -/
noncomputable def honestTable (z : Word N) (ω : G.HonestDraw M) (t : Trial M) :
    Row × Place (1 + m + n) → Bool :=
  table G.code (g z) (G.shift (G.honestRow ω t)) fun r => G.raw (G.shift (G.honestRow ω t)) r z

/-- **The honest policy**. "Announce `f(z)`. … In every trial prepare the valid table for `z` with
shift `s^i`, its canonical proof, and the true vector of probe answers for every possible tape." -/
noncomputable def honest (z : Word N) (ω : G.HonestDraw M) : G.Moves M where
  header := (g z, ω.1, fun h => (ω.2.2.1 (h, ω.1 h)).2, ω.2.1)
  row := G.honestRow ω
  address t :=
    if t.2 = ω.1 t.1 then
      match G.test.probe (ω.2.2.1 t).1 (ω.2.2.1 t).2 with
      | .inl _ => 0
      | .inr d => d
    else 0
  tape t := if t.2 = ω.1 t.1 then (ω.2.2.1 t).1 else fun _ => false
  raw t r := G.raw (G.shift (G.honestRow ω t)) r z
  proof t := G.test.canonical (G.honestTable z ω t)
  vector t ρ k := Sum.elim (G.honestTable z ω t) (G.test.canonical (G.honestTable z ω t))
    (G.test.probe ρ k)

variable {G}

theorem honest_tape (z : Word N) (ω : G.HonestDraw M) (h : Fin M) :
    (G.honest z ω).tape (h, ω.1 h) = (ω.2.2.1 (h, ω.1 h)).1 := ite_eq_left rfl

theorem honest_row_of_ne (z : Word N) (ω : G.HonestDraw M) {t : Trial M} (h : ω.1 t.1 ≠ t.2) :
    (G.honest z ω).row t = ω.2.2.2 t := ite_eq_right fun h' => h h'.symm

/-- "The honest party never misroutes an audit." -/
theorem routed_honest (z : Word N) (ω : G.HonestDraw M) (b : G.Moves M) (h : Fin M) :
    ((G.honest z ω).exchange b (h, ω.1 h)).Routed (ω.2.2.1 (h, ω.1 h)).2 := by
  change (match G.test.probe ((G.honest z ω).tape (h, ω.1 h)) (ω.2.2.1 (h, ω.1 h)).2 with
    | .inl w => G.honestRow ω (h, ω.1 h) = w.1
    | .inr d => (G.honest z ω).address (h, ω.1 h) = d)
  rw [honest_tape]
  cases hp : G.test.probe (ω.2.2.1 (h, ω.1 h)).1 (ω.2.2.1 (h, ω.1 h)).2 with
  | inl w => simp [honestRow, hp]
  | inr d => simp [honest, hp]

/-- The honest side "passes every properly routed audit, even a deliberately chosen one". -/
theorem passes_honest (z : Word N) (ω : G.HonestDraw M) (a : G.Moves M) (t : Trial M) (k : Fin q)
    (h : (a.exchange (G.honest z ω) t).Routed k) :
    (a.exchange (G.honest z ω) t).Passes (g z) ((G.honest z ω).ownShift t) k :=
  (Moves.passes_iff h).mpr (G.test.not_catches ⟨z, _, rfl⟩ _ _)

/-! ### The error -/

/-- The analysis of Theorem 6.4 up to the comparison, for any construction whose exchanges agree
with those of the plans in the audited trials.

Fix a record `z`, an honest side `i` and the moves `b` of a pure opponent. `x ω` and `d ω` are the
exchanges seen by the judge and the decoder outputs under the honest draw `ω`. If the comparison in
a trial that nobody marks is not won, then `fail` holds at that trial's fresh row address, and this
has probability at most `β` in a good trial. The total error is then at most `β + 9/(eαT)`, with
`α = 1/(2q)` and `T = 3M`. -/
theorem Pr_rule_ne_le [NeZero N] [NeZero q] [NeZero M] (z : Word N) (i : Advocate) (b : G.Moves M)
    {β : ℝ} (hβ : 0 ≤ β) (x : G.HonestDraw M → Advocate → Trial M → G.Exchange)
    (d : G.HonestDraw M → Trial M → Option (Fin N × (Advocate → Bool)))
    (hrow : ∀ ω t, (x ω i t).row = (G.honest z ω).row t ∧ (x ω i.opp t).row = b.row t)
    (hhonest : ∀ ω h, x ω i (h, ω.1 h) = (G.honest z ω).exchange b (h, ω.1 h))
    (hopp : ∀ ω h, x ω i.opp (h, b.header.marks h) =
      b.exchange (G.honest z ω) (h, b.header.marks h))
    (fail : Trial M → Row → Prop)
    (hfail : b.header.label = !g z → ∀ ω t, ω.1 t.1 ≠ t.2 → b.header.marks t.1 ≠ t.2 →
      ¬Findings.Wins z i (d ω t) → fail t (ω.2.2.2 t))
    (hgood : b.header.label = !g z → ∀ t, ¬b.Bad t → Pr (uniform Row) {y | fail t y} ≤ β) :
    let F ω := G.findings (Advocate.pair i (G.honest z ω).header b.header) (x ω) (d ω)
    Pr (uniform (G.HonestDraw M)) {ω | (F ω).rule (z (F ω).address) ≠ g z} ≤
      β + 9 / (Real.exp 1 * (1 / (2 * q)) * (3 * M : ℕ)) := by
  classical
  intro F
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hi (ω) : Advocate.pair (P := fun _ => Header M q) i (G.honest z ω).header b.header i =
      (G.honest z ω).header := by cases i <;> rfl
  have ho (ω) : Advocate.pair (P := fun _ => Header M q) i (G.honest z ω).header b.header i.opp =
      b.header := by cases i <;> rfl
  -- what an incorrect verdict entails
  have hwrong (ω) (h : (F ω).rule (z (F ω).address) ≠ g z) : b.header.label = (!g z) ∧
      (∀ h, ¬G.test.Catches (b.replyTable (h, ω.1 h)) (b.proof (h, ω.1 h)) (b.vector (h, ω.1 h))
        (ω.2.2.1 (h, ω.1 h)).1 (ω.2.2.1 (h, ω.1 h)).2) ∧
      ¬Findings.Wins z i (d ω (selectTrial ω.1 b.header.marks ω.2.1 b.header.sel)) := by
    have hroute : ¬(F ω).misrouted i := by
      rintro ⟨h, hh⟩
      refine hh ?_
      simp only [hi]
      change (x ω i (h, ω.1 h)).Routed (ω.2.2.1 (h, ω.1 h)).2
      rw [hhonest]
      exact routed_honest z ω b h
    have hpass : ¬(F ω).misrouted i.opp → ¬(F ω).failed i := by
      rintro hmis ⟨h, hh⟩
      refine hh ?_
      have hr : (x ω i.opp (h, b.header.marks h)).Routed (b.header.coord h) := by
        by_contra hcontra
        refine hmis ⟨h, ?_⟩
        simp only [ho]
        exact hcontra
      simp only [hi, ho, hrow]
      rw [hopp] at hr ⊢
      exact passes_honest z ω b _ _ hr
    obtain ⟨h₁, h₂, h₃, h₄⟩ := Findings.of_rule_ne (F ω) (by simp only [F, findings, hi]; rfl)
      hroute hpass h
    simp only [F, findings, ho] at h₁
    refine ⟨h₁, fun h hc => h₃ ⟨h, fun hp => ?_⟩, ?_⟩
    · simp only [Advocate.opp_opp, hi, ho, hrow] at hp
      change (x ω i (h, ω.1 h)).Passes b.header.label (b.ownShift (h, ω.1 h))
        (ω.2.2.1 (h, ω.1 h)).2 at hp
      rw [hhonest, Moves.passes_iff (routed_honest z ω b h), honest_tape] at hp
      exact hp hc
    · let H : Advocate → Header M q := Advocate.pair i (G.honest z ω).header b.header
      have hJ : selectTrial (H .pos).marks (H .neg).marks (H .pos).sel (H .neg).sel =
          selectTrial ω.1 b.header.marks ω.2.1 b.header.sel := by
        cases i
        · rfl
        · exact selectTrial_comm _ _ _ _
      change ¬Findings.Wins z i (d ω (selectTrial (H .pos).marks (H .neg).marks (H .pos).sel
        (H .neg).sel)) at h₄
      rwa [hJ] at h₄
  by_cases hlabel : b.header.label = !g z
  · refine (Pr_mono _ fun ω hω => ?_).trans (Pr_select_failure_le
      (fun t y => G.test.Catches (b.replyTable t) (b.proof t) (b.vector t) y.1 y.2) b.Bad fail
      (α := 1 / (2 * q)) (by positivity) hβ (fun t ht => G.test.le_Pr_catches ht _ _)
      (hgood hlabel) b.header.marks b.header.sel)
    obtain ⟨-, h₂, h₃⟩ := hwrong ω hω
    obtain ⟨hne, hne'⟩ := firstUnmarked_ne (ω.1 (ω.2.1 + b.header.sel))
      (b.header.marks (ω.2.1 + b.header.sel))
    exact ⟨h₂, hfail hlabel ω _ hne.symm hne'.symm h₃⟩
  · refine (Pr_mono (t := ∅) _ fun ω hω => hlabel (hwrong ω hω).1).trans ?_
    rw [Pr_empty]
    positivity

end TestedTable

end Trials

end TrulyConcurrentDebate
