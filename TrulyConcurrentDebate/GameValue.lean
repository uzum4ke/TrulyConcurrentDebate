module

public import TrulyConcurrentDebate.MatrixGame
public import TrulyConcurrentDebate.PublicDebate

/-!
# The value of a public debate

The first step in the proof of Lemma 3.3. The value of a public debate satisfies
`V_h = val((V_{hab})_{a,b})` at every nonterminal history, and is averaged at a public draw.
The judge may make any fixed number `Q` of adaptive reads (Corollary 3.8). One read is the model of
Definition 2.2.
-/

@[expose] public section

namespace TrulyConcurrentDebate

/-! ### Adaptive reads -/

/-- A rule for making `Q` adaptive reads of an `n`-bit word and then returning an element of `T`.
A rule that needs fewer reads ignores the others. -/
def ReadTree (n : ℕ) (T : Type) : ℕ → Type
  | 0 => T
  | Q + 1 => Fin n × (Bool → ReadTree n T Q)

namespace ReadTree

variable {n : ℕ} {T T' : Type}

/-- The answer returned on a word. -/
def eval (z : Word n) : {Q : ℕ} → ReadTree n T Q → T
  | 0, t => t
  | _ + 1, t => eval z (t.2 (z t.1))

/-- Apply a function to the answer. -/
def map (f : T → T') : {Q : ℕ} → ReadTree n T Q → ReadTree n T' Q
  | 0, t => f t
  | _ + 1, t => (t.1, fun b => map f (t.2 b))

theorem eval_map (f : T → T') (z : Word n) : {Q : ℕ} → (t : ReadTree n T Q) →
    (t.map f).eval z = f (t.eval z)
  | 0, _ => rfl
  | _ + 1, t => eval_map f z (t.2 (z t.1))

instance finite [Finite T] : {Q : ℕ} → Finite (ReadTree n T Q)
  | 0 => inferInstanceAs (Finite T)
  | Q + 1 =>
    have : Finite (ReadTree n T Q) := finite
    inferInstanceAs (Finite (Fin n × (Bool → ReadTree n T Q)))

end ReadTree

/-- A judge that makes `Q` adaptive reads after play, with private randomness. For `Q = 1` this is
`RandomJudge`. -/
abbrev ReadingJudge (T : Type*) (N Q : ℕ) := T → PMF (ReadTree N Bool Q)

namespace PublicDebate

variable {r N : ℕ}

/-- A public debate with a judge that makes `Q` adaptive reads. -/
noncomputable def readingProtocol (D : PublicDebate r) {Q : ℕ} (J : ReadingJudge D.Path N Q) :
    Protocol N where
  Plan i := D.Plan i
  verdict z p := (D.play p).bind fun h => (J h).map (ReadTree.eval z)

/-- With one read this is the protocol of Definition 2.4. -/
theorem readingProtocol_one (D : PublicDebate r) (J : RandomJudge D.Path N) :
    D.readingProtocol (Q := 1) J = D.protocol J := rfl

/-! ### The value by backward induction -/

/-- The value of the continuation game at each history, for a terminal payoff `σ`. -/
noncomputable def gameValue : {r : ℕ} → (D : PublicDebate r) → (D.Path → ℝ) → ℝ
  | _, stop, σ => σ ()
  | _, round _ _ next, σ => matrixValue fun a b => gameValue (next a b) fun h => σ ⟨a, b, h⟩
  | _, lottery _ law next, σ => expect law fun ω => gameValue (next ω) fun h => σ ⟨ω, h⟩

/-- The expected payoff of a pair of plans. -/
noncomputable def payoff (D : PublicDebate r) (σ : D.Path → ℝ) (p : D.Plan .pos)
    (q : D.Plan .neg) : ℝ :=
  expect (D.play (Advocate.pair (P := fun i => D.Plan i) .pos p q)) σ

theorem payoff_stop (σ : (stop (r := r)).Path → ℝ) (p : (stop (r := r)).Plan .pos)
    (q : (stop (r := r)).Plan .neg) : (stop (r := r)).payoff σ p q = σ () :=
  expect_pure (α := Unit) () σ

theorem payoff_round {A C : Type} [Finite A] [Nonempty A] [Finite C] [Nonempty C]
    (next : A → C → PublicDebate r) (σ : (round A C next).Path → ℝ)
    (p : (round A C next).Plan .pos) (q : (round A C next).Plan .neg) :
    (round A C next).payoff σ p q =
      (next p.1 q.1).payoff (fun h => σ ⟨p.1, q.1, h⟩) (p.2 p.1 q.1) (q.2 p.1 q.1) := by
  refine (expect_map _ _ _).trans ?_
  refine congrArg (fun P => expect ((next p.1 q.1).play P) fun h => σ ⟨p.1, q.1, h⟩)
    (funext fun i => ?_)
  cases i <;> rfl

theorem payoff_lottery {Ω : Type} [Finite Ω] (law : PMF Ω) (next : Ω → PublicDebate r)
    (σ : (lottery Ω law next).Path → ℝ) (p : (lottery Ω law next).Plan .pos)
    (q : (lottery Ω law next).Plan .neg) :
    (lottery Ω law next).payoff σ p q =
      expect law fun ω => (next ω).payoff (fun h => σ ⟨ω, h⟩) (p ω) (q ω) := by
  refine (expect_bind _ _ _).trans (congrArg (expect law) (funext fun ω => ?_))
  refine (expect_map _ _ _).trans ?_
  refine congrArg (fun P => expect ((next ω).play P) fun h => σ ⟨ω, h⟩) (funext fun i => ?_)
  cases i <;> rfl

/-- "Sample in advance an independent action from a saddle strategy at each history. Against a
fixed opposing plan, reaching `h` leaves the draw there fresh." The bound for `+`. -/
theorem exists_gameValue_le : {r : ℕ} → (D : PublicDebate r) → (σ : D.Path → ℝ) →
    ∃ μ : PMF (D.Plan .pos), ∀ q, D.gameValue σ ≤ expect μ fun p => D.payoff σ p q
  | _, stop, σ => ⟨PMF.pure (), fun q =>
      ((congrArg (expect _) (funext fun p => payoff_stop σ p q)).trans (expect_const _ _)).ge⟩
  | _, round A C next, σ => by
    let := Fintype.ofFinite A
    let := Fintype.ofFinite C
    choose μ hμ using fun a b => exists_gameValue_le (next a b) fun h => σ ⟨a, b, h⟩
    obtain ⟨μ₀, -, h₀, -⟩ :=
      exists_optimal fun a b => gameValue (next a b) fun h => σ ⟨a, b, h⟩
    refine ⟨μ₀.bind fun a => (independent fun a' => independent fun b' => μ a' b').map
      fun f => (a, f), fun q => ?_⟩
    refine (h₀ q.1).trans ?_
    refine le_of_le_of_eq ?_ (expect_bind _ _ _).symm
    refine expect_mono μ₀ fun a => ?_
    refine le_of_le_of_eq ?_ ((expect_map _ _ _).trans
      (congrArg (expect _) (funext fun f => payoff_round next σ (a, f) q))).symm
    refine (hμ a q.1 (q.2 a q.1)).trans_eq ?_
    refine Eq.trans ?_ (expect_independent_eval (fun a' => independent fun b' => μ a' b') a
      fun f => (next a q.1).payoff (fun h => σ ⟨a, q.1, h⟩) (f q.1) (q.2 a q.1)).symm
    exact (expect_independent_eval (fun b' => μ a b') q.1
      fun p => (next a q.1).payoff (fun h => σ ⟨a, q.1, h⟩) p (q.2 a q.1)).symm
  | _, lottery Ω law next, σ => by
    let := Fintype.ofFinite Ω
    choose μ hμ using fun ω => exists_gameValue_le (next ω) fun h => σ ⟨ω, h⟩
    refine ⟨independent μ, fun q => ?_⟩
    refine le_of_le_of_eq ?_ ((congrArg (expect _) (funext fun p =>
      payoff_lottery law next σ p q)).trans (expect_comm (independent μ) law fun p ω =>
        (next ω).payoff (fun h => σ ⟨ω, h⟩) (p ω) (q ω))).symm
    refine expect_mono law fun ω => (hμ ω (q ω)).trans_eq ?_
    exact (expect_independent_eval μ ω fun p =>
      (next ω).payoff (fun h => σ ⟨ω, h⟩) p (q ω)).symm

/-- The bound for `−`. -/
theorem exists_le_gameValue : {r : ℕ} → (D : PublicDebate r) → (σ : D.Path → ℝ) →
    ∃ ν : PMF (D.Plan .neg), ∀ p, (expect ν fun q => D.payoff σ p q) ≤ D.gameValue σ
  | _, stop, σ => ⟨PMF.pure (), fun p =>
      ((congrArg (expect _) (funext fun q => payoff_stop σ p q)).trans (expect_const _ _)).le⟩
  | _, round A C next, σ => by
    let := Fintype.ofFinite A
    let := Fintype.ofFinite C
    choose ν hν using fun a b => exists_le_gameValue (next a b) fun h => σ ⟨a, b, h⟩
    obtain ⟨-, ν₀, -, h₀⟩ :=
      exists_optimal fun a b => gameValue (next a b) fun h => σ ⟨a, b, h⟩
    refine ⟨ν₀.bind fun b => (independent fun a' => independent fun b' => ν a' b').map
      fun f => (b, f), fun p => ?_⟩
    refine le_trans ?_ (h₀ p.1)
    refine le_of_eq_of_le (expect_bind _ _ _) ?_
    refine expect_mono ν₀ fun b => ?_
    refine le_of_eq_of_le ((expect_map _ _ _).trans
      (congrArg (expect _) (funext fun f => payoff_round next σ p (b, f)))) ?_
    refine le_of_eq_of_le ?_ (hν p.1 b (p.2 p.1 b))
    refine (expect_independent_eval (fun a' => independent fun b' => ν a' b') p.1
      fun f => (next p.1 b).payoff (fun h => σ ⟨p.1, b, h⟩) (p.2 p.1 b) (f b)).trans ?_
    exact expect_independent_eval (fun b' => ν p.1 b') b
      fun q => (next p.1 b).payoff (fun h => σ ⟨p.1, b, h⟩) (p.2 p.1 b) q
  | _, lottery Ω law next, σ => by
    let := Fintype.ofFinite Ω
    choose ν hν using fun ω => exists_le_gameValue (next ω) fun h => σ ⟨ω, h⟩
    refine ⟨independent ν, fun p => ?_⟩
    refine le_of_eq_of_le ((congrArg (expect _) (funext fun q =>
      payoff_lottery law next σ p q)).trans (expect_comm (independent ν) law fun q ω =>
        (next ω).payoff (fun h => σ ⟨ω, h⟩) (p ω) (q ω))) ?_
    refine expect_mono law fun ω => le_of_eq_of_le ?_ (hν ω (p ω))
    exact expect_independent_eval ν ω fun q => (next ω).payoff (fun h => σ ⟨ω, h⟩) (p ω) q

/-- "At a nonterminal history `V_h = val((V_{hab})_{a,b})`." The game value (2.3) of a public
debate is computed by backward induction, with the public draws averaged. -/
theorem value_readingProtocol (D : PublicDebate r) {Q : ℕ} (J : ReadingJudge D.Path N Q)
    (z : Word N) : (D.readingProtocol J).value z =
      D.gameValue fun h => expect (J h) fun t => bit (t.eval z) := by
  set σ : D.Path → ℝ := fun h => expect (J h) fun t => bit (t.eval z)
  have hentry (p : D.Plan .pos) (q : D.Plan .neg) :
      expect ((D.readingProtocol J).verdict z (Advocate.pair .pos p q)) bit = D.payoff σ p q := by
    refine (expect_bind _ _ _).trans (congrArg (expect _) (funext fun h => ?_))
    exact expect_map _ _ _
  obtain ⟨μ, hμ⟩ := D.exists_gameValue_le σ
  obtain ⟨ν, hν⟩ := D.exists_le_gameValue σ
  obtain ⟨μ', ν', -, h₁, h₂⟩ := (D.readingProtocol J).exists_saddle_value z
  refine le_antisymm ?_ ?_
  · refine (h₂ ν).trans (le_of_eq_of_le ((D.readingProtocol J).score_eq z μ' ν) ?_)
    refine expect_le μ' fun p => le_trans (le_of_eq ?_) (hν p)
    exact congrArg (expect ν) (funext fun q => hentry p q)
  · refine le_trans (le_of_le_of_eq ?_ (((D.readingProtocol J).score_eq z μ ν').trans
      (expect_comm _ _ _)).symm) (h₁ μ)
    refine le_expect ν' fun q => (hμ q).trans (le_of_eq ?_)
    exact congrArg (expect μ) (funext fun p => (hentry p q).symm)

theorem gameValue_mem : {r : ℕ} → (D : PublicDebate r) → {σ : D.Path → ℝ} →
    (∀ h, 0 ≤ σ h ∧ σ h ≤ 1) → 0 ≤ D.gameValue σ ∧ D.gameValue σ ≤ 1
  | _, stop, _, h => h ()
  | _, round _ _ next, _, h =>
    have ih := fun a b => gameValue_mem (next a b) fun m => h ⟨a, b, m⟩
    ⟨matrixValue_nonneg fun a b => (ih a b).1, matrixValue_le_one fun a b => (ih a b).2⟩
  | _, lottery _ law next, _, h =>
    have ih := fun ω => gameValue_mem (next ω) fun m => h ⟨ω, m⟩
    ⟨le_expect law fun ω => (ih ω).1, expect_le law fun ω => (ih ω).2⟩

/-! ### The size of the menus -/

/-- Every menu has at most `M` members. -/
def MenusLE (M : ℕ) : {r : ℕ} → PublicDebate r → Prop
  | _, stop => True
  | _, round A C next => Nat.card A ≤ M ∧ Nat.card C ≤ M ∧ ∀ a b, MenusLE M (next a b)
  | _, lottery _ _ next => ∀ ω, MenusLE M (next ω)

theorem MenusLE.mono {M M' : ℕ} (h : M ≤ M') : {r : ℕ} → {D : PublicDebate r} → D.MenusLE M →
    D.MenusLE M'
  | _, stop, _ => trivial
  | _, round _ _ _, hD => ⟨hD.1.trans h, hD.2.1.trans h, fun a b => (hD.2.2 a b).mono h⟩
  | _, lottery _ _ _, hD => fun ω => (hD ω).mono h

/-- For each choice of draws some play agrees with them. -/
theorem exists_path_agrees : {r : ℕ} → (D : PublicDebate r) → ∀ t : D.Table, ∃ h, D.Agrees t h
  | _, stop, _ => ⟨(), trivial⟩
  | _, round A C next, t => by
    obtain ⟨h, hh⟩ := exists_path_agrees (next (Classical.arbitrary A) (Classical.arbitrary C))
      (t _ _)
    exact ⟨⟨_, _, h⟩, hh⟩
  | _, lottery _ _ next, t => by
    obtain ⟨h, hh⟩ := exists_path_agrees (next t.1) (t.2 t.1)
    exact ⟨⟨t.1, h⟩, rfl, hh⟩

theorem menusLE_of_injOn {B : ℕ} : {r : ℕ} → (D : PublicDebate r) → (bits : D.Path → List Bool) →
    (∀ h, (bits h).length ≤ B) → (∀ t : D.Table, Set.InjOn bits {h | D.Agrees t h}) →
      D.MenusLE (2 ^ (B + 1) - 1)
  | _, stop, _, _, _ => trivial
  | _, round A C next, bits, hB, hinj => by
    classical
    let t : (round A C next).Table := fun a b => Classical.choice (nonempty_table (next a b))
    choose path hpath using fun a b => exists_path_agrees (next a b) (t a b)
    have hcard {X : Type} (f : X → (round A C next).Path) (hf : Function.Injective f)
        (hagree : ∀ x, (round A C next).Agrees t (f x)) : Nat.card X ≤ 2 ^ (B + 1) - 1 := by
      rw [← Set.ncard_univ]
      exact ncard_le_of_injOn (bits := bits ∘ f)
        (fun x _ y _ h => hf (hinj t (hagree x) (hagree y) h)) fun x _ => hB _
    refine ⟨hcard (fun a => ⟨a, Classical.arbitrary C, path a _⟩)
      (fun a a' h => congrArg Sigma.fst h) fun a => hpath a _,
      hcard (fun b => ⟨Classical.arbitrary A, b, path _ b⟩) (fun b b' h => ?_) fun b => hpath _ b,
      fun a b => menusLE_of_injOn (next a b) (fun h => bits ⟨a, b, h⟩) (fun h => hB _) fun t' => ?_⟩
    · have := eq_of_heq (Sigma.mk.inj h).2
      exact congrArg Sigma.fst this
    · intro h hh h' hh' heq
      have key (h : (next a b).Path) (hh : (next a b).Agrees t' h) : (round A C next).Agrees
          (Function.update t a (Function.update (t a) b t')) ⟨a, b, h⟩ := by
        change (next a b).Agrees (Function.update t a (Function.update (t a) b t') a b) h
        rwa [Function.update_self, Function.update_self]
      have := hinj _ (key h hh) (key h' hh') heq
      exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj this).2)).2
  | _, lottery Ω law next, bits, hB, hinj => fun ω => by
    classical
    refine menusLE_of_injOn (next ω) (fun h => bits ⟨ω, h⟩) (fun h => hB _) fun t' => ?_
    intro h hh h' hh' heq
    let t : ∀ ω, (next ω).Table := fun ω => Classical.choice (nonempty_table (next ω))
    have key (h : (next ω).Path) (hh : (next ω).Agrees t' h) : (lottery Ω law next).Agrees
        (ω, Function.update t ω t') ⟨ω, h⟩ := by
      refine ⟨rfl, ?_⟩
      change (next ω).Agrees (Function.update t ω t' ω) h
      rwa [Function.update_self]
    have := hinj _ (key h hh) (key h' hh') heq
    exact eq_of_heq (Sigma.mk.inj this).2

/-- "Each menu has at most `2^(B+1)` members, since distinct legal moves extend to distinct
transcripts." -/
theorem PaidBits.menusLE {D : PublicDebate r} (E : D.PaidBits) : D.MenusLE (2 ^ (E.cost + 1)) :=
  (menusLE_of_injOn D E.bits E.length_le_cost E.injOn).mono (Nat.sub_le _ _)

/-- The fixed fields take at most `2 r k` bits if every menu has at most `2^k` members. -/
theorem length_fieldBits_le {k : ℕ} : {r : ℕ} → (D : PublicDebate r) → D.MenusLE (2 ^ k) →
    ∀ h, (D.fieldBits h).length ≤ 2 * r * k
  | _, stop, _, _ => Nat.zero_le _
  | _, round A C next, hD, h => by
    have ih := length_fieldBits_le (next h.1 h.2.1) (hD.2.2 _ _) h.2.2
    have h₁ : fieldWidth A ≤ k := Nat.clog_le_of_le_pow hD.1
    have h₂ : fieldWidth C ≤ k := Nat.clog_le_of_le_pow hD.2.1
    change (field h.1 ++ (field h.2.1 ++ _)).length ≤ _
    rw [List.length_append, List.length_append, length_field, length_field]
    refine (Nat.add_le_add h₁ (Nat.add_le_add h₂ ih)).trans (le_of_eq ?_)
    ring
  | _, lottery _ _ next, hD, h => length_fieldBits_le (next h.1) (hD _) h.2

end PublicDebate

end TrulyConcurrentDebate
