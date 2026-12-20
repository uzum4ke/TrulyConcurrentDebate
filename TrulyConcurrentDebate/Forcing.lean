module

public import TrulyConcurrentDebate.PublicDebate

/-!
# Pure winning strategies in public debates

An advocate who can force an event by choosing messages one at a time has a pure plan that forces
it. This gives exact debates, with zero error.
-/

@[expose] public section

namespace TrulyConcurrentDebate.PublicDebate

/-- Advocate `i` can make every play satisfy `S`, whatever the other sends. At each history it
chooses a message without seeing the other's present choice. -/
def Forces (i : Advocate) : {r : ℕ} → (D : PublicDebate r) → (D.Path → Prop) → Prop
  | _, stop, S => S ()
  | _, round A C next, S => ∃ m : Menu A C i, ∀ m' : Menu A C i.opp,
      Forces i (next (Advocate.pair (P := Menu A C) i m m' .pos)
        (Advocate.pair (P := Menu A C) i m m' .neg)) fun h => S ⟨_, _, h⟩
  | _, lottery _ _ next, S => ∀ ω, Forces i (next ω) fun h => S ⟨ω, h⟩

theorem Forces.mono {i : Advocate} : {r : ℕ} → {D : PublicDebate r} → {S S' : D.Path → Prop} →
    D.Forces i S → (∀ h, S h → S' h) → D.Forces i S'
  | _, stop, _, _, h, hS => by
    simp only [Forces] at h ⊢
    exact hS _ h
  | _, round _ _ _, _, _, h, hS => by
    simp only [Forces] at h ⊢
    obtain ⟨m, hm⟩ := h
    exact ⟨m, fun m' => (hm m').mono fun _ => hS _⟩
  | _, lottery _ _ _, _, _, h, hS => by
    simp only [Forces] at h ⊢
    exact fun ω => (h ω).mono fun _ => hS _

theorem forces_of_forall {i : Advocate} : {r : ℕ} → {D : PublicDebate r} → {S : D.Path → Prop} →
    (∀ h, S h) → D.Forces i S
  | _, stop, _, h => by
    simp only [Forces]
    exact h _
  | _, round A C _, _, h => by
    have : Nonempty (Menu A C i) := by cases i <;> infer_instance
    simp only [Forces]
    exact ⟨Classical.arbitrary _, fun _ => forces_of_forall fun _ => h _⟩
  | _, lottery _ _ _, _, h => by
    simp only [Forces]
    exact fun _ => forces_of_forall fun _ => h _

theorem exists_plan_of_forces (i : Advocate) : {r : ℕ} → (D : PublicDebate r) →
    {S : D.Path → Prop} → D.Forces i S →
      ∃ p : D.Plan i, ∀ q : D.Plan i.opp,
        Pr (D.play (Advocate.pair (P := fun i => D.Plan i) i p q)) {h | ¬S h} = 0
  | _, stop, S, h => by
    classical
    refine ⟨(), fun q => ?_⟩
    refine (Pr_pure (α := Unit) () {h | ¬S h}).trans (ite_eq_right fun hn => hn ?_)
    simpa only [Forces] using h
  | _, round A C next, S, h => by
    classical
    simp only [Forces] at h
    obtain ⟨m, hm⟩ := h
    let T (a : A) (b : C) : (next a b).Path → Prop := fun h => S ⟨a, b, h⟩
    let p (a : A) (b : C) : Plan i (next a b) :=
      if h : Forces i (next a b) (T a b) then (exists_plan_of_forces i (next a b) h).choose
      else Classical.arbitrary _
    have hp (a : A) (b : C) (h : Forces i (next a b) (T a b)) (q : Plan i.opp (next a b)) :
        Pr ((next a b).play (Advocate.pair (P := fun i => Plan i (next a b)) i (p a b) q))
          {h | ¬T a b h} = 0 := by
      simp only [p, h, dite_true]
      exact (exists_plan_of_forces i (next a b) h).choose_spec q
    refine ⟨(m, p), fun q => ?_⟩
    have := hp _ _ (hm q.1) (q.2 _ _)
    refine (Pr_map _ _ _).trans (Eq.trans ?_ this)
    cases i <;> refine congrArg (fun p => Pr (play _ p) _) (funext fun j => ?_) <;> cases j <;> rfl
  | _, lottery Ω law next, S, h => by
    simp only [Forces] at h
    choose p hp using fun ω => exists_plan_of_forces i (next ω) (h ω)
    refine ⟨p, fun q => ?_⟩
    refine (Pr_bind _ _ _).trans ?_
    refine (congrArg (expect law) (funext fun ω => ?_)).trans (expect_const law 0)
    refine (Pr_map _ _ _).trans (Eq.trans ?_ (hp ω (q ω)))
    refine congrArg (fun p => Pr (play _ p) _) (funext fun j => ?_)
    cases i <;> cases j <;> rfl

variable {r N : ℕ} {D : PublicDebate r}

/-- If on every allowed record each advocate can force the correct verdict, the debate is exact. -/
theorem correct_of_forces {J : Judge D.Path N} {f : Problem N}
    (h : ∀ (z : f.promise) (i : Advocate), D.Forces i fun m => J.verdict z m = f.decision z) :
    (D.protocol J.toRandom).Correct f 0 := by
  refine (D.correct_iff J f 0).mpr fun z i => ?_
  obtain ⟨p, hp⟩ := D.exists_plan_of_forces i (h z i)
  refine ⟨PMF.pure p, fun ν => ?_⟩
  rw [law, Pr_bind, expect_product]
  refine le_of_eq ((expect_pure p _).trans ?_)
  exact (congrArg (expect ν) (funext hp)).trans (expect_const ν 0)

end TrulyConcurrentDebate.PublicDebate
