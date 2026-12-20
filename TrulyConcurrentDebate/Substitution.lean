module

public import TrulyConcurrentDebate.Judge
public import TrulyConcurrentDebate.PublicDebate

/-!
# Pulling a debate back along an encoding

Theorem 2.6 and Corollary 3.7 write a word `x` on `n` bits into a longer record `z(x)`. Every entry
of `z(x)` is a constant, a bit of `x` or its complement. A debate about `z(x)` is then a debate
about `x` in which the judge still makes at most one read.
-/

@[expose] public section

namespace TrulyConcurrentDebate

/-- An entry of an encoded record. -/
inductive Source (n : ℕ) where
  /-- A constant. -/
  | const (b : Bool)
  /-- The bit `x_i`, complemented if `c` is true. -/
  | bit (i : Fin n) (c : Bool)

/-- The value of an entry. -/
def Source.eval {n : ℕ} (x : Word n) : Source n → Bool
  | const b => b
  | bit i c => xor (x i) c

/-- An encoding of words on `n` bits as records of length `N`, entry by entry. -/
abbrev Substitution (n N : ℕ) := Fin N → Source n

namespace Substitution

variable {n N : ℕ}

/-- The encoded record `z(x)`. -/
def apply (σ : Substitution n N) (x : Word n) : Word N := fun j => (σ j).eval x

variable [NeZero n] (σ : Substitution n N)

/-- "A read returns a constant, a bit of `x`, or its complement." The address and rule on `x` that
replace an address and rule on `z(x)`. -/
def inspection (r : Fin N × (Bool → Bool)) : Fin n × (Bool → Bool) :=
  match σ r.1 with
  | .const b => (0, fun _ => r.2 b)
  | .bit i c => (i, fun v => r.2 (xor v c))

theorem inspection_eval (r : Fin N × (Bool → Bool)) (x : Word n) :
    (σ.inspection r).2 (x (σ.inspection r).1) = r.2 (σ.apply x r.1) := by
  rw [inspection, apply]
  cases σ r.1 <;> rfl

end Substitution

variable {n N : ℕ} {T : Type*}

/-- The judge on `x` that simulates a deterministic judge on `z(x)`. -/
def Judge.pullback [NeZero n] (σ : Substitution n N) (J : Judge T N) : Judge T n where
  address m := (σ.inspection (J.address m, J.rule m)).1
  rule m := (σ.inspection (J.address m, J.rule m)).2

theorem Judge.verdict_pullback [NeZero n] (σ : Substitution n N) (J : Judge T N) (x : Word n)
    (m : T) : (J.pullback σ).verdict x m = J.verdict (σ.apply x) m :=
  σ.inspection_eval (J.address m, J.rule m) x

/-- The judge on `x` that simulates a judge on `z(x)`. -/
noncomputable def RandomJudge.pullback [NeZero n] (σ : Substitution n N) (J : RandomJudge T N) :
    RandomJudge T n := fun m => (J m).map σ.inspection

theorem RandomJudge.verdict_pullback [NeZero n] (σ : Substitution n N) (J : RandomJudge T N)
    (x : Word n) (m : T) : (J.pullback σ).verdict x m = J.verdict (σ.apply x) m := by
  rw [verdict, pullback, PMF.map_comp, verdict]
  congr 1
  funext r
  exact σ.inspection_eval r x

/-- The same debate, judged on encoded records. The plans are unchanged. -/
def Protocol.pullback (P : Protocol N) (z : Word n → Word N) : Protocol n where
  Plan := P.Plan
  verdict x := P.verdict (z x)

theorem Debate.protocol_pullback [NeZero n] {O : LabelledOrder} (D : Debate O)
    (σ : Substitution n N) (J : RandomJudge D.Transcript N) :
    D.protocol (J.pullback σ) = (D.protocol J).pullback σ.apply := by
  simp only [Debate.protocol, Protocol.pullback, RandomJudge.verdict_pullback]

theorem PublicDebate.protocol_pullback [NeZero n] {r : ℕ} (D : PublicDebate r)
    (σ : Substitution n N) (J : RandomJudge D.Path N) :
    D.protocol (J.pullback σ) = (D.protocol J).pullback σ.apply := by
  have h (x : Word n) : (J.pullback σ).verdict x = J.verdict (σ.apply x) :=
    funext (J.verdict_pullback σ x)
  simp only [PublicDebate.protocol, Protocol.pullback, h]

/-- The problem `f'` is `f` on encoded records. -/
def Problem.Encodes (f : Problem N) (z : Word n → Word N) (f' : Problem n) : Prop :=
  ∀ x : f'.promise, ∃ h : z x ∈ f.promise, f.decision ⟨z x, h⟩ = f'.decision x

theorem Protocol.Directional.pullback {P : Protocol N} {f : Problem N} {f' : Problem n} {ε : ℝ}
    {z : Word n → Word N} (hf : f.Encodes z f') (h : P.Directional f ε) :
    (P.pullback z).Directional f' ε := fun x => by
  obtain ⟨hx, hfx⟩ := hf x
  have := h ⟨z x, hx⟩
  rwa [hfx] at this

theorem Protocol.Correct.pullback {P : Protocol N} {f : Problem N} {f' : Problem n} {ε : ℝ}
    {z : Word n → Word N} (hf : f.Encodes z f') (h : P.Correct f ε) :
    (P.pullback z).Correct f' ε := fun x i => by
  obtain ⟨hx, hfx⟩ := hf x
  have := h ⟨z x, hx⟩ i
  rwa [hfx] at this

end TrulyConcurrentDebate
