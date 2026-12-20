module

public import Mathlib.Order.Nat
public import Mathlib.Tactic.Common

/-!
# Bounded execution of deterministic transition systems

`Steps f n a b` says that `n` transitions of `f` lead from `a` to `b`, and `run f fuel a` executes
at most `fuel` of them. `Steps` is what running times are measured in.

Adapted from the library EffectiveTopos, file `Computability/Execution.lean`, copyright (c) 2026
EffectiveTopos contributors, under the MIT licence in `TrulyConcurrentDebate/Machine/LICENSE`. The
bounded relation `Within` is new.
-/

@[expose] public section

namespace TrulyConcurrentDebate.Machine

universe u

variable {σ : Type u}

/-- Exactly `n` transitions, without inserting steps at a halted state. -/
inductive Steps (f : σ → Option σ) : ℕ → σ → σ → Prop
  | refl (a : σ) : Steps f 0 a a
  | head {n : ℕ} {a b c : σ} : f a = some b → Steps f n b c → Steps f (n + 1) a c

/-- Run for at most `fuel` transitions, returning only a terminal configuration. -/
def run (f : σ → Option σ) : ℕ → σ → Option σ
  | 0, a => match f a with
    | none => some a
    | some _ => none
  | fuel + 1, a => match f a with
    | none => some a
    | some b => run f fuel b

variable {f : σ → Option σ} {a b c : σ} {fuel n m : ℕ}

/-- A terminal configuration is returned for every budget, including zero. -/
theorem run_of_halt (h : f a = none) (fuel : ℕ) : run f fuel a = some a := by
  cases fuel <;> simp [run, h]

/-- A successful bounded run reaches a terminal state within its budget. -/
theorem run_sound (h : run f fuel a = some b) : ∃ n ≤ fuel, Steps f n a b ∧ f b = none := by
  induction fuel generalizing a with
  | zero =>
    cases hs : f a with
    | none =>
      have hab : a = b := by simpa [run, hs] using h
      subst b
      exact ⟨0, le_rfl, Steps.refl a, hs⟩
    | some c => simp [run, hs] at h
  | succ fuel ih =>
    cases hs : f a with
    | none =>
      have hab : a = b := by simpa [run, hs] using h
      subst b
      exact ⟨0, Nat.zero_le _, Steps.refl a, hs⟩
    | some c =>
      obtain ⟨n, hn, hsteps, hhalt⟩ := ih (by simpa [run, hs] using h)
      exact ⟨n + 1, Nat.succ_le_succ hn, Steps.head hs hsteps, hhalt⟩

/-- A finite halting run is found by any sufficiently large budget. -/
theorem run_complete (h : Steps f n a b) (hhalt : f b = none) (hbudget : n ≤ fuel) :
    run f fuel a = some b := by
  induction h generalizing fuel with
  | refl a => exact run_of_halt hhalt fuel
  | @head n a c b hs hsteps ih =>
    cases fuel with
    | zero => omega
    | succ fuel => simpa [run, hs] using ih hhalt (Nat.le_of_succ_le_succ hbudget)

/-- Exact correctness statement for bounded execution. -/
theorem run_eq_some_iff : run f fuel a = some b ↔ ∃ n ≤ fuel, Steps f n a b ∧ f b = none :=
  ⟨run_sound, fun ⟨_, hn, hsteps, hhalt⟩ => run_complete hsteps hhalt hn⟩

/-- Once a result is found, increasing the budget preserves that result. -/
theorem run_mono {fuel' : ℕ} (hle : fuel ≤ fuel') (h : run f fuel a = some b) :
    run f fuel' a = some b := by
  obtain ⟨n, hn, hsteps, hhalt⟩ := run_sound h
  exact run_complete hsteps hhalt (hn.trans hle)

/-- A step-preserving encoding also preserves bounded execution and halting checks. -/
theorem run_map {τ : Type*} (g : τ → Option τ) (encode : σ → τ)
    (h : ∀ a, g (encode a) = (f a).map encode) (fuel : ℕ) (a : σ) :
    run g fuel (encode a) = (run f fuel a).map encode := by
  induction fuel generalizing a with
  | zero => cases hs : f a <;> simp [run, h, hs]
  | succ fuel ih => cases hs : f a <;> simp [run, h, hs, ih]

theorem Steps.trans (h : Steps f n a b) (h' : Steps f m b c) : Steps f (n + m) a c := by
  induction h with
  | refl => simpa using h'
  | head hs _ ih => rw [Nat.add_right_comm]; exact .head hs (ih h')

/-! ### At most a given number of transitions -/

/-- At most `n` transitions lead from `a` to `b`. -/
def Within (f : σ → Option σ) (n : ℕ) (a b : σ) : Prop := ∃ m ≤ n, Steps f m a b

theorem Within.refl (a : σ) (n : ℕ) : Within f n a a := ⟨0, Nat.zero_le _, .refl a⟩

theorem Within.single (h : f a = some b) : Within f 1 a b := ⟨1, le_rfl, .head h (.refl b)⟩

theorem Within.mono (h : Within f n a b) (hn : n ≤ m) : Within f m a b := by
  obtain ⟨k, hk, hs⟩ := h
  exact ⟨k, hk.trans hn, hs⟩

theorem Within.trans (h : Within f n a b) (h' : Within f m b c) : Within f (n + m) a c := by
  obtain ⟨k, hk, hs⟩ := h
  obtain ⟨k', hk', hs'⟩ := h'
  exact ⟨k + k', Nat.add_le_add hk hk', hs.trans hs'⟩

theorem Within.head (h : f a = some b) (h' : Within f n b c) : Within f (n + 1) a c := by
  obtain ⟨k, hk, hs⟩ := h'
  exact ⟨k + 1, Nat.succ_le_succ hk, .head h hs⟩

/-- A run that reaches a terminal configuration within the budget is found by `run`. -/
theorem Within.run_eq (h : Within f n a b) (hb : f b = none) : run f n a = some b := by
  obtain ⟨k, hk, hs⟩ := h
  exact run_complete hs hb hk

/-- A transition of one system is simulated by at most `n` transitions of another. -/
theorem Steps.simulate {τ : Type*} {g : τ → Option τ} {enc : σ → τ} {cost : σ → ℕ} {B : ℕ}
    (h : Steps f n a b) (hsim : ∀ s s', f s = some s' → Within g (cost s) (enc s) (enc s'))
    (hcost : ∀ k s, k < n → Steps f k a s → cost s ≤ B) : Within g (n * B) (enc a) (enc b) := by
  induction h with
  | refl a => exact .refl _ _
  | @head n a c b hs hsteps ih =>
    have h₁ := (hsim _ _ hs).mono (hcost 0 a (Nat.succ_pos _) (.refl _))
    have h₂ := ih fun k s hk hks => hcost (k + 1) s (Nat.succ_lt_succ hk) (.head hs hks)
    exact (h₁.trans h₂).mono (by rw [Nat.succ_mul, Nat.add_comm (n * B)])

end TrulyConcurrentDebate.Machine
