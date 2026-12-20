module

public import TrulyConcurrentDebate.Machine.Execution
public import TrulyConcurrentDebate.Machine.Program

/-!
# The tableau of a run

The theorem of Cook and Levin turns a polynomial-time relation into circuits. The relation is
decided by a program of the machine model (`Program.lean`): a Turing machine with one tape, which
may also read a memory and flip coins. For the tableau the memory and the coins are all zero, so
that the run is fixed by the input, and a halted configuration stays as it is.

The cell at position `a` after `t` steps holds a symbol and, if the head is there, the state
(`view`). It follows from the cells at `a - 1`, `a` and `a + 1` after `t - 1` steps by a fixed
rule (`view_succ`). This locality is what the circuits of `CookLevin.lean` compute, row by row.
-/

@[expose] public section

namespace TrulyConcurrentDebate.Machine

open Turing

namespace Program

variable (p : Program)

/-- The memory and the coins of the tableau: all zero. -/
def zeros : ℕ → Bool := fun _ => false

/-- One step with the memory zero. A halted configuration stays. -/
def stepZ (c : Config p.State) : Config p.State := (p.step zeros c).getD c

/-- The move of the head in one step. -/
def shift (c : Config p.State) : ℤ :=
  match p.transitions c.state c.tape.head with
  | some (.left _) => -1
  | some (.right _) => 1
  | _ => 0

/-- The configuration after `t` steps on the input `w`, with all coins zero. -/
def conf (w : List Bool) (t : ℕ) : Config p.State := p.stepZ^[t] (p.init w zeros)

/-- The position of the head after `t` steps. It starts at `0`. -/
def pos (w : List Bool) : ℕ → ℤ
  | 0 => 0
  | t + 1 => pos w t + p.shift (p.conf w t)

/-- A cell of the tableau: a symbol, and the state if the head is there. -/
abbrev Cell := Symbol × Option p.State

/-- The cell at position `a` after `t` steps. -/
def view (w : List Bool) (t : ℕ) (a : ℤ) : p.Cell :=
  ((p.conf w t).tape.nth (a - p.pos w t),
    if a = p.pos w t then some (p.conf w t).state else none)

/-- The state that enters a cell from its left neighbour. -/
def fromLeft (k : p.Cell) : Option p.State :=
  k.2.bind fun q => match p.transitions q k.1 with
    | some (.right q') => some q'
    | _ => none

/-- The state that enters a cell from its right neighbour. -/
def fromRight (k : p.Cell) : Option p.State :=
  k.2.bind fun q => match p.transitions q k.1 with
    | some (.left q') => some q'
    | _ => none

/-- **The local rule** of the tableau: a cell after a step, from the cell and its two neighbours
before it. -/
def rule (k₁ k₂ k₃ : p.Cell) : p.Cell :=
  match k₂.2 with
  | some q => match p.transitions q k₂.1 with
    | none => k₂
    | some (.left _) => (k₂.1, none)
    | some (.right _) => (k₂.1, none)
    | some (.write s q') => (s, some q')
    | some (.lookup q₀ _) => (k₂.1, some q₀)
    | some (.flip q₀ _) => (k₂.1, some q₀)
  | none => (k₂.1, (p.fromLeft k₁).or (p.fromRight k₃))

theorem conf_succ (w : List Bool) (t : ℕ) : p.conf w (t + 1) = p.stepZ (p.conf w t) :=
  Function.iterate_succ_apply' _ _ _

theorem coins_conf (w : List Bool) (t : ℕ) : (p.conf w t).coins = zeros := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [conf_succ]
    unfold stepZ step Transitions.step
    cases h : p.transitions (p.conf w t).state (p.conf w t).tape.head with
    | none => simpa using ih
    | some i =>
      cases i <;> simp only [Option.map_some, Option.getD_some, Instruction.apply, ih]
      funext n
      rfl

theorem fromLeft_view (w : List Bool) (t : ℕ) (b : ℤ) :
    p.fromLeft (p.view w t b) = if b = p.pos w t then
      (match p.transitions (p.conf w t).state (p.conf w t).tape.head with
        | some (.right q') => some q'
        | _ => none) else none := by
  unfold fromLeft view
  split_ifs with h
  · subst h
    simp
  · rfl

theorem fromRight_view (w : List Bool) (t : ℕ) (b : ℤ) :
    p.fromRight (p.view w t b) = if b = p.pos w t then
      (match p.transitions (p.conf w t).state (p.conf w t).tape.head with
        | some (.left q') => some q'
        | _ => none) else none := by
  unfold fromRight view
  split_ifs with h
  · subst h
    simp
  · rfl

/-- **The tableau is local**: each cell after a step follows from three cells before it. -/
theorem view_succ (w : List Bool) (t : ℕ) (a : ℤ) :
    p.view w (t + 1) a = p.rule (p.view w t (a - 1)) (p.view w t a) (p.view w t (a + 1)) := by
  have hc := p.coins_conf w t
  have hL : p.fromLeft ((p.conf w t).tape.nth (a - 1 - p.pos w t),
      if a - 1 = p.pos w t then some (p.conf w t).state else none) = _ :=
    p.fromLeft_view w t (a - 1)
  have hR : p.fromRight ((p.conf w t).tape.nth (a + 1 - p.pos w t),
      if a + 1 = p.pos w t then some (p.conf w t).state else none) = _ :=
    p.fromRight_view w t (a + 1)
  have hpos : p.pos w (t + 1) = p.pos w t + p.shift (p.conf w t) := rfl
  have hview : p.view w t a = ((p.conf w t).tape.nth (a - p.pos w t),
      if a = p.pos w t then some (p.conf w t).state else none) := rfl
  rw [hview]
  unfold view
  rw [hpos, conf_succ]
  generalize p.conf w t = c at hc hL hR ⊢
  generalize p.pos w t = P at hL hR ⊢
  unfold stepZ step Transitions.step shift rule
  by_cases ha : a = P
  · subst ha
    have h₀ : a - a = 0 := Int.sub_self a
    simp only [ite_true, h₀, Tape.nth_zero]
    cases hT : p.transitions c.state c.tape.head with
    | none => simp
    | some i =>
      cases i with
      | left q' =>
        simp only [Option.map_some, Option.getD_some, Instruction.apply, Tape.move_left_nth]
        refine Prod.ext ?_ ?_
        · change c.tape.nth _ = c.tape.nth 0
          congr 1
          omega
        · simp only [show a ≠ a + -1 by omega, ite_false]
      | right q' =>
        simp only [Option.map_some, Option.getD_some, Instruction.apply, Tape.move_right_nth]
        refine Prod.ext ?_ ?_
        · change c.tape.nth _ = c.tape.nth 0
          congr 1
          omega
        · simp only [show a ≠ a + 1 by omega, ite_false]
      | write s q' =>
        simp only [Option.map_some, Option.getD_some, Instruction.apply, Int.add_zero, h₀,
          ite_true, Tape.nth_zero]
        rfl
      | lookup q₀ q₁ =>
        simp [Instruction.apply, hc, zeros]
      | flip q₀ q₁ =>
        simp [Instruction.apply, hc, zeros]
  · simp only [ha, ite_false]
    rw [hL, hR]
    cases hT : p.transitions c.state c.tape.head with
    | none =>
      simp only [Option.map_none, Option.getD_none, Int.add_zero, ha, ite_false]
      split_ifs <;> simp
    | some i =>
      cases i with
      | left q' =>
        simp only [Option.map_some, Option.getD_some, Instruction.apply, Tape.move_left_nth]
        by_cases h₂ : a + 1 = P
        · have h₁ : a - 1 ≠ P := by omega
          simp only [h₁, h₂, ite_false, ite_true, Option.none_or]
          refine Prod.ext ?_ ?_
          · change c.tape.nth _ = c.tape.nth _
            congr 1
            omega
          · simp only [show a = P + -1 by omega, ite_true]
        · have h₁ : a ≠ P + -1 := by omega
          simp only [h₂, ite_false, h₁]
          refine Prod.ext ?_ ?_
          · change c.tape.nth _ = c.tape.nth _
            congr 1
            omega
          · split_ifs <;> simp
      | right q' =>
        simp only [Option.map_some, Option.getD_some, Instruction.apply, Tape.move_right_nth]
        by_cases h₁ : a - 1 = P
        · simp only [h₁, ite_true, Option.some_or]
          refine Prod.ext ?_ ?_
          · change c.tape.nth _ = c.tape.nth _
            congr 1
            omega
          · simp only [show a = P + 1 by omega, ite_true]
        · have h₂ : a ≠ P + 1 := by omega
          simp only [h₁, ite_false, h₂, Option.none_or]
          refine Prod.ext ?_ ?_
          · change c.tape.nth _ = c.tape.nth _
            congr 1
            omega
          · split_ifs <;> simp
      | write s q' =>
        simp only [Option.map_some, Option.getD_some, Instruction.apply, Tape.write_nth,
          Int.add_zero]
        have h₀ : a - P ≠ 0 := by omega
        simp only [h₀, ite_false, ha]
        split_ifs <;> simp
      | lookup q₀ q₁ =>
        simp only [Option.map_some, Option.getD_some, Instruction.apply, Int.add_zero, ha,
          ite_false]
        split_ifs <;> simp
      | flip q₀ q₁ =>
        simp only [Option.map_some, Option.getD_some, Instruction.apply, Int.add_zero, ha,
          ite_false]
        split_ifs <;> simp

/-! ### The first row, the far cells and the last row -/

theorem wordTape_nth_negSucc (w : List Bool) (n : ℕ) :
    (wordTape w).nth (Int.negSucc n) = .blank := by
  simp [wordTape, Tape.mk₁, Tape.mk₂, Tape.nth, ListBlank.nth_mk]

theorem wordTape_nth_nat (w : List Bool) (n : ℕ) :
    (wordTape w).nth n = (w.map Symbol.ofBool).getI n := by
  simp [wordTape, Tape.mk₁, Tape.mk₂, ListBlank.nth_mk]

theorem view_zero (w : List Bool) (a : ℤ) :
    p.view w 0 a = ((wordTape w).nth a, if a = 0 then some 0 else none) := by
  simp only [view, conf, pos, init, Function.iterate_zero, id_eq, Int.sub_zero]
  rfl

theorem shift_bound (c : Config p.State) : -1 ≤ p.shift c ∧ p.shift c ≤ 1 := by
  unfold shift
  split <;> omega

/-- The head moves at most one cell in each step. -/
theorem pos_bound (w : List Bool) (t : ℕ) : -(t : ℤ) ≤ p.pos w t ∧ p.pos w t ≤ t := by
  induction t with
  | zero => simp [pos]
  | succ t ih =>
    have := p.shift_bound (p.conf w t)
    simp only [pos]
    omega

theorem rule_blank : p.rule (.blank, none) (.blank, none) (.blank, none) = (.blank, none) := rfl

/-- **The far cells stay blank**: after `t` steps, the cells more than `t` cells away from the
input hold a blank and not the head. -/
theorem view_far (w : List Bool) (t : ℕ) (a : ℤ) (ha : a < -t ∨ (w.length : ℤ) + t < a) :
    p.view w t a = (.blank, none) := by
  induction t generalizing a with
  | zero =>
    rw [view_zero]
    have ha0 : a ≠ 0 := by omega
    simp only [ha0, ite_false]
    rcases ha with ha | ha
    · obtain ⟨n, rfl⟩ := Int.eq_negSucc_of_lt_zero (by omega : a < 0)
      rw [wordTape_nth_negSucc]
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ a)
      rw [wordTape_nth_nat, List.getI_eq_default _ (by simp; omega)]
      rfl
  | succ t ih =>
    rw [view_succ, ih, ih, ih] <;> first | rfl | omega

theorem iterate_of_steps {σ : Type*} {f : σ → Option σ} {m : ℕ} {a c : σ} (h : Steps f m a c) :
    (fun x => (f x).getD x)^[m] a = c := by
  induction h with
  | refl => rfl
  | head hs _ ih =>
    rw [Function.iterate_succ_apply]
    simpa [hs] using ih

/-- A run that halts within `T` steps is in its final configuration after `T` steps. -/
theorem conf_of_outputs {w out : List Bool} {T : ℕ} (h : p.Outputs zeros w zeros T out) :
    p.step zeros (p.conf w T) = none ∧ readTape (p.conf w T).tape = out := by
  obtain ⟨c, ⟨m, hm, hs⟩, hc, ho⟩ := h
  have h₁ : p.stepZ^[m] (p.init w zeros) = c := iterate_of_steps hs
  have h₂ : p.stepZ c = c := by simp [stepZ, hc]
  have h₃ : p.conf w T = c := by
    unfold conf
    rw [show T = (T - m) + m by omega, Function.iterate_add_apply, h₁]
    exact Function.iterate_fixed h₂ _
  rw [h₃]
  exact ⟨hc, ho⟩

theorem readSymbols_eq_single {l : List Symbol} {b : Bool} (h : readSymbols l = [b]) :
    l.getI 0 = Symbol.ofBool b ∧ l.getI 1 = .blank := by
  rcases l with _ | ⟨x, l⟩
  · simp [readSymbols] at h
  · have hrest (h' : readSymbols l = []) : l.getI 0 = .blank := by
      rcases l with _ | ⟨y, l⟩
      · rfl
      · cases y <;> simp_all [readSymbols]
    cases x <;> simp only [readSymbols, List.cons.injEq, reduceCtorEq] at h
    · obtain ⟨rfl, h'⟩ := h
      exact ⟨rfl, hrest h'⟩
    · obtain ⟨rfl, h'⟩ := h
      exact ⟨rfl, hrest h'⟩

/-- A tape that shows the word `[b]` has the bit `b` at the head and a blank after it. -/
theorem nth_of_readTape {T : Tape Symbol} {b : Bool} (h : readTape T = [b]) :
    T.nth 0 = Symbol.ofBool b ∧ T.nth 1 = .blank := by
  have h₀ : T.right₀.nth 0 = T.nth 0 := by simpa using T.right₀_nth 0
  have h₁ : T.right₀.nth 1 = T.nth 1 := by simpa using T.right₀_nth 1
  rw [← h₀, ← h₁]
  unfold readTape at h
  revert h
  refine ListBlank.induction_on T.right₀ fun l h => ?_
  rw [readHalf_mk] at h
  rw [ListBlank.nth_mk, ListBlank.nth_mk]
  exact readSymbols_eq_single h

/-- **The last row shows the output**: for a run that outputs the bit `b`, the head is on a `one`
followed by a blank exactly when `b` is true. -/
theorem output_iff {w : List Bool} {T : ℕ} {b : Bool} (h : p.Outputs zeros w zeros T [b]) :
    (∃ a : ℤ, ∃ q, p.view w T a = (.one, some q) ∧ p.view w T (a + 1) = (.blank, none)) ↔
      b = true := by
  obtain ⟨-, hread⟩ := p.conf_of_outputs h
  obtain ⟨h₀, h₁⟩ := nth_of_readTape hread
  constructor
  · rintro ⟨a, q, ha, -⟩
    simp only [view, Prod.mk.injEq] at ha
    have hp : a = p.pos w T := by
      by_contra hne
      simp [hne] at ha
    rw [hp, Int.sub_self, h₀] at ha
    cases b
    · simp [Symbol.ofBool] at ha
    · rfl
  · rintro rfl
    refine ⟨p.pos w T, (p.conf w T).state, ?_, ?_⟩
    · simp only [view, Int.sub_self, h₀, ite_true]
      rfl
    · simp only [view, show p.pos w T + 1 - p.pos w T = 1 by omega, h₁,
        show p.pos w T + 1 ≠ p.pos w T by omega, ite_false]

end Program

end TrulyConcurrentDebate.Machine
