module

public import TrulyConcurrentDebate.Machine.Library
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Programs as feasible functions

A function computed by a program in polynomial time is feasible. A feasible loop runs the program on
a tape given by two lists. Together with `Feasible.polyTime` this shows that polynomial time is the
same on machines and on commands, so the closure properties of feasible functions hold for
polynomial time. This is needed to combine the programs of the cited theorem, which are only known
to exist, with the algorithms of the paper.
-/

@[expose] public section

namespace TrulyConcurrentDebate.Machine

/-- A tape cell, `none` for a blank. -/
abbrev Cell := Option Bool

/-- The symbol in a cell. -/
def Cell.symbol (c : Cell) : Symbol := c.elim .blank .ofBool

/-- A configuration, the number of the state, the cells to the left and those from the head on. -/
abbrev Frame := ℕ × (List Cell × List Cell)

namespace Simulate

/-- A table entry, a number for the instruction, the next state and the symbol that is written. -/
abbrev Entry := ℕ × (ℕ × Cell)

/-- The cell of a symbol. -/
def cell : Symbol → Cell
  | .blank => none
  | .zero => some false
  | .one => some true

theorem symbol_cell (s : Symbol) : (cell s).symbol = s := by cases s <;> rfl

variable {Λ : Type}

/-- An instruction as a table entry. Without memory and coins the two jumps go to the first state.
-/
def entry (num : Λ → ℕ) : Option (Instruction Λ) → Entry
  | none => (0, (0, none))
  | some (.left q) => (1, (num q, none))
  | some (.right q) => (2, (num q, none))
  | some (.write s q) => (3, (num q, cell s))
  | some (.lookup q _) => (4, (num q, none))
  | some (.flip q _) => (4, (num q, none))

/-- The number of a symbol. -/
def index (c : Cell) : ℕ := c.elim 0 fun b => bif b then 2 else 1

/-- The table of a program as data. -/
def table (p : Program) : List (List Entry) :=
  List.ofFn fun q : p.State =>
    [.blank, .zero, .one].map fun s => entry Fin.val (p.transitions q s)

/-- One step, "by the table". Nothing happens after the program has halted. -/
def act (e : Entry) (y : Frame) : Frame :=
  if e.1 = 0 then y
  else if e.1 = 1 then (e.2.1, (y.2.1.tail, y.2.1.headD none :: y.2.2.headD none :: y.2.2.tail))
  else if e.1 = 2 then (e.2.1, (y.2.2.headD none :: y.2.1, y.2.2.tail))
  else if e.1 = 3 then (e.2.1, (y.2.1, e.2.2 :: y.2.2.tail))
  else (e.2.1, y.2)

theorem act_left (n : ℕ) (c : Cell) (y : Frame) : act (1, (n, c)) y =
    (n, (y.2.1.tail, y.2.1.headD none :: y.2.2.headD none :: y.2.2.tail)) := rfl

theorem act_right (n : ℕ) (c : Cell) (y : Frame) : act (2, (n, c)) y =
    (n, (y.2.2.headD none :: y.2.1, y.2.2.tail)) := rfl

theorem act_write (n : ℕ) (c : Cell) (y : Frame) : act (3, (n, c)) y =
    (n, (y.2.1, c :: y.2.2.tail)) := rfl

theorem act_jump (n : ℕ) (c : Cell) (y : Frame) : act (4, (n, c)) y = (n, y.2) := rfl

/-- The table entry for a frame. -/
def current (T : List (List Entry)) (y : Frame) : Entry :=
  (T.getD y.1 []).getD (index (y.2.2.headD none)) (0, (0, none))

/-- The word from the head to the first blank. -/
def read (R : List Cell) : List Bool := R.foldr (fun c w => c.elim [] fun b => b :: w) []

/-- The tape of a frame. -/
def tapeOf (y : List Cell × List Cell) : Turing.Tape Symbol :=
  tape (y.1.map Cell.symbol) (y.2.map Cell.symbol)

/-- The frame `y` describes the configuration `c`. -/
def Describes {p : Program} (y : Frame) (c : Config p.State) : Prop :=
  y.1 = c.state.val ∧ tapeOf y.2 = c.tape ∧ c.coins = fun _ => false

theorem tapeOf_head (L R : List Cell) :
    tapeOf (L, R) = tape (L.map Cell.symbol) ((R.headD none).symbol :: R.tail.map Cell.symbol) := by
  cases R with
  | nil => exact (tape_append_blank _ []).symm
  | cons a R => rfl

theorem current_table {p : Program} {y : Frame} {c : Config p.State} (h : Describes y c) :
    current (table p) y = entry Fin.val (p.transitions c.state c.tape.head) := by
  obtain ⟨h₁, h₂, -⟩ := h
  have hhead : c.tape.head = (y.2.2.headD none).symbol := by
    rw [← h₂, ← Prod.mk.eta (p := y.2), tapeOf_head, tape_head]
  have hrow : (table p).getD y.1 [] =
      [.blank, .zero, .one].map fun s => entry Fin.val (p.transitions c.state s) := by
    rw [h₁, table, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  rw [current, hrow, hhead]
  rcases y.2.2.headD none with _ | _ | _ <;> rfl

theorem act_current {p : Program} {y : Frame} {c : Config p.State} (h : Describes y c) :
    match p.step (fun _ => false) c with
    | none => act (current (table p) y) y = y
    | some c' => Describes (act (current (table p) y) y) c' := by
  rw [current_table h]
  obtain ⟨h₁, h₂, h₃⟩ := h
  have ht := tapeOf_head y.2.1 y.2.2
  rw [Prod.mk.eta, h₂] at ht
  rw [Program.step, Transitions.step]
  cases hi : p.transitions c.state c.tape.head with
  | none => rfl
  | some i =>
    cases i with
    | left q =>
      rw [entry, act_left]
      refine ⟨rfl, ?_, h₃⟩
      change _ = c.tape.move .left
      rw [ht, tape_left]
      cases y.2.1 <;> rfl
    | right q =>
      rw [entry, act_right]
      refine ⟨rfl, ?_, h₃⟩
      change _ = c.tape.move .right
      rw [ht, tape_right]
      rfl
    | write s q =>
      rw [entry, act_write]
      refine ⟨rfl, ?_, h₃⟩
      change _ = c.tape.write s
      rw [ht, tape_write, tapeOf, List.map_cons, symbol_cell]
    | lookup q q' =>
      rw [entry, act_jump]
      exact ⟨rfl, h₂, h₃⟩
    | flip q q' =>
      rw [entry, act_jump]
      refine ⟨?_, h₂, ?_⟩
      · change q.val = (bif c.coins 0 then q' else q).val
        rw [h₃]
        rfl
      · change (fun n => c.coins (n + 1)) = _
        rw [h₃]

theorem iterate_steps {p : Program} {n : ℕ} {c c' : Config p.State}
    (h : Steps (p.step fun _ => false) n c c') {y : Frame} (hy : Describes y c) :
    Describes ((fun y => act (current (table p) y) y)^[n] y) c' := by
  induction h generalizing y with
  | refl => exact hy
  | head hs _ ih =>
    rw [Function.iterate_succ_apply]
    have := act_current hy
    rw [hs] at this
    exact ih this

theorem read_eq (R : List Cell) : read R = readSymbols (R.map Cell.symbol) := by
  induction R with
  | nil => rfl
  | cons c R ih => rcases c with _ | _ | _ <;> simp [read, Cell.symbol, Symbol.ofBool, readSymbols,
      ← ih]

/-- The program run for `n` steps. -/
def run (p : Program) (n : ℕ) (w : List Bool) : List Bool :=
  read ((fun y => act (current (table p) y) y)^[n] (0, ([], w.map some))).2.2

theorem run_eq {p : Program} {w o : List Bool} {t n : ℕ}
    (h : p.Outputs (fun _ => false) w (fun _ => false) t o) (hn : t ≤ n) : run p n w = o := by
  obtain ⟨c, ⟨m, hm, hs⟩, hhalt, ho⟩ := h
  have h₀ : Describes (p := p) (0, ([], w.map some)) (p.init w fun _ => false) := by
    refine ⟨rfl, ?_, rfl⟩
    change tape [] ((w.map some).map Cell.symbol) = tape [] (w.map .ofBool)
    rw [List.map_map]
    rfl
  have h₁ := iterate_steps hs h₀
  have hfix := act_current h₁
  rw [hhalt] at hfix
  have : (fun y => act (current (table p) y) y)^[n] (0, ([], w.map some)) =
      (fun y => act (current (table p) y) y)^[m] (0, ([], w.map some)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (hm.trans hn)
    rw [Nat.add_comm, Function.iterate_add_apply]
    exact Function.iterate_fixed (f := fun y => act (current (table p) y) y) hfix k
  rw [run, this, ← ho, ← h₁.2.1, read_eq]
  exact (readTape_tape _ _).symm

/-! ### The size of a frame -/

theorem exists_state_bound (T : List (List Entry)) :
    ∃ Q, ∀ y, (current T y).2.1 ≤ Q ∧ size (current T y).2.2 ≤ 2 := by
  refine ⟨(T.flatten.map fun e => e.2.1).sum, fun y => ⟨?_, ?_⟩⟩
  · rw [current, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rcases h : T[y.1]? with _ | row
    · simp
    rw [Option.getD_some]
    rcases h' : row[index (y.2.2.headD none)]? with _ | e
    · exact Nat.zero_le _
    rw [Option.getD_some]
    refine List.single_le_sum (by simp) _ (List.mem_map.mpr ⟨e, ?_, rfl⟩)
    exact List.mem_flatten.mpr ⟨row, List.mem_of_getElem? h, List.mem_of_getElem? h'⟩
  · rcases (current T y).2.2 with _ | b <;> simp

theorem size_cell (c : Cell) : size c ≤ 2 := by cases c <;> simp

theorem size_tail_le {α : Type} [Coded α] (l : List α) : size l.tail ≤ size l :=
  size_le_of_sublist (List.tail_sublist l)

/-- In each step the tape grows by at most two cells. -/
theorem size_act {T : List (List Entry)} {Q : ℕ}
    (hQ : ∀ y, (current T y).2.1 ≤ Q ∧ size (current T y).2.2 ≤ 2) {y : Frame} (hy : y.1 ≤ Q) :
    (act (current T y) y).1 ≤ Q ∧
      2 * size (act (current T y) y).2.1 + size (act (current T y) y).2.2 ≤
        2 * size y.2.1 + size y.2.2 + 12 := by
  obtain ⟨h₁, h₂⟩ := hQ y
  have h₃ := size_cell (y.2.1.headD none)
  have h₄ := size_cell (y.2.2.headD none)
  have h₅ := size_tail_le y.2.1
  have h₆ := size_tail_le y.2.2
  rw [act]
  split_ifs
  · exact ⟨hy, by omega⟩
  · refine ⟨h₁, ?_⟩
    simp only [size_cons]
    omega
  · refine ⟨h₁, ?_⟩
    simp only [size_cons]
    omega
  · refine ⟨h₁, ?_⟩
    simp only [size_cons]
    omega
  · exact ⟨h₁, by dsimp only; omega⟩

end Simulate

open Simulate in
/-- The bounded simulation of a fixed program is feasible. -/
theorem Feasible.simulate {α : Type} [Coded α] (p : Program) {n : Memory × α → ℕ}
    {w : Memory × α → List Bool} (hn : Feasible n) (hw : Feasible w) :
    Feasible fun x => Simulate.run p (n x) (w x) := by
  obtain ⟨Q, hQ⟩ := exists_state_bound (table p)
  have hread {l : Memory × α → List Cell} (hl : Feasible l) :
      Feasible fun x => Simulate.read (l x) := by
    refine foldr (h := fun _ (c : Cell) (w : List Bool) => c.elim [] fun b => b :: w)
      (by fun_prop) hl (const []) (fun x => 4 * Machine.size (l x) + 1) (by fun_prop) ?_
    intro x v hv
    have h (v : List Cell) : (Simulate.read v).length ≤ v.length := by
      induction v with
      | nil => exact le_rfl
      | cons c v ih =>
        rcases c with _ | b
        · exact Nat.zero_le _
        · exact Nat.succ_le_succ ih
    have h₁ := h v
    have h₂ := hv.length_le
    have h₃ := length_le_size (l x)
    change Machine.size (Simulate.read v) ≤ _
    rw [size_bits]
    omega
  have hstep : Feasible fun y : Memory × (α × Frame) => act (current (table p) y.2.2) y.2.2 := by
    unfold act current index
    fun_prop
  let s (x : Memory × α) : Frame := (0, ([], (w x).map Option.some))
  have hs : Feasible s := by unfold s; fun_prop
  have hiter (x : Memory × α) (i : ℕ) :
      ((fun y => act (current (table p) y) y)^[i] (s x)).1 ≤ Q ∧
        2 * Machine.size ((fun y => act (current (table p) y) y)^[i] (s x)).2.1 +
          Machine.size ((fun y => act (current (table p) y) y)^[i] (s x)).2.2 ≤
            Machine.size (s x) + 12 * i := by
    induction i with
    | zero =>
      refine ⟨Nat.zero_le _, ?_⟩
      simp only [Function.iterate_zero, id_eq, size_prod']
      omega
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h₁, h₂⟩ := size_act hQ ih.1
      exact ⟨h₁, by omega⟩
  obtain ⟨b, hb, h⟩ := (show Feasible fun x =>
    2 * (Q + 1) + (Machine.size (s x) + 12 * n x + 1) + 1 by fun_prop).poly_bound
  have := iterate (h := fun _ y => act (current (table p) y) y) hstep hn hs hb fun x i hi => by
    refine le_trans ?_ (h x)
    obtain ⟨h₁, h₂⟩ := hiter x i
    rw [size_prod', size_prod', size_nat]
    omega
  exact hread this.snd.snd

/-- **Polynomial time on machines is polynomial time on commands.** -/
theorem PolyTime.feasible {α β : Type} [Coded α] [Coded β] {f : α → β} (hf : PolyTime f) :
    Feasible fun x : Memory × α => f x.2 := by
  obtain ⟨p, k, hp⟩ := hf
  have h₁ : Feasible fun x : Memory × α => (Raw.mk (enc x.2)).word := Feasible.arg.toRaw.word
  have h₂ : Feasible fun x : Memory × α =>
      Raw.mk (Simulate.run p ((size x.2 + 2) ^ k) (Raw.mk (enc x.2)).word) :=
    (Feasible.simulate p (by fun_prop) h₁).raw
  exact h₂.recode fun x => (Simulate.run_eq (hp _ _ x.2) le_rfl).symm

theorem polyTime_iff_feasible {α β : Type} [Coded α] [Coded β] {f : α → β} :
    PolyTime f ↔ Feasible fun x : Memory × α => f x.2 := ⟨PolyTime.feasible, Feasible.polyTime⟩

/-- Polynomial-time functions are closed under composition. -/
theorem PolyTime.comp {α β γ : Type} [Coded α] [Coded β] [Coded γ] {g : β → γ} {f : α → β}
    (hg : PolyTime g) (hf : PolyTime f) : PolyTime fun a => g (f a) :=
  (hg.feasible.comp hf.feasible).polyTime

/-- The form of `PolyTime.feasible` for calls inside a feasible function. -/
theorem PolyTime.call {α β γ : Type} [Coded α] [Coded β] [Coded γ] {g : β → γ}
    (hg : PolyTime g) {f : Memory × α → β} (hf : Feasible f) : Feasible fun x => g (f x) :=
  hg.feasible.comp hf

end TrulyConcurrentDebate.Machine
