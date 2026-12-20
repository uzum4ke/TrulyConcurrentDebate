module

public import TrulyConcurrentDebate.Machine.Execution
public import Mathlib.Computability.TuringMachine.Tape
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.DeriveFintype

/-!
# Finite-table machines with random access and coins

The computation model for the running times of the paper. A program is a finite table of transitions
over the alphabet blank, zero, one. In one step a machine writes one symbol, moves its head by one
cell, reads one bit of a memory, or flips a coin. The memory is the "random access" of
Proposition 7.3. A lookup reads the address written in binary from the head to the first blank, and
the next state depends on the bit stored there. So a step is a bit operation or a table access.

Words are given on an otherwise blank tape with the head on the first symbol, and the output is
read from the head to the first blank.

Adapted from the library EffectiveTopos, files `Computability/TuringMachine.lean` and
`Computability/TuringMachine/FiniteControl.lean`, copyright (c) 2026 EffectiveTopos contributors,
under the MIT licence in `TrulyConcurrentDebate/Machine/LICENSE`. The two instructions `lookup` and
`flip`, words as inputs and outputs, and the running times are new. A program without them is a
Post-Turing machine, `Turing.TM0` in Mathlib.
-/

@[expose] public section

namespace TrulyConcurrentDebate.Machine

open Turing (Tape ListBlank)

/-! ### Symbols and words on a tape -/

/-- The fixed tape alphabet. `blank`, rather than the bit `zero`, is the default. -/
inductive Symbol
  | blank
  | zero
  | one
  deriving DecidableEq, Repr, Inhabited, Fintype

/-- A bit as a nonblank symbol. -/
def Symbol.ofBool (b : Bool) : Symbol := if b then .one else .zero

@[simp] theorem Symbol.default_eq : (default : Symbol) = .blank := rfl

@[simp] theorem Symbol.ofBool_ne_blank (b : Bool) : Symbol.ofBool b ≠ .blank := by
  cases b <;> simp [ofBool]

/-- The word written from the start of a list of symbols up to the first blank. -/
def readSymbols : List Symbol → List Bool
  | [] => []
  | .blank :: _ => []
  | .zero :: xs => false :: readSymbols xs
  | .one :: xs => true :: readSymbols xs

@[simp] theorem readSymbols_map (w : List Bool) : readSymbols (w.map .ofBool) = w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simpa [Symbol.ofBool, readSymbols] using ih

@[simp] theorem readSymbols_word (w : List Bool) (xs : List Symbol) :
    readSymbols (w.map .ofBool ++ .blank :: xs) = w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simpa [Symbol.ofBool, readSymbols] using ih

theorem readSymbols_append_blanks (xs : List Symbol) (n : ℕ) :
    readSymbols (xs ++ List.replicate n .blank) = readSymbols xs := by
  induction xs with
  | nil => cases n <;> rfl
  | cons a xs ih => cases a <;> simp [readSymbols, ih]

/-- The word on a half-tape. Trailing blanks do not change it. -/
def readHalf (xs : ListBlank Symbol) : List Bool :=
  xs.liftOn readSymbols fun a _ ⟨n, h⟩ => by
    subst h
    exact (readSymbols_append_blanks a n).symm

@[simp] theorem readHalf_mk (xs : List Symbol) : readHalf (ListBlank.mk xs) = readSymbols xs := rfl

/-- The word written from the head to the right, up to the first blank. -/
def readTape (t : Tape Symbol) : List Bool := readHalf t.right₀

/-- The tape with a word written from the head to the right. -/
def wordTape (w : List Bool) : Tape Symbol := Tape.mk₁ (w.map .ofBool)

@[simp] theorem readTape_wordTape (w : List Bool) : readTape (wordTape w) = w := by
  simp [readTape, wordTape, Tape.mk₁, Tape.mk₂]

/-! ### Machines -/

/-- The number written by a word in binary, least significant bit first. -/
def value : List Bool → ℕ
  | [] => 0
  | b :: w => b.toNat + 2 * value w

/-- The contents of the memory, a bit at each address. -/
abbrev Memory := ℕ → Bool

/-- The results of the coin flips that are still to come. -/
abbrev Coins := ℕ → Bool

/-- What a machine does in one step. `lookup` and `flip` have one next state for each bit. -/
inductive Instruction (Λ : Type) where
  | left (next : Λ)
  | right (next : Λ)
  | write (s : Symbol) (next : Λ)
  | lookup (zero one : Λ)
  | flip (zero one : Λ)

/-- A change of the names of the states. -/
def Instruction.map {Λ Λ' : Type} (e : Λ → Λ') : Instruction Λ → Instruction Λ'
  | .left q => .left (e q)
  | .right q => .right (e q)
  | .write s q => .write s (e q)
  | .lookup q₀ q₁ => .lookup (e q₀) (e q₁)
  | .flip q₀ q₁ => .flip (e q₀) (e q₁)

/-- A configuration, the state, the tape and the coins that have not been flipped. -/
structure Config (Λ : Type) where
  state : Λ
  tape : Tape Symbol
  coins : Coins

/-- The configuration after an instruction. -/
def Instruction.apply {Λ : Type} (mem : Memory) (c : Config Λ) : Instruction Λ → Config Λ
  | .left q => ⟨q, c.tape.move .left, c.coins⟩
  | .right q => ⟨q, c.tape.move .right, c.coins⟩
  | .write s q => ⟨q, c.tape.write s, c.coins⟩
  | .lookup q₀ q₁ => ⟨bif mem (value (readTape c.tape)) then q₁ else q₀, c.tape, c.coins⟩
  | .flip q₀ q₁ => ⟨bif c.coins 0 then q₁ else q₀, c.tape, fun n => c.coins (n + 1)⟩

/-- A machine, given by its transition function. It halts where there is no instruction. -/
abbrev Transitions (Λ : Type) := Λ → Symbol → Option (Instruction Λ)

/-- One step. -/
def Transitions.step {Λ : Type} (M : Transitions Λ) (mem : Memory) (c : Config Λ) :
    Option (Config Λ) := (M c.state c.tape.head).map (·.apply mem c)

/-- The three entries of a transition table row; `none` means halt. -/
structure Row (states : ℕ) where
  onBlank : Option (Instruction (Fin states))
  onZero : Option (Instruction (Fin states))
  onOne : Option (Instruction (Fin states))

/-- Look up an entry in a transition row. -/
def Row.entry {states : ℕ} (row : Row states) : Symbol → Option (Instruction (Fin states))
  | .blank => row.onBlank
  | .zero => row.onZero
  | .one => row.onOne

/-- A finite program with at least one state, whose initial state is zero. The vector stores data
for every state and symbol, rather than a transition function. -/
structure Program where
  extraStates : ℕ
  table : Vector (Row (extraStates + 1)) (extraStates + 1)

namespace Program

/-- The finite control states of a program. -/
abbrev State (p : Program) := Fin (p.extraStates + 1)

/-- The transition function of a program. -/
def transitions (p : Program) : Transitions p.State := fun q a => (p.table.get q).entry a

/-- One step of a program with a given memory. -/
def step (p : Program) (mem : Memory) : Config p.State → Option (Config p.State) :=
  p.transitions.step mem

/-- The initial configuration, with the input on the tape and the head on its first symbol. -/
def init (p : Program) (input : List Bool) (coins : Coins) : Config p.State :=
  ⟨0, wordTape input, coins⟩

/-- **Running time**. On this input, memory and coins, the program halts after at most `t` steps
with the given output. -/
def Outputs (p : Program) (mem : Memory) (input : List Bool) (coins : Coins) (t : ℕ)
    (output : List Bool) : Prop :=
  ∃ c, Within (p.step mem) t (p.init input coins) c ∧ p.step mem c = none ∧
    readTape c.tape = output

/-- The output after at most `t` steps, or `none` if the program has not halted by then. -/
def runWord (p : Program) (mem : Memory) (input : List Bool) (coins : Coins) (t : ℕ) :
    Option (List Bool) :=
  (run (p.step mem) t (p.init input coins)).map fun c => readTape c.tape

theorem outputs_iff (p : Program) {mem : Memory} {input output : List Bool} {coins : Coins}
    {t : ℕ} : p.Outputs mem input coins t output ↔ p.runWord mem input coins t = some output := by
  rw [runWord, Option.map_eq_some_iff]
  constructor
  · rintro ⟨c, h, hc, ho⟩
    exact ⟨c, h.run_eq hc, ho⟩
  · rintro ⟨c, h, ho⟩
    obtain ⟨n, hn, hs, hc⟩ := run_sound h
    exact ⟨c, ⟨n, hn, hs⟩, hc, ho⟩

theorem Outputs.mono {p : Program} {mem : Memory} {input output : List Bool} {coins : Coins}
    {t t' : ℕ} (h : p.Outputs mem input coins t output) (ht : t ≤ t') :
    p.Outputs mem input coins t' output := by
  obtain ⟨c, h, hc, ho⟩ := h
  exact ⟨c, h.mono ht, hc, ho⟩

/-- The output of a program does not depend on the budget. -/
theorem Outputs.unique {p : Program} {mem : Memory} {input o o' : List Bool} {coins : Coins}
    {t t' : ℕ} (h : p.Outputs mem input coins t o) (h' : p.Outputs mem input coins t' o') :
    o = o' := by
  have h₁ := (p.outputs_iff).mp (h.mono (le_max_left t t'))
  have h₂ := (p.outputs_iff).mp (h'.mono (le_max_right t t'))
  exact Option.some_injective _ (h₁.symm.trans h₂)

end Program

/-! ### Packing finite control into a table -/

/-- Any machine with finitely many states is run by a finite program, step by step. -/
theorem exists_program {Λ : Type} [Finite Λ] (M : Transitions Λ) (start : Λ) :
    ∃ p : Program, ∀ mem input coins t output,
      (∃ c, Within (M.step mem) t ⟨start, wordTape input, coins⟩ c ∧ M.step mem c = none ∧
        readTape c.tape = output) → p.Outputs mem input coins t output := by
  classical
  have := Fintype.ofFinite Λ
  have hcard : 0 < Fintype.card Λ := Fintype.card_pos_iff.mpr ⟨start⟩
  let e₀ : Fin (Fintype.card Λ - 1 + 1) ≃ Λ :=
    (finCongr (Nat.sub_add_cancel hcard)).trans (Fintype.equivFin Λ).symm
  let e := e₀.trans (Equiv.swap (e₀ 0) start)
  have he : e 0 = start := by simp [e]
  let entry (q : Fin (Fintype.card Λ - 1 + 1)) (a : Symbol) := (M (e q) a).map (·.map e.symm)
  let p : Program := ⟨Fintype.card Λ - 1, Vector.ofFn fun q =>
    ⟨entry q .blank, entry q .zero, entry q .one⟩⟩
  have hentry (q : p.State) (a : Symbol) : p.transitions q a = entry q a := by
    have h : p.table.get q = ⟨entry q .blank, entry q .zero, entry q .one⟩ := by
      change (Vector.ofFn _)[q.val] = _
      rw [Vector.getElem_ofFn]
    rw [Program.transitions, h]
    cases a <;> rfl
  let conv (c : Config Λ) : Config p.State := ⟨e.symm c.state, c.tape, c.coins⟩
  have hstep (mem : Memory) (c : Config Λ) :
      p.step mem (conv c) = (M.step mem c).map conv := by
    rw [Program.step, Transitions.step, hentry]
    simp only [entry, conv, Equiv.apply_symm_apply, Transitions.step]
    cases M c.state c.tape.head with
    | none => rfl
    | some i =>
      cases i with
      | lookup => exact congrArg some (by simp [Instruction.map, Instruction.apply, apply_ite])
      | flip => exact congrArg some (by simp [Instruction.map, Instruction.apply, apply_ite])
      | _ => rfl
  refine ⟨p, fun mem input coins t output ⟨c, h, hc, ho⟩ => ?_⟩
  rw [Program.outputs_iff, Program.runWord]
  have hinit : p.init input coins = conv ⟨start, wordTape input, coins⟩ := by
    simp only [Program.init, conv, ← he, Equiv.symm_apply_apply]
  rw [hinit, run_map _ conv (hstep mem), h.run_eq hc]
  exact congrArg some ho

end TrulyConcurrentDebate.Machine
