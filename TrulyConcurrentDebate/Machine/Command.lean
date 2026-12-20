module

public import TrulyConcurrentDebate.Machine.Program
public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Basic.Finite.Sum

/-!
# A language of registers

Commands act on finitely many registers, each holding a word whose first bit can be pushed, popped
and tested. The cost of a command counts its elementary steps. `Compile.lean` runs commands on the
machines of `Program.lean` with polynomial overhead. The polynomial-time algorithms of the paper
are built on commands.
-/

@[expose] public section

namespace TrulyConcurrentDebate.Machine

/-- The words in the registers. -/
abbrev Registers := ℕ → List Bool

/-- A command. The registers are numbered. `pop` removes the first bit of a register and branches on
it, `lookup` branches on the bit of the memory whose address is in a register, `flip` branches on a
coin, and `loop` pops a register until it is empty, with a body for each bit. -/
inductive Command
  | skip
  | push (r : ℕ) (b : Bool)
  | pop (r : ℕ) (empty zero one : Command)
  | lookup (r : ℕ) (zero one : Command)
  | flip (zero one : Command)
  | seq (a b : Command)
  | loop (r : ℕ) (zero one : Command)

/-- The registers and the coins that have not been flipped. -/
structure Store where
  regs : Registers
  coins : Coins

/-- The store with a new word in one register. -/
def Store.set (s : Store) (r : ℕ) (w : List Bool) : Store := ⟨Function.update s.regs r w, s.coins⟩

/-- The store after a coin flip. -/
def Store.flipped (s : Store) : Store := ⟨s.regs, fun n => s.coins (n + 1)⟩

/-- The registers of a command at the start, an input in register `0` and nothing else. -/
def Store.input (w : List Bool) (ω : Coins) : Store := ⟨fun r => if r = 0 then w else [], ω⟩

open Command in
/-- `Exec mem c t s s'` says that `c` leads from `s` to `s'` in exactly `t` elementary steps. -/
inductive Exec (mem : Memory) : Command → ℕ → Store → Store → Prop
  | skip (s) : Exec mem skip 1 s s
  | push (r b s) : Exec mem (push r b) 1 s (s.set r (b :: s.regs r))
  | pop_empty {r e z o t s s'} : s.regs r = [] → Exec mem e t s s' →
      Exec mem (pop r e z o) (t + 1) s s'
  | pop_zero {r e z o t s s' w} : s.regs r = false :: w → Exec mem z t (s.set r w) s' →
      Exec mem (pop r e z o) (t + 1) s s'
  | pop_one {r e z o t s s' w} : s.regs r = true :: w → Exec mem o t (s.set r w) s' →
      Exec mem (pop r e z o) (t + 1) s s'
  | lookup_zero {r z o t s s'} : mem (value (s.regs r)) = false → Exec mem z t s s' →
      Exec mem (lookup r z o) (t + 1) s s'
  | lookup_one {r z o t s s'} : mem (value (s.regs r)) = true → Exec mem o t s s' →
      Exec mem (lookup r z o) (t + 1) s s'
  | flip_zero {z o t s s'} : s.coins 0 = false → Exec mem z t s.flipped s' →
      Exec mem (flip z o) (t + 1) s s'
  | flip_one {z o t s s'} : s.coins 0 = true → Exec mem o t s.flipped s' →
      Exec mem (flip z o) (t + 1) s s'
  | seq {a b t t' s s' s''} : Exec mem a t s s' → Exec mem b t' s' s'' →
      Exec mem (seq a b) (t' + t) s s''
  | loop_empty {r z o s} : s.regs r = [] → Exec mem (loop r z o) 1 s s
  | loop_zero {r z o t t' s s' s'' w} : s.regs r = false :: w → Exec mem z t (s.set r w) s' →
      Exec mem (loop r z o) t' s' s'' → Exec mem (loop r z o) (t' + t + 1) s s''
  | loop_one {r z o t t' s s' s'' w} : s.regs r = true :: w → Exec mem o t (s.set r w) s' →
      Exec mem (loop r z o) t' s' s'' → Exec mem (loop r z o) (t' + t + 1) s s''

/-- Every elementary step adds at most one bit to a register. -/
theorem Exec.length_le {mem : Memory} {c : Command} {t : ℕ} {s s' : Store}
    (h : Exec mem c t s s') (r : ℕ) : (s'.regs r).length ≤ (s.regs r).length + t := by
  have hset (s : Store) (r' : ℕ) (w : List Bool) (hw : w.length ≤ (s.regs r').length + 1) :
      ((s.set r' w).regs r).length ≤ (s.regs r).length + 1 := by
    by_cases hr : r = r'
    · subst hr
      simpa [Store.set] using hw
    · simp [Store.set, Function.update_of_ne hr]
  have hpop {s : Store} {r' : ℕ} {b : Bool} {w : List Bool} (h : s.regs r' = b :: w) :
      ((s.set r' w).regs r).length ≤ (s.regs r).length := by
    by_cases hr : r = r'
    · subst hr
      simp [Store.set, h]
    · simp [Store.set, Function.update_of_ne hr]
  induction h with
  | skip => omega
  | push r' b s => exact hset s r' _ (by simp)
  | pop_zero hw _ ih => have := hpop hw; omega
  | pop_one hw _ ih => have := hpop hw; omega
  | loop_zero hw _ _ ih ih' => have := hpop hw; omega
  | loop_one hw _ _ ih ih' => have := hpop hw; omega
  | flip_zero _ _ ih => simp only [Store.flipped] at ih; omega
  | flip_one _ _ ih => simp only [Store.flipped] at ih; omega
  | _ => omega

/-! ### Commands as instructions with jumps -/

/-- An instruction with jumps to labels. -/
inductive Op (Λ : Type) where
  | jump (next : Λ)
  | push (r : ℕ) (b : Bool) (next : Λ)
  | pop (r : ℕ) (empty zero one : Λ)
  | lookup (r : ℕ) (zero one : Λ)
  | flip (zero one : Λ)

/-- The registers named in an instruction are among the first `k`. -/
def Op.Below (k : ℕ) {Λ : Type} : Op Λ → Prop
  | .jump _ => True
  | .push r _ _ => r < k
  | .pop r _ _ _ => r < k
  | .lookup r _ _ => r < k
  | .flip _ _ => True

/-- One step at the label `l` in the store `s`. -/
def Op.next {Λ : Type} (mem : Memory) (s : Store) : Op Λ → Λ × Store
  | .jump l => (l, s)
  | .push r b l => (l, s.set r (b :: s.regs r))
  | .pop r e z o => match s.regs r with
    | [] => (e, s)
    | false :: w => (z, s.set r w)
    | true :: w => (o, s.set r w)
  | .lookup r z o => (bif mem (value (s.regs r)) then o else z, s)
  | .flip z o => (bif s.coins 0 then o else z, s.flipped)

/-- One step of a labelled program. -/
def opStep {Λ : Type} (P : Λ → Option (Op Λ)) (mem : Memory) (c : Λ × Store) :
    Option (Λ × Store) := (P c.1).map (·.next mem c.2)

namespace Command

/-- The labels of a command. -/
def Label : Command → Type
  | skip => Unit
  | push _ _ => Unit
  | pop _ e z o => Option (Label e ⊕ Label z ⊕ Label o)
  | lookup _ z o => Option (Label z ⊕ Label o)
  | flip z o => Option (Label z ⊕ Label o)
  | seq a b => Label a ⊕ Label b
  | loop _ z o => Option (Label z ⊕ Label o)

instance finite_label : ∀ c : Command, Finite (Label c)
  | skip => inferInstanceAs (Finite Unit)
  | push _ _ => inferInstanceAs (Finite Unit)
  | pop _ e z o =>
    have := finite_label e
    have := finite_label z
    have := finite_label o
    inferInstanceAs (Finite (Option (Label e ⊕ Label z ⊕ Label o)))
  | lookup _ z o =>
    have := finite_label z
    have := finite_label o
    inferInstanceAs (Finite (Option (Label z ⊕ Label o)))
  | flip z o =>
    have := finite_label z
    have := finite_label o
    inferInstanceAs (Finite (Option (Label z ⊕ Label o)))
  | seq a b =>
    have := finite_label a
    have := finite_label b
    inferInstanceAs (Finite (Label a ⊕ Label b))
  | loop _ z o =>
    have := finite_label z
    have := finite_label o
    inferInstanceAs (Finite (Option (Label z ⊕ Label o)))

/-- The first label of a command. -/
def entry : ∀ c : Command, Label c
  | skip => ()
  | push _ _ => ()
  | pop _ _ _ _ => none
  | lookup _ _ _ => none
  | flip _ _ => none
  | seq a _ => .inl (entry a)
  | loop _ _ _ => none

/-- The instructions of a command that continues at `exit`, with labels named by `name`. -/
def code {Λ : Type} : ∀ c : Command, Λ → (Label c → Λ) → Label c → Op Λ
  | skip, exit, _, _ => .jump exit
  | push r b, exit, _, _ => .push r b exit
  | pop r e z o, exit, name, l => match l with
    | none => .pop r (name (some (.inl e.entry))) (name (some (.inr (.inl z.entry))))
        (name (some (.inr (.inr o.entry))))
    | some (.inl l) => e.code exit (fun l => name (some (.inl l))) l
    | some (.inr (.inl l)) => z.code exit (fun l => name (some (.inr (.inl l)))) l
    | some (.inr (.inr l)) => o.code exit (fun l => name (some (.inr (.inr l)))) l
  | lookup r z o, exit, name, l => match l with
    | none => .lookup r (name (some (.inl z.entry))) (name (some (.inr o.entry)))
    | some (.inl l) => z.code exit (fun l => name (some (.inl l))) l
    | some (.inr l) => o.code exit (fun l => name (some (.inr l))) l
  | flip z o, exit, name, l => match l with
    | none => .flip (name (some (.inl z.entry))) (name (some (.inr o.entry)))
    | some (.inl l) => z.code exit (fun l => name (some (.inl l))) l
    | some (.inr l) => o.code exit (fun l => name (some (.inr l))) l
  | seq a b, exit, name, l => match l with
    | .inl l => a.code (name (.inr b.entry)) (fun l => name (.inl l)) l
    | .inr l => b.code exit (fun l => name (.inr l)) l
  | loop r z o, exit, name, l => match l with
    | none => .pop r exit (name (some (.inl z.entry))) (name (some (.inr o.entry)))
    | some (.inl l) => z.code (name none) (fun l => name (some (.inl l))) l
    | some (.inr l) => o.code (name none) (fun l => name (some (.inr l))) l

/-- A bound on the numbers of the registers of a command. -/
def width : Command → ℕ
  | skip => 0
  | push r _ => r + 1
  | pop r e z o => r + 1 + e.width + z.width + o.width
  | lookup r z o => r + 1 + z.width + o.width
  | flip z o => z.width + o.width
  | seq a b => a.width + b.width
  | loop r z o => r + 1 + z.width + o.width

theorem below_code {Λ : Type} {k : ℕ} : ∀ (c : Command) (exit : Λ) (name : Label c → Λ)
    (l : Label c), c.width ≤ k → (c.code exit name l).Below k
  | skip, _, _, _, _ => trivial
  | push _ _, _, _, _, h => h
  | pop r e z o, exit, name, l, h => by
    simp only [width] at h
    rcases l with _ | l | l | l
    · exact (by omega : r < k)
    · exact below_code e _ _ l (by omega)
    · exact below_code z _ _ l (by omega)
    · exact below_code o _ _ l (by omega)
  | lookup r z o, exit, name, l, h => by
    simp only [width] at h
    rcases l with _ | l | l
    · exact (by omega : r < k)
    · exact below_code z _ _ l (by omega)
    · exact below_code o _ _ l (by omega)
  | flip z o, exit, name, l, h => by
    simp only [width] at h
    rcases l with _ | l | l
    · exact trivial
    · exact below_code z _ _ l (by omega)
    · exact below_code o _ _ l (by omega)
  | seq a b, exit, name, l, h => by
    simp only [width] at h
    rcases l with l | l
    · exact below_code a _ _ l (by omega)
    · exact below_code b _ _ l (by omega)
  | loop r z o, exit, name, l, h => by
    simp only [width] at h
    rcases l with _ | l | l
    · exact (by omega : r < k)
    · exact below_code z _ _ l (by omega)
    · exact below_code o _ _ l (by omega)

end Command

/-- A program that contains the instructions of a command runs it in the same number of steps. -/
theorem Exec.steps {mem : Memory} {c : Command} {t : ℕ} {s s' : Store} (h : Exec mem c t s s') :
    ∀ {Λ : Type} (P : Λ → Option (Op Λ)) (exit : Λ) (name : c.Label → Λ),
      (∀ l, P (name l) = some (c.code exit name l)) →
        Steps (opStep P mem) t (name c.entry, s) (exit, s') := by
  have single {Λ : Type} {P : Λ → Option (Op Λ)} {l : Λ} {s : Store} {op : Op Λ}
      (h : P l = some op) : opStep P mem (l, s) = some (op.next mem s) := by
    simp [opStep, h]
  induction h with
  | skip s => exact fun P exit name hP => .head (single (hP ())) (.refl _)
  | push r b s => exact fun P exit name hP => .head (single (hP ())) (.refl _)
  | pop_empty hw _ ih =>
    intro Λ P exit name hP
    refine .head ((single (hP none)).trans ?_) (ih P exit _ fun l => hP (some (.inl l)))
    simp [Command.code, Op.next, hw]
  | pop_zero hw _ ih =>
    intro Λ P exit name hP
    refine .head ((single (hP none)).trans ?_) (ih P exit _ fun l => hP (some (.inr (.inl l))))
    simp [Command.code, Op.next, hw]
  | pop_one hw _ ih =>
    intro Λ P exit name hP
    refine .head ((single (hP none)).trans ?_) (ih P exit _ fun l => hP (some (.inr (.inr l))))
    simp [Command.code, Op.next, hw]
  | lookup_zero hm _ ih =>
    intro Λ P exit name hP
    refine .head ((single (hP none)).trans ?_) (ih P exit _ fun l => hP (some (.inl l)))
    simp [Command.code, Op.next, hm]
  | lookup_one hm _ ih =>
    intro Λ P exit name hP
    refine .head ((single (hP none)).trans ?_) (ih P exit _ fun l => hP (some (.inr l)))
    simp [Command.code, Op.next, hm]
  | flip_zero hm _ ih =>
    intro Λ P exit name hP
    refine .head ((single (hP none)).trans ?_) (ih P exit _ fun l => hP (some (.inl l)))
    simp [Command.code, Op.next, hm]
  | flip_one hm _ ih =>
    intro Λ P exit name hP
    refine .head ((single (hP none)).trans ?_) (ih P exit _ fun l => hP (some (.inr l)))
    simp [Command.code, Op.next, hm]
  | seq _ _ ih ih' =>
    intro Λ P exit name hP
    rw [Nat.add_comm]
    exact (ih P _ _ fun l => hP (.inl l)).trans (ih' P exit _ fun l => hP (.inr l))
  | loop_empty hw =>
    intro Λ P exit name hP
    refine .head ((single (hP none)).trans ?_) (.refl _)
    simp [Command.code, Op.next, hw]
  | @loop_zero r z o t t' s s' s'' w hw _ _ ih ih' =>
    intro Λ P exit name hP
    refine .head (b := (name (some (.inl z.entry)), s.set r w)) ((single (hP none)).trans ?_) ?_
    · simp [Command.code, Op.next, hw]
    · rw [Nat.add_comm]
      exact (ih P _ _ fun l => hP (some (.inl l))).trans (ih' P exit name hP)
  | @loop_one r z o t t' s s' s'' w hw _ _ ih ih' =>
    intro Λ P exit name hP
    refine .head (b := (name (some (.inr o.entry)), s.set r w)) ((single (hP none)).trans ?_) ?_
    · simp [Command.code, Op.next, hw]
    · rw [Nat.add_comm]
      exact (ih P _ _ fun l => hP (some (.inr l))).trans (ih' P exit name hP)

end TrulyConcurrentDebate.Machine
