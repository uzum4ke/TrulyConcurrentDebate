module

public import TrulyConcurrentDebate.Machine.Command
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Running commands on a machine

The registers of a command lie one after another on the tape, each followed by a blank. One step of
a command moves the head to its register, changes the first symbol there by shifting the rest of
the tape, and returns. So `t` steps on an input of length `n` take `O((n + t) t)` steps of the
machine (`Exec.outputs`).

The scheme follows the compiler of the library EffectiveTopos, files
`Computability/TuringMachine/Compiler/{Unary,CounterToTM}.lean`, which keeps numbers in unary. Here
registers hold words and the steps are counted.
-/

@[expose] public section

namespace TrulyConcurrentDebate.Machine

open Turing (Tape ListBlank)

/-! ### The tape as two lists -/

/-- The tape with `L` to the left of the head, nearest symbol first, and `R` from the head on. -/
def tape (L R : List Symbol) : Tape Symbol := Tape.mk₂ L R

@[simp] theorem tape_head (L : List Symbol) (a : Symbol) (R : List Symbol) :
    (tape L (a :: R)).head = a := rfl

@[simp] theorem tape_head_nil (L : List Symbol) : (tape L []).head = .blank := rfl

@[simp] theorem tape_write (L : List Symbol) (a b : Symbol) (R : List Symbol) :
    (tape L (a :: R)).write b = tape L (b :: R) := rfl

@[simp] theorem tape_right (L : List Symbol) (a : Symbol) (R : List Symbol) :
    (tape L (a :: R)).move .right = tape (a :: L) R := by
  simp [tape, Tape.mk₂, Tape.mk', Tape.move]

theorem tape_left (L : List Symbol) (a : Symbol) (R : List Symbol) :
    (tape L (a :: R)).move .left = tape L.tail (L.headI :: a :: R) := by
  cases L <;> simp [tape, Tape.mk₂, Tape.mk', Tape.move]

@[simp] theorem tape_left_cons (b : Symbol) (L : List Symbol) (a : Symbol) (R : List Symbol) :
    (tape (b :: L) (a :: R)).move .left = tape L (b :: a :: R) := tape_left _ _ _

theorem tape_blank_left (R : List Symbol) : tape [.blank] R = tape [] R := by
  change Tape.mk' (ListBlank.mk [Symbol.blank]) _ = Tape.mk' (ListBlank.mk []) _
  congr 1
  exact Quotient.sound (Or.inr ⟨1, rfl⟩)

theorem tape_append_blank (L R : List Symbol) : tape L (R ++ [.blank]) = tape L R := by
  change Tape.mk' _ (ListBlank.mk (R ++ [Symbol.blank])) = Tape.mk' _ (ListBlank.mk R)
  congr 1
  exact Quotient.sound (Or.inr ⟨1, rfl⟩)

@[simp] theorem readTape_tape (L R : List Symbol) : readTape (tape L R) = readSymbols R := by
  simp [readTape, tape, Tape.mk₂]

/-! ### The layout of the registers -/

/-- A list of words, each followed by a blank. -/
def layout (ws : List (List Bool)) : List Symbol :=
  ws.flatMap fun w => w.map Symbol.ofBool ++ [.blank]

@[simp] theorem layout_nil : layout [] = [] := rfl

@[simp] theorem layout_cons (w : List Bool) (ws : List (List Bool)) :
    layout (w :: ws) = w.map Symbol.ofBool ++ .blank :: layout ws := by simp [layout]

@[simp] theorem layout_append (ws ws' : List (List Bool)) :
    layout (ws ++ ws') = layout ws ++ layout ws' := List.flatMap_append

@[simp] theorem count_layout (ws : List (List Bool)) : (layout ws).count .blank = ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have : (w.map Symbol.ofBool).count .blank = 0 := List.count_eq_zero.mpr fun h => by
      obtain ⟨b, -, hb⟩ := List.mem_map.mp h
      exact Symbol.ofBool_ne_blank b hb
    rw [layout_cons, List.count_append, this, List.count_cons_self, ih, List.length_cons, zero_add]

theorem layout_ends (ws : List (List Bool)) (h : ws ≠ []) :
    ∃ Z, layout ws = Z ++ [.blank] := by
  induction ws with
  | nil => exact absurd rfl h
  | cons w ws ih =>
    by_cases hw : ws = []
    · exact ⟨w.map Symbol.ofBool, by simp [hw]⟩
    · obtain ⟨Z, hZ⟩ := ih hw
      exact ⟨w.map Symbol.ofBool ++ .blank :: Z, by simp [hZ]⟩

theorem length_layout (ws : List (List Bool)) :
    (layout ws).length = (ws.map List.length).sum + ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [ih]; omega

/-- The first `k` registers on the tape. -/
def registerTape (k : ℕ) (regs : Registers) : List Symbol := layout ((List.range k).map regs)

theorem registerTape_split {k r : ℕ} (h : r < k) (regs : Registers) :
    registerTape k regs = layout ((List.range r).map regs) ++ ((regs r).map Symbol.ofBool ++
      .blank :: layout ((List.range' (r + 1) (k - r - 1)).map regs)) := by
  have : List.range k = List.range r ++ r :: List.range' (r + 1) (k - r - 1) := by
    rw [List.range_eq_range', List.range_eq_range', ← List.range'_succ,
      show k = r + (k - r - 1 + 1) by omega, ← List.range'_append]
    congr 2 <;> omega
  rw [registerTape, this, List.map_append, List.map_cons, layout_append, layout_cons]

theorem registerTape_update {k r : ℕ} (h : r < k) (regs : Registers) (w : List Bool) :
    registerTape k (Function.update regs r w) =
      layout ((List.range r).map regs) ++ (w.map Symbol.ofBool ++
        .blank :: layout ((List.range' (r + 1) (k - r - 1)).map regs)) := by
  have h₁ : (List.range r).map (Function.update regs r w) = (List.range r).map regs :=
    List.map_congr_left fun i hi => by
      have := List.mem_range.mp hi
      exact Function.update_of_ne (by omega) _ _
  have h₂ : (List.range' (r + 1) (k - r - 1)).map (Function.update regs r w) =
      (List.range' (r + 1) (k - r - 1)).map regs :=
    List.map_congr_left fun i hi => by
      have := (List.mem_range'_1.mp hi).1
      exact Function.update_of_ne (by omega) _ _
  rw [registerTape_split h, Function.update_self, h₁, h₂]

/-! ### The machine -/

/-- The control states. `count` is the number of registers that are still to be passed. -/
inductive Control (Λ : Type) (k : ℕ)
  /-- At the start of the tape, about to execute the instruction at `l`. -/
  | start (l : Λ)
  /-- Moving right to the register of the instruction. -/
  | seek (l : Λ) (count : Fin (k + 2))
  /-- Inserting a symbol by shifting the rest to the right. -/
  | insert (next : Λ) (s : Symbol) (count : Fin (k + 2))
  | inserted (next : Λ) (s : Symbol) (count : Fin (k + 2))
  /-- Deleting a symbol by shifting the rest to the left. -/
  | delete (next : Λ) (count : Fin (k + 2))
  | fetch (next : Λ) (count : Fin (k + 2))
  | store (next : Λ) (s : Symbol) (count : Fin (k + 2))
  | advance (next : Λ) (count : Fin (k + 2))
  /-- Moving back to the start of the tape. -/
  | home (next : Λ) (count : Fin (k + 2))
  deriving Fintype

instance {Λ : Type} [Finite Λ] (k : ℕ) : Finite (Control Λ k) := by
  have := Fintype.ofFinite Λ
  exact Finite.of_fintype _

/-- A number of registers, as part of the control state. -/
def few (k n : ℕ) : Fin (k + 2) := Fin.ofNat (k + 2) n

theorem val_few {k n : ℕ} (h : n ≤ k + 1) : (few k n).val = n :=
  Nat.mod_eq_of_lt (by omega)

/-- The number of registers left after reading a symbol. -/
def pass (s : Symbol) (n : ℕ) : ℕ := if s = .blank then n - 1 else n

theorem count_tail {a : Symbol} {X : List Symbol} {n : ℕ} (h : (a :: X).count .blank = n) :
    X.count .blank = pass a n := by
  rw [List.count_cons] at h
  by_cases ha : a = .blank
  · simp [ha] at h
    simp [pass, ha]
    omega
  · simp [ha] at h
    simp [pass, ha]
    omega

theorem pass_le {a : Symbol} {n m : ℕ} (h : n ≤ m) : pass a n ≤ m := by
  rw [pass]
  split <;> omega

/-- The machine that executes a labelled program on `k` registers. -/
def compiled {Λ : Type} (k : ℕ) (P : Λ → Option (Op Λ)) : Transitions (Control Λ k)
  | .start l, s => (P l).map fun
    | .jump n => .write s (.start n)
    | .push r _ _ => .write s (.seek l (few k r))
    | .pop r _ _ _ => .write s (.seek l (few k r))
    | .lookup r _ _ => .write s (.seek l (few k r))
    | .flip z o => .flip (.start z) (.start o)
  | .seek l n, s =>
    if n.val = 0 then (P l).bind fun
      | .push r b n => some (.write s (.insert n (.ofBool b) (few k (k - r))))
      | .pop r e z o => match s with
        | .blank => some (.write s (.home e (few k (r + 1))))
        | .zero => some (.write s (.delete z (few k (k - r))))
        | .one => some (.write s (.delete o (few k (k - r))))
      | .lookup r z o =>
        let c := few k (if s = .blank then r + 1 else r)
        some (.lookup (.home z c) (.home o c))
      | _ => none
    else some (.right (.seek l (few k (pass s n.val))))
  | .insert next c n, s => some (.write c (.inserted next s (few k (pass s n.val))))
  | .inserted next c n, _ =>
    some (.right (if n.val = 0 then .home next (few k k) else .insert next c n))
  | .delete next n, _ => some (.right (.fetch next n))
  | .fetch next n, s => some (.left (.store next s (few k (pass s n.val))))
  | .store next c n, _ =>
    some (.write c (if n.val = 0 then .home next (few k k) else .advance next n))
  | .advance next n, _ => some (.right (.delete next n))
  | .home next n, s =>
    if s = .blank then
      if n.val = 0 then some (.right (.start next)) else some (.left (.home next (few k (n - 1))))
    else some (.left (.home next n))

section Phases

variable {Λ : Type} {k : ℕ} {P : Λ → Option (Op Λ)} {mem : Memory} {ω : Coins}

/-- Moving right over `count` registers. -/
theorem seek_phase {l : Λ} {n : ℕ} (hn : n ≤ k + 1) (X : List Symbol) (hX : X.count .blank = n)
    (hend : X = [] ∨ ∃ Z, X = Z ++ [.blank]) (L R : List Symbol) :
    Within ((compiled k P).step mem) X.length ⟨.seek l (few k n), tape L (X ++ R), ω⟩
      ⟨.seek l (few k 0), tape (X.reverse ++ L) R, ω⟩ := by
  induction X generalizing n L with
  | nil =>
    obtain rfl : n = 0 := by simpa using hX.symm
    exact .refl _ _
  | cons a X ih =>
    have hend' : X = [] ∨ ∃ Z, X = Z ++ [.blank] := by
      rcases hend with h | ⟨Z, hZ⟩
      · cases h
      · cases Z with
        | nil => exact .inl (List.cons.inj hZ).2
        | cons b Z => exact .inr ⟨Z, (List.cons.inj hZ).2⟩
    have hpos : n ≠ 0 := by
      rintro rfl
      rcases hend with h | ⟨Z, hZ⟩
      · cases h
      · rw [hZ] at hX
        simp at hX
    have hpass : X.count .blank = pass a n := count_tail hX
    have hle : pass a n ≤ k + 1 := pass_le hn
    have hstep : (compiled k P).step mem ⟨.seek l (few k n), tape L (a :: (X ++ R)), ω⟩ =
        some ⟨.seek l (few k (pass a n)), tape (a :: L) (X ++ R), ω⟩ := by
      simp [Transitions.step, compiled, Instruction.apply, val_few hn, hpos]
    refine .head hstep ?_
    have := ih hle hpass hend' (a :: L)
    simpa using this

/-- Moving back over `count` registers to the start of the tape. -/
theorem home_phase {next : Λ} {n : ℕ} (hn : n ≤ k + 1) (X : List Symbol)
    (hX : X.count .blank = n) (R : List Symbol) :
    Within ((compiled k P).step mem) (X.length + 1)
      ⟨.home next (few k n), tape X.tail (X.headI :: R), ω⟩
      ⟨.start next, tape [] (X.reverse ++ R), ω⟩ := by
  induction X generalizing n R with
  | nil =>
    obtain rfl : n = 0 := by simpa using hX.symm
    refine .single ?_
    simp [Transitions.step, compiled, Instruction.apply, val_few hn, tape_blank_left]
  | cons a X ih =>
    have hpass : X.count .blank = pass a n := count_tail hX
    have hle : pass a n ≤ k + 1 := pass_le hn
    have hstep : (compiled k P).step mem ⟨.home next (few k n), tape X (a :: R), ω⟩ =
        some ⟨.home next (few k (pass a n)), tape X.tail (X.headI :: a :: R), ω⟩ := by
      by_cases ha : a = .blank
      · have hpos : n ≠ 0 := by
          rintro rfl
          simp [ha] at hX
        simp [Transitions.step, compiled, Instruction.apply, val_few hn, ha, hpos, pass, tape_left]
      · simp [Transitions.step, compiled, Instruction.apply, ha, pass, tape_left]
    refine .head hstep ?_
    have := ih hle hpass (a :: R)
    simpa using this

/-- From the blank after the last register back to the start of the tape. -/
theorem home_last {next : Λ} (hk : 1 ≤ k) (X : List Symbol) (hX : X.count .blank + 1 = k) :
    Within ((compiled k P).step mem) (X.length + 2)
      ⟨.home next (few k k), tape X.reverse [.blank], ω⟩
      ⟨.start next, tape [] (X ++ [.blank]), ω⟩ := by
  have hstep : (compiled k P).step mem ⟨.home next (few k k), tape X.reverse [.blank], ω⟩ =
      some ⟨.home next (few k (k - 1)), tape X.reverse.tail (X.reverse.headI :: [.blank]), ω⟩ := by
    have : k ≠ 0 := by omega
    simp [Transitions.step, compiled, Instruction.apply, val_few (Nat.le_succ k), this, tape_left]
  have h := home_phase (P := P) (mem := mem) (ω := ω) (next := next) (n := k - 1) (k := k)
    (by omega) X.reverse (by rw [List.count_reverse]; omega) [.blank]
  rw [List.reverse_reverse, List.length_reverse] at h
  exact .head hstep h

/-- Writing a symbol in front of the rest of the tape. -/
theorem insert_phase {next : Λ} {n : ℕ} (hn : n ≤ k + 1) (c : Symbol) (Z : List Symbol)
    (hZ : (Z ++ [Symbol.blank]).count .blank = n) (L : List Symbol) :
    Within ((compiled k P).step mem) (2 * (Z.length + 1))
      ⟨.insert next c (few k n), tape L (Z ++ [.blank]), ω⟩
      ⟨.home next (few k k), tape ((c :: Z).reverse ++ L) [.blank], ω⟩ := by
  induction Z generalizing n c L with
  | nil =>
    obtain rfl : n = 1 := by simpa using hZ.symm
    have h₁ : (compiled k P).step mem ⟨.insert next c (few k 1), tape L [.blank], ω⟩ =
        some ⟨.inserted next .blank (few k 0), tape L [c], ω⟩ := by
      simp [Transitions.step, compiled, Instruction.apply, val_few hn, pass]
    have h₂ : (compiled k P).step mem ⟨.inserted next .blank (few k 0), tape L [c], ω⟩ =
        some ⟨.home next (few k k), tape (c :: L) [.blank], ω⟩ := by
      simp [Transitions.step, compiled, Instruction.apply, val_few (Nat.zero_le (k + 1)),
        ← tape_append_blank (c :: L) []]
    exact .head h₁ (.single h₂)
  | cons a Z ih =>
    have hpass : (Z ++ [Symbol.blank]).count .blank = pass a n := count_tail hZ
    have hle : pass a n ≤ k + 1 := pass_le hn
    have hpos : pass a n ≠ 0 := by
      rw [← hpass, List.count_append]
      simp
    have h₁ : (compiled k P).step mem
        ⟨.insert next c (few k n), tape L (a :: (Z ++ [.blank])), ω⟩ =
          some ⟨.inserted next a (few k (pass a n)), tape L (c :: (Z ++ [.blank])), ω⟩ := by
      simp [Transitions.step, compiled, Instruction.apply, val_few hn]
    have h₂ : (compiled k P).step mem
        ⟨.inserted next a (few k (pass a n)), tape L (c :: (Z ++ [.blank])), ω⟩ =
          some ⟨.insert next a (few k (pass a n)), tape (c :: L) (Z ++ [.blank]), ω⟩ := by
      simp [Transitions.step, compiled, Instruction.apply, val_few hle, hpos]
    have := ih hle a hpass (c :: L)
    have h := (Within.head h₁ (.head h₂ this)).mono
      (show _ ≤ 2 * ((a :: Z).length + 1) by simp only [List.length_cons]; omega)
    simpa using h

/-- Deleting the symbol under the head. -/
theorem delete_phase {next : Λ} {n : ℕ} (hn : n ≤ k + 1) (x : Symbol) (Z : List Symbol)
    (hZ : (Z ++ [Symbol.blank]).count .blank = n) (L : List Symbol) :
    Within ((compiled k P).step mem) (4 * (Z.length + 1))
      ⟨.delete next (few k n), tape L (x :: (Z ++ [.blank])), ω⟩
      ⟨.home next (few k k), tape (Z.reverse ++ L) [.blank], ω⟩ := by
  induction Z generalizing n x L with
  | nil =>
    obtain rfl : n = 1 := by simpa using hZ.symm
    have h₁ : (compiled k P).step mem ⟨.delete next (few k 1), tape L [x, .blank], ω⟩ =
        some ⟨.fetch next (few k 1), tape (x :: L) [.blank], ω⟩ := by
      simp [Transitions.step, compiled, Instruction.apply]
    have h₂ : (compiled k P).step mem ⟨.fetch next (few k 1), tape (x :: L) [.blank], ω⟩ =
        some ⟨.store next .blank (few k 0), tape L [x, .blank], ω⟩ := by
      simp [Transitions.step, compiled, Instruction.apply, val_few hn, pass]
    have h₃ : (compiled k P).step mem ⟨.store next .blank (few k 0), tape L [x, .blank], ω⟩ =
        some ⟨.home next (few k k), tape L [.blank], ω⟩ := by
      have : tape L [.blank, .blank] = tape L [.blank] := tape_append_blank L [.blank]
      simp [Transitions.step, compiled, Instruction.apply, val_few (Nat.zero_le (k + 1)), this]
    exact (Within.head h₁ (.head h₂ (.single h₃))).mono (by simp)
  | cons a Z ih =>
    have hpass : (Z ++ [Symbol.blank]).count .blank = pass a n := count_tail hZ
    have hle : pass a n ≤ k + 1 := pass_le hn
    have hpos : pass a n ≠ 0 := by
      rw [← hpass, List.count_append]
      simp
    have h₁ : (compiled k P).step mem
        ⟨.delete next (few k n), tape L (x :: a :: (Z ++ [.blank])), ω⟩ =
          some ⟨.fetch next (few k n), tape (x :: L) (a :: (Z ++ [.blank])), ω⟩ := by
      simp [Transitions.step, compiled, Instruction.apply]
    have h₂ : (compiled k P).step mem
        ⟨.fetch next (few k n), tape (x :: L) (a :: (Z ++ [.blank])), ω⟩ =
          some ⟨.store next a (few k (pass a n)), tape L (x :: a :: (Z ++ [.blank])), ω⟩ := by
      simp [Transitions.step, compiled, Instruction.apply, val_few hn]
    have h₃ : (compiled k P).step mem
        ⟨.store next a (few k (pass a n)), tape L (x :: a :: (Z ++ [.blank])), ω⟩ =
          some ⟨.advance next (few k (pass a n)), tape L (a :: a :: (Z ++ [.blank])), ω⟩ := by
      simp [Transitions.step, compiled, Instruction.apply, val_few hle, hpos]
    have h₄ : (compiled k P).step mem
        ⟨.advance next (few k (pass a n)), tape L (a :: a :: (Z ++ [.blank])), ω⟩ =
          some ⟨.delete next (few k (pass a n)), tape (a :: L) (a :: (Z ++ [.blank])), ω⟩ := by
      simp [Transitions.step, compiled, Instruction.apply]
    have := ih hle a hpass (a :: L)
    have h := (Within.head h₁ (.head h₂ (.head h₃ (.head h₄ this)))).mono
      (show _ ≤ 4 * ((a :: Z).length + 1) by simp only [List.length_cons]; omega)
    simpa using h

/-- One instruction takes a number of steps linear in the length of the tape. -/
theorem compiled_next {l : Λ} {op : Op Λ} (hP : P l = some op) (hk : op.Below k) (s : Store) :
    Within ((compiled k P).step mem) (6 * ((registerTape k s.regs).length + 2))
      ⟨.start l, tape [] (registerTape k s.regs), s.coins⟩
      ⟨.start (op.next mem s).1, tape [] (registerTape k (op.next mem s).2.regs),
        (op.next mem s).2.coins⟩ := by
  -- the head moves to the first symbol of register `r`
  have hseek {r : ℕ} (hr : r < k)
      (hop : ∀ a, compiled k P (.start l) a = some (.write a (.seek l (few k r)))) :
      Within ((compiled k P).step mem) ((layout ((List.range r).map s.regs)).length + 1)
        ⟨.start l, tape [] (registerTape k s.regs), s.coins⟩
        ⟨.seek l (few k 0), tape (layout ((List.range r).map s.regs)).reverse
          ((s.regs r).map Symbol.ofBool ++
            .blank :: layout ((List.range' (r + 1) (k - r - 1)).map s.regs)), s.coins⟩ := by
    have h₁ : (compiled k P).step mem
        ⟨.start l, tape [] (registerTape k s.regs), s.coins⟩ =
          some ⟨.seek l (few k r), tape [] (registerTape k s.regs), s.coins⟩ := by
      simp [Transitions.step, hop, Instruction.apply]
    refine .head h₁ ?_
    rw [registerTape_split hr]
    have h₂ := seek_phase (P := P) (mem := mem) (ω := s.coins) (l := l) (n := r) (k := k)
      (by omega) (layout ((List.range r).map s.regs)) (by simp) (by
        rcases Nat.eq_zero_or_pos r with rfl | h
        · exact .inl rfl
        · exact .inr (layout_ends _ (by simp; omega))) [] ((s.regs r).map Symbol.ofBool ++
            .blank :: layout ((List.range' (r + 1) (k - r - 1)).map s.regs))
    simpa using h₂
  cases op with
  | jump n =>
    refine (Within.single ?_).mono (show 1 ≤ _ by omega)
    simp [Transitions.step, compiled, hP, Instruction.apply, Op.next]
  | flip z o =>
    refine (Within.single ?_).mono (show 1 ≤ _ by omega)
    cases h : s.coins 0 <;>
      simp [Transitions.step, compiled, hP, Instruction.apply, Op.next, h, Store.flipped]
  | push r b n =>
    have hr : r < k := hk
    obtain ⟨Z, hZ⟩ := layout_ends (s.regs r :: (List.range' (r + 1) (k - r - 1)).map s.regs)
      (by simp)
    have hcount : (Z ++ [Symbol.blank]).count .blank = k - r := by
      rw [← hZ, count_layout, List.length_cons, List.length_map, List.length_range']
      omega
    have hcount' : Z.count .blank + 1 = k - r := by simpa using hcount
    rw [layout_cons] at hZ
    have h₁ := hseek hr fun a => by simp [compiled, hP]
    have hlen : (registerTape k s.regs).length =
        (layout ((List.range r).map s.regs)).length + (Z.length + 1) := by
      rw [registerTape_split hr, hZ]
      simp
    rw [hZ] at h₁
    have h₂ : (compiled k P).step mem ⟨.seek l (few k 0),
        tape (layout ((List.range r).map s.regs)).reverse (Z ++ [.blank]), s.coins⟩ =
          some ⟨.insert n (.ofBool b) (few k (k - r)),
            tape (layout ((List.range r).map s.regs)).reverse (Z ++ [.blank]), s.coins⟩ := by
      simp [Transitions.step, compiled, hP, Instruction.apply, val_few (Nat.zero_le (k + 1))]
    have h₃ := insert_phase (P := P) (mem := mem) (ω := s.coins) (next := n) (n := k - r)
      (show k - r ≤ k + 1 by omega) (.ofBool b) Z hcount
      (layout ((List.range r).map s.regs)).reverse
    have hX : (layout ((List.range r).map s.regs) ++ .ofBool b :: Z).count .blank + 1 = k := by
      rw [List.count_append, List.count_cons_of_ne (Symbol.ofBool_ne_blank b), count_layout,
        List.length_map, List.length_range]
      omega
    have h₄ := home_last (P := P) (mem := mem) (ω := s.coins) (next := n)
        (show 1 ≤ k by omega) _ hX
    rw [List.reverse_append] at h₄
    have hfinal : layout ((List.range r).map s.regs) ++ .ofBool b :: Z ++ [.blank] =
        registerTape k (Function.update s.regs r (b :: s.regs r)) := by
      rw [registerTape_update hr, List.map_cons, List.cons_append, hZ]
      simp
    rw [hfinal] at h₄
    refine (h₁.trans (.head h₂ (h₃.trans h₄))).mono ?_
    rw [hlen]
    simp only [List.length_append, List.length_cons]
    omega
  | pop r e z o =>
    have hr : r < k := hk
    have h₁ := hseek hr fun a => by simp [compiled, hP]
    have hlen := congrArg List.length (registerTape_split hr s.regs)
    cases hw : s.regs r with
    | nil =>
      rw [hw] at h₁ hlen
      have h₂ : (compiled k P).step mem ⟨.seek l (few k 0),
          tape (layout ((List.range r).map s.regs)).reverse
            (.blank :: layout ((List.range' (r + 1) (k - r - 1)).map s.regs)), s.coins⟩ =
          some ⟨.home e (few k (r + 1)), tape (layout ((List.range r).map s.regs)).reverse
            (.blank :: layout ((List.range' (r + 1) (k - r - 1)).map s.regs)), s.coins⟩ := by
        simp [Transitions.step, compiled, hP, Instruction.apply, val_few (Nat.zero_le (k + 1))]
      have h₃ := home_phase (P := P) (mem := mem) (ω := s.coins) (next := e) (n := r + 1) (k := k)
        (by omega) (.blank :: (layout ((List.range r).map s.regs)).reverse)
        (by simp [List.count_reverse]) (layout ((List.range' (r + 1) (k - r - 1)).map s.regs))
      have hfinal : (.blank :: (layout ((List.range r).map s.regs)).reverse).reverse ++
          layout ((List.range' (r + 1) (k - r - 1)).map s.regs) = registerTape k s.regs := by
        rw [registerTape_split hr, hw]
        simp
      rw [hfinal] at h₃
      have hnext : (Op.pop r e z o).next mem s = (e, s) := by simp [Op.next, hw]
      rw [hnext]
      refine (h₁.trans (.head h₂ h₃)).mono ?_
      simp only [List.length_append, List.length_cons, List.length_reverse, List.length_map,
        List.length_nil] at hlen ⊢
      omega
    | cons b w =>
      rw [hw] at h₁ hlen
      obtain ⟨Z, hZ⟩ := layout_ends (w :: (List.range' (r + 1) (k - r - 1)).map s.regs) (by simp)
      have hcount : (Z ++ [Symbol.blank]).count .blank = k - r := by
        rw [← hZ, count_layout, List.length_cons, List.length_map, List.length_range']
        omega
      have hcount' : Z.count .blank + 1 = k - r := by simpa using hcount
      rw [layout_cons] at hZ
      rw [List.map_cons, List.cons_append, hZ] at h₁ hlen
      let n := bif b then o else z
      have h₂ : (compiled k P).step mem ⟨.seek l (few k 0),
          tape (layout ((List.range r).map s.regs)).reverse
            (.ofBool b :: (Z ++ [.blank])), s.coins⟩ =
          some ⟨.delete n (few k (k - r)), tape (layout ((List.range r).map s.regs)).reverse
            (.ofBool b :: (Z ++ [.blank])), s.coins⟩ := by
        cases b <;> simp [Transitions.step, compiled, hP, Instruction.apply, n, Symbol.ofBool,
          val_few (Nat.zero_le (k + 1))]
      have h₃ := delete_phase (P := P) (mem := mem) (ω := s.coins) (next := n) (n := k - r)
        (show k - r ≤ k + 1 by omega) (.ofBool b) Z hcount
        (layout ((List.range r).map s.regs)).reverse
      have hX : (layout ((List.range r).map s.regs) ++ Z).count .blank + 1 = k := by
        rw [List.count_append, count_layout, List.length_map, List.length_range]
        omega
      have h₄ := home_last (P := P) (mem := mem) (ω := s.coins) (next := n)
        (show 1 ≤ k by omega) _ hX
      rw [List.reverse_append] at h₄
      have hfinal : layout ((List.range r).map s.regs) ++ Z ++ [.blank] =
          registerTape k (Function.update s.regs r w) := by
        rw [registerTape_update hr, hZ, List.append_assoc]
      rw [hfinal] at h₄
      have hnext : (Op.pop r e z o).next mem s = (n, s.set r w) := by
        cases b <;> simp [Op.next, hw, n]
      rw [hnext]
      refine (h₁.trans (.head h₂ (h₃.trans h₄))).mono ?_
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
      omega
  | lookup r z o =>
    have hr : r < k := hk
    have h₁ := hseek hr fun a => by simp [compiled, hP]
    have hlen := congrArg List.length (registerTape_split hr s.regs)
    let n := bif mem (value (s.regs r)) then o else z
    have hnext : (Op.lookup r z o).next mem s = (n, s) := rfl
    rw [hnext]
    cases hw : s.regs r with
    | nil =>
      have h₂ : (compiled k P).step mem ⟨.seek l (few k 0),
          tape (layout ((List.range r).map s.regs)).reverse ((s.regs r).map Symbol.ofBool ++
            .blank :: layout ((List.range' (r + 1) (k - r - 1)).map s.regs)), s.coins⟩ =
          some ⟨.home n (few k (r + 1)), tape (layout ((List.range r).map s.regs)).reverse
            (.blank :: layout ((List.range' (r + 1) (k - r - 1)).map s.regs)), s.coins⟩ := by
        cases hm : mem (value []) <;>
          simp [Transitions.step, compiled, hP, Instruction.apply, val_few (Nat.zero_le (k + 1)),
            n, hw, readSymbols, hm]
      have h₃ := home_phase (P := P) (mem := mem) (ω := s.coins) (next := n) (n := r + 1) (k := k)
        (by omega) (.blank :: (layout ((List.range r).map s.regs)).reverse)
        (by simp [List.count_reverse]) (layout ((List.range' (r + 1) (k - r - 1)).map s.regs))
      have hfinal : (.blank :: (layout ((List.range r).map s.regs)).reverse).reverse ++
          layout ((List.range' (r + 1) (k - r - 1)).map s.regs) = registerTape k s.regs := by
        rw [registerTape_split hr, hw]
        simp
      rw [hfinal] at h₃
      refine (h₁.trans (.head h₂ h₃)).mono ?_
      simp only [List.length_append, List.length_cons, List.length_reverse, List.length_map]
        at hlen ⊢
      omega
    | cons b w =>
      have h₂ : (compiled k P).step mem ⟨.seek l (few k 0),
          tape (layout ((List.range r).map s.regs)).reverse ((s.regs r).map Symbol.ofBool ++
            .blank :: layout ((List.range' (r + 1) (k - r - 1)).map s.regs)), s.coins⟩ =
          some ⟨.home n (few k r), tape (layout ((List.range r).map s.regs)).reverse
            (.ofBool b :: (w.map Symbol.ofBool ++
              .blank :: layout ((List.range' (r + 1) (k - r - 1)).map s.regs))), s.coins⟩ := by
        have hread : readSymbols (.ofBool b :: (w.map Symbol.ofBool ++
            .blank :: layout ((List.range' (r + 1) (k - r - 1)).map s.regs))) = b :: w :=
          readSymbols_word (b :: w) _
        cases hm : mem (value (b :: w)) <;>
          simp [Transitions.step, compiled, hP, Instruction.apply, val_few (Nat.zero_le (k + 1)),
            n, hw, hread, hm]
      have h₃ := home_phase (P := P) (mem := mem) (ω := s.coins) (next := n) (n := r) (k := k)
        (by omega) (.ofBool b :: (layout ((List.range r).map s.regs)).reverse) (by
          rw [List.count_cons_of_ne (Symbol.ofBool_ne_blank b), List.count_reverse]
          simp) (w.map Symbol.ofBool ++
              .blank :: layout ((List.range' (r + 1) (k - r - 1)).map s.regs))
      have hfinal : (.ofBool b :: (layout ((List.range r).map s.regs)).reverse).reverse ++
          (w.map Symbol.ofBool ++
            .blank :: layout ((List.range' (r + 1) (k - r - 1)).map s.regs)) =
              registerTape k s.regs := by
        rw [registerTape_split hr, hw]
        simp
      rw [hfinal] at h₃
      refine (h₁.trans (.head h₂ h₃)).mono ?_
      simp only [List.length_append, List.length_cons, List.length_reverse, List.length_map]
        at hlen ⊢
      omega

end Phases

/-- One instruction adds at most one symbol to the tape. -/
theorem length_registerTape_next {Λ : Type} {k : ℕ} {mem : Memory} {op : Op Λ}
    (hk : op.Below k) (s : Store) : (registerTape k (op.next mem s).2.regs).length ≤
      (registerTape k s.regs).length + 1 := by
  have hset {r : ℕ} (hr : r < k) (w : List Bool) (hw : w.length ≤ (s.regs r).length + 1) :
      (registerTape k (s.set r w).regs).length ≤ (registerTape k s.regs).length + 1 := by
    rw [Store.set, registerTape_update hr, registerTape_split hr]
    simp only [List.length_append, List.length_map, List.length_cons]
    omega
  cases op with
  | push r b n => exact hset hk _ (by simp)
  | pop r e z o =>
    cases hw : s.regs r with
    | nil => simp [Op.next, hw]
    | cons b w =>
      have := hset hk w (by simp [hw]; omega)
      cases b <;> simpa [Op.next, hw] using this
  | _ => simp [Op.next, Store.flipped]

theorem length_registerTape_steps {Λ : Type} {k : ℕ} {P : Λ → Option (Op Λ)} {mem : Memory}
    (hP : ∀ l op, P l = some op → op.Below k) {t : ℕ} {c c' : Λ × Store}
    (h : Steps (opStep P mem) t c c') :
    (registerTape k c'.2.regs).length ≤ (registerTape k c.2.regs).length + t := by
  induction h with
  | refl => omega
  | @head n a b c hs _ ih =>
    obtain ⟨op, hop, rfl⟩ := Option.map_eq_some_iff.mp hs
    have := length_registerTape_next (mem := mem) (hP _ _ hop) a.2
    omega

theorem registerTape_input (k : ℕ) (w : List Bool) :
    registerTape (k + 1) (fun r => if r = 0 then w else []) =
      w.map Symbol.ofBool ++ List.replicate (k + 1) .blank := by
  rw [registerTape, List.range_succ_eq_map, List.map_cons, List.map_map, layout_cons]
  have : (List.range k).map ((fun r => if r = 0 then w else []) ∘ Nat.succ) =
      List.replicate k [] := by
    rw [List.eq_replicate_iff]
    simp
  rw [this, List.replicate_succ]
  refine congrArg _ (congrArg _ ?_)
  clear this
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, layout_cons, ih]; rfl

/-- **Commands run on a machine with polynomial overhead.** For each command there is one program,
that works on all inputs, memories and coins. -/
theorem exists_program_of_command (c : Command) : ∃ (p : Program) (K : ℕ),
    ∀ mem w ω t s', Exec mem c t (.input w ω) s' →
      p.Outputs mem w ω (K * (w.length + t + 1) ^ 2) (s'.regs 0) := by
  let k := c.width
  let P : Option c.Label → Option (Op (Option c.Label)) := fun l =>
    l.map (c.code none some)
  obtain ⟨p, hp⟩ := exists_program (compiled (k + 1) P) (.start (some c.entry))
  refine ⟨p, 6 * (k + 3), fun mem w ω t s' h => ?_⟩
  have hsteps := h.steps P none some fun l => rfl
  have hbelow (l op) (hl : P l = some op) : op.Below (k + 1) := by
    obtain ⟨l, rfl, rfl⟩ := Option.map_eq_some_iff.mp hl
    exact c.below_code _ _ _ (Nat.le_succ _)
  let enc (x : Option c.Label × Store) : Config (Control (Option c.Label) (k + 1)) :=
    ⟨.start x.1, tape [] (registerTape (k + 1) x.2.regs), x.2.coins⟩
  have hlen : (registerTape (k + 1) (Store.input w ω).regs).length = w.length + (k + 1) := by
    rw [Store.input, registerTape_input]
    simp
  have hrun := hsteps.simulate (g := (compiled (k + 1) P).step mem) (enc := enc)
    (cost := fun x => 6 * ((registerTape (k + 1) x.2.regs).length + 2))
    (B := 6 * (w.length + (k + 1) + t + 2)) (fun x y hxy => by
      obtain ⟨op, hop, rfl⟩ := Option.map_eq_some_iff.mp hxy
      exact compiled_next hop (hbelow _ _ hop) x.2)
    (fun j x hj hx => by
      have := length_registerTape_steps hbelow hx
      rw [hlen] at this
      omega)
  refine (hp mem w ω (t * (6 * (w.length + (k + 1) + t + 2))) _
    ⟨enc (none, s'), ?_, ?_, ?_⟩).mono ?_
  · have : enc (some c.entry, .input w ω) = ⟨.start (some c.entry), wordTape w, ω⟩ := by
      refine congrArg (fun T => (⟨_, T, ω⟩ : Config _)) ?_
      change tape [] (registerTape (k + 1) fun r => if r = 0 then w else []) = _
      rw [registerTape_input]
      generalize k + 1 = n
      induction n with
      | zero => simp [wordTape, tape, Tape.mk₁]
      | succ n ih => rw [List.replicate_succ', ← List.append_assoc, tape_append_blank, ih]
    rw [← this]
    exact hrun
  · rfl
  · change readTape (tape [] (registerTape (k + 1) s'.regs)) = _
    rw [readTape_tape, registerTape_split (Nat.succ_pos k), List.range_zero]
    simp
  · calc t * (6 * (w.length + (k + 1) + t + 2))
        ≤ (w.length + t + 1) * (6 * ((k + 3) * (w.length + t + 1))) := by
          refine Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 6 ?_)
          nlinarith
      _ = 6 * (k + 3) * (w.length + t + 1) ^ 2 := by ring

end TrulyConcurrentDebate.Machine
