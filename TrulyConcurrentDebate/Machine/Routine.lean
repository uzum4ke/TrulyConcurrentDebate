module

public import TrulyConcurrentDebate.Machine.Command
public import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Routines of the register language

The commands from which the polynomial-time functions are put together, with their running times.
They move, copy and erase registers and pack two words into one. A command is moved to other
registers with `Command.shift`, so that it leaves the registers below untouched.
-/

@[expose] public section

namespace TrulyConcurrentDebate.Machine

/-! ### Running within a number of steps -/

/-- The command leads from `s` to `s'` in at most `n` steps. -/
def Runs (mem : Memory) (c : Command) (n : ℕ) (s s' : Store) : Prop := ∃ t ≤ n, Exec mem c t s s'

section Runs

variable {mem : Memory} {a b e z o : Command} {n m r : ℕ} {s s' s'' : Store}

theorem Runs.mono (h : Runs mem a n s s') (hn : n ≤ m) : Runs mem a m s s' := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht.trans hn, h⟩

theorem Runs.skip (s : Store) : Runs mem .skip 1 s s := ⟨1, le_rfl, .skip s⟩

theorem Runs.push (r : ℕ) (b : Bool) (s : Store) :
    Runs mem (.push r b) 1 s (s.set r (b :: s.regs r)) := ⟨1, le_rfl, .push r b s⟩

theorem Runs.seq (h : Runs mem a n s s') (h' : Runs mem b m s' s'') :
    Runs mem (.seq a b) (n + m) s s'' := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨t', ht', h'⟩ := h'
  exact ⟨t' + t, by omega, .seq h h'⟩

theorem Runs.pop_empty (hw : s.regs r = []) (h : Runs mem e n s s') :
    Runs mem (.pop r e z o) (n + 1) s s' := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t + 1, by omega, .pop_empty hw h⟩

theorem Runs.pop_cons {b : Bool} {w : List Bool} (hw : s.regs r = b :: w)
    (h : Runs mem (if b then o else z) n (s.set r w) s') :
    Runs mem (.pop r e z o) (n + 1) s s' := by
  obtain ⟨t, ht, h⟩ := h
  cases b
  · exact ⟨t + 1, by omega, .pop_zero hw h⟩
  · exact ⟨t + 1, by omega, .pop_one hw h⟩

theorem Runs.lookup (h : Runs mem (if mem (value (s.regs r)) then o else z) n s s') :
    Runs mem (.lookup r z o) (n + 1) s s' := by
  obtain ⟨t, ht, h⟩ := h
  cases hm : mem (value (s.regs r))
  · rw [hm] at h
    exact ⟨t + 1, by omega, .lookup_zero hm h⟩
  · rw [hm] at h
    exact ⟨t + 1, by omega, .lookup_one hm h⟩

theorem Runs.loop_empty (hw : s.regs r = []) : Runs mem (.loop r z o) 1 s s :=
  ⟨1, le_rfl, .loop_empty hw⟩

theorem Runs.loop_cons {b : Bool} {w : List Bool} (hw : s.regs r = b :: w)
    (h : Runs mem (if b then o else z) n (s.set r w) s')
    (h' : Runs mem (.loop r z o) m s' s'') : Runs mem (.loop r z o) (n + m + 1) s s'' := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨t', ht', h'⟩ := h'
  cases b
  · exact ⟨t' + t + 1, by omega, .loop_zero hw h h'⟩
  · exact ⟨t' + t + 1, by omega, .loop_one hw h h'⟩

theorem Runs.length_le (h : Runs mem a n s s') (r : ℕ) :
    (s'.regs r).length ≤ (s.regs r).length + n := by
  obtain ⟨t, ht, h⟩ := h
  have := h.length_le r
  omega

end Runs

/-! ### Stores as lists -/

/-- The store whose first registers hold the given words. The others are empty. -/
def st (ws : List (List Bool)) (ω : Coins) : Store := ⟨fun r => ws.getD r [], ω⟩

theorem st_ext {ws ws' : List (List Bool)} (h : ∀ r, ws.getD r [] = ws'.getD r []) (ω : Coins) :
    st ws ω = st ws' ω := congrArg (Store.mk · ω) (funext h)

@[simp] theorem st_regs (ws : List (List Bool)) (ω : Coins) (r : ℕ) :
    (st ws ω).regs r = ws.getD r [] := rfl

@[simp] theorem st_coins (ws : List (List Bool)) (ω : Coins) : (st ws ω).coins = ω := rfl

theorem st_set {ws : List (List Bool)} {ω : Coins} {r : ℕ} (hr : r < ws.length) (w : List Bool) :
    (st ws ω).set r w = st (ws.set r w) ω := by
  refine congrArg (Store.mk · ω) (funext fun i => ?_)
  simp only [st, Function.update_apply, List.getD_eq_getElem?_getD]
  by_cases hi : i = r
  · subst hi
    simp [hr]
  · rw [ite_eq_right hi, List.getElem?_set_ne (Ne.symm hi)]

theorem input_eq_st (w : List Bool) (ω : Coins) : Store.input w ω = st [w] ω := by
  refine congrArg (Store.mk · ω) (funext fun i => ?_)
  cases i <;> simp

/-- The store with registers `pre` followed by those of `s`. -/
def Store.above (pre : List (List Bool)) (s : Store) : Store :=
  ⟨fun r => if r < pre.length then pre.getD r [] else s.regs (r - pre.length), s.coins⟩

theorem above_st (pre ws : List (List Bool)) (ω : Coins) :
    (st ws ω).above pre = st (pre ++ ws) ω := by
  refine congrArg (Store.mk · ω) (funext fun i => ?_)
  split
  · next h => exact (List.getD_append _ _ _ _ h).symm
  · next h => exact (List.getD_append_right _ _ _ _ (not_lt.mp h)).symm

theorem above_set (pre : List (List Bool)) (s : Store) (r : ℕ) (w : List Bool) :
    (s.above pre).set (r + pre.length) w = (s.set r w).above pre := by
  refine congrArg (Store.mk · s.coins) (funext fun i => ?_)
  simp only [Store.above, Store.set, Function.update_apply]
  by_cases hi : i = r + pre.length
  · subst hi
    simp
  · rw [ite_eq_right hi]
    split
    · rfl
    · rw [ite_eq_right (by omega)]

/-- The command acting on the registers from `k` on. -/
def Command.shift (k : ℕ) : Command → Command
  | skip => skip
  | push r b => push (r + k) b
  | pop r e z o => pop (r + k) (e.shift k) (z.shift k) (o.shift k)
  | lookup r z o => lookup (r + k) (z.shift k) (o.shift k)
  | flip z o => flip (z.shift k) (o.shift k)
  | seq a b => seq (a.shift k) (b.shift k)
  | loop r z o => loop (r + k) (z.shift k) (o.shift k)

/-- A shifted command leaves the registers below unchanged. -/
theorem Exec.shift {mem : Memory} {c : Command} {t : ℕ} {s s' : Store} (h : Exec mem c t s s')
    (pre : List (List Bool)) :
    Exec mem (c.shift pre.length) t (s.above pre) (s'.above pre) := by
  have hregs (s : Store) (r : ℕ) : (s.above pre).regs (r + pre.length) = s.regs r := by
    simp [Store.above]
  induction h with
  | skip s => exact .skip _
  | push r b s =>
    have := Exec.push (mem := mem) (r + pre.length) b (s.above pre)
    rwa [hregs, above_set] at this
  | pop_empty hw _ ih => exact .pop_empty ((hregs _ _).trans hw) ih
  | pop_zero hw _ ih => exact .pop_zero ((hregs _ _).trans hw) (by rwa [above_set])
  | pop_one hw _ ih => exact .pop_one ((hregs _ _).trans hw) (by rwa [above_set])
  | lookup_zero hm _ ih => exact .lookup_zero (by rwa [hregs]) ih
  | lookup_one hm _ ih => exact .lookup_one (by rwa [hregs]) ih
  | flip_zero hm _ ih => exact .flip_zero hm ih
  | flip_one hm _ ih => exact .flip_one hm ih
  | seq _ _ ih ih' => exact .seq ih ih'
  | loop_empty hw => exact .loop_empty ((hregs _ _).trans hw)
  | loop_zero hw _ _ ih ih' => exact .loop_zero ((hregs _ _).trans hw) (by rwa [above_set]) ih'
  | loop_one hw _ _ ih ih' => exact .loop_one ((hregs _ _).trans hw) (by rwa [above_set]) ih'

/-- A command that turns `u` into `v` also does so above other registers. -/
theorem Runs.shift {mem : Memory} {c : Command} {n : ℕ} {u v : List Bool} {ω ω' : Coins}
    (h : Runs mem c n (st [u] ω) (st [v] ω')) {k : ℕ} (pre : List (List Bool))
    (hk : pre.length = k) :
    Runs mem (c.shift k) n (st (pre ++ [u]) ω) (st (pre ++ [v]) ω') := by
  obtain ⟨t, ht, h⟩ := h
  subst hk
  refine ⟨t, ht, ?_⟩
  rw [← above_st, ← above_st]
  exact h.shift pre

/-! ### Moving, copying and erasing -/

namespace Command

/-- Push the bits of register `a`, reversed, onto register `b`. -/
def move (a b : ℕ) : Command := loop a (push b false) (push b true)

/-- Erase register `a`. -/
def clear (a : ℕ) : Command := loop a skip skip

/-- Push a fixed word onto register `a`. -/
def pushes (a : ℕ) : List Bool → Command
  | [] => skip
  | b :: w => seq (pushes a w) (push a b)

end Command

variable {mem : Memory}

theorem runs_move {a b : ℕ} (hab : a ≠ b) (s : Store) :
    Runs mem (.move a b) (2 * (s.regs a).length + 1) s
      ((s.set b ((s.regs a).reverse ++ s.regs b)).set a []) := by
  generalize hw : s.regs a = w
  induction w generalizing s with
  | nil =>
    have : (s.set b (([] : List Bool).reverse ++ s.regs b)).set a [] = s := by
      simp only [Store.set, List.reverse_nil, List.nil_append, Function.update_eq_self]
      rw [← hw, Function.update_eq_self]
    rw [this]
    exact .loop_empty hw
  | cons x w ih =>
    have h₁ : Runs mem (if x then .push b true else .push b false) 1 (s.set a w)
        ((s.set a w).set b (x :: s.regs b)) := by
      have := Runs.push (mem := mem) b x (s.set a w)
      rw [show (s.set a w).regs b = s.regs b from Function.update_of_ne hab.symm _ _] at this
      cases x <;> exact this
    have h₂ := ih ((s.set a w).set b (x :: s.regs b)) (by simp [Store.set, hab])
    have h := (Runs.loop_cons hw h₁ h₂).mono
      (show _ ≤ 2 * (x :: w).length + 1 by simp only [List.length_cons]; omega)
    refine (congrArg (Runs mem _ _ _) ?_).mp h
    refine congrArg (Store.mk · s.coins) (funext fun i => ?_)
    simp only [Store.set, Function.update_apply]
    by_cases hia : i = a
    · simp [hia]
    · by_cases hib : i = b
      · simp [hib, hab.symm]
      · simp [hia, hib]

theorem runs_clear (a : ℕ) (s : Store) :
    Runs mem (.clear a) (2 * (s.regs a).length + 1) s (s.set a []) := by
  generalize hw : s.regs a = w
  induction w generalizing s with
  | nil =>
    have : s.set a [] = s := by rw [Store.set, ← hw, Function.update_eq_self]
    rw [this]
    exact .loop_empty hw
  | cons x w ih =>
    have h₁ : Runs mem (if x then .skip else .skip) 1 (s.set a w) (s.set a w) := by
      cases x <;> exact .skip _
    have h₂ := ih (s.set a w) (by simp [Store.set])
    have h := (Runs.loop_cons hw h₁ h₂).mono
      (show _ ≤ 2 * (x :: w).length + 1 by simp only [List.length_cons]; omega)
    simpa [Store.set, Command.clear] using h

theorem runs_pushes (a : ℕ) (w : List Bool) (s : Store) :
    Runs mem (.pushes a w) (w.length + 1) s (s.set a (w ++ s.regs a)) := by
  induction w with
  | nil =>
    have : s.set a ([] ++ s.regs a) = s := by
      rw [List.nil_append, Store.set, Function.update_eq_self]
    rw [this]
    exact .skip s
  | cons b w ih =>
    have h := ih.seq (.push a b _)
    simpa [Store.set, Command.pushes] using h

/-- `runs_move` for a store given as a list. -/
theorem runs_move_st {a b : ℕ} (hab : a ≠ b) {ws : List (List Bool)} (ha : a < ws.length)
    (hb : b < ws.length) (ω : Coins) :
    Runs mem (.move a b) (2 * (ws.getD a []).length + 1) (st ws ω)
      (st ((ws.set b ((ws.getD a []).reverse ++ ws.getD b [])).set a []) ω) := by
  have h := runs_move (mem := mem) hab (st ws ω)
  rwa [st_set hb, st_set (by simpa using ha)] at h

/-! ### Two words in one -/

/-- A word in a form that shows where it ends. Every bit follows a one. -/
def double (u : List Bool) : List Bool := u.flatMap fun b => [true, b]

/-- Two words as one word. -/
def pack (u v : List Bool) : List Bool := double u ++ false :: v

@[simp] theorem double_nil : double [] = [] := rfl

@[simp] theorem double_cons (b : Bool) (u : List Bool) : double (b :: u) = true :: b :: double u :=
  rfl

@[simp] theorem double_append (u v : List Bool) : double (u ++ v) = double u ++ double v :=
  List.flatMap_append

@[simp] theorem length_double (u : List Bool) : (double u).length = 2 * u.length := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [ih]; omega

theorem length_pack (u v : List Bool) : (pack u v).length = 2 * u.length + v.length + 1 := by
  simp [pack]; omega

theorem pack_inj {u u' v v' : List Bool} : pack u v = pack u' v' ↔ u = u' ∧ v = v' := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  induction u generalizing u' with
  | nil =>
    cases u' with
    | nil => exact ⟨rfl, (List.cons.inj h).2⟩
    | cons b u' => simp [pack] at h
  | cons a u ih =>
    cases u' with
    | nil => simp [pack] at h
    | cons b u' =>
      simp only [pack, double_cons, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := ih h.2
      exact ⟨by rw [h.1], rfl⟩

namespace Command

/-- Copy register `0` to register `1`, with register `2` empty. -/
def copy : Command := seq (move 0 2)
  (loop 2 (seq (push 0 false) (push 1 false)) (seq (push 0 true) (push 1 true)))

/-- Exchange registers `0` and `1`, with registers `2` and `3` empty. -/
def swap : Command := seq (move 0 2) (seq (move 1 3) (seq (move 2 1) (move 3 0)))

/-- Pack registers `0` and `1` into register `0`, with register `2` empty. -/
def packing : Command := seq (push 1 false) (seq (move 0 2)
  (seq (loop 2 (seq (push 1 false) (push 1 true)) (seq (push 1 true) (push 1 true)))
    (seq (move 1 2) (move 2 0))))

/-- Split register `0` into registers `0` and `1`, with registers `2` and `3` empty. -/
def unpacking : Command := seq
  (loop 0 (move 0 3) (pop 0 skip (push 2 false) (push 2 true))) (seq (move 2 0) (move 3 1))

end Command

theorem runs_copy (x : List Bool) (ω : Coins) :
    Runs mem .copy (5 * x.length + 2) (st [x] ω) (st [x, x] ω) := by
  have hloop (u u' w : List Bool) : Runs mem (.loop 2 (.seq (.push 0 false) (.push 1 false))
      (.seq (.push 0 true) (.push 1 true))) (3 * w.length + 1) (st [u, u', w] ω)
        (st [w.reverse ++ u, w.reverse ++ u', []] ω) := by
    induction w generalizing u u' with
    | nil => exact .loop_empty rfl
    | cons b w ih =>
      have h₁ : Runs mem (if b then .seq (.push 0 true) (.push 1 true)
          else .seq (.push 0 false) (.push 1 false)) 2 ((st [u, u', b :: w] ω).set 2 w)
            (st [b :: u, b :: u', w] ω) := by
        have := (Runs.push (mem := mem) 0 b (st [u, u', w] ω)).seq (.push 1 b _)
        cases b <;> simpa [st_set] using this
      have h := Runs.loop_cons rfl h₁ (ih (b :: u) (b :: u'))
      simpa using h.mono (show _ ≤ 3 * (b :: w).length + 1 by simp only [List.length_cons]; omega)
  have h₁ := runs_move_st (mem := mem) (a := 0) (b := 2) (by decide) (ws := [x, [], []])
    (by simp) (by simp) ω
  have h₂ := hloop [] [] x.reverse
  have h := h₁.seq (by simpa using h₂)
  have e₁ : st [x, [], []] ω = st [x] ω := st_ext (by rintro (_ | _ | _ | r) <;> rfl) ω
  have e₂ : st [x, x, []] ω = st [x, x] ω := st_ext (by rintro (_ | _ | _ | r) <;> rfl) ω
  rw [e₁, e₂] at h
  exact h.mono (by simp; omega)

theorem runs_swap (a b : List Bool) (ω : Coins) :
    Runs mem .swap (4 * (a.length + b.length) + 4) (st [a, b] ω) (st [b, a] ω) := by
  have h₁ := runs_move_st (mem := mem) (a := 0) (b := 2) (by decide) (ws := [a, b, [], []])
    (by simp) (by simp) ω
  have h₂ := runs_move_st (mem := mem) (a := 1) (b := 3) (by decide) (ws := [[], b, a.reverse, []])
    (by simp) (by simp) ω
  have h₃ := runs_move_st (mem := mem) (a := 2) (b := 1) (by decide)
    (ws := [[], [], a.reverse, b.reverse]) (by simp) (by simp) ω
  have h₄ := runs_move_st (mem := mem) (a := 3) (b := 0) (by decide)
    (ws := [[], a, [], b.reverse]) (by simp) (by simp) ω
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ,
    List.append_nil, List.reverse_reverse, List.length_reverse] at h₁ h₂ h₃ h₄
  have h := h₁.seq (h₂.seq (h₃.seq h₄))
  have e₁ : st [a, b, [], []] ω = st [a, b] ω := st_ext (by rintro (_ | _ | _ | _ | r) <;> rfl) ω
  have e₂ : st [b, a, [], []] ω = st [b, a] ω := st_ext (by rintro (_ | _ | _ | _ | r) <;> rfl) ω
  rw [e₁, e₂] at h
  exact h.mono (by omega)

theorem runs_packing (u v : List Bool) (ω : Coins) :
    Runs mem .packing (7 * (pack u v).length + 6) (st [u, v] ω) (st [pack u v] ω) := by
  have hloop (x y w : List Bool) : Runs mem (.loop 2 (.seq (.push 1 false) (.push 1 true))
      (.seq (.push 1 true) (.push 1 true))) (3 * w.length + 1) (st [x, y, w] ω)
        (st [x, double w.reverse ++ y, []] ω) := by
    induction w generalizing y with
    | nil => exact .loop_empty rfl
    | cons b w ih =>
      have h₁ : Runs mem (if b then .seq (.push 1 true) (.push 1 true)
          else .seq (.push 1 false) (.push 1 true)) 2 ((st [x, y, b :: w] ω).set 2 w)
            (st [x, true :: b :: y, w] ω) := by
        have := (Runs.push (mem := mem) 1 b (st [x, y, w] ω)).seq (.push 1 true _)
        cases b <;> simpa [st_set] using this
      have h := Runs.loop_cons rfl h₁ (ih (true :: b :: y))
      simpa using h.mono (show _ ≤ 3 * (b :: w).length + 1 by simp only [List.length_cons]; omega)
  have h₀ : Runs mem (.push 1 false) 1 (st [u, v, []] ω) (st [u, false :: v, []] ω) := by
    simpa [st_set] using Runs.push (mem := mem) 1 false (st [u, v, []] ω)
  have h₁ := runs_move_st (mem := mem) (a := 0) (b := 2) (by decide) (ws := [u, false :: v, []])
    (by simp) (by simp) ω
  have h₂ := hloop [] (false :: v) u.reverse
  have h₃ := runs_move_st (mem := mem) (a := 1) (b := 2) (by decide)
    (ws := [[], pack u v, []]) (by simp) (by simp) ω
  have h₄ := runs_move_st (mem := mem) (a := 2) (b := 0) (by decide)
    (ws := [[], [], (pack u v).reverse]) (by simp) (by simp) ω
  rw [List.reverse_reverse, ← pack] at h₂
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ,
    List.append_nil, List.reverse_reverse, List.length_reverse] at h₁ h₂ h₃ h₄
  have h := h₀.seq (h₁.seq (h₂.seq (h₃.seq h₄)))
  have e₁ : st [u, v, []] ω = st [u, v] ω := st_ext (by rintro (_ | _ | _ | r) <;> rfl) ω
  have e₂ : st [pack u v, [], []] ω = st [pack u v] ω :=
    st_ext (by rintro (_ | _ | _ | r) <;> rfl) ω
  rw [e₁, e₂] at h
  refine h.mono ?_
  rw [length_pack]
  omega

theorem runs_unpacking (u v : List Bool) (ω : Coins) :
    Runs mem .unpacking (5 * (pack u v).length + 5) (st [pack u v] ω) (st [u, v] ω) := by
  have hloop (w : List Bool) : Runs mem (.loop 0 (.move 0 3) (.pop 0 .skip (.push 2 false)
      (.push 2 true))) (3 * u.length + 2 * v.length + 3) (st [pack u v, [], w, []] ω)
        (st [[], [], u.reverse ++ w, v.reverse] ω) := by
    induction u generalizing w with
    | nil =>
      have h₁ := runs_move_st (mem := mem) (a := 0) (b := 3) (by decide) (ws := [v, [], w, []])
        (by simp) (by simp) ω
      have h := Runs.loop_cons (mem := mem) (r := 0) (z := .move 0 3)
        (o := .pop 0 .skip (.push 2 false) (.push 2 true)) (s := st [pack [] v, [], w, []] ω)
        (b := false) (w := v) rfl (by simpa [st_set] using h₁) (.loop_empty (by simp))
      exact h.mono (by simp)
    | cons b u ih =>
      have h₁ : Runs mem (.pop 0 .skip (.push 2 false) (.push 2 true)) 2
          ((st [pack (b :: u) v, [], w, []] ω).set 0 (b :: pack u v))
            (st [pack u v, [], b :: w, []] ω) := by
        have := Runs.push (mem := mem) 2 b (st [pack u v, [], w, []] ω)
        refine Runs.pop_cons (b := b) (w := pack u v) (by simp [st_set]) ?_
        cases b <;> simpa [st_set] using this
      have h := Runs.loop_cons (mem := mem) (r := 0) (z := .move 0 3)
        (o := .pop 0 .skip (.push 2 false) (.push 2 true))
        (s := st [pack (b :: u) v, [], w, []] ω) (b := true) (w := b :: pack u v) rfl h₁
        (ih (b :: w))
      simpa using h.mono (show _ ≤ 3 * (b :: u).length + 2 * v.length + 3 by
        simp only [List.length_cons]; omega)
  have h₁ := hloop []
  have h₂ := runs_move_st (mem := mem) (a := 2) (b := 0) (by decide)
    (ws := [[], [], u.reverse, v.reverse]) (by simp) (by simp) ω
  have h₃ := runs_move_st (mem := mem) (a := 3) (b := 1) (by decide)
    (ws := [u, [], [], v.reverse]) (by simp) (by simp) ω
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ,
    List.append_nil, List.reverse_reverse, List.length_reverse] at h₁ h₂ h₃
  have h := h₁.seq (h₂.seq h₃)
  have e₁ : st [pack u v, [], [], []] ω = st [pack u v] ω :=
    st_ext (by rintro (_ | _ | _ | _ | r) <;> rfl) ω
  have e₂ : st [u, v, [], []] ω = st [u, v] ω := st_ext (by rintro (_ | _ | _ | _ | r) <;> rfl) ω
  rw [e₁, e₂] at h
  refine h.mono ?_
  rw [length_pack]
  omega

end TrulyConcurrentDebate.Machine
