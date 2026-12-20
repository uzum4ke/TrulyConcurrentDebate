module

public import TrulyConcurrentDebate.BitField
public import TrulyConcurrentDebate.Machine.Library

/-!
# Field arithmetic in polynomial time

The algorithms of `BitField.lean` are feasible. The number of words of `d` bits is `2^d`, so the
search for an irreducible polynomial is feasible if `2^d` is polynomial in the size of the input.
In the paper "finite field degrees are `O_ε(log(N+S+2))`".
-/

@[expose] public section

namespace TrulyConcurrentDebate.Machine.Feasible

variable {α : Type} [Coded α] {p u v z e w : Memory × α → List Bool} {d n m : Memory × α → ℕ}

@[fun_prop]
theorem fieldAdd (hu : Feasible u) (hv : Feasible v) :
    Feasible fun x => BitField.add (u x) (v x) := by
  unfold BitField.add
  fun_prop

@[fun_prop]
theorem fieldZero (hd : Feasible d) : Feasible fun x => BitField.zero (d x) := by
  unfold BitField.zero
  fun_prop

@[fun_prop]
theorem fieldOne (hd : Feasible d) : Feasible fun x => BitField.one (d x) := by
  unfold BitField.one
  fun_prop

@[fun_prop]
theorem fieldShift (hp : Feasible p) (hv : Feasible v) :
    Feasible fun x => BitField.shift (p x) (v x) := by
  unfold BitField.shift
  fun_prop

theorem length_add_le (u v : List Bool) : (BitField.add u v).length ≤ u.length := by
  simp [BitField.add]

theorem length_shift_le (p v : List Bool) : 
    (BitField.shift p v).length ≤ Nat.max v.length 1 := by
  have h : (v.tail ++ [false]).length = Nat.max v.length 1 := by
    cases v <;> simp
  rw [BitField.shift]
  split
  · exact (length_add_le _ _).trans h.le
  · exact h.le

theorem length_mulFold_le (p v u a : List Bool) (ha : a.length ≤ p.length + 1) :
    (u.foldl (fun a b => if b then BitField.add (BitField.shift p a) v else BitField.shift p a)
      a).length ≤ p.length + 1 := by
  induction u generalizing a with
  | nil => exact ha
  | cons b u ih =>
    refine ih _ ?_
    have h₁ := (length_shift_le p a).trans (Nat.max_le.mpr ⟨ha, by omega⟩)
    have h₂ := length_add_le (BitField.shift p a) v
    dsimp only
    split <;> omega

theorem length_mul_le (p u v : List Bool) : (BitField.mul p u v).length ≤ p.length + 1 :=
  length_mulFold_le p v u _ (by simp)

@[fun_prop]
theorem fieldMul (hp : Feasible p) (hu : Feasible u) (hv : Feasible v) :
    Feasible fun x => BitField.mul (p x) (u x) (v x) := by
  have h : Feasible fun y : Memory × ((List Bool × List Bool) × (List Bool × Bool)) =>
      if y.2.2.2 then BitField.add (BitField.shift y.2.1.1 y.2.2.1) y.2.1.2
        else BitField.shift y.2.1.1 y.2.2.1 := by
    fun_prop
  refine foldl (h := fun x a b => if b then BitField.add (BitField.shift (p x) a) (v x)
      else BitField.shift (p x) a)
    (h.comp (f := fun y : Memory × (α × (List Bool × Bool)) =>
      ((p (y.1, y.2.1), v (y.1, y.2.1)), y.2.2))
      (((hp.comp arg.fst).pair (hv.comp arg.fst)).pair arg.snd)) hu
    (s := fun x => BitField.zero (p x).length) (by fun_prop)
    (fun x => 4 * ((p x).length + 1) + 1) (by fun_prop) fun x w _ => ?_
  rw [size_bits]
  have := length_mulFold_le (p x) (v x) w (BitField.zero (p x).length) (by simp)
  omega

@[fun_prop]
theorem fieldPow (hp : Feasible p) (hz : Feasible z) (he : Feasible e) :
    Feasible fun x => BitField.pow (p x) (z x) (e x) := by
  have h : Feasible fun y : Memory × ((List Bool × List Bool) × (Bool × List Bool)) =>
      if y.2.2.1 then BitField.mul y.2.1.1 (BitField.mul y.2.1.1 y.2.2.2 y.2.2.2) y.2.1.2
        else BitField.mul y.2.1.1 y.2.2.2 y.2.2.2 := by
    fun_prop
  refine foldr (h := fun x b a => if b then BitField.mul (p x) (BitField.mul (p x) a a) (z x)
      else BitField.mul (p x) a a)
    (h.comp (f := fun y : Memory × (α × (Bool × List Bool)) =>
      ((p (y.1, y.2.1), z (y.1, y.2.1)), y.2.2))
      (((hp.comp arg.fst).pair (hz.comp arg.fst)).pair arg.snd)) he
    (s := fun x => BitField.one (p x).length) (by fun_prop)
    (fun x => 4 * ((p x).length + 1) + 1) (by fun_prop) fun x w _ => ?_
  rw [size_bits]
  refine Nat.succ_le_succ (Nat.mul_le_mul_left 4 ?_)
  cases w with
  | nil => simp [BitField.one]
  | cons b w =>
    rw [List.foldr_cons]
    split <;> exact length_mul_le _ _ _

@[fun_prop]
theorem fieldInv (hp : Feasible p) (hu : Feasible u) :
    Feasible fun x => BitField.inv (p x) (u x) := by
  unfold BitField.inv
  fun_prop

@[fun_prop]
theorem fieldEval (hp : Feasible p) (hz : Feasible z) (hu : Feasible u) :
    Feasible fun x => BitField.eval (p x) (z x) (u x) := by
  have h : Feasible fun y : Memory × ((List Bool × List Bool) × (Bool × List Bool)) =>
      if y.2.2.1 then BitField.add (BitField.mul y.2.1.1 y.2.2.2 y.2.1.2)
        (BitField.one y.2.1.1.length)
        else BitField.mul y.2.1.1 y.2.2.2 y.2.1.2 := by
    fun_prop
  refine foldr (h := fun x b a => if b then BitField.add (BitField.mul (p x) a (z x))
      (BitField.one (p x).length)
      else BitField.mul (p x) a (z x))
    (h.comp (f := fun y : Memory × (α × (Bool × List Bool)) =>
      ((p (y.1, y.2.1), z (y.1, y.2.1)), y.2.2))
      (((hp.comp arg.fst).pair (hz.comp arg.fst)).pair arg.snd)) hu
    (s := fun x => BitField.zero (p x).length) (by fun_prop)
    (fun x => 4 * ((p x).length + 1) + 1) (by fun_prop) fun x w _ => ?_
  rw [size_bits]
  refine Nat.succ_le_succ (Nat.mul_le_mul_left 4 ?_)
  cases w with
  | nil => simp
  | cons b w =>
    rw [List.foldr_cons]
    split
    · exact (length_add_le _ _).trans (length_mul_le _ _ _)
    · exact length_mul_le _ _ _

@[fun_prop]
theorem fieldInner (hu : Feasible u) (hv : Feasible v) :
    Feasible fun x => BitField.inner (u x) (v x) := by
  unfold BitField.inner
  fun_prop

@[fun_prop]
theorem fieldBits (hd : Feasible d) (hn : Feasible n) :
    Feasible fun x => BitField.bits (d x) (n x) := by
  have h : Feasible fun x => (List.range (d x)).map fun i => (n x).testBit i :=
    map ((hn.comp arg.fst).testBit arg.snd) hd.range
  exact h

/-- All words of a given length, if there are polynomially many. -/
theorem fieldWords (hd : Feasible d) (hm : Feasible m) (h : ∀ x, 2 ^ d x ≤ m x) :
    Feasible fun x => BitField.words (d x) :=
  map (f := fun x => BitField.bits (d x)) ((hd.comp arg.fst).fieldBits arg.snd)
    (two_pow hd hm h).range

/-- "Exhaustive search for irreducible polynomials … takes polynomial time." -/
theorem fieldModulus (hd : Feasible d) (hm : Feasible m) (h : ∀ x, 2 ^ d x ≤ m x) :
    Feasible fun x => BitField.modulus (d x) := by
  have hw := fieldWords hd hm h
  have h₀ : Feasible fun y : Memory × ((ℕ × List (List Bool)) × List Bool) =>
      y.2.1.2.all fun u => u == BitField.zero y.2.1.1 ||
        y.2.1.2.any fun v => BitField.mul y.2.2 u v == BitField.one y.2.1.1 := by
    fun_prop
  have h₂ : Feasible fun y : Memory × (α × List Bool) =>
      BitField.isModulus (d (y.1, y.2.1)) y.2.2 :=
    h₀.comp (f := fun y : Memory × (α × List Bool) =>
      ((d (y.1, y.2.1), BitField.words (d (y.1, y.2.1))), y.2.2))
      (((hd.comp arg.fst).pair (hw.comp arg.fst)).pair arg.snd)
  exact (find? (p := fun x => BitField.isModulus (d x)) h₂ hw).optionGetD hd.fieldZero

end TrulyConcurrentDebate.Machine.Feasible
