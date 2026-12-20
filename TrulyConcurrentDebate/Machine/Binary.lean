module

public import TrulyConcurrentDebate.Machine.Library
public import TrulyConcurrentDebate.BitField

/-!
# Numbers in binary

The judge of §6 and §7 handles addresses and counts up to `N` while its work is polylogarithmic
in `N`, so it keeps them in binary, least significant bit first. This file has the successor and
the comparison of binary words, with their values.
-/

@[expose] public section

namespace TrulyConcurrentDebate.Machine

/-! ### Values -/

theorem value_lt_two_pow (w : List Bool) : value w < 2 ^ w.length := by
  induction w with
  | nil => simp [value]
  | cons b w ih => cases b <;> simp [value, pow_succ] <;> omega

theorem value_injective {u v : List Bool} (h : u.length = v.length) (hv : value u = value v) :
    u = v := by
  induction u generalizing v with
  | nil => exact (List.length_eq_zero_iff.mp h.symm).symm
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      simp only [value] at hv
      have hab : a = b := by cases a <;> cases b <;> simp at hv ⊢ <;> omega
      subst hab
      rw [ih (by simpa using h) (by omega)]

theorem value_bits {d n : ℕ} (h : n < 2 ^ d) : value (BitField.bits d n) = n := by
  induction d generalizing n with
  | zero => simp at h; simp [BitField.bits, value, h]
  | succ d ih =>
    have hb : BitField.bits (d + 1) n = n.testBit 0 :: BitField.bits d (n / 2) := by
      refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
      cases i with
      | zero => simp [BitField.getElem_bits]
      | succ i =>
        simp only [BitField.getElem_bits, List.getElem_cons_succ]
        rw [Nat.testBit_succ]
    rw [hb, value, ih (by rw [pow_succ] at h; omega), Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one n with h₂ | h₂ <;> simp [h₂] <;> omega

theorem bits_value (w : List Bool) : BitField.bits w.length (value w) = w :=
  value_injective (by simp) (value_bits (value_lt_two_pow w))

/-! ### The successor -/

/-- The successor in binary. A carry out of the last bit adds a bit. -/
def succBits : List Bool → List Bool
  | [] => [true]
  | false :: w => true :: w
  | true :: w => false :: succBits w

theorem value_succBits (w : List Bool) : value (succBits w) = value w + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [succBits, value, ih] <;> omega

/-- For words of equal length, `succBits u' = u` says that `u` writes the successor of `u'`. -/
theorem succBits_eq_iff {u u' : List Bool} (h : u.length = u'.length) :
    succBits u' = u ↔ value u = value u' + 1 := by
  induction u' generalizing u with
  | nil =>
    obtain rfl : u = [] := List.length_eq_zero_iff.mp h
    simp [succBits, value]
  | cons b' w' ih =>
    cases u with
    | nil => simp at h
    | cons b w =>
      have hw : w.length = w'.length := by simpa using h
      cases b' with
      | false =>
        simp only [succBits, List.cons.injEq, value, Bool.toNat_false]
        constructor
        · rintro ⟨rfl, rfl⟩
          simp
          omega
        · intro hv
          have hb : b = true := by cases b <;> simp at hv ⊢; omega
          subst hb
          exact ⟨rfl, (value_injective hw (by simp at hv; omega)).symm⟩
      | true =>
        simp only [succBits, List.cons.injEq, value, Bool.toNat_true]
        rw [ih hw]
        constructor
        · rintro ⟨rfl, hv⟩
          simp
          omega
        · intro hv
          have hb : b = false := by cases b <;> simp at hv ⊢; omega
          subst hb
          simp at hv
          exact ⟨rfl, by omega⟩

/-- The successor computed by a loop over the word, with the successor of each suffix. -/
def succStep (b : Bool) (s : List Bool × List Bool) : List Bool × List Bool :=
  (if b then false :: s.1 else true :: s.2, b :: s.2)

theorem foldr_succStep (w : List Bool) : w.foldr succStep ([true], []) = (succBits w, w) := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [List.foldr_cons, ih]; cases b <;> rfl

theorem length_succBits_le (w : List Bool) : (succBits w).length ≤ w.length + 1 := by
  induction w with
  | nil => simp [succBits]
  | cons b w ih => cases b <;> simp [succBits]; omega

/-! ### Comparison -/

/-- Whether the first word writes a smaller number than the second. The most significant pair of
different bits decides. -/
def ltBits (u v : List Bool) : Bool :=
  (u.zip v).foldl (fun acc p => bif p.1 == p.2 then acc else (!p.1 && p.2)) false

theorem foldl_ltBits {u v : List Bool} (h : u.length = v.length) (acc : Bool) :
    (u.zip v).foldl (fun acc p => bif p.1 == p.2 then acc else (!p.1 && p.2)) acc =
      if u = v then acc else decide (value u < value v) := by
  induction u generalizing v acc with
  | nil =>
    obtain rfl : v = [] := List.length_eq_zero_iff.mp h.symm
    rfl
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      have hl : u.length = v.length := by simpa using h
      rw [List.zip_cons_cons, List.foldl_cons, ih hl]
      by_cases huv : u = v
      · subst huv
        cases a <;> cases b <;> simp [value]
      · have hne : value u ≠ value v := fun h' => huv (value_injective hl h')
        rw [ite_eq_right_iff.mpr (fun h' => absurd h' huv),
          ite_eq_right_iff.mpr (fun h' => absurd (List.cons.inj h').2 huv)]
        simp only [value]
        cases a <;> cases b <;> simp <;> omega

theorem ltBits_eq {u v : List Bool} (h : u.length = v.length) :
    ltBits u v = decide (value u < value v) := by
  rw [ltBits, foldl_ltBits h]
  split
  · next huv => subst huv; simp
  · rfl

/-! ### Running time -/

section Time

variable {α : Type} [Coded α] {u v : Memory × α → List Bool}

@[fun_prop]
theorem Feasible.succBits (hu : Feasible u) : Feasible fun x => Machine.succBits (u x) := by
  have h : Feasible fun x => ((u x).foldr succStep ([true], [])).1 := by
    refine Feasible.fst (Feasible.foldr (h := fun _ => succStep) ?_ hu (.const ([true], []))
      (fun x => 2 * (4 * ((u x).length + 1) + 1) + (4 * (u x).length + 1) + 1) (by fun_prop)
      fun x w hw => ?_)
    · unfold succStep
      fun_prop
    · rw [foldr_succStep, size_prod, size_bits, size_bits]
      have h₁ := length_succBits_le w
      have h₂ := hw.length_le
      omega
  exact h.of_eq fun x => by rw [foldr_succStep]

@[fun_prop]
theorem Feasible.ltBits (hu : Feasible u) (hv : Feasible v) :
    Feasible fun x => Machine.ltBits (u x) (v x) := by
  unfold Machine.ltBits
  refine Feasible.foldl (h := fun _ (acc : Bool) (p : Bool × Bool) =>
    bif p.1 == p.2 then acc else (!p.1 && p.2)) (by fun_prop) (by fun_prop) (.const false)
    (fun _ => 1) (.const 1) fun x w hw => ?_
  simp

end Time

end TrulyConcurrentDebate.Machine
