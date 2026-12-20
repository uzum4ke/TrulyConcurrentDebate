module

public import TrulyConcurrentDebate.Folding
public import TrulyConcurrentDebate.Machine.Lookup
import Mathlib.Tactic.Ring

/-!
# The Margulis–Gabber–Galil graphs on numbers

Dinur's Lemma 2.2 asks for a "polynomial-time constructible family" of expanders. The vertices of
the square `Z_c × Z_c` are numbered by `code` (`(x, y) ↦ y + c x`). On these numbers a step of
the graph (`mstepD`) and the folded rotation map (`foldRotD`) are arithmetic, and so are computed in
polynomial time. `code_step` and `foldRotD_eq` say that they agree with the graphs of
`Margulis.lean` and `Folding.lean`.
-/

@[expose] public section

namespace TrulyConcurrentDebate.Expander.Margulis

open Machine

/-! ### A step on numbers -/

/-- One coordinate of a step, with natural numbers in place of residues: `a + 2b`, `a - 2b`,
`a + 2b + 1` or `a - 1 - 2b` for `j = 0, 1, 2, 3`. -/
def shD (s j a b : ℕ) : ℕ :=
  a + 2 * b * (if j % 2 = 1 then s - 1 else 1) + (if j = 2 then 1 else if j = 3 then s - 1 else 0)

/-- The coordinates after step `l` from `(a, b)`. -/
def stepPairD (s l a b : ℕ) : ℕ × ℕ :=
  if l < 4 then (shD s l a b, b) else (a, shD s (l - 4) b a)

/-- Step `l` from the vertex numbered `c` of the square of side `s`. -/
def mstepD (s l c : ℕ) : ℕ :=
  (stepPairD s l (c / s) (c % s)).2 % s + s * ((stepPairD s l (c / s) (c % s)).1 % s)

/-- The partner of a port on numbers. -/
def partnerD (l : ℕ) : ℕ := if l % 2 = 0 then l + 1 else l - 1

theorem cast_sub_one {s : ℕ} [NeZero s] : ((s - 1 : ℕ) : ZMod s) = -1 := by
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne s)), ZMod.natCast_self, Nat.cast_one,
    zero_sub]

theorem step_natCast {s : ℕ} [NeZero s] (l : Fin 8) (a b : ℕ) :
    step l ((a : ZMod s), (b : ZMod s)) =
      (((stepPairD s l a b).1 : ZMod s), ((stepPairD s l a b).2 : ZMod s)) := by
  fin_cases l <;>
    simp [step, t1, t1', t2, t2', e1, e2, stepPairD, shD, cast_sub_one] <;> ring

theorem val_finEquiv_symm {s : ℕ} [NeZero s] (x : ZMod s) :
    ((ZMod.finEquiv s).symm x).val = x.val := by
  obtain _ | s := s
  · exact absurd rfl (NeZero.ne 0)
  · rfl

theorem val_code (k : ℕ) (z : Pt (side k)) :
    (code k z).val = z.2.val + side k * z.1.val := by
  simp [code, val_finEquiv_symm]

theorem code_natCast (k a b : ℕ) :
    (code k ((a : ZMod (side k)), (b : ZMod (side k)))).val =
      b % side k + side k * (a % side k) := by
  rw [val_code, ZMod.val_natCast, ZMod.val_natCast]

/-- **A step on numbers** agrees with a step of the graph. -/
theorem code_step (k : ℕ) (l : Fin 8) (z : Pt (side k)) :
    (code k (step l z)).val = mstepD (side k) l (code k z).val := by
  have ha := ZMod.val_lt z.1
  have hb := ZMod.val_lt z.2
  have hz : z = ((z.1.val : ZMod (side k)), (z.2.val : ZMod (side k))) := by
    simp only [ZMod.natCast_val, ZMod.cast_id', id]
  have hdiv : (z.2.val + side k * z.1.val) / side k = z.1.val := by
    rw [Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero (NeZero.ne _)), Nat.div_eq_of_lt hb,
      zero_add]
  have hmod : (z.2.val + side k * z.1.val) % side k = z.2.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  rw [val_code k z, mstepD, hdiv, hmod]
  conv_lhs => rw [hz, step_natCast, code_natCast]

theorem partnerD_val (l : Fin 8) : partnerD l = (partner l).val := by
  fin_cases l <;> rfl

/-! ### The folded rotation map on numbers -/

/-- **The folded rotation map** on numbers: the vertex, the member of the class and the port. -/
def foldRotD (k x i l : ℕ) : ℕ × ℕ × ℕ :=
  if x + i * k < side k * side k then
    (mstepD (side k) l (x + i * k) % k, mstepD (side k) l (x + i * k) / k, partnerD l)
  else (x, i, l)

/-- The folded rotation map on numbers agrees with `foldRot`. -/
theorem foldRotD_eq (k : ℕ) (e : Fin k × (Fin 4 × Fin 8)) :
    foldRotD k e.1 e.2.1 e.2.2 =
      ((foldRot k e).1.val, (foldRot k e).2.1.val, (foldRot k e).2.2.val) := by
  obtain ⟨x, i, l⟩ := e
  unfold foldRotD foldRot
  by_cases h : x.val + i.val * k < side k * side k
  · simp only [h, ↓reduceIte, ↓reduceDIte, fold, quot, code_step, Equiv.apply_symm_apply,
      partnerD_val]
  · simp only [h, ↓reduceIte, ↓reduceDIte]

/-! ### Polynomial time -/

/-- The square root by counting: `⌊√n⌋ + 1` numbers below `n + 1` have their square at most `n`. -/
theorem sqrt_eq_length (n : ℕ) :
    Nat.sqrt n + 1 = ((List.range (n + 1)).filter fun r => decide (r * r ≤ n)).length := by
  have key : ∀ q N, q < N →
      ((List.range N).filter fun r => decide (r ≤ q)).length = q + 1 := by
    intro q N
    induction N with
    | zero => intro h; omega
    | succ N ih =>
      intro h
      rw [List.range_succ, List.filter_append, List.length_append]
      rcases Nat.lt_or_ge q N with h' | h'
      · rw [ih h']
        simp [show ¬ N ≤ q by omega]
      · have hq : q = N := by omega
        subst hq
        rw [List.filter_eq_self.mpr fun r hr => by simp at hr; simp; omega]
        simp
  rw [← key (Nat.sqrt n) (n + 1) (Nat.lt_succ_of_le (Nat.sqrt_le_self n))]
  congr 1
  refine List.filter_congr fun r _ => ?_
  simp only [decide_eq_decide]
  exact Nat.le_sqrt

@[fun_prop]
theorem feasible_sqrt {α : Type} [Coded α] {n : Memory × α → ℕ} (hn : Feasible n) :
    Feasible fun x => Nat.sqrt (n x) := by
  have hp : Feasible fun y : Memory × (α × ℕ) => decide (y.2.2 * y.2.2 ≤ n (y.1, y.2.1)) :=
    Feasible.decide_le (by fun_prop) (hn.comp (f := fun y : Memory × (α × ℕ) => y.2.1)
      (by fun_prop))
  have h : Feasible fun x =>
      ((List.range (n x + 1)).filter fun r => decide (r * r ≤ n x)).length - 1 :=
    ((Feasible.filter hp (Feasible.range hn.succ)).length).sub (.const 1)
  exact h.of_eq fun x => by rw [← sqrt_eq_length]; rfl

@[fun_prop]
theorem feasible_side {α : Type} [Coded α] {k : Memory × α → ℕ} (hk : Feasible k) :
    Feasible fun x => side (k x) := by
  unfold side
  exact (feasible_sqrt (hk.sub (.const 1))).succ

@[fun_prop]
theorem feasible_shD {α : Type} [Coded α] {s j a b : Memory × α → ℕ} (hs : Feasible s)
    (hj : Feasible j) (ha : Feasible a) (hb : Feasible b) :
    Feasible fun x => shD (s x) (j x) (a x) (b x) := by
  unfold shD
  fun_prop

@[fun_prop]
theorem feasible_mstepD {α : Type} [Coded α] {s l c : Memory × α → ℕ} (hs : Feasible s)
    (hl : Feasible l) (hc : Feasible c) : Feasible fun x => mstepD (s x) (l x) (c x) := by
  have hp : Feasible fun x => stepPairD (s x) (l x) (c x / s x) (c x % s x) := by
    unfold stepPairD
    refine Feasible.ite (by fun_prop) ((feasible_shD hs hl (by fun_prop) (by fun_prop)).pair
      (by fun_prop)) ((by fun_prop : Feasible fun x => c x / s x).pair
      (feasible_shD hs (by fun_prop) (by fun_prop) (by fun_prop)))
  unfold mstepD
  fun_prop

@[fun_prop]
theorem feasible_partnerD {α : Type} [Coded α] {l : Memory × α → ℕ} (hl : Feasible l) :
    Feasible fun x => partnerD (l x) := by
  unfold partnerD
  fun_prop

@[fun_prop]
theorem feasible_foldRotD {α : Type} [Coded α] {k x i l : Memory × α → ℕ} (hk : Feasible k)
    (hx : Feasible x) (hi : Feasible i) (hl : Feasible l) :
    Feasible fun y => foldRotD (k y) (x y) (i y) (l y) := by
  have hs := feasible_side hk
  have hm := feasible_mstepD hs hl (show Feasible fun y => x y + i y * k y by fun_prop)
  unfold foldRotD
  exact Feasible.ite (by fun_prop) ((hm.mod hk).pair ((hm.div hk).pair (feasible_partnerD hl)))
    (hx.pair (hi.pair hl))

end TrulyConcurrentDebate.Expander.Margulis
