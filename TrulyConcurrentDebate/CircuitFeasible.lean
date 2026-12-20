module

public import TrulyConcurrentDebate.CookLevin
public import TrulyConcurrentDebate.Machine.Lookup

/-!
# The tableau circuits in polynomial time

The entries of the tableau circuit of a program (`CookLevin.entry`) are computed in polynomial time
from the pattern of the input, the number of steps and the address. The kinds of cells form a
finite set fixed by the program, so the functions of kinds are lookups in constant tables.
-/

@[expose] public section

namespace TrulyConcurrentDebate

namespace Machine.Feasible

variable {α β γ : Type} [Coded α] [Coded β] [Coded γ]

@[fun_prop] theorem sumInl {f : Memory × α → β} (hf : Feasible f) :
    Feasible fun x => (Sum.inl (f x) : β ⊕ γ) :=
  ((const false).rawCons hf.toRaw).recode fun _ => rfl

@[fun_prop] theorem sumInr {f : Memory × α → γ} (hf : Feasible f) :
    Feasible fun x => (Sum.inr (f x) : β ⊕ γ) :=
  ((const true).rawCons hf.toRaw).recode fun _ => rfl

end Machine.Feasible

namespace CookLevin

open Machine Machine.Program

variable (p : Machine.Program)

/-! ### Constant-size functions of the kinds of cells -/

theorem cellOf_min (k : ℕ) : cellOf p k = cellOf p (min k (ncell p)) := by
  unfold cellOf
  by_cases h : k < ncell p
  · rw [min_eq_left h.le]
  · rw [min_eq_right (not_lt.mp h)]
    simp [h]

/-- The number of the kind of a one with the head in state `r`, and `0` beyond the states. -/
noncomputable def oneIdx (r : ℕ) : ℕ :=
  if h : r < nstates p then idx p (.one, some ⟨r, h⟩) else 0

theorem oneIdx_min (r : ℕ) : oneIdx p r = oneIdx p (min r (nstates p)) := by
  unfold oneIdx
  by_cases h : r < nstates p
  · rw [min_eq_left h.le]
  · rw [min_eq_right (not_lt.mp h)]
    simp [h]

/-- The literal of a kind of cell under the head `h`: the bit of a one or a zero with that head. -/
def litKind (c : p.Cell) (h : Option p.State) : Option Bool :=
  if c.2 = h then (match c.1 with
    | .one => some true
    | .zero => some false
    | .blank => none) else none

variable {p} (pat : List (Bool ⊕ ℕ)) (T : ℕ)

theorem initEntry_eq (i k : ℕ) : initEntry p pat T i k =
    (inputAt pat T i).elim (cst (decide (cellOf p k = (.blank, head0 p T i)))) fun s =>
      s.elim (fun b => cst (decide (cellOf p k = (Symbol.ofBool b, head0 p T i)))) fun j =>
        (litKind p (cellOf p k) (head0 p T i)).elim (cst false) fun b => lit j b := by
  unfold initEntry litKind
  rcases inputAt pat T i with _ | b | j
  · rfl
  · rfl
  · simp only [Option.elim, Sum.elim]
    split_ifs
    · generalize (cellOf p k).1 = c
      cases c <;> rfl
    · rfl

theorem finalEntry_eq (i r v : ℕ) : finalEntry p pat T i r v =
    if r < nstates p then gate false (if r = 0 then 0 else v - 1) (wire p pat T T i (oneIdx p r))
    else if r = nstates p then gate true (v - 1) (right p pat T T i (idx p (.blank, none)))
    else gate false (if i = 0 then 0 else v - (nstates p + 2)) (v - 1) := by
  unfold finalEntry oneIdx
  split_ifs <;> rfl

/-! ### Polynomial time -/

section Feasible

variable (p) {α : Type} [Coded α] {pat : Memory × α → List (Bool ⊕ ℕ)} {T : Memory × α → ℕ}

theorem feasible_cellF {k : Memory × α → ℕ} (hk : Feasible k) :
    Feasible fun x => (⟨cellOf p (k x)⟩ : FCode p.Cell) := by
  have h := (hk.min (Feasible.const (ncell p))).below (ncell p + 1)
    (fun x => Nat.lt_succ_of_le (min_le_right _ _)) fun n => (⟨cellOf p n⟩ : FCode p.Cell)
  exact h.of_eq fun x => by rw [← cellOf_min]

theorem feasible_cellEq {k : Memory × α → ℕ} (hk : Feasible k) (c : p.Cell) :
    Feasible fun x => decide (cellOf p (k x) = c) :=
  (feasible_cellF p hk).fcode fun c' => decide (c' = c)

theorem feasible_oneIdx {r : Memory × α → ℕ} (hr : Feasible r) :
    Feasible fun x => oneIdx p (r x) := by
  have h := (hr.min (Feasible.const (nstates p))).below (nstates p + 1)
    (fun x => Nat.lt_succ_of_le (min_le_right _ _)) (oneIdx p)
  exact h.of_eq fun x => by rw [← oneIdx_min]

theorem feasible_ruleIdx {τ : Memory × α → ℕ} (hτ : Feasible τ) :
    Feasible fun x => ruleIdx p (τ x) :=
  Feasible.fcode₃ (feasible_cellF p (hτ.div (.const (ncell p * ncell p))))
    (feasible_cellF p ((hτ.div (.const (ncell p))).mod (.const (ncell p))))
    (feasible_cellF p (hτ.mod (.const (ncell p)))) fun a b c => idx p (p.rule a b c)

theorem feasible_cst {b : Memory × α → Bool} (hb : Feasible b) : Feasible fun x => cst (b x) := by
  unfold cst; fun_prop

theorem feasible_lit {j : Memory × α → ℕ} {b : Memory × α → Bool} (hj : Feasible j)
    (hb : Feasible b) : Feasible fun x => lit (j x) (b x) := by
  unfold lit; fun_prop

theorem feasible_gate {g : Memory × α → Bool} {a b : Memory × α → ℕ} (hg : Feasible g)
    (ha : Feasible a) (hb : Feasible b) : Feasible fun x => gate (g x) (a x) (b x) := by
  unfold gate; fun_prop

theorem feasible_width (hpat : Feasible pat) (hT : Feasible T) :
    Feasible fun x => width (pat x) (T x) := by
  unfold width; fun_prop

theorem feasible_wire (hpat : Feasible pat) (hT : Feasible T) {t i k : Memory × α → ℕ}
    (ht : Feasible t) (hi : Feasible i) (hk : Feasible k) :
    Feasible fun x => wire p (pat x) (T x) (t x) (i x) (k x) := by
  have := feasible_width hpat hT
  unfold wire addr; fun_prop

theorem feasible_left (hpat : Feasible pat) (hT : Feasible T) {t i k : Memory × α → ℕ}
    (ht : Feasible t) (hi : Feasible i) (hk : Feasible k) :
    Feasible fun x => left p (pat x) (T x) (t x) (i x) (k x) := by
  unfold left
  exact Feasible.ite (Feasible.decide_natEq hi (.const 0))
    (Feasible.ite (feasible_cellEq p hk _) (.const 1) (.const 0))
    (feasible_wire p hpat hT ht (hi.sub (.const 1)) hk)

theorem feasible_right (hpat : Feasible pat) (hT : Feasible T) {t i k : Memory × α → ℕ}
    (ht : Feasible t) (hi : Feasible i) (hk : Feasible k) :
    Feasible fun x => right p (pat x) (T x) (t x) (i x) (k x) := by
  unfold right
  exact Feasible.ite (Feasible.decide_natEq (hi.add (.const 1)) (feasible_width hpat hT))
    (Feasible.ite (feasible_cellEq p hk _) (.const 1) (.const 0))
    (feasible_wire p hpat hT ht (hi.add (.const 1)) hk)

theorem feasible_base2 (hpat : Feasible pat) (hT : Feasible T) :
    Feasible fun x => base2 p (pat x) (T x) := by
  have := feasible_width hpat hT
  unfold base2; fun_prop

theorem feasible_size (hpat : Feasible pat) (hT : Feasible T) :
    Feasible fun x => size p (pat x) (T x) := by
  have := feasible_width hpat hT
  have := feasible_base2 p hpat hT
  unfold size; fun_prop

theorem feasible_inputAt (hpat : Feasible pat) (hT : Feasible T) {i : Memory × α → ℕ}
    (hi : Feasible i) : Feasible fun x => inputAt (pat x) (T x) (i x) := by
  unfold inputAt
  exact Feasible.ite (Feasible.decide_le (hT.add (.const 1)) hi)
    (Feasible.getElem? hpat (hi.sub (hT.add (.const 1)))) (.const none)

/-- A constant-size function of a kind of cell and of whether the head starts at a position. -/
theorem feasible_headFun {β : Type} [Coded β] [Inhabited β] {k i : Memory × α → ℕ}
    (hk : Feasible k) (hi : Feasible i) (hT : Feasible T)
    (φ : p.Cell → Option p.State → β) :
    Feasible fun x => φ (cellOf p (k x)) (head0 p (T x) (i x)) := by
  have h := Feasible.bounded₂ (feasible_cellF p hk)
    (Feasible.decide_natEq hi (hT.add (.const 1)))
    (fun c hb => φ c.val (if hb then some 0 else none)) (Fintype.card p.Cell) 1
    (fun _ => FCode.size_le _) (fun _ => le_of_eq (size_bool _))
  refine h.of_eq fun x => ?_
  simp only [head0]
  by_cases hx : i x = T x + 1 <;> simp [hx]

theorem feasible_initEntry (hpat : Feasible pat) (hT : Feasible T) {i k : Memory × α → ℕ}
    (hi : Feasible i) (hk : Feasible k) :
    Feasible fun x => initEntry p (pat x) (T x) (i x) (k x) := by
  simp only [initEntry_eq]
  have h₁ : Feasible fun x => cst (decide (cellOf p (k x) = (.blank, head0 p (T x) (i x)))) :=
    feasible_cst (feasible_headFun p hk hi hT fun c h => decide (c = (.blank, h)))
  have hb : Feasible fun y : Memory × (α × Bool) =>
      cst (decide (cellOf p (k (y.1, y.2.1)) =
        (Symbol.ofBool y.2.2, head0 p (T (y.1, y.2.1)) (i (y.1, y.2.1))))) := by
    have h := Feasible.bounded₂ (feasible_cellF p hk.under)
      (Feasible.pair (Feasible.decide_natEq hi.under (hT.under.add (.const 1)))
        (by fun_prop : Feasible fun y : Memory × (α × Bool) => y.2.2))
      (fun c hb => cst (decide (c.val = (Symbol.ofBool hb.2, if hb.1 then some 0 else none))))
      (Fintype.card p.Cell) 4 (fun _ => FCode.size_le _) (fun _ => by simp)
    refine h.of_eq fun y => ?_
    simp only [head0]
    by_cases hy : i (y.1, y.2.1) = T (y.1, y.2.1) + 1 <;> simp [hy]
  have hj : Feasible fun y : Memory × (α × ℕ) =>
      (litKind p (cellOf p (k (y.1, y.2.1))) (head0 p (T (y.1, y.2.1)) (i (y.1, y.2.1)))).elim
        (cst false) fun b => lit y.2.2 b := by
    refine Feasible.optionElim (feasible_headFun p hk.under hi.under hT.under (litKind p))
      (feasible_cst (.const false)) ?_
    exact feasible_lit (by fun_prop) (by fun_prop)
  have hs : Feasible fun y : Memory × (α × (Bool ⊕ ℕ)) =>
      y.2.2.elim (fun b => cst (decide (cellOf p (k (y.1, y.2.1)) =
          (Symbol.ofBool b, head0 p (T (y.1, y.2.1)) (i (y.1, y.2.1))))))
        fun j => (litKind p (cellOf p (k (y.1, y.2.1)))
          (head0 p (T (y.1, y.2.1)) (i (y.1, y.2.1)))).elim (cst false) fun b => lit j b :=
    Feasible.sumElim hb hj (e := fun y : Memory × (α × (Bool ⊕ ℕ)) => y.2.1) (by fun_prop)
      (by fun_prop)
  exact Feasible.optionElim (feasible_inputAt hpat hT hi) h₁ hs

theorem feasible_gadget (hpat : Feasible pat) (hT : Feasible T) {t i k r v : Memory × α → ℕ}
    (ht : Feasible t) (hi : Feasible i) (hk : Feasible k) (hr : Feasible r) (hv : Feasible v) :
    Feasible fun x => gadget p (pat x) (T x) (t x) (i x) (k x) (r x) (v x) := by
  have hr3 : Feasible fun x => r x / 3 := hr.div (.const 3)
  unfold gadget
  refine Feasible.ite (Feasible.decide_natEq (hr.mod (.const 3)) (.const 0))
    (feasible_gate (.const true)
      (feasible_left p hpat hT ht hi (hr3.div (.const (ncell p * ncell p))))
      (feasible_wire p hpat hT ht hi ((hr3.div (.const (ncell p))).mod (.const (ncell p)))))
    (Feasible.ite (Feasible.decide_natEq (hr.mod (.const 3)) (.const 1))
      (feasible_gate (.const true) (hv.sub (.const 1))
        (feasible_right p hpat hT ht hi (hr3.mod (.const (ncell p)))))
      (feasible_gate (.const false)
        (Feasible.ite (Feasible.decide_natEq hr3 (.const 0)) (.const 0) (hv.sub (.const 3)))
        (Feasible.ite (Feasible.decide_natEq (feasible_ruleIdx p hr3) hk) (hv.sub (.const 1))
          (.const 0))))

theorem feasible_blockEntry (hpat : Feasible pat) (hT : Feasible T) {t i k r v : Memory × α → ℕ}
    (ht : Feasible t) (hi : Feasible i) (hk : Feasible k) (hr : Feasible r) (hv : Feasible v) :
    Feasible fun x => blockEntry p (pat x) (T x) (t x) (i x) (k x) (r x) (v x) := by
  unfold blockEntry
  exact Feasible.ite (Feasible.decide_natEq ht (.const 0))
    (Feasible.ite (Feasible.decide_natEq (hr.add (.const 1)) (.const (gsize p)))
      (feasible_initEntry p hpat hT hi hk) (feasible_cst (.const false)))
    (feasible_gadget p hpat hT (ht.sub (.const 1)) hi hk hr hv)

theorem feasible_finalEntry (hpat : Feasible pat) (hT : Feasible T) {i r v : Memory × α → ℕ}
    (hi : Feasible i) (hr : Feasible r) (hv : Feasible v) :
    Feasible fun x => finalEntry p (pat x) (T x) (i x) (r x) (v x) := by
  simp only [finalEntry_eq]
  exact Feasible.ite (Feasible.decide_lt hr (.const (nstates p)))
    (feasible_gate (.const false)
      (Feasible.ite (Feasible.decide_natEq hr (.const 0)) (.const 0) (hv.sub (.const 1)))
      (feasible_wire p hpat hT hT hi (feasible_oneIdx p hr)))
    (Feasible.ite (Feasible.decide_natEq hr (.const (nstates p)))
      (feasible_gate (.const true) (hv.sub (.const 1))
        (feasible_right p hpat hT hT hi (.const _)))
      (feasible_gate (.const false)
        (Feasible.ite (Feasible.decide_natEq hi (.const 0)) (.const 0)
          (hv.sub (.const (nstates p + 2))))
        (hv.sub (.const 1))))

/-- **The entries of the tableau circuit are computed in polynomial time.** -/
theorem feasible_entry (hpat : Feasible pat) (hT : Feasible T) {v : Memory × α → ℕ}
    (hv : Feasible v) : Feasible fun x => entry p (pat x) (T x) (v x) := by
  have hb := feasible_base2 p hpat hT
  have hw := feasible_width hpat hT
  have hq : Feasible fun x => (v x - 2) / gsize p := (hv.sub (.const 2)).div (.const _)
  have hf : Feasible fun x => v x - base2 p (pat x) (T x) := hv.sub hb
  unfold entry
  exact Feasible.ite (Feasible.decide_natEq hv (.const 0)) (feasible_cst (.const false))
    (Feasible.ite (Feasible.decide_natEq hv (.const 1)) (feasible_cst (.const true))
      (Feasible.ite (Feasible.decide_lt hv hb)
        (feasible_blockEntry p hpat hT ((hq.div (.const _)).div hw) ((hq.div (.const _)).mod hw)
          (hq.mod (.const _)) ((hv.sub (.const 2)).mod (.const _)) hv)
        (feasible_finalEntry p hpat hT (hf.div (.const _)) (hf.mod (.const _)) hv)))

end Feasible

end CookLevin

end TrulyConcurrentDebate
