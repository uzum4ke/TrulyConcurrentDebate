module

public import TrulyConcurrentDebate.Amplification
public import TrulyConcurrentDebate.MargulisData

/-!
# Tables of graphs: cloning and degree reduction

Dinur's Theorem 4.1 asks that the construction of a round be computed "in polynomial time". A
numbered graph is written as a table (`Tab`): its sizes, the two ends and the constraint of each
edge, and the vertex of each copy. This file computes the first two steps of a round, cloning and
degree reduction, on tables: the vertex of each end (`endptD`), the place of an end among the ends
at its vertex (`rankD`), the rotation map of the reduced graph (`drRotD`) and its constraints
(`drConD`). The lemmas `endptD_tab`, `rankD_tab`, `drRotD_tab` and `drConD_tab` say that the
computations agree with `CGraph.clone`, `CGraph.rank` and `CGraph.reduce` with the numberings of
`NGraph.next`.
-/

@[expose] public section

namespace TrulyConcurrentDebate.PCPP

open Finset Machine Expander

/-- The constraints on two values of six bits. -/
abbrev Con := Bits → Bits → Bool

/-- **The table of a numbered graph**: the length of the input and the numbers of vertices, edges
and copies of each input bit; the two ends and the constraint of each edge; and the vertex of each
copy, copy `r` of bit `j` at place `r + nR j`. -/
abbrev Tab := (ℕ × ℕ × ℕ × ℕ) × (List (ℕ × ℕ × FCode Con) × List ℕ)

namespace Tab

variable (T : Tab)

/-- The length of the input. -/
def mD : ℕ := T.1.1

/-- The number of vertices. -/
def nVD : ℕ := T.1.2.1

/-- The number of edges. -/
def nED : ℕ := T.1.2.2.1

/-- The number of copies of each input bit. -/
def nRD : ℕ := T.1.2.2.2

/-- One end of an edge. -/
def srcD (e : ℕ) : ℕ := (T.2.1.getD e (0, 0, default)).1

/-- The other end of an edge. -/
def tgtD (e : ℕ) : ℕ := (T.2.1.getD e (0, 0, default)).2.1

/-- The constraint of an edge. -/
def conD (e : ℕ) : FCode Con := (T.2.1.getD e (0, 0, default)).2.2

/-- The vertex of copy `r` of bit `j`. -/
def slotD (j r : ℕ) : ℕ := T.2.2.getD (r + nRD T * j) 0

/-! ### Cloning -/

/-- The number of clones. -/
def KD : ℕ := cloneCount (nED T) (mD T * nRD T)

/-- The number of edges of the cloned graph. -/
def NcD : ℕ := nED T + mD T * (nRD T * KD T)

/-- The number of ends of the edges of the cloned graph. -/
def NwD : ℕ := NcD T * 2

/-- The vertex of the end numbered `w` of the cloned graph. The old vertices keep their numbers
and the clones come after them. -/
def endptD (w : ℕ) : ℕ :=
  if w / 2 < nED T then (if w % 2 = 1 then tgtD T (w / 2) else srcD T (w / 2))
  else if w % 2 = 1 then
    slotD T ((w / 2 - nED T) / (nRD T * KD T)) ((w / 2 - nED T) % (nRD T * KD T) / KD T)
  else nVD T + (w / 2 - nED T)

/-- The number of ends at the vertex of an end. -/
def degD (w : ℕ) : ℕ :=
  ((List.range (NwD T)).filter fun w' => decide (endptD T w' = endptD T w)).length

/-- The place of an end among the ends at its vertex. -/
def rankD (w : ℕ) : ℕ :=
  ((List.range (NwD T)).filter fun w' =>
    decide (endptD T w' = endptD T w) && decide (w' < w)).length

/-- The end at place `k` at the vertex `v`. -/
def kthD (v k : ℕ) : ℕ :=
  ((List.range (NwD T)).find? fun w' =>
    decide (endptD T w' = v) && decide (rankD T w' = k)).getD 0

/-! ### Degree reduction -/

/-- Whether a port of the reduced graph is the edge of the end. -/
def isNoneD (o : FCode (Option CGraph.Port)) : Bool := o.val.isNone

/-- The member of the class of a port of a cloud. -/
def portI (o : FCode (Option CGraph.Port)) : ℕ := o.val.elim 0 fun p => p.1.val

/-- The edge of the folded expander of a port of a cloud. -/
def portL (o : FCode (Option CGraph.Port)) : ℕ := o.val.elim 0 fun p => p.2.val

/-- The port of a cloud with given numbers. -/
def mkPort (i l : ℕ) : FCode (Option CGraph.Port) :=
  ⟨some (⟨i % 4, Nat.mod_lt _ (by norm_num)⟩, ⟨l % 8, Nat.mod_lt _ (by norm_num)⟩)⟩

/-- **The rotation map of the reduced graph** on numbers. -/
def drRotD (w : ℕ) (o : FCode (Option CGraph.Port)) : ℕ × FCode (Option CGraph.Port) :=
  bif isNoneD o then (if w % 2 = 0 then w + 1 else w - 1, o)
  else (kthD T (endptD T w) (Margulis.foldRotD (degD T w) (rankD T w) (portI o) (portL o)).1,
    mkPort (Margulis.foldRotD (degD T w) (rankD T w) (portI o) (portL o)).2.1
      (Margulis.foldRotD (degD T w) (rankD T w) (portI o) (portL o)).2.2)

/-- A constraint read backwards. -/
def flipD (c : FCode Con) : FCode Con := ⟨fun a b => c.val b a⟩

/-- The constraint of an edge of the cloned graph: an old constraint, or equality of the first
bits for a clone. -/
def baseConD (e : ℕ) : FCode Con := if e < nED T then conD T e else ⟨fun a b => a 0 == b 0⟩

/-- **The constraints of the reduced graph** on numbers. -/
def drConD (w : ℕ) (o : FCode (Option CGraph.Port)) : FCode Con :=
  bif isNoneD o then (if w % 2 = 1 then flipD (baseConD T (w / 2)) else baseConD T (w / 2))
  else ⟨fun a b => a == b⟩

end Tab

/-! ### Polynomial time -/

namespace Tab

variable {α : Type} [Coded α] {T : Memory × α → Tab}

@[fun_prop] theorem feasible_mD (hT : Feasible T) : Feasible fun x => mD (T x) := by
  unfold mD; fun_prop

@[fun_prop] theorem feasible_nVD (hT : Feasible T) : Feasible fun x => nVD (T x) := by
  unfold nVD; fun_prop

@[fun_prop] theorem feasible_nED (hT : Feasible T) : Feasible fun x => nED (T x) := by
  unfold nED; fun_prop

@[fun_prop] theorem feasible_nRD (hT : Feasible T) : Feasible fun x => nRD (T x) := by
  unfold nRD; fun_prop

@[fun_prop] theorem feasible_srcD (hT : Feasible T) {e : Memory × α → ℕ} (he : Feasible e) :
    Feasible fun x => srcD (T x) (e x) := by
  unfold srcD; fun_prop

@[fun_prop] theorem feasible_tgtD (hT : Feasible T) {e : Memory × α → ℕ} (he : Feasible e) :
    Feasible fun x => tgtD (T x) (e x) := by
  unfold tgtD; fun_prop

@[fun_prop] theorem feasible_conD (hT : Feasible T) {e : Memory × α → ℕ} (he : Feasible e) :
    Feasible fun x => conD (T x) (e x) := by
  unfold conD; fun_prop

@[fun_prop] theorem feasible_slotD (hT : Feasible T) {j r : Memory × α → ℕ} (hj : Feasible j)
    (hr : Feasible r) : Feasible fun x => slotD (T x) (j x) (r x) := by
  unfold slotD; fun_prop

@[fun_prop] theorem feasible_KD (hT : Feasible T) : Feasible fun x => KD (T x) := by
  unfold KD cloneCount; fun_prop

@[fun_prop] theorem feasible_NcD (hT : Feasible T) : Feasible fun x => NcD (T x) := by
  unfold NcD; fun_prop

@[fun_prop] theorem feasible_NwD (hT : Feasible T) : Feasible fun x => NwD (T x) := by
  unfold NwD; fun_prop

@[fun_prop] theorem feasible_endptD (hT : Feasible T) {w : Memory × α → ℕ} (hw : Feasible w) :
    Feasible fun x => endptD (T x) (w x) := by
  unfold endptD; fun_prop

@[fun_prop] theorem feasible_degD (hT : Feasible T) {w : Memory × α → ℕ} (hw : Feasible w) :
    Feasible fun x => degD (T x) (w x) := by
  have hp : Feasible fun y : Memory × (α × ℕ) =>
      decide (endptD (T (y.1, y.2.1)) y.2.2 = endptD (T (y.1, y.2.1)) (w (y.1, y.2.1))) :=
    Feasible.decide_natEq (feasible_endptD hT.under (by fun_prop))
      (feasible_endptD hT.under hw.under)
  exact (Feasible.filter hp (Feasible.range (feasible_NwD hT))).length

@[fun_prop] theorem feasible_rankD (hT : Feasible T) {w : Memory × α → ℕ} (hw : Feasible w) :
    Feasible fun x => rankD (T x) (w x) := by
  have hp : Feasible fun y : Memory × (α × ℕ) =>
      decide (endptD (T (y.1, y.2.1)) y.2.2 = endptD (T (y.1, y.2.1)) (w (y.1, y.2.1))) &&
        decide (y.2.2 < w (y.1, y.2.1)) :=
    (Feasible.decide_natEq (feasible_endptD hT.under (by fun_prop))
      (feasible_endptD hT.under hw.under)).and (Feasible.decide_lt (by fun_prop) hw.under)
  exact (Feasible.filter hp (Feasible.range (feasible_NwD hT))).length

@[fun_prop] theorem feasible_kthD (hT : Feasible T) {v k : Memory × α → ℕ} (hv : Feasible v)
    (hk : Feasible k) : Feasible fun x => kthD (T x) (v x) (k x) := by
  have hp : Feasible fun y : Memory × (α × ℕ) =>
      decide (endptD (T (y.1, y.2.1)) y.2.2 = v (y.1, y.2.1)) &&
        decide (rankD (T (y.1, y.2.1)) y.2.2 = k (y.1, y.2.1)) :=
    (Feasible.decide_natEq (feasible_endptD hT.under (by fun_prop)) hv.under).and
      (Feasible.decide_natEq (feasible_rankD hT.under (by fun_prop)) hk.under)
  exact (Feasible.find? hp (Feasible.range (feasible_NwD hT))).optionGetD (.const 0)

variable {o : Memory × α → FCode (Option CGraph.Port)}

@[fun_prop] theorem feasible_isNoneD (ho : Feasible o) : Feasible fun x => isNoneD (o x) :=
  ho.fcode Option.isNone

@[fun_prop] theorem feasible_portI (ho : Feasible o) : Feasible fun x => portI (o x) :=
  ho.fcode fun p => p.elim 0 fun p => p.1.val

@[fun_prop] theorem feasible_portL (ho : Feasible o) : Feasible fun x => portL (o x) :=
  ho.fcode fun p => p.elim 0 fun p => p.2.val

@[fun_prop] theorem feasible_mkPort {i l : Memory × α → ℕ} (hi : Feasible i) (hl : Feasible l) :
    Feasible fun x => mkPort (i x) (l x) := by
  refine (Feasible.bounded₂ (hi.mod (.const 4)) (hl.mod (.const 8)) mkPort 4 8
    (fun x => ?_) (fun x => ?_)).of_eq fun x => ?_
  · rw [size_nat]
    exact Nat.mod_lt _ (by norm_num)
  · rw [size_nat]
    exact Nat.mod_lt _ (by norm_num)
  · simp [mkPort]

@[fun_prop] theorem feasible_drRotD (hT : Feasible T) {w : Memory × α → ℕ} (hw : Feasible w)
    (ho : Feasible o) : Feasible fun x => drRotD (T x) (w x) (o x) := by
  unfold drRotD; fun_prop

@[fun_prop] theorem feasible_flipD {c : Memory × α → FCode Con} (hc : Feasible c) :
    Feasible fun x => flipD (c x) :=
  hc.fcode fun c => (⟨fun a b => c b a⟩ : FCode Con)

@[fun_prop] theorem feasible_baseConD (hT : Feasible T) {e : Memory × α → ℕ} (he : Feasible e) :
    Feasible fun x => baseConD (T x) (e x) := by
  unfold baseConD; fun_prop

@[fun_prop] theorem feasible_drConD (hT : Feasible T) {w : Memory × α → ℕ} (hw : Feasible w)
    (ho : Feasible o) : Feasible fun x => drConD (T x) (w x) (o x) := by
  unfold drConD; fun_prop

end Tab

/-! ### Counting on numbers -/

theorem length_filter_range {X : Type*} [Fintype X] {N : ℕ} (e : X ≃ Fin N) (q : ℕ → Bool)
    (p : X → Prop) [DecidablePred p] (h : ∀ x, q (e x) = decide (p x)) :
    ((List.range N).filter q).length = #{x | p x} := by
  have h₁ : ((List.range N).filter q).length = ((Finset.range N).filter fun i => q i).card := by
    rw [Finset.card_def, Finset.filter_val, Finset.range_val, Multiset.range,
      Multiset.filter_coe, Multiset.coe_card]
    rfl
  rw [h₁]
  symm
  refine Finset.card_bij (fun x _ => (e x).val) (fun x hx => ?_) (fun x _ y _ hxy => ?_)
    (fun i hi => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp [h x, hx]
  · exact e.injective (Fin.ext hxy)
  · simp only [Finset.mem_filter, Finset.mem_range] at hi
    refine ⟨e.symm ⟨i, hi.1⟩, ?_, by simp⟩
    have := h (e.symm ⟨i, hi.1⟩)
    simp only [Equiv.apply_symm_apply] at this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h' : decide (p (e.symm ⟨i, hi.1⟩)) = true := by
      rw [← this]
      exact hi.2
    exact of_decide_eq_true h'

theorem find?_range_eq {X : Type*} {N : ℕ} (e : X ≃ Fin N) (q : ℕ → Bool) (x : X)
    (hx : q (e x) = true) (huniq : ∀ y, q (e y) = true → y = x) :
    ((List.range N).find? q).getD 0 = (e x).val := by
  have hsome : ((List.range N).find? q).isSome := List.find?_isSome.mpr ⟨_, by simp, hx⟩
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome
  have h₁ := List.find?_some hi
  have h₂ := List.mem_range.mp (List.mem_of_find?_eq_some hi)
  have h₃ := huniq (e.symm ⟨i, h₂⟩) (by simpa using h₁)
  rw [hi, Option.getD_some]
  rw [← h₃]
  simp

theorem add_mul_div_of_lt {a b q : ℕ} (hb : b < q) : (b + q * a) / q = a := by
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hb), Nat.div_eq_of_lt hb, zero_add]

theorem add_mul_mod_of_lt {a b q : ℕ} (hb : b < q) : (b + q * a) % q = b := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

namespace NGraph

variable {m : ℕ} (H : NGraph m)

open Tab

/-- **The table of a numbered graph.** -/
def tab : Tab :=
  ((m, H.nV, H.nE, H.nR), (List.ofFn fun e : Fin H.nE =>
    ((H.graph.src e).val, (H.graph.tgt e).val, (⟨H.graph.con e⟩ : FCode Con)),
    List.ofFn fun c : Fin (m * H.nR) => (H.graph.slot (finProdFinEquiv.symm c)).val))

@[simp] theorem mD_tab : mD H.tab = m := rfl
@[simp] theorem nVD_tab : nVD H.tab = H.nV := rfl
@[simp] theorem nED_tab : nED H.tab = H.nE := rfl
@[simp] theorem nRD_tab : nRD H.tab = H.nR := rfl
@[simp] theorem KD_tab : KD H.tab = H.clones := rfl
theorem NwD_tab : NwD H.tab = (H.nE + m * (H.nR * H.clones)) * 2 := rfl

theorem srcD_tab (e : Fin H.nE) : srcD H.tab e = (H.graph.src e).val := by
  simp [srcD, tab]

theorem tgtD_tab (e : Fin H.nE) : tgtD H.tab e = (H.graph.tgt e).val := by
  simp [tgtD, tab]

theorem conD_tab (e : Fin H.nE) : conD H.tab e = ⟨H.graph.con e⟩ := by
  simp [conD, tab]

theorem slotD_tab (j : Fin m) (r : Fin H.nR) : slotD H.tab j r = (H.graph.slot (j, r)).val := by
  have hlt : r.val + H.nR * j.val < m * H.nR := (finProdFinEquiv (j, r)).isLt
  have hsymm : finProdFinEquiv.symm ⟨r.val + H.nR * j.val, hlt⟩ = (j, r) := by
    rw [Equiv.symm_apply_eq]
    exact Fin.ext (by simp)
  unfold slotD
  rw [nRD_tab, List.getD_eq_getElem _ _ (by simpa [tab] using hlt)]
  simp only [tab, List.getElem_ofFn]
  rw [hsymm]

/-! ### The ends of the cloned graph -/

/-- The edges of the cloned graph. -/
abbrev CEdge := Fin H.nE ⊕ Fin m × Fin H.nR × Fin H.clones

/-- The numbering of the ends of the cloned graph in a round. -/
abbrev eW : H.CEdge × Bool ≃ Fin ((H.nE + m * (H.nR * H.clones)) * 2) :=
  endEquiv H.nE m H.nR H.clones

/-- The place of a clone among the clones. -/
def cidx (c : Fin m × Fin H.nR × Fin H.clones) : ℕ := c.2.2 + H.clones * c.2.1 +
  H.nR * H.clones * c.1

/-- The numbers of the vertices of the cloned graph. -/
def vc : Fin H.nV ⊕ Fin m × Fin H.nR × Fin H.clones → ℕ
  | .inl v => v.val
  | .inr c => H.nV + H.cidx c

theorem cidx_lt (c : Fin m × Fin H.nR × Fin H.clones) : H.cidx c < m * (H.nR * H.clones) := by
  have := (finProdFinEquiv (c.1, finProdFinEquiv c.2)).isLt
  simpa [cidx, mul_comm, mul_assoc, mul_left_comm, add_comm, add_left_comm, add_assoc] using this

theorem vc_injective : Function.Injective H.vc := by
  rintro (v | c) (v' | c') h <;> simp only [vc] at h
  · exact congrArg _ (Fin.ext h)
  · have := v.isLt
    omega
  · have := v'.isLt
    omega
  · congr 1
    have h' : H.cidx c = H.cidx c' := by omega
    obtain ⟨j, r, k⟩ := c
    obtain ⟨j', r', k'⟩ := c'
    have hk : k.val + H.clones * r.val < H.nR * H.clones :=
      (finProdFinEquiv (r, k)).isLt
    have hk' : k'.val + H.clones * r'.val < H.nR * H.clones :=
      (finProdFinEquiv (r', k')).isLt
    simp only [cidx] at h'
    have h₁ : j.val = j'.val := by
      rw [← add_mul_div_of_lt (a := j.val) hk, ← add_mul_div_of_lt (a := j'.val) hk', h']
    have h₂ : k.val + H.clones * r.val = k'.val + H.clones * r'.val := by
      rw [← add_mul_mod_of_lt (a := j.val) hk, ← add_mul_mod_of_lt (a := j'.val) hk', h']
    have hk₀ := k.isLt
    have hk₀' := k'.isLt
    have h₃ : r.val = r'.val := by
      rw [← add_mul_div_of_lt (a := r.val) hk₀, ← add_mul_div_of_lt (a := r'.val) hk₀', h₂]
    have h₄ : k.val = k'.val := by
      rw [← add_mul_mod_of_lt (a := r.val) hk₀, ← add_mul_mod_of_lt (a := r'.val) hk₀', h₂]
    simp [Fin.ext h₁, Fin.ext h₃, Fin.ext h₄]

theorem val_eW (x : H.CEdge) (b : Bool) :
    (H.eW (x, b)).val = b.toNat + 2 * (x.elim Fin.val fun c => H.nE + H.cidx c) := by
  rcases x with e | ⟨j, r, k⟩ <;> cases b <;>
    simp [eW, endEquiv, cloneEdgeEquiv, finTwoEquiv, cidx]

theorem endptD_tab (x : H.CEdge) (b : Bool) :
    endptD H.tab (H.eW (x, b)).val = H.vc ((H.graph.clone H.clones).endpt (x, b)) := by
  rw [val_eW]
  have hdiv : (b.toNat + 2 * (x.elim Fin.val fun c => H.nE + H.cidx c)) / 2 =
      x.elim Fin.val fun c => H.nE + H.cidx c :=
    add_mul_div_of_lt (Bool.toNat_lt b)
  have hmod : (b.toNat + 2 * (x.elim Fin.val fun c => H.nE + H.cidx c)) % 2 = b.toNat :=
    add_mul_mod_of_lt (Bool.toNat_lt b)
  unfold endptD
  rw [hdiv, hmod]
  rcases x with e | ⟨j, r, k⟩
  · simp only [Sum.elim_inl, nED_tab]
    cases b <;> simp [CGraph.endpt, CGraph.clone, vc, srcD_tab, tgtD_tab]
  · simp only [Sum.elim_inr, nED_tab, show ¬ H.nE + H.cidx (j, r, k) < H.nE by omega,
      ↓reduceIte, Nat.add_sub_cancel_left, nRD_tab, KD_tab, nVD_tab]
    have hk : k.val + H.clones * r.val < H.nR * H.clones :=
      (finProdFinEquiv (r, k)).isLt
    have h₁ : H.cidx (j, r, k) / (H.nR * H.clones) = j := add_mul_div_of_lt hk
    have h₂ : H.cidx (j, r, k) % (H.nR * H.clones) / H.clones = r := by
      simp only [cidx]
      rw [add_mul_mod_of_lt hk, add_mul_div_of_lt k.isLt]
    cases b
    · simp [CGraph.endpt, CGraph.clone, vc]
    · simp only [Bool.toNat_true, ↓reduceIte, h₁, h₂, slotD_tab]
      simp [CGraph.endpt, CGraph.clone, vc]

theorem endptD_tab' (h : H.CEdge × Bool) :
    endptD H.tab (H.eW h).val = H.vc ((H.graph.clone H.clones).endpt h) :=
  H.endptD_tab h.1 h.2

/-- The numbering of the ends at each vertex of the cloned graph in a round. -/
noncomputable abbrev ι : (H.graph.clone H.clones).Numbering :=
  (H.graph.clone H.clones).rankNumbering H.eW

theorem degD_tab (h : H.CEdge × Bool) :
    degD H.tab (H.eW h).val = (H.graph.clone H.clones).deg ((H.graph.clone H.clones).endpt h) := by
  unfold degD
  rw [NwD_tab]
  refine length_filter_range H.eW _ _ fun h' => ?_
  rw [endptD_tab', endptD_tab']
  exact decide_eq_decide.mpr H.vc_injective.eq_iff

theorem rankD_tab (h : H.CEdge × Bool) :
    rankD H.tab (H.eW h).val = (H.graph.clone H.clones).rank H.eW h := by
  unfold rankD CGraph.rank
  rw [NwD_tab]
  refine length_filter_range H.eW _ _ fun h' => ?_
  rw [endptD_tab', endptD_tab']
  simp only [H.vc_injective.eq_iff, Fin.lt_def, Bool.decide_and]

theorem kthD_tab (v : Fin H.nV ⊕ Fin m × Fin H.nR × Fin H.clones)
    (k : Fin ((H.graph.clone H.clones).deg v)) :
    kthD H.tab (H.vc v) k = (H.eW (H.ι v k).val).val := by
  unfold kthD
  rw [NwD_tab]
  refine find?_range_eq H.eW _ _ ?_ fun y hy => ?_
  · rw [endptD_tab', (H.ι v k).property, rankD_tab, CGraph.rank_rankNumbering]
    simp
  · simp only [Bool.and_eq_true, decide_eq_true_eq, endptD_tab', rankD_tab] at hy
    have he := H.vc_injective hy.1
    refine (H.graph.clone H.clones).rank_inj H.eW (he.trans (H.ι v k).property.symm) ?_
    rw [hy.2, CGraph.rank_rankNumbering]

theorem drRotD_tab (h : H.CEdge × Bool) (o : Option CGraph.Port) :
    drRotD H.tab (H.eW h).val ⟨o⟩ =
      ((H.eW (CGraph.drRot H.ι (h, o)).1).val, ⟨(CGraph.drRot H.ι (h, o)).2⟩) := by
  obtain ⟨x, b⟩ := h
  rcases o with _ | p
  · simp only [drRotD, isNoneD, Option.isNone_none, Bool.cond_true, CGraph.drRot]
    rw [val_eW, val_eW]
    generalize (x.elim Fin.val fun c => H.nE + H.cidx c) = X
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, Bool.not_false, Bool.not_true] <;>
      split <;> simp only [Prod.mk.injEq, and_true] <;> omega
  · simp only [drRotD, isNoneD, Option.isNone_some, Bool.cond_false, portI, portL,
      Option.elim_some]
    set v := (H.graph.clone H.clones).endpt (x, b)
    have hd := degD_tab H (x, b)
    have hr := rankD_tab H (x, b)
    rw [hd, hr, endptD_tab']
    have hf := Margulis.foldRotD_eq ((H.graph.clone H.clones).deg v)
      (((H.ι v).symm ⟨(x, b), rfl⟩), p)
    rw [CGraph.rankNumbering_symm] at hf
    rw [hf, kthD_tab]
    simp only [CGraph.drRot, CGraph.cloudRot, mkPort]
    congr 2
    obtain ⟨i, l⟩ := (Margulis.foldRot ((H.graph.clone H.clones).deg v)
      ((H.ι v).symm ⟨(x, b), rfl⟩, p)).2
    simp [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt l.isLt]

theorem drConD_tab (hH : H.Good) (h : H.CEdge × Bool) (o : Option CGraph.Port) :
    drConD H.tab (H.eW h).val ⟨o⟩ = ⟨(H.graph.clone H.clones).drCon (h, o)⟩ := by
  obtain ⟨x, b⟩ := h
  rcases o with _ | p
  · simp only [drConD, isNoneD, Option.isNone_none, Bool.cond_true]
    rw [val_eW]
    have hdiv : (b.toNat + 2 * (x.elim Fin.val fun c => H.nE + H.cidx c)) / 2 =
        x.elim Fin.val fun c => H.nE + H.cidx c :=
      add_mul_div_of_lt (Bool.toNat_lt b)
    have hmod : (b.toNat + 2 * (x.elim Fin.val fun c => H.nE + H.cidx c)) % 2 = b.toNat :=
      add_mul_mod_of_lt (Bool.toNat_lt b)
    rw [hdiv, hmod]
    have hbase : baseConD H.tab (x.elim Fin.val fun c => H.nE + H.cidx c) =
        ⟨(H.graph.clone H.clones).con x⟩ := by
      rcases x with e | c
      · simp [baseConD, conD_tab, CGraph.clone]
      · simp only [baseConD, Sum.elim_inr, nED_tab, show ¬ H.nE + H.cidx c < H.nE by omega,
          ↓reduceIte]
        congr 1
        funext a a'
        simp [CGraph.clone, hH.ext]
    rw [hbase]
    cases b
    · simp only [Bool.toNat_false, zero_ne_one, ↓reduceIte, FCode.mk.injEq]
      funext a a'
      rfl
    · simp only [Bool.toNat_true, ↓reduceIte, flipD, FCode.mk.injEq]
      funext a a'
      rfl
  · simp only [drConD, isNoneD, Option.isNone_some, Bool.cond_false, FCode.mk.injEq]
    funext a a'
    rfl

end NGraph

end TrulyConcurrentDebate.PCPP
