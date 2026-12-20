module

public import TrulyConcurrentDebate.HonestChain

/-!
# Tables of honest assignments

The table of an assignment lists its values in the order of the vertices. `honestNextD` computes the
table of the honest assignment of the next graph (`NGraph.honestNext`) from the table of the graph
and the table of the assignment, and `honestNextD_tab` says that it does. A vertex of the powered
graph holds the values of the ends of all short walks from it; there are a constant number of them,
so each such opinion is a constant-size value, computed by walking along each of them.
-/

@[expose] public section

namespace TrulyConcurrentDebate.PCPP

open Finset Machine Expander LongCode

/- The values of the powered graphs need large instances. -/
set_option synthInstance.maxSize 4096

/-- The table of an assignment: its values in the order of the vertices. -/
def sTab {n : ℕ} (σ : Fin n → Bits) : List (FCode Bits) := List.ofFn fun v => ⟨σ v⟩

theorem length_sTab {n : ℕ} (σ : Fin n → Bits) : (sTab σ).length = n := List.length_ofFn

theorem getD_sTab {n : ℕ} (σ : Fin n → Bits) (v : Fin n) (d : FCode Bits) :
    (sTab σ).getD v.val d = ⟨σ v⟩ := by
  rw [List.getD_eq_getElem _ _ (by simp [sTab])]
  simp [sTab]

/-- All values of a finite type, in a fixed order. -/
noncomputable def allList (X : Type) [Fintype X] : List (FCode X) :=
  (Finset.univ : Finset X).toList.map FCode.mk

theorem mem_allList {X : Type} [Fintype X] (x : X) : (⟨x⟩ : FCode X) ∈ allList X :=
  List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ x))

instance {X : Type} [DecidableEq X] : DecidableEq (FCode X) := fun a b =>
  decidable_of_iff (a.val = b.val) (by cases a; cases b; simp)

/-- The function with the values `L` on `allList X`, in its order. -/
noncomputable def funOfList {X Y : Type} [Fintype X] [DecidableEq X] [Inhabited Y]
    (L : List (FCode Y)) : FCode (X → Y) :=
  ⟨fun x => (L.getD ((allList X).idxOf ⟨x⟩) default).val⟩

theorem funOfList_map {X Y : Type} [Fintype X] [DecidableEq X] [Inhabited Y] (g : X → Y) :
    funOfList ((allList X).map fun x => ⟨g x.val⟩) = ⟨g⟩ := by
  simp only [funOfList, FCode.mk.injEq]
  funext x
  have hlt := List.idxOf_lt_length_of_mem (mem_allList x)
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlt), List.getElem_map,
    List.getElem_idxOf hlt]

/-- The short walks of the powered graphs, in a fixed order. -/
noncomputable def shortList : List (FCode (Short XLabel (gapT + gapΔ))) := allList _

/-- The opinion with the values `L` on the walks of `shortList`, in their order. -/
noncomputable def powOfList (L : List (FCode Bits)) : FCode PowVal := funOfList L

theorem powOfList_map (g : Short XLabel (gapT + gapΔ) → Bits) :
    powOfList (shortList.map fun s => ⟨g s.val⟩) = ⟨g⟩ :=
  funOfList_map g

/-- A position in a block of the rounds, from a number. -/
noncomputable def finB (n : ℕ) : FCode (Fin (blen roundb)) :=
  ⟨⟨n % blen roundb, Nat.mod_lt _ (by positivity)⟩⟩

/-- The long-code function with a given number. -/
noncomputable def fnOf (n : ℕ) : FCode (Fn (tlen roundb)) :=
  FCode.ofEquiv fnEquiv NGraph.roundFn_pos n

/-- Two values of the powered graph as one value. -/
def pairD (a b : FCode PowVal) : FCode (PowVal × PowVal) := ⟨(a.val, b.val)⟩

/-- The joined blocks of two values of the powered graph. -/
noncomputable def inputD (a b : PowVal) : LongCode.Pt (tlen roundb) :=
  Fin.append (blk roundCode selfBitD a) (blk roundCode selfBitD b)

/-- The honest value of a bit of a block. -/
noncomputable def blkD (a : FCode PowVal) (k : FCode (Fin (blen roundb))) : FCode Bits :=
  ⟨fun _ => blk roundCode selfBitD a.val k.val⟩

/-- The honest value of an entry of a long code. -/
noncomputable def fnValD (ab : FCode (PowVal × PowVal)) (f : FCode (Fn (tlen roundb))) :
    FCode Bits :=
  ⟨fun _ => decide (f.val (inputD ab.val.1 ab.val.2) = 1)⟩

/-- The honest answers to a test. -/
noncomputable def testValD (ab : FCode (PowVal × PowVal)) (c : FCode PowCon) (τ : FCode TestR) :
    FCode Bits :=
  ⟨view (inputD ab.val.1 ab.val.2) (fun f => decide (f (inputD ab.val.1 ab.val.2) = 1)) ∘
    queries (edgePredD c.val) τ.val⟩

namespace Tab

variable (T : Tab) (S : List (FCode Bits))

/-- **The honest value of a vertex of the cloned graph**: a clone takes the value of the vertex of
its copy. -/
def cloneValD (c : ℕ) : FCode Bits :=
  if c < nVD T then S.getD c default
  else S.getD (slotD T ((c - nVD T) / (nRD T * KD T)) ((c - nVD T) % (nRD T * KD T) / KD T))
    default

/-- **The honest value of a vertex of the expanderized graph.** -/
def xValD (z : ℕ) : FCode Bits :=
  if z < NwD T then cloneValD T S (endptD T z) else ⟨NGraph.padValue⟩

/-- **The honest value of a vertex of the powered graph**: the values at the ends of the short
walks. -/
noncomputable def powValD (z : ℕ) : FCode PowVal :=
  powOfList (shortList.map fun s => xValD T S (traceD T z (s.val.2.toList.map FCode.mk)).1)

/-- An edge of the powered graph from its number: the values of its ends and its constraint. -/
noncomputable def pEdgeD (ei : ℕ) : FCode (PowVal × PowVal) × FCode PowCon :=
  (pairD (powValD T S (ei / roundD))
      (powValD T S (powEdgeD T (ei / roundD) (stepsOf (ei % roundD))).1),
    (powEdgeD T (ei / roundD) (stepsOf (ei % roundD))).2)

/-- **The honest value of vertex `i` of the next graph.** -/
noncomputable def honestVD (i : ℕ) : FCode Bits :=
  if i < sqD T * blen roundb then blkD (powValD T S (i / blen roundb)) (finB i)
  else if i - sqD T * blen roundb < sqD T * roundD * roundFn then
    fnValD (pEdgeD T S ((i - sqD T * blen roundb) / roundFn)).1
      (fnOf ((i - sqD T * blen roundb) % roundFn))
  else
    testValD (pEdgeD T S ((i - sqD T * blen roundb - sqD T * roundD * roundFn) / roundT)).1
      (pEdgeD T S ((i - sqD T * blen roundb - sqD T * roundD * roundFn) / roundT)).2
      (testOf ((i - sqD T * blen roundb - sqD T * roundD * roundFn) % roundT))

/-- **The table of the honest assignment of the next graph.** -/
noncomputable def honestNextD : List (FCode Bits) := (List.range (nVNext T)).map (honestVD T S)

end Tab

/-! ### The tables agree with the honest assignments -/

namespace NGraph

variable {m : ℕ} (H : NGraph m)

open Tab

theorem cloneValD_tab (σ : Fin H.nV → Bits) (v : Fin H.nV ⊕ Fin m × Fin H.nR × Fin H.clones) :
    cloneValD H.tab (sTab σ) (H.vc v) = ⟨H.graph.cloneHonest H.clones σ v⟩ := by
  rcases v with v | ⟨j, r, k⟩
  · simp only [cloneValD, vc, nVD_tab, v.isLt, ↓reduceIte, getD_sTab]
    rfl
  · have hk : k.val + H.clones * r.val < H.nR * H.clones := (finProdFinEquiv (r, k)).isLt
    have h₁ : H.cidx (j, r, k) = (k.val + H.clones * r.val) + H.nR * H.clones * j.val := rfl
    have h₂ : (H.cidx (j, r, k)) / (H.nR * H.clones) = j.val := by
      rw [h₁]; exact add_mul_div_of_lt hk
    have h₃ : (H.cidx (j, r, k)) % (H.nR * H.clones) = k.val + H.clones * r.val := by
      rw [h₁]; exact add_mul_mod_of_lt hk
    have h₄ : (k.val + H.clones * r.val) / H.clones = r.val := add_mul_div_of_lt k.isLt
    simp only [cloneValD, vc, nVD_tab, show ¬ H.nV + H.cidx (j, r, k) < H.nV by omega,
      ↓reduceIte, Nat.add_sub_cancel_left, nRD_tab, KD_tab, h₂, h₃, h₄]
    rw [show j.val = (j : ℕ) from rfl, slotD_tab, getD_sTab]
    rfl

theorem xValD_tab (σ : Fin H.nV → Bits) (z : Margulis.Pt (Margulis.side H.nW)) :
    xValD H.tab (sTab σ) (H.xcode z).val = ⟨H.xHonest σ z⟩ := by
  unfold xValD
  rw [NwD_tab]
  by_cases hz : (H.xcode z).val < H.nW
  · have hv : (H.eW (H.eW.symm ⟨_, hz⟩)).val = (H.xcode z).val := by simp
    simp only [hz, ↓reduceIte]
    rw [← hv, endptD_tab', cloneValD_tab]
    simp [xHonest, RCGraph.expPad, hz]
  · simp [hz, xHonest, RCGraph.expPad]

theorem powValD_tab (hH : H.Good) (σ : Fin H.nV → Bits) (z : Margulis.Pt (Margulis.side H.nW)) :
    powValD H.tab (sTab σ) (H.xcode z).val = ⟨H.powHonest σ z⟩ := by
  have h : (shortList.map fun s => xValD H.tab (sTab σ)
      (traceD H.tab (H.xcode z).val (s.val.2.toList.map FCode.mk)).1) =
      shortList.map fun s => (⟨H.powHonest σ z s.val⟩ : FCode Bits) :=
    List.map_congr_left fun s _ => by rw [traceD_tab H hH, xValD_tab]; rfl
  rw [powValD, h, powOfList_map]

theorem add_mul_lt_mul {a b c n : ℕ} (ha : a < b) (hc : c < n) : a + b * c < n * b := by
  nlinarith

/-- **A vertex of the next graph on numbers**: the table gives the honest value. -/
theorem honestVD_tab (hH : H.Good) (σ : Fin H.nV → Bits)
    (v : CGraph.CVert (Margulis.Pt (Margulis.side H.nW))
      (Margulis.Pt (Margulis.side H.nW) × Steps) roundb) :
    honestVD H.tab (sTab σ) (vertEquiv _ v).val =
      ⟨(H.X.power gapT gapΔ).honest roundCode CGraph.selfBit (H.powHonest σ) v⟩ := by
  have hpe (z : Margulis.Pt (Margulis.side H.nW)) (s : Steps) :
      pEdgeD H.tab (sTab σ) (powEdgeEquiv _ (z, s)).val =
        (pairD ⟨H.powHonest σ z⟩ ⟨H.powHonest σ ((H.X.power gapT gapΔ).tgt (z, s))⟩,
          ⟨(H.X.power gapT gapΔ).con (z, s)⟩) := by
    rw [powEdgeEquiv_val]
    have h₁ : ((stepsEquiv s).val + roundD * (H.xcode z).val) / roundD = (H.xcode z).val :=
      add_mul_div_of_lt (stepsEquiv s).isLt
    have h₂ : ((stepsEquiv s).val + roundD * (H.xcode z).val) % roundD = (stepsEquiv s).val :=
      add_mul_mod_of_lt (stepsEquiv s).isLt
    simp only [pEdgeD, h₁, h₂, stepsOf_val, powEdgeD_tab H hH, powValD_tab H hH]
  rcases v with ⟨z, k⟩ | ⟨⟨z, s⟩, f⟩ | ⟨⟨z, s⟩, τ⟩
  · rw [vertEquiv_inl]
    have hlt : k.val + blen roundb * (H.xcode z).val < sqD H.tab * blen roundb := by
      rw [sqD_tab]
      exact add_mul_lt_mul k.isLt (H.xcode z).isLt
    have h₁ : (k.val + blen roundb * (H.xcode z).val) / blen roundb = (H.xcode z).val :=
      add_mul_div_of_lt k.isLt
    have h₂ : finB (k.val + blen roundb * (H.xcode z).val) = ⟨k⟩ := by
      simp only [finB, FCode.mk.injEq]
      exact Fin.ext (add_mul_mod_of_lt k.isLt)
    simp only [honestVD, hlt, ↓reduceIte, h₁, h₂, powValD_tab H hH]
    rfl
  · rw [vertEquiv_inr_inl]
    have hr : (fnEquiv f).val + roundFn * (powEdgeEquiv _ (z, s)).val <
        sqD H.tab * roundD * roundFn := by
      rw [sqD_tab]
      exact add_mul_lt_mul (fnEquiv f).isLt (powEdgeEquiv _ (z, s)).isLt
    have h₀ : ¬ Margulis.side H.nW * Margulis.side H.nW * blen roundb +
        ((fnEquiv f).val + roundFn * (powEdgeEquiv _ (z, s)).val) <
          sqD H.tab * blen roundb := by
      rw [sqD_tab]
      omega
    have h₁ : ((fnEquiv f).val + roundFn * (powEdgeEquiv _ (z, s)).val) / roundFn =
        (powEdgeEquiv _ (z, s)).val := add_mul_div_of_lt (fnEquiv f).isLt
    have h₂ : ((fnEquiv f).val + roundFn * (powEdgeEquiv _ (z, s)).val) % roundFn =
        (fnEquiv f).val := add_mul_mod_of_lt (fnEquiv f).isLt
    have h₃ : Margulis.side H.nW * Margulis.side H.nW * blen roundb +
        ((fnEquiv f).val + roundFn * (powEdgeEquiv _ (z, s)).val) - sqD H.tab * blen roundb =
          (fnEquiv f).val + roundFn * (powEdgeEquiv _ (z, s)).val := by
      rw [sqD_tab, Nat.add_sub_cancel_left]
    simp only [honestVD, h₀, ↓reduceIte, h₃, hr, h₁, h₂, hpe]
    simp only [fnOf, FCode.ofEquiv_apply]
    rfl
  · rw [vertEquiv_inr_inr]
    have h₀ : ¬ Margulis.side H.nW * Margulis.side H.nW * blen roundb +
        (Margulis.side H.nW * Margulis.side H.nW * roundD * roundFn +
          ((testEquiv τ).val + roundT * (powEdgeEquiv _ (z, s)).val)) <
          sqD H.tab * blen roundb := by
      rw [sqD_tab]
      omega
    have h₀' : ¬ Margulis.side H.nW * Margulis.side H.nW * roundD * roundFn +
        ((testEquiv τ).val + roundT * (powEdgeEquiv _ (z, s)).val) <
          sqD H.tab * roundD * roundFn := by
      rw [sqD_tab]
      omega
    have h₁ : ((testEquiv τ).val + roundT * (powEdgeEquiv _ (z, s)).val) / roundT =
        (powEdgeEquiv _ (z, s)).val := add_mul_div_of_lt (testEquiv τ).isLt
    have h₂ : ((testEquiv τ).val + roundT * (powEdgeEquiv _ (z, s)).val) % roundT =
        (testEquiv τ).val := add_mul_mod_of_lt (testEquiv τ).isLt
    have h₃ : Margulis.side H.nW * Margulis.side H.nW * blen roundb +
        (Margulis.side H.nW * Margulis.side H.nW * roundD * roundFn +
          ((testEquiv τ).val + roundT * (powEdgeEquiv _ (z, s)).val)) - sqD H.tab * blen roundb =
          Margulis.side H.nW * Margulis.side H.nW * roundD * roundFn +
            ((testEquiv τ).val + roundT * (powEdgeEquiv _ (z, s)).val) := by
      rw [sqD_tab, Nat.add_sub_cancel_left]
    have h₄ : Margulis.side H.nW * Margulis.side H.nW * roundD * roundFn +
        ((testEquiv τ).val + roundT * (powEdgeEquiv _ (z, s)).val) -
          sqD H.tab * roundD * roundFn =
          (testEquiv τ).val + roundT * (powEdgeEquiv _ (z, s)).val := by
      rw [sqD_tab, Nat.add_sub_cancel_left]
    simp only [honestVD, h₀, ↓reduceIte, h₃, h₀', h₄, h₁, h₂, hpe, testOf_val]
    rfl

/-- **The table of the honest assignment of the next graph** is computed from the tables. -/
theorem honestNextD_tab (hH : H.Good) (σ : Fin H.nV → Bits) :
    honestNextD H.tab (sTab σ) = sTab (H.honestNext σ) := by
  refine List.ext_getElem ?_ fun i h₁ h₂ => ?_
  · simp only [honestNextD, List.length_map, List.length_range, length_sTab]
    rfl
  have hi : i < H.next.nV := by rwa [length_sTab] at h₂
  obtain ⟨v, hv⟩ := (vertEquiv H.nW).surjective ⟨i, hi⟩
  have hi' : i = (vertEquiv H.nW v).val := by rw [hv]
  subst hi'
  simp only [honestNextD, List.getElem_map, List.getElem_range]
  rw [honestVD_tab H hH]
  simp only [sTab, List.getElem_ofFn]
  exact congrArg (fun u => (⟨(H.X.power gapT gapΔ).honest roundCode CGraph.selfBit
    (H.powHonest σ) u⟩ : FCode Bits)) ((vertEquiv _).symm_apply_apply v).symm

end NGraph

/-! ### Rounds on graphs with their honest assignments -/

/-- A round on the tables of a graph and of an assignment. -/
noncomputable def hStepD (p : Tab × List (FCode Bits)) : Tab × List (FCode Bits) :=
  (Tab.nextTab p.1, Tab.honestNextD p.1 p.2)

namespace NGraph

theorem hStepD_tab {m : ℕ} {p : Assigned m} (hp : p.1.Good) :
    hStepD (p.1.tab, sTab p.2) = ((honestStep p).1.tab, sTab (honestStep p).2) := by
  simp only [hStepD, nextTab_tab p.1 hp, honestNextD_tab p.1 hp]
  rfl

/-- **The rounds on tables** compute the tables of the rounds and of the honest assignments. -/
theorem hStepD_iterate {m : ℕ} {p : Assigned m} (hp : p.1.Good) (k : ℕ) :
    hStepD^[k] (p.1.tab, sTab p.2) = ((honestStep^[k] p).1.tab, sTab (honestStep^[k] p).2) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hStepD_tab hp]
    exact ih (p := honestStep p) hp.next

end NGraph

/-! ### Polynomial time -/

section Feasible

variable {α : Type} [Coded α]

@[fun_prop] theorem feasible_finB {n : Memory × α → ℕ} (hn : Feasible n) :
    Feasible fun x => finB (n x) := by
  refine ((hn.mod (.const (blen roundb))).below (blen roundb)
    (fun x => Nat.mod_lt _ (by positivity)) finB).of_eq fun x => ?_
  simp [finB]

@[fun_prop] theorem feasible_fnOf {n : Memory × α → ℕ} (hn : Feasible n) :
    Feasible fun x => fnOf (n x) :=
  Feasible.ofEquiv _ _ hn

@[fun_prop] theorem feasible_pairD {a b : Memory × α → FCode PowVal} (ha : Feasible a)
    (hb : Feasible b) : Feasible fun x => pairD (a x) (b x) :=
  Feasible.fcode₂ ha hb fun a b => pairD ⟨a⟩ ⟨b⟩

@[fun_prop] theorem feasible_blkD {a : Memory × α → FCode PowVal}
    {k : Memory × α → FCode (Fin (blen roundb))} (ha : Feasible a) (hk : Feasible k) :
    Feasible fun x => blkD (a x) (k x) :=
  Feasible.fcode₂ ha hk fun a k => blkD ⟨a⟩ ⟨k⟩

@[fun_prop] theorem feasible_fnValD {ab : Memory × α → FCode (PowVal × PowVal)}
    {f : Memory × α → FCode (Fn (tlen roundb))} (hab : Feasible ab) (hf : Feasible f) :
    Feasible fun x => fnValD (ab x) (f x) :=
  Feasible.fcode₂ hab hf fun a b => fnValD ⟨a⟩ ⟨b⟩

@[fun_prop] theorem feasible_testValD {ab : Memory × α → FCode (PowVal × PowVal)}
    {c : Memory × α → FCode PowCon} {τ : Memory × α → FCode TestR} (hab : Feasible ab)
    (hc : Feasible c) (hτ : Feasible τ) : Feasible fun x => testValD (ab x) (c x) (τ x) :=
  Feasible.fcode₃ hab hc hτ fun a b c => testValD ⟨a⟩ ⟨b⟩ ⟨c⟩

theorem feasible_powOfList {L : Memory × α → List (FCode Bits)} (hL : Feasible L) (B : ℕ)
    (hB : ∀ x, (L x).length ≤ B) : Feasible fun x => powOfList (L x) :=
  hL.bounded powOfList (B * (2 * Fintype.card Bits + 2) + 1) fun x =>
    (size_list_le fun a _ => FCode.size_le a).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hB x)) 1)

namespace Tab

variable {T : Memory × α → Tab} {S : Memory × α → List (FCode Bits)}

@[fun_prop] theorem feasible_cloneValD (hT : Feasible T) (hS : Feasible S)
    {c : Memory × α → ℕ} (hc : Feasible c) : Feasible fun x => cloneValD (T x) (S x) (c x) := by
  unfold cloneValD
  exact Feasible.ite (Feasible.decide_lt hc (feasible_nVD hT)) (by fun_prop) (by fun_prop)

@[fun_prop] theorem feasible_xValD (hT : Feasible T) (hS : Feasible S) {z : Memory × α → ℕ}
    (hz : Feasible z) : Feasible fun x => xValD (T x) (S x) (z x) := by
  unfold xValD
  exact Feasible.ite (Feasible.decide_lt hz (feasible_NwD hT))
    (feasible_cloneValD hT hS (feasible_endptD hT hz)) (.const _)

@[fun_prop] theorem feasible_powValD (hT : Feasible T) (hS : Feasible S) {z : Memory × α → ℕ}
    (hz : Feasible z) : Feasible fun x => powValD (T x) (S x) (z x) := by
  have hw : Feasible fun y : Memory × (α × FCode (Short XLabel (gapT + gapΔ))) =>
      (y.2.2.val.2.toList.map FCode.mk : List (FCode XLabel)) :=
    Feasible.fcode (u := fun y : Memory × (α × FCode (Short XLabel (gapT + gapΔ))) => y.2.2)
      (by fun_prop) fun s => s.2.toList.map FCode.mk
  have ht := feasible_traceD hT.under hz.under hw
  have hf : Feasible fun y : Memory × (α × FCode (Short XLabel (gapT + gapΔ))) =>
      xValD (T (y.1, y.2.1)) (S (y.1, y.2.1)) (traceD (T (y.1, y.2.1)) (z (y.1, y.2.1))
        (y.2.2.val.2.toList.map FCode.mk)).1 :=
    feasible_xValD hT.under hS.under ht.fst
  exact feasible_powOfList (Feasible.map hf (.const shortList)) shortList.length
    fun x => (List.length_map _).le

@[fun_prop] theorem feasible_pEdgeD (hT : Feasible T) (hS : Feasible S) {ei : Memory × α → ℕ}
    (hei : Feasible ei) : Feasible fun x => pEdgeD (T x) (S x) (ei x) := by
  unfold pEdgeD
  fun_prop

@[fun_prop] theorem feasible_honestVD (hT : Feasible T) (hS : Feasible S) {i : Memory × α → ℕ}
    (hi : Feasible i) : Feasible fun x => honestVD (T x) (S x) (i x) := by
  unfold honestVD
  exact Feasible.ite (Feasible.decide_lt hi (by fun_prop))
    (by fun_prop) (Feasible.ite (Feasible.decide_lt (by fun_prop) (by fun_prop))
      (by fun_prop) (by fun_prop))

@[fun_prop] theorem feasible_honestNextD (hT : Feasible T) (hS : Feasible S) :
    Feasible fun x => honestNextD (T x) (S x) := by
  unfold honestNextD
  have hn : Feasible fun x => nVNext (T x) := by unfold nVNext; fun_prop
  exact Feasible.map (f := fun x i => honestVD (T x) (S x) i)
    (feasible_honestVD hT.under hS.under (by fun_prop)) (Feasible.range hn)

end Tab

@[fun_prop] theorem feasible_hStepD {p : Memory × α → Tab × List (FCode Bits)}
    (hp : Feasible p) : Feasible fun x => hStepD (p x) := by
  unfold hStepD
  exact (Tab.feasible_nextTab hp.fst).pair (Tab.feasible_honestNextD hp.fst hp.snd)

end Feasible

end TrulyConcurrentDebate.PCPP
