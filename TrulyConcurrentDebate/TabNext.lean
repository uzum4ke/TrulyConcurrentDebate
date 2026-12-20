module

public import TrulyConcurrentDebate.TabPower

/-!
# Tables of graphs: composition and a whole round

The last step of a round composes the powered graph with the assignment tester. An edge of the
composed graph is an edge of the powered graph, a test and one of six queries. Its first end is the
test, its far end is the vertex of the query, and its constraint depends only on the test and the
query. The query is a constant-size function of the constraint of the powered edge and of the test.
`nextTab` computes the table of the next graph from the table of a graph, and `nextTab_tab` says
that it is the table of `NGraph.next`.
-/

@[expose] public section

namespace TrulyConcurrentDebate.PCPP

open Finset Machine Expander LongCode

/- The values of the powered graphs need large instances. -/
set_option synthInstance.maxSize 4096

/-- The tests of the tester of the rounds. -/
abbrev TestR := Test (tlen roundb)

/-- The label of a value of the powered graph: the first bit of its opinion about its vertex. -/
def selfBitD (a : PowVal) : Bool := a (.of []) 0

/-- The predicate of an edge of the composed graph, from the constraint of the powered edge. -/
noncomputable def edgePredD (c : PowCon) : LongCode.Pt (tlen roundb) → Bool :=
  pred roundCode selfBitD selfBitD c

/-- A query of the tester: whether it reads the input of the tester, its position in the input,
and the number of its entry of the table. -/
noncomputable def qData (pc : FCode PowCon) (τ : FCode TestR) (j : FCode (Fin 6)) :
    Bool × ℕ × ℕ :=
  (queries (edgePredD pc.val) τ.val j.val).elim (fun k => (true, k.val, 0))
    fun f => (false, 0, (fnEquiv f).val)

theorem roundT_pos : 0 < roundT := lt_of_lt_of_le (Nat.two_pow_pos _) NGraph.two_pow_le_roundT

/-- The steps with a given number. -/
noncomputable def stepsOf (n : ℕ) : FCode Steps := FCode.ofEquiv stepsEquiv NGraph.roundD_pos n

/-- The test with a given number. -/
noncomputable def testOf (n : ℕ) : FCode TestR := FCode.ofEquiv testEquiv roundT_pos n

/-- A query of six as a value. -/
def fin6 (n : ℕ) : FCode (Fin 6) := ⟨⟨n % 6, Nat.mod_lt _ (by norm_num)⟩⟩

/-- The constraint of an edge of the composed graph. -/
def conNextD (τ : FCode TestR) (j : FCode (Fin 6)) : FCode Con :=
  ⟨fun α γ => accept τ.val.1 α && (α j.val == γ 0)⟩

namespace Tab

variable (T : Tab)

/-- The number of vertices of the expanderized graph. -/
def sqD : ℕ := sD T * sD T

/-- The far end of edge `i` of the next graph. -/
noncomputable def nextTgtD (i : ℕ) : ℕ :=
  bif (qData (powEdgeD T (i / 6 / roundT / roundD) (stepsOf (i / 6 / roundT % roundD))).2
      (testOf (i / 6 % roundT)) (fin6 i)).1 then
    (if (qData (powEdgeD T (i / 6 / roundT / roundD) (stepsOf (i / 6 / roundT % roundD))).2
        (testOf (i / 6 % roundT)) (fin6 i)).2.1 < blen roundb then
      (qData (powEdgeD T (i / 6 / roundT / roundD) (stepsOf (i / 6 / roundT % roundD))).2
        (testOf (i / 6 % roundT)) (fin6 i)).2.1 + blen roundb * (i / 6 / roundT / roundD)
    else
      ((qData (powEdgeD T (i / 6 / roundT / roundD) (stepsOf (i / 6 / roundT % roundD))).2
        (testOf (i / 6 % roundT)) (fin6 i)).2.1 - blen roundb) +
        blen roundb * (powEdgeD T (i / 6 / roundT / roundD)
          (stepsOf (i / 6 / roundT % roundD))).1)
  else sqD T * blen roundb +
    ((qData (powEdgeD T (i / 6 / roundT / roundD) (stepsOf (i / 6 / roundT % roundD))).2
      (testOf (i / 6 % roundT)) (fin6 i)).2.2 + roundFn * (i / 6 / roundT))

/-- **Edge `i` of the next graph**: its two ends and its constraint. -/
noncomputable def nextEdgeD (i : ℕ) : ℕ × ℕ × FCode Con :=
  (sqD T * blen roundb + (sqD T * roundD * roundFn + i / 6), nextTgtD T i,
    conNextD (testOf (i / 6 % roundT)) (fin6 i))

/-- The vertex of copy `r` of bit `j` of the next graph. -/
noncomputable def nextSlotD (j r : ℕ) : ℕ :=
  (2 ^ roundb + r % 2 ^ roundb) + blen roundb * (2 * (nED T + (r / 2 ^ roundb % KD T +
    KD T * (r / 2 ^ roundb / KD T) + nRD T * KD T * j)))

/-- The number of vertices of the next graph. -/
noncomputable def nVNext : ℕ :=
  sqD T * blen roundb + (sqD T * roundD * roundFn + sqD T * roundD * roundT)

/-- The number of edges of the next graph. -/
noncomputable def nENext : ℕ := sqD T * roundD * roundT * 6

/-- The number of copies of each input bit in the next graph. -/
noncomputable def nRNext : ℕ := nRD T * KD T * 2 ^ roundb

/-- **The table of the next graph.** -/
noncomputable def nextTab : Tab :=
  ((mD T, nVNext T, nENext T, nRNext T), ((List.range (nENext T)).map (nextEdgeD T),
    (List.range (mD T * nRNext T)).map fun c => nextSlotD T (c / nRNext T) (c % nRNext T)))

end Tab

/-! ### Polynomial time -/

section Feasible

variable {α : Type} [Coded α]

@[fun_prop] theorem feasible_stepsOf {n : Memory × α → ℕ} (hn : Feasible n) :
    Feasible fun x => stepsOf (n x) :=
  Feasible.ofEquiv _ _ hn

@[fun_prop] theorem feasible_testOf {n : Memory × α → ℕ} (hn : Feasible n) :
    Feasible fun x => testOf (n x) :=
  Feasible.ofEquiv _ _ hn

@[fun_prop] theorem feasible_fin6 {n : Memory × α → ℕ} (hn : Feasible n) :
    Feasible fun x => fin6 (n x) := by
  refine ((hn.mod (.const 6)).below 6 (fun x => Nat.mod_lt _ (by norm_num)) fin6).of_eq
    fun x => ?_
  simp [fin6]

@[fun_prop] theorem feasible_qData {pc : Memory × α → FCode PowCon}
    {τ : Memory × α → FCode TestR} {j : Memory × α → FCode (Fin 6)} (hpc : Feasible pc)
    (hτ : Feasible τ) (hj : Feasible j) : Feasible fun x => qData (pc x) (τ x) (j x) :=
  Feasible.fcode₃ hpc hτ hj fun a b c => qData ⟨a⟩ ⟨b⟩ ⟨c⟩

@[fun_prop] theorem feasible_conNextD {τ : Memory × α → FCode TestR}
    {j : Memory × α → FCode (Fin 6)} (hτ : Feasible τ) (hj : Feasible j) :
    Feasible fun x => conNextD (τ x) (j x) :=
  Feasible.fcode₂ hτ hj fun a b => conNextD ⟨a⟩ ⟨b⟩

namespace Tab

variable {T : Memory × α → Tab}

@[fun_prop] theorem feasible_sqD (hT : Feasible T) : Feasible fun x => sqD (T x) := by
  unfold sqD; fun_prop

@[fun_prop] theorem feasible_nextTgtD (hT : Feasible T) {i : Memory × α → ℕ} (hi : Feasible i) :
    Feasible fun x => nextTgtD (T x) (i x) := by
  unfold nextTgtD; fun_prop

@[fun_prop] theorem feasible_nextEdgeD (hT : Feasible T) {i : Memory × α → ℕ}
    (hi : Feasible i) : Feasible fun x => nextEdgeD (T x) (i x) := by
  unfold nextEdgeD; fun_prop

@[fun_prop] theorem feasible_nextSlotD (hT : Feasible T) {j r : Memory × α → ℕ}
    (hj : Feasible j) (hr : Feasible r) : Feasible fun x => nextSlotD (T x) (j x) (r x) := by
  unfold nextSlotD; fun_prop

@[fun_prop] theorem feasible_nextTab (hT : Feasible T) : Feasible fun x => nextTab (T x) := by
  unfold nextTab nVNext nENext nRNext
  have hT' : Feasible fun y : Memory × (α × ℕ) => T (y.1, y.2.1) := hT.under
  have hK : Feasible fun y : Memory × (α × ℕ) =>
      nRD (T (y.1, y.2.1)) * KD (T (y.1, y.2.1)) * 2 ^ roundb :=
    ((feasible_nRD hT').mul (feasible_KD hT')).mul (.const _)
  have h₁ := Feasible.map (f := fun x i => nextEdgeD (T x) i)
    (feasible_nextEdgeD hT.under (by fun_prop)) (l := fun x => List.range (sqD (T x) * roundD *
      roundT * 6)) (by fun_prop)
  have h₂ := Feasible.map (f := fun x c => nextSlotD (T x) (c / (nRD (T x) * KD (T x) *
      2 ^ roundb)) (c % (nRD (T x) * KD (T x) * 2 ^ roundb)))
    (feasible_nextSlotD hT' (Feasible.div (by fun_prop) hK) (Feasible.mod (by fun_prop) hK))
    (l := fun x => List.range (mD (T x) * (nRD (T x) * KD (T x) * 2 ^ roundb))) (by fun_prop)
  fun_prop

end Tab

end Feasible

/-! ### The numberings of a round on numbers -/

theorem powEdgeEquiv_val (n : ℕ) (e : Margulis.Pt (Margulis.side n) × Steps) :
    (powEdgeEquiv n e).val = (stepsEquiv e.2).val + roundD * (Margulis.code n e.1).val := by
  simp [powEdgeEquiv]

theorem edgeEquiv_val (n : ℕ)
    (d : ((Margulis.Pt (Margulis.side n) × Steps) × Test (tlen roundb)) × Fin 6) :
    (edgeEquiv n d).val =
      d.2.val + 6 * ((testEquiv d.1.2).val + roundT * (powEdgeEquiv n d.1.1).val) := by
  simp [edgeEquiv]

theorem vertEquiv_inl (n : ℕ) (v : Margulis.Pt (Margulis.side n)) (k : Fin (blen roundb)) :
    (vertEquiv n (.inl (v, k))).val = k.val + blen roundb * (Margulis.code n v).val := by
  simp [vertEquiv]

theorem vertEquiv_inr_inl (n : ℕ) (e : Margulis.Pt (Margulis.side n) × Steps)
    (f : Fn (tlen roundb)) :
    (vertEquiv n (.inr (.inl (e, f)))).val = Margulis.side n * Margulis.side n * blen roundb +
      ((fnEquiv f).val + roundFn * (powEdgeEquiv n e).val) := by
  simp [vertEquiv]

theorem vertEquiv_inr_inr (n : ℕ) (e : Margulis.Pt (Margulis.side n) × Steps) (τ : TestR) :
    (vertEquiv n (.inr (.inr (e, τ)))).val = Margulis.side n * Margulis.side n * blen roundb +
      (Margulis.side n * Margulis.side n * roundD * roundFn +
        ((testEquiv τ).val + roundT * (powEdgeEquiv n e).val)) := by
  simp [vertEquiv]

theorem copyEquiv_val (nR K : ℕ) (c : (Fin nR × Fin K) × Fin (2 ^ roundb)) :
    (copyEquiv nR K c).val = c.2.val + 2 ^ roundb * (c.1.2.val + K * c.1.1.val) := by
  simp [copyEquiv]

theorem stepsOf_val (x : Steps) : stepsOf (stepsEquiv x).val = ⟨x⟩ :=
  FCode.ofEquiv_apply _ _ x

theorem testOf_val (x : TestR) : testOf (testEquiv x).val = ⟨x⟩ :=
  FCode.ofEquiv_apply _ _ x

theorem fin6_val (j : Fin 6) : fin6 j.val = ⟨j⟩ := by
  simp [fin6, Nat.mod_eq_of_lt j.isLt]

namespace NGraph

variable {m : ℕ} (H : NGraph m)

open Tab

/-- The composed graph of a round, before its numbering. -/
noncomputable abbrev C := (H.X.power gapT gapΔ).compose roundCode CGraph.selfBit

theorem next_graph :
    H.next.graph = H.C.relabel (vertEquiv _) (edgeEquiv _) (copyEquiv _ _) := rfl

theorem sqD_tab : sqD H.tab = Margulis.side H.nW * Margulis.side H.nW := rfl

theorem qvert_val (e : Margulis.Pt (Margulis.side H.nW) × Steps) (q : Query (tlen roundb)) :
    (vertEquiv _ ((H.X.power gapT gapΔ).qvert e q)).val =
      q.elim (fun k => if k.val < blen roundb then k.val + blen roundb * (H.xcode e.1).val
          else (k.val - blen roundb) + blen roundb *
            (H.xcode ((H.X.power gapT gapΔ).tgt e)).val)
        fun f => Margulis.side H.nW * Margulis.side H.nW * blen roundb +
          ((fnEquiv f).val + roundFn * (powEdgeEquiv _ e).val) := by
  rcases q with k | f
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp only [CGraph.qvert, Fin.addCases_left, vertEquiv_inl, Sum.elim_inl, Fin.val_castAdd,
        k.isLt, ↓reduceIte]
      rfl
    · simp only [CGraph.qvert, Fin.addCases_right, vertEquiv_inl, Sum.elim_inl, Fin.val_natAdd,
        show ¬ blen roundb + k.val < blen roundb by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  · simp only [CGraph.qvert, vertEquiv_inr_inl, Sum.elim_inr]

theorem qData_elim (q : Query (tlen roundb)) (zc w S ei : ℕ) :
    (bif (q.elim (fun k => (true, k.val, 0)) fun f => (false, 0, (fnEquiv f).val)).1 then
      (if (q.elim (fun k => (true, k.val, 0)) fun f => (false, 0, (fnEquiv f).val)).2.1 <
          blen roundb then
        (q.elim (fun k => (true, k.val, 0)) fun f => (false, 0, (fnEquiv f).val)).2.1 +
          blen roundb * zc
      else (q.elim (fun k => (true, k.val, 0)) fun f => (false, 0, (fnEquiv f).val)).2.1 -
          blen roundb + blen roundb * w)
    else S + ((q.elim (fun k => (true, k.val, 0)) fun f => (false, 0, (fnEquiv f).val)).2.2 +
      roundFn * ei)) =
      q.elim (fun k => if k.val < blen roundb then k.val + blen roundb * zc
          else k.val - blen roundb + blen roundb * w)
        fun f => S + ((fnEquiv f).val + roundFn * ei) := by
  rcases q with k | f <;> rfl

/-- **An edge of the next graph on numbers** agrees with the composed graph. -/
theorem nextEdgeD_tab (hH : H.Good)
    (d : ((Margulis.Pt (Margulis.side H.nW) × Steps) × TestR) × Fin 6) :
    nextEdgeD H.tab (edgeEquiv _ d).val =
      ((vertEquiv _ (H.C.src d)).val, (vertEquiv _ (H.C.tgt d)).val, ⟨H.C.con d⟩) := by
  obtain ⟨⟨⟨z, stp⟩, τ⟩, j⟩ := d
  have hi := edgeEquiv_val H.nW (((z, stp), τ), j)
  rw [powEdgeEquiv_val] at hi
  have ha : (stepsEquiv stp).val < roundD := (stepsEquiv stp).isLt
  have ht : (testEquiv τ).val < roundT := (testEquiv τ).isLt
  have hj := j.isLt
  rw [hi]
  generalize ha' : (stepsEquiv stp).val = a at ha ⊢
  generalize ht' : (testEquiv τ).val = t at ht ⊢
  have hs : stepsOf a = ⟨stp⟩ := by rw [← ha']; exact stepsOf_val stp
  have hτ : testOf t = ⟨τ⟩ := by rw [← ht']; exact testOf_val τ
  have h1 : (j.val + 6 * (t + roundT * (a + roundD * (Margulis.code H.nW z).val))) / 6 =
      t + roundT * (a + roundD * (Margulis.code H.nW z).val) := add_mul_div_of_lt hj
  have h2 : (j.val + 6 * (t + roundT * (a + roundD * (Margulis.code H.nW z).val))) % 6 =
      j.val := add_mul_mod_of_lt hj
  have h3 : (t + roundT * (a + roundD * (Margulis.code H.nW z).val)) / roundT =
      a + roundD * (Margulis.code H.nW z).val := add_mul_div_of_lt ht
  have h4 : (t + roundT * (a + roundD * (Margulis.code H.nW z).val)) % roundT = t :=
    add_mul_mod_of_lt ht
  have h5 : (a + roundD * (Margulis.code H.nW z).val) / roundD = (Margulis.code H.nW z).val :=
    add_mul_div_of_lt ha
  have h6 : (a + roundD * (Margulis.code H.nW z).val) % roundD = a := add_mul_mod_of_lt ha
  have h7 : fin6 (j.val + 6 * (t + roundT * (a + roundD * (Margulis.code H.nW z).val))) =
      ⟨j⟩ := by
    simp only [fin6, FCode.mk.injEq]
    exact Fin.ext h2
  have hp := powEdgeD_tab H hH z stp
  have hq : (H.X.power gapT gapΔ).edgePred roundCode CGraph.selfBit (z, stp) =
      edgePredD ((H.X.power gapT gapΔ).con (z, stp)) := rfl
  unfold nextEdgeD nextTgtD
  simp only [h1, h3, h4, h5, h6, h7, hs, hτ]
  rw [show (Margulis.code H.nW z).val = (H.xcode z).val from rfl, hp]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp only [CGraph.compose, vertEquiv_inr_inr, powEdgeEquiv_val, sqD_tab, ha', ht']
  · simp only [CGraph.compose, qvert_val, hq, qData, powEdgeEquiv_val, ha', sqD_tab]
    exact qData_elim _ _ _ _ _

theorem nextSlotD_tab (jj : Fin m) (c : (Fin H.nR × Fin H.clones) × Fin (2 ^ roundb)) :
    nextSlotD H.tab jj (copyEquiv _ _ c).val = (vertEquiv _ (H.C.slot (jj, c))).val := by
  obtain ⟨⟨r, k⟩, t⟩ := c
  rw [copyEquiv_val]
  have hk : k.val + H.clones * r.val < H.nR * H.clones := (finProdFinEquiv (r, k)).isLt
  have h1 : (t.val + 2 ^ roundb * (k.val + H.clones * r.val)) % 2 ^ roundb = t.val :=
    add_mul_mod_of_lt t.isLt
  have h2 : (t.val + 2 ^ roundb * (k.val + H.clones * r.val)) / 2 ^ roundb =
      k.val + H.clones * r.val := add_mul_div_of_lt t.isLt
  have h3 : (k.val + H.clones * r.val) % H.clones = k.val := add_mul_mod_of_lt k.isLt
  have h4 : (k.val + H.clones * r.val) / H.clones = r.val := add_mul_div_of_lt k.isLt
  have hs : (Margulis.code H.nW ((H.X.power gapT gapΔ).slot (jj, (r, k)))).val =
      2 * (H.nE + H.cidx (jj, r, k)) := by
    have := val_eW H (.inr (jj, r, k)) false
    simp only [Bool.toNat_false, zero_add, Sum.elim_inr] at this
    rw [← this]
    simp [X, CGraph.expand, RCGraph.addVoid, RCGraph.pad, RCGraph.expPad, CGraph.prep,
      CGraph.reduce, CGraph.cloneEnd, RCGraph.power]
  simp only [nextSlotD, h1, h2, h3, h4, nED_tab, KD_tab, nRD_tab, CGraph.compose, vertEquiv_inl,
    Fin.val_natAdd, hs]
  simp only [cidx]

theorem nextEdgeD_next (hH : H.Good) (e : Fin H.next.nE) :
    nextEdgeD H.tab e.val =
      ((H.next.graph.src e).val, (H.next.graph.tgt e).val, ⟨H.next.graph.con e⟩) := by
  obtain ⟨d, rfl⟩ := (edgeEquiv H.nW).surjective e
  rw [nextEdgeD_tab H hH d, next_graph]
  simp [CGraph.relabel]

theorem nextSlotD_next (jj : Fin m) (r : Fin H.next.nR) :
    nextSlotD H.tab jj r.val = (H.next.graph.slot (jj, r)).val := by
  obtain ⟨c, rfl⟩ := (copyEquiv H.nR H.clones).surjective r
  rw [nextSlotD_tab H jj c, next_graph]
  simp [CGraph.relabel]

/-- **The table of the next graph** is computed from the table of a graph. -/
theorem nextTab_tab (hH : H.Good) : nextTab H.tab = H.next.tab := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · refine List.ext_getElem (by simp [nextTab, tab, nENext]; rfl) fun i h₁ h₂ => ?_
    have hi : i < H.next.nE := by simpa [tab] using h₂
    simp only [nextTab, tab, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact nextEdgeD_next H hH ⟨i, hi⟩
  · refine List.ext_getElem (by simp [nextTab, tab, nRNext]; rfl) fun c h₁ h₂ => ?_
    have hc : c < m * H.next.nR := by simpa [tab] using h₂
    simp only [nextTab, tab, List.getElem_map, List.getElem_range, List.getElem_ofFn,
      finProdFinEquiv_symm_apply]
    have hr : 0 < H.next.nR := Nat.pos_of_ne_zero fun h => by simp [h] at hc
    exact nextSlotD_next H ⟨c / H.next.nR, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
      ⟨c % H.next.nR, Nat.mod_lt _ hr⟩

end NGraph

end TrulyConcurrentDebate.PCPP
