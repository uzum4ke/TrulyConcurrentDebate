module

public import TrulyConcurrentDebate.FinalQuery

/-!
# The proof of proximity behind Proposition 5.3

Proposition 5.3 needs, for a relation decided in polynomial time, a verifier with logarithmic
randomness and constantly many queries, a canonical proof computed in polynomial time, completeness
on every tape, and soundness for words far from every witness. This file proves it by the route of
`ROADMAP.md`.

For an explicit input `x` the machine that decides `R x` becomes a circuit (`CookLevin.lean`), the
circuit its first constraint graph (`InitialGraph.lean`), and `k = log |E(G0)|` rounds of gap
amplification give the amplified graph. The canonical proof is the honest assignment of the
amplified graph, six bits a vertex. The verifier runs one test of the final test (`FinalTest.lean`),
named by the tape modulo the number of tests (`FinalQuery.lean`). Everything is computed from the
tables of the graphs, so the verifier and the canonical proof run in polynomial time.

The statement is the form of the cited theorem that the proof of Proposition 5.3 uses: soundness is
for words at distance at least `μ` from every witness, whatever the proof.
-/

@[expose] public section

namespace TrulyConcurrentDebate.PCPP

open Machine NGraph Tab

/-! ### The tables of an explicit input -/

/-- The data of the reduction: the length of the witnesses, and a machine for the relation with its
exponent of time. -/
structure Setup (X : Type) [Coded X] where
  /-- The length of the witnesses. -/
  n : X → ℕ
  /-- The machine that decides the relation. -/
  prog : Machine.Program
  /-- The exponent of its running time. -/
  k : ℕ

namespace Setup

variable {X : Type} [Coded X] (S : Setup X)

/-- The input of the machine: the code of `x`, and the places of the bits of the witness. -/
def pat (x : X) : List (Bool ⊕ ℕ) := CookLevin.patOf (enc x) (S.n x)

/-- The running time of the machine. -/
def time (x : X) : ℕ := (2 * size x + 4 * S.n x + 4) ^ S.k

/-- The number of nodes of the circuit. -/
noncomputable def sz (x : X) : ℕ := CookLevin.size S.prog (S.pat x) (S.time x)

/-- The nodes of the circuit. -/
noncomputable def ent (x : X) : ℕ → Entry := CookLevin.entry S.prog (S.pat x) (S.time x)

/-- The circuit of `R x`. -/
noncomputable def circ (x : X) : Circuit (S.n x) :=
  CookLevin.circuit S.prog (S.pat x) (S.time x) (S.n x)

/-- The table of the first graph. -/
noncomputable def tab0 (x : X) : Tab := Tab0.initTab (S.n x) (S.sz x) (S.ent x) (S.sz x - 1)

/-- The number of rounds, `log |E(G0)|`. -/
noncomputable def rds (x : X) : ℕ := Nat.clog 2 (S.sz x * 2 + (S.n x + 1))

/-- The table of the amplified graph. -/
noncomputable def finalTab (x : X) : Tab := nextTab^[S.rds x] (S.tab0 x)

/-- The first graph with the honest assignment of `y`. -/
noncomputable def start (x : X) (y : List Bool) : Assigned (S.n x) :=
  ⟨initial (S.circ x), Initial.honest (inWord (S.n x) y) ∘ finSumFinEquiv.symm⟩

/-- The tables of the amplified graph and of its honest assignment. -/
noncomputable def honest (z : X × List Bool) : Tab × List (FCode Bits) :=
  hStepD^[S.rds z.1] (S.tab0 z.1, Tab0.honest0D (S.n z.1) (S.sz z.1) (S.ent z.1) z.2)

/-- **The canonical proof**: the honest assignment of the amplified graph, six bits a vertex. -/
noncomputable def canonical (z : X × List Bool) : List Bool :=
  (S.honest z).2.flatMap fun a => List.ofFn a.val

/-- **The verifier.** On tape `ρ` it asks the fourteen positions of test `ρ mod N` whatever the
answers, then accepts if the test passes. -/
noncomputable def ver (z : X × (List Bool × List Bool)) : ℕ ⊕ Bool :=
  if z.2.2.length < 14 then
    .inl (queryD (S.finalTab z.1) (residue (nTestD (S.finalTab z.1)) z.2.1) z.2.2.length)
  else .inr (acceptD (S.finalTab z.1) (residue (nTestD (S.finalTab z.1)) z.2.1) z.2.2)

/-- The length of the proof. -/
noncomputable def last (x : X) : ℕ := 6 * (amplified (S.circ x)).nV

/-- A bound on the numbers of vertices, edges and copies of the amplified graph. -/
noncomputable def bound (x : X) : ℕ :=
  (2 * (S.sz x * 2 + (S.n x + 1))) ^ roundG * (S.sz x + S.n x + (S.sz x * 2 + (S.n x + 1)) + 1 + 1)

/-! ### The tables are those of the graphs -/

theorem sz_pos (x : X) : 0 < S.sz x := CookLevin.size_pos _ _ _

theorem tab0_eq (x : X) : S.tab0 x = (initial (S.circ x)).tab :=
  Tab0.initTab_eq (out := ⟨S.sz x - 1, by have := S.sz_pos x; omega⟩)

theorem nextTab_iterate {m : ℕ} {H : NGraph m} (hH : H.Good) (i : ℕ) :
    nextTab^[i] H.tab = (next^[i] H).tab := by
  induction i generalizing H with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, nextTab_tab H hH]
    exact ih hH.next

theorem finalTab_eq (x : X) : S.finalTab x = (amplified (S.circ x)).tab := by
  rw [finalTab, tab0_eq, nextTab_iterate (good_initial _)]
  rfl

theorem fst_hStepD_iterate (i : ℕ) (q : Tab × List (FCode Bits)) :
    (hStepD^[i] q).1 = nextTab^[i] q.1 := by
  induction i generalizing q with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl

theorem start_eq (x : X) (y : List Bool) :
    (S.tab0 x, Tab0.honest0D (S.n x) (S.sz x) (S.ent x) y) =
      ((S.start x y).1.tab, sTab (S.start x y).2) :=
  Prod.ext (S.tab0_eq x) (Tab0.honest0D_eq (out := ⟨S.sz x - 1, by have := S.sz_pos x; omega⟩) y)

theorem honest_eq (x : X) (y : List Bool) :
    S.honest (x, y) = ((honestStep^[S.rds x] (S.start x y)).1.tab,
      sTab (honestStep^[S.rds x] (S.start x y)).2) := by
  change hStepD^[S.rds x] (S.tab0 x, Tab0.honest0D (S.n x) (S.sz x) (S.ent x) y) = _
  rw [start_eq]
  exact hStepD_iterate (good_initial _) _

theorem honestStep_iterate_eq (x : X) (y : List Bool) (i : ℕ) :
    (honestStep^[i] (S.start x y)).1 = next^[i] (initial (S.circ x)) :=
  honestStep_iterate_fst _ _

/-! ### The canonical proof as a word -/

theorem flatMap_sTab {N : ℕ} (σ : Fin N → Bits) :
    (sTab σ).flatMap (fun a => List.ofFn a.val) =
      List.ofFn fun i : Fin (6 * N) => σ ⟨i / 6, by have := i.isLt; omega⟩ ⟨i % 6, by omega⟩ := by
  rw [List.ofFn_mul']
  simp only [sTab, List.flatMap, List.map_ofFn]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun v => ?_))
  refine congrArg List.ofFn (funext fun j => ?_)
  have key : ∀ (i : ℕ) (hi : i = 6 * v.val + j.val) (h₁ : i / 6 < N) (h₂ : i % 6 < 6),
      σ ⟨i / 6, h₁⟩ ⟨i % 6, h₂⟩ = σ v j := by
    rintro _ rfl _ _
    exact congrArg₂ σ (Fin.ext (show (6 * v.val + j.val) / 6 = v.val by omega))
      (Fin.ext (show (6 * v.val + j.val) % 6 = j.val by omega))
  exact (key _ rfl _ _).symm

theorem length_flatMap_sTab {N : ℕ} (σ : Fin N → Bits) :
    ((sTab σ).flatMap fun a => List.ofFn a.val).length = 6 * N := by
  rw [flatMap_sTab, List.length_ofFn]

theorem getD_flatMap_sTab {N : ℕ} (σ : Fin N → Bits) (v : Fin N) (k : Fin 6) :
    ((sTab σ).flatMap fun a => List.ofFn a.val).getD (6 * v + k) false = σ v k := by
  have h : 6 * v.val + k.val < 6 * N := by omega
  rw [flatMap_sTab, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact h),
    List.getElem_ofFn]
  have key : ∀ (i : ℕ) (hi : i = 6 * v.val + k.val) (h₁ : i / 6 < N) (h₂ : i % 6 < 6),
      σ ⟨i / 6, h₁⟩ ⟨i % 6, h₂⟩ = σ v k := by
    rintro _ rfl _ _
    exact congrArg₂ σ (Fin.ext (show (6 * v.val + k.val) / 6 = v.val by omega))
      (Fin.ext (show (6 * v.val + k.val) % 6 = k.val by omega))
  exact key _ rfl _ _

/-! ### The verdict -/

/-- The verdict of the verifier, when the table of the amplified graph is that of `H`. -/
theorem verdict_ver {x : X} {H : NGraph (S.n x)} (hT : S.finalTab x = H.tab) (ρ : List Bool)
    (f : ℕ → Bool) :
    verdict (fun a => S.ver (x, (ρ, a))) f 14 [] =
      acceptD H.tab (value ρ % (H.nE * (S.n x * H.nR + 1)))
        ((List.range 14).map fun k => f (queryD H.tab (value ρ % (H.nE * (S.n x * H.nR + 1))) k)) :=
  (verdict_fixed (queryD (S.finalTab x) (residue (nTestD (S.finalTab x)) ρ))
    (acceptD (S.finalTab x) (residue (nTestD (S.finalTab x)) ρ)) 14 f).trans
    (by rw [hT, nTestD_tab, residue_eq])

theorem acceptD_symm {m : ℕ} (H : NGraph m) (hH : H.Good) (σ : Fin H.nV → Bits) (y : Fin m → Bool)
    {f : ℕ → Bool} (hy : ∀ j : Fin m, f j = y j)
    (hσ : ∀ (v : Fin H.nV) (k : Fin 6), f (m + 6 * v + k) = σ v k) {t : ℕ}
    (ht : t < H.nE * (m * H.nR + 1)) :
    acceptD H.tab t ((List.range 14).map fun k => f (queryD H.tab t k)) =
      !H.graph.finalReject σ y ((finalEquiv H.nE m H.nR).symm ⟨t, ht⟩) := by
  have h := acceptD_tab H hH σ y hy hσ ((finalEquiv H.nE m H.nR).symm ⟨t, ht⟩).1
    ((finalEquiv H.nE m H.nR).symm ⟨t, ht⟩).2
  simp only [Prod.mk.eta, Equiv.apply_symm_apply] at h
  exact h

/-! ### Completeness, soundness and the range of the queries -/

variable {R : X → List Bool → Bool}

theorem honest_initial {m : ℕ} (C : Circuit m) {w : Fin m → Bool} (hw : C.eval w = true) :
    (initial C).graph.unsat (Initial.honest w ∘ finSumFinEquiv.symm) = 0 ∧
      (initial C).graph.dist (Initial.honest w ∘ finSumFinEquiv.symm) w = 0 := by
  have hc : (Initial.honest (C := C) w ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv =
      Initial.honest w := by
    funext v
    simp
  exact ⟨(CGraph.unsat_relabel _ _ _ _ _).trans ((congrArg (Initial.graph C).unsat hc).trans
      (prob_eq_zero fun e => by simp [Initial.holds_honest w hw e])),
    (CGraph.dist_relabel _ _ _ _ _ _).trans
      ((congrArg (fun σ => (Initial.graph C).dist σ w) hc).trans
        (prob_eq_zero fun j => by simp [Initial.graph, Initial.honest]))⟩

/-- **Completeness**: the canonical proof of a witness passes on every tape. -/
theorem complete (hC : ∀ x (w : Word (S.n x)), (S.circ x).eval w = R x w.list)
    (hlen : ∀ x y, R x y = true → y.length = S.n x) {x : X} {y : List Bool} (hy : R x y = true)
    (ρ : List Bool) :
    verdict (fun a => S.ver (x, (ρ, a))) (fun i => (y ++ S.canonical (x, y)).getD i false) 14 [] =
      true := by
  have hyl : y.length = S.n x := hlen x y hy
  have hw : (inWord (S.n x) y).list = y := by
    refine List.ext_getElem (by simp [hyl]) fun i h₁ h₂ => ?_
    simp [Word.list, inWord, List.getElem?_eq_getElem h₂]
  have hev : (S.circ x).eval (inWord (S.n x) y) = true := by rw [hC, hw, hy]
  obtain ⟨h₁, h₂⟩ := honest_initial (S.circ x) hev
  obtain ⟨hG, hu, hd⟩ := honest_iterate (p := S.start x y) (good_initial _) h₁ h₂ (S.rds x)
  have hT : S.finalTab x = (honestStep^[S.rds x] (S.start x y)).1.tab :=
    (fst_hStepD_iterate _ _).symm.trans (congrArg Prod.fst (S.honest_eq x y))
  have hcan : S.canonical (x, y) = (sTab (honestStep^[S.rds x] (S.start x y)).2).flatMap
      fun a => List.ofFn a.val := by
    rw [canonical, honest_eq]
  have hpos : 0 < (honestStep^[S.rds x] (S.start x y)).1.nE *
      (S.n x * (honestStep^[S.rds x] (S.start x y)).1.nR + 1) := by
    refine Nat.mul_pos ?_ (Nat.succ_pos _)
    rw [honestStep_iterate_eq]
    exact nE_iterate_pos (Nat.add_pos_right _ (Nat.succ_pos _)) _
  rw [S.verdict_ver hT, acceptD_symm _ hG (honestStep^[S.rds x] (S.start x y)).2 (inWord (S.n x) y)
    (f := fun i => (y ++ S.canonical (x, y)).getD i false) (fun j => ?_) (fun v k => ?_)
    (Nat.mod_lt _ hpos), CGraph.final_complete _ _ _ hu hd]
  · rfl
  · exact List.getD_append _ _ _ _ (by rw [hyl]; exact j.isLt)
  · rw [List.getD_append_right _ _ _ _ (by omega), hcan,
      show S.n x + 6 * v.val + k.val - y.length = 6 * v.val + k.val by omega]
    exact getD_flatMap_sTab _ v k

theorem length_canonical (x : X) (y : List Bool) : (S.canonical (x, y)).length = S.last x := by
  rw [canonical, honest_eq, length_flatMap_sTab, last, honestStep_iterate_eq]
  rfl

theorem ver_lt (x : X) (ρ a : List Bool) (i : ℕ) (h : S.ver (x, (ρ, a)) = .inl i) :
    i < S.n x + S.last x := by
  unfold ver at h
  split_ifs at h
  · cases h
    rw [finalTab_eq, nTestD_tab, residue_eq]
    exact queryD_lt _ (good_amplified _)
      (Nat.mod_lt _ (Nat.mul_pos (nE_amplified_pos _) (Nat.succ_pos _))) _

/-- **Soundness**: a word at distance at least `μ` from every witness is rejected with probability
at least `finalα / 2 * μ`, whatever the proof, once the tape has enough bits. -/
theorem sound (hC : ∀ x (w : Word (S.n x)), (S.circ x).eval w = R x w.list) (x : X)
    (y : Word (S.n x)) (P : Word (S.last x)) {μ : ℝ} (hμ : μ ≤ 1)
    (hfar : ∀ y' : Word (S.n x), R x y'.list = true → μ ≤ relDist y y') {r : ℕ}
    (hr : (amplified (S.circ x)).nE * (S.n x * (amplified (S.circ x)).nR + 1) ≤ 2 ^ r) :
    finalα / 2 * μ ≤ Pr (uniform (Word r)) {ρ | verdict (fun a => S.ver (x, (ρ.list, a)))
      (fun i => (y.list ++ P.list).getD i false) 14 [] = false} := by
  have hH := good_amplified (S.circ x)
  have hpos : 0 < (amplified (S.circ x)).nE * (S.n x * (amplified (S.circ x)).nR + 1) :=
    Nat.mul_pos (nE_amplified_pos _) (Nat.succ_pos _)
  let σ : Fin (amplified (S.circ x)).nV → Bits := fun v k => P ⟨6 * v + k, by
    have := v.isLt
    have := k.isLt
    change _ < 6 * _
    omega⟩
  let bad (t : Fin ((amplified (S.circ x)).nE * (S.n x * (amplified (S.circ x)).nR + 1))) :
      Bool := (amplified (S.circ x)).graph.finalReject σ y
    ((finalEquiv (amplified (S.circ x)).nE (S.n x) (amplified (S.circ x)).nR).symm t)
  have hset : {ρ : Word r | verdict (fun a => S.ver (x, (ρ.list, a)))
      (fun i => (y.list ++ P.list).getD i false) 14 [] = false} =
      {ρ | bad ⟨value ρ.list % _, Nat.mod_lt _ hpos⟩ = true} := by
    ext ρ
    simp only [Set.mem_ofPred_eq]
    rw [S.verdict_ver (S.finalTab_eq x), acceptD_symm _ hH σ y
      (f := fun i => (y.list ++ P.list).getD i false) (fun j => ?_) (fun v k => ?_)
      (Nat.mod_lt _ hpos)]
    · simp [bad]
    · rw [List.getD_append _ _ _ _ (by simp), Word.getD_list]
    · rw [List.getD_append_right _ _ _ _ (by rw [Word.length_list]; omega), Word.length_list,
        show S.n x + 6 * v.val + k.val - S.n x = 6 * v.val + k.val by omega]
      exact Word.getD_list P ⟨6 * v + k, _⟩ false
  rw [hset]
  refine le_trans ?_ (half_prob_le_Pr_residue hpos hr bad)
  have h₁ : prob bad = prob ((amplified (S.circ x)).graph.finalReject σ y) :=
    prob_comp_equiv _ _
  have h₂ := amplified_sound (S.circ x) σ y hμ fun w hw => hfar w (by rw [← hC]; exact hw)
  rw [h₁]
  linarith

/-! ### Sizes -/

theorem initial_nE_pos (x : X) : 0 < (initial (S.circ x)).nE :=
  Nat.add_pos_right _ (Nat.succ_pos _)

theorem msize_iterate_le (x : X) {i : ℕ} (hi : i ≤ S.rds x) :
    (next^[i] (initial (S.circ x))).msize ≤ S.bound x :=
  msize_rounds_le (good_initial _) hi (S.initial_nE_pos x)

theorem tabBound_mono {m M M' : ℕ} (h : M ≤ M') : tabBound m M ≤ tabBound m M' :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)

theorem size_finalTab_iterate (x : X) {i : ℕ} (hi : i ≤ S.rds x) :
    size (nextTab^[i] (S.tab0 x)) ≤ tabBound (S.n x) (S.bound x) := by
  rw [tab0_eq, nextTab_iterate (good_initial _)]
  exact (size_tab_le _ (good_iterate (good_initial _) i).copies).trans
    (tabBound_mono (S.msize_iterate_le x hi))

/-- A bound on the sizes of the honest tables. -/
noncomputable def hbound (x : X) : ℕ :=
  2 * tabBound (S.n x) (S.bound x) + (S.bound x * (2 * Nat.card Bits + 2) + 1) + 1

theorem size_honest_iterate (x : X) (y : List Bool) {i : ℕ} (hi : i ≤ S.rds x) :
    size (hStepD^[i] (S.tab0 x, Tab0.honest0D (S.n x) (S.sz x) (S.ent x) y)) ≤ S.hbound x := by
  rw [start_eq, hStepD_iterate (good_initial _), size_prod]
  have e₁ := S.honestStep_iterate_eq x y i
  have hm : (honestStep^[i] (S.start x y)).1.msize ≤ S.bound x := by
    rw [e₁]
    exact S.msize_iterate_le x hi
  have hg : (honestStep^[i] (S.start x y)).1.Good := by
    rw [e₁]
    exact good_iterate (good_initial _) i
  have h₁ := (size_tab_le _ hg.copies).trans (tabBound_mono (m := S.n x) hm)
  have h₂ := size_sTab_le (honestStep^[i] (S.start x y)).2
  have h₃ : (honestStep^[i] (S.start x y)).1.nV * (2 * Nat.card Bits + 2) ≤
      S.bound x * (2 * Nat.card Bits + 2) :=
    Nat.mul_le_mul_right _ (le_trans (by unfold msize; omega) hm)
  unfold hbound
  omega

/-- A bound on the length of the proof and on the number of tests. -/
noncomputable def gbound (x : X) : ℕ := 6 * S.bound x + S.bound x * (S.n x * S.bound x + 1)

theorem msize_amplified_le (x : X) : (amplified (S.circ x)).msize ≤ S.bound x :=
  S.msize_iterate_le x le_rfl

theorem last_le (x : X) : S.last x ≤ S.gbound x := by
  have h := S.msize_amplified_le x
  unfold msize at h
  unfold last gbound
  omega

theorem nTest_le (x : X) :
    (amplified (S.circ x)).nE * (S.n x * (amplified (S.circ x)).nR + 1) ≤ S.gbound x := by
  have h := S.msize_amplified_le x
  unfold msize at h
  have h₁ : (amplified (S.circ x)).nE * (S.n x * (amplified (S.circ x)).nR + 1) ≤
      S.bound x * (S.n x * S.bound x + 1) :=
    Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)
  unfold gbound
  omega

theorem nTest_pos (x : X) : 0 < nTestD (S.finalTab x) := by
  rw [finalTab_eq, nTestD_tab]
  exact Nat.mul_pos (nE_amplified_pos _) (Nat.succ_pos _)

/-! ### Polynomial time -/

section Feasible

variable (hn : PolyTime S.n) {α : Type} [Coded α] {g : Memory × α → X} (hg : Feasible g)
include hn hg

theorem feasible_n : Feasible fun x => S.n (g x) := hn.call hg

theorem feasible_pat : Feasible fun x => S.pat (g x) := by
  have h₁ := S.feasible_n hn hg
  have h₂ : Feasible fun x => enc (g x) := hg.toRaw.word.of_eq fun _ => rfl
  unfold pat CookLevin.patOf Machine.double
  fun_prop

theorem feasible_time : Feasible fun x => S.time (g x) := by
  have h₁ := S.feasible_n hn hg
  have h₂ := hg.size
  have h₃ : Feasible fun x => 2 * size (g x) + 4 * S.n (g x) + 4 := by fun_prop
  exact h₃.powConst _

theorem feasible_sz : Feasible fun x => S.sz (g x) :=
  CookLevin.feasible_size S.prog (S.feasible_pat hn hg) (S.feasible_time hn hg)

theorem feasible_ent : Feasible fun y : Memory × (α × ℕ) => S.ent (g (y.1, y.2.1)) y.2.2 :=
  CookLevin.feasible_entry S.prog (S.feasible_pat hn hg.under) (S.feasible_time hn hg.under)
    Feasible.arg.snd

theorem feasible_tab0 : Feasible fun x => S.tab0 (g x) :=
  Tab0.feasible_initTab (S.feasible_n hn hg) (S.feasible_sz hn hg) (S.feasible_ent hn hg)
    ((S.feasible_sz hn hg).sub (.const 1))

theorem feasible_rds : Feasible fun x => S.rds (g x) := by
  have h₁ := S.feasible_n hn hg
  have h₂ := S.feasible_sz hn hg
  have h₃ : Feasible fun x => S.sz (g x) * 2 + (S.n (g x) + 1) := by fun_prop
  exact h₃.clog

theorem feasible_bound : Feasible fun x => S.bound (g x) := by
  have h₁ := S.feasible_n hn hg
  have h₂ := S.feasible_sz hn hg
  have h₃ : Feasible fun x => 2 * (S.sz (g x) * 2 + (S.n (g x) + 1)) := by fun_prop
  have h₄ := h₃.powConst roundG
  unfold bound
  fun_prop

theorem feasible_tabBound : Feasible fun x => tabBound (S.n (g x)) (S.bound (g x)) := by
  have h₁ := S.feasible_n hn hg
  have h₂ := S.feasible_bound hn hg
  have h₃ : Feasible fun x => S.n (g x) + S.bound (g x) + Nat.card Con + 2 := by fun_prop
  have h₄ := h₃.powConst 2
  unfold tabBound
  fun_prop

theorem feasible_hbound : Feasible fun x => S.hbound (g x) := by
  have h₁ := S.feasible_tabBound hn hg
  have h₂ := S.feasible_bound hn hg
  unfold hbound
  fun_prop

theorem feasible_gbound : Feasible fun x => S.gbound (g x) := by
  have h₁ := S.feasible_n hn hg
  have h₂ := S.feasible_bound hn hg
  unfold gbound
  fun_prop

theorem feasible_finalTab : Feasible fun x => S.finalTab (g x) := by
  obtain ⟨b, hb, hB⟩ := (S.feasible_tabBound hn hg).poly_bound
  exact Feasible.iterate (h := fun _ => nextTab) (feasible_nextTab Feasible.arg.snd)
    (S.feasible_rds hn hg) (S.feasible_tab0 hn hg) hb
    fun x i hi => (S.size_finalTab_iterate (g x) hi).trans (hB x)

theorem feasible_honest {u : Memory × α → List Bool} (hu : Feasible u) :
    Feasible fun x => S.honest (g x, u x) := by
  obtain ⟨b, hb, hB⟩ := (S.feasible_hbound hn hg).poly_bound
  exact Feasible.iterate (h := fun _ => hStepD) (feasible_hStepD Feasible.arg.snd)
    (S.feasible_rds hn hg) ((S.feasible_tab0 hn hg).pair (Tab0.feasible_honest0D
      (S.feasible_n hn hg) (S.feasible_sz hn hg) (S.feasible_ent hn hg) hu)) hb
    fun x i hi => (S.size_honest_iterate (g x) (u x) hi).trans (hB x)

theorem feasible_canonical {u : Memory × α → List Bool} (hu : Feasible u) :
    Feasible fun x => S.canonical (g x, u x) := by
  unfold canonical
  exact Feasible.flatMap (Feasible.fcode Feasible.arg.snd fun a => List.ofFn a)
    (S.feasible_honest hn hg hu).snd

theorem feasible_ver {ρ a : Memory × α → List Bool} (hρ : Feasible ρ) (ha : Feasible a) :
    Feasible fun x => S.ver (g x, (ρ x, a x)) := by
  have hT := S.feasible_finalTab hn hg
  have ht := feasible_residue (feasible_nTestD hT) (fun x => S.nTest_pos (g x)) hρ
  unfold ver
  exact Feasible.ite (ha.length.decide_lt (.const 14)) (feasible_queryD hT ht ha.length).sumInl
    (feasible_acceptD hT ht ha).sumInr

end Feasible

end Setup

/-- **The proof of proximity behind Proposition 5.3**, proved for every relation decided in
polynomial time. It is the form of `StrongCanonicalPCPP.coded` that the proof of Proposition 5.3
uses: the same verifier, canonical proof, bounds and completeness, with soundness for words at
distance at least `μ` from every witness, whatever the proof. -/
theorem exists_pcpp {X : Type} [Coded X] {R : X → List Bool → Bool} {n : X → ℕ}
    (hR : PolyTime fun x : X × List Bool => R x.1 x.2) (hn : PolyTime n)
    (hlen : ∀ x y, R x y = true → y.length = n x) :
    ∃ (α : ℝ) (Q c : ℕ) (p : X → ℕ) (canonical : X × List Bool → List Bool)
      (V : X × (List Bool × List Bool) → ℕ ⊕ Bool),
      0 < α ∧ PolyTime canonical ∧ PolyTime V ∧
      (∀ x, p x ≤ (size x + 2) ^ c) ∧
      (∀ x y, R x y = true → (canonical (x, y)).length = p x) ∧
      (∀ x (ρ : Word (c * Nat.clog 2 (size x + 2))) (a : List Bool) (i : ℕ), a.length < Q →
        V (x, (ρ.list, a)) = .inl i → i < n x + p x) ∧
      (∀ x y, R x y = true → ∀ ρ : Word (c * Nat.clog 2 (size x + 2)),
        verdict (fun a => V (x, (ρ.list, a))) (fun i => (y ++ canonical (x, y)).getD i false) Q [] =
          true) ∧
      ∀ x (y : Word (n x)) (P : Word (p x)) (μ : ℝ), μ ≤ 1 →
        (∀ y' : Word (n x), R x y'.list = true → μ ≤ relDist y y') →
        α * μ ≤ Pr (uniform (Word (c * Nat.clog 2 (size x + 2))))
          {ρ | verdict (fun a => V (x, (ρ.list, a)))
            (fun i => (y.list ++ P.list).getD i false) Q [] = false} := by
  obtain ⟨prog, k, hprog⟩ := CookLevin.exists_circuit hR
  let S : Setup X := ⟨n, prog, k⟩
  have hC : ∀ x (w : Word (S.n x)), (S.circ x).eval w = R x w.list := fun x w => hprog x (n x) w
  obtain ⟨b, ⟨c, hc⟩, hb⟩ := (S.feasible_gbound hn (g := fun x : Memory × X => x.2)
    Feasible.arg).poly_bound
  have hg (x : X) : S.gbound x ≤ (size x + 2) ^ c := (hb (fun _ => false, x)).trans (hc _)
  refine ⟨NGraph.finalα / 2, 14, c, S.last, S.canonical, S.ver,
    by have := NGraph.finalα_pos; positivity, ?_, ?_, fun x => (S.last_le x).trans (hg x),
    fun x y _ => S.length_canonical x y, fun x ρ a i _ h => S.ver_lt x ρ.list a i h,
    fun x y hy ρ => S.complete hC hlen hy ρ.list,
    fun x y P μ hμ hfar => S.sound hC x y P hμ hfar ?_⟩
  · exact Feasible.polyTime (S.feasible_canonical hn Feasible.arg.fst Feasible.arg.snd)
  · exact Feasible.polyTime
      (S.feasible_ver hn Feasible.arg.fst Feasible.arg.snd.fst Feasible.arg.snd.snd)
  · calc _ ≤ S.gbound x := S.nTest_le x
      _ ≤ (size x + 2) ^ c := hg x
      _ ≤ (2 ^ Nat.clog 2 (size x + 2)) ^ c :=
        Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) _) _
      _ = 2 ^ (c * Nat.clog 2 (size x + 2)) := by rw [← pow_mul, mul_comm]

end TrulyConcurrentDebate.PCPP
