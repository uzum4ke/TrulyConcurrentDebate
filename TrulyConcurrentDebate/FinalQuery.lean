module

public import TrulyConcurrentDebate.TabBounds
public import TrulyConcurrentDebate.FinalTest
public import TrulyConcurrentDebate.CitedPCPP

/-!
# The final test on tables

The verifier of the proof of proximity reads the amplified graph from its table. A tape names one
test of the final test of `FinalTest.lean`: an edge, and either no copy or a copy of an input bit.
The tape is read as a number in binary and reduced modulo the number of tests. Once the tape has
enough bits this makes each test at least half as likely as under the uniform law, which costs a
factor `1 / 2` in the soundness constant.

The proof is the assignment, six bits a vertex, after the bits of the input. The verifier asks the
same fourteen positions whatever the answers: the six bits at each end of the edge, then the first
bit at the vertex of the copy and the input bit that the copy holds.
-/

@[expose] public section

namespace TrulyConcurrentDebate.PCPP

open Machine Finset

/-! ### Machines whose queries do not depend on the answers -/

/-- The verdict of a machine that asks `q 0, …, q (Q - 1)` whatever the answers and then decides on
the answers. -/
theorem verdict_fixed (q : ℕ → ℕ) (dec : List Bool → Bool) (Q : ℕ) (oracle : ℕ → Bool) :
    verdict (fun a => if a.length < Q then .inl (q a.length) else .inr (dec a)) oracle Q [] =
      dec ((List.range Q).map fun k => oracle (q k)) := by
  have key (k : ℕ) : ∀ a : List Bool, a.length + k = Q →
      verdict (fun a => if a.length < Q then .inl (q a.length) else .inr (dec a)) oracle k a =
        dec (a ++ (List.range' a.length k).map fun k => oracle (q k)) := by
    induction k with
    | zero =>
      intro a ha
      simp [verdict, show ¬a.length < Q by omega]
    | succ k ih =>
      intro a ha
      simp only [verdict, show a.length < Q by omega, ↓reduceIte, Sum.elim_inl]
      rw [ih _ (by simp only [List.length_append, List.length_singleton]; omega),
        List.range'_succ]
      simp
  simpa [List.range_eq_range'] using key Q [] (by simp)

/-! ### Tapes as numbers modulo the number of tests -/

/-- The value of a tape modulo `N`, computed bit by bit. -/
def residue (N : ℕ) (ρ : List Bool) : ℕ := ρ.foldr (fun b r => (cond b 1 0 + 2 * r) % N) 0

theorem residue_eq (N : ℕ) (ρ : List Bool) : residue N ρ = value ρ % N := by
  induction ρ with
  | nil => simp [residue, value]
  | cons b ρ ih =>
    change (cond b 1 0 + 2 * residue N ρ) % N = (b.toNat + 2 * value ρ) % N
    have hb : cond b 1 0 = b.toNat := by cases b <;> rfl
    rw [ih, hb]
    exact ((Nat.mod_modEq _ N).mul_left 2).add_left _

theorem Pr_uniform_eq_prob {α : Type*} [Fintype α] [Nonempty α] (p : α → Bool) :
    Pr (uniform α) {a | p a = true} = prob p := by
  classical
  rw [Pr_eq_expect, expect_uniform, prob]
  congr 1
  simp [Finset.sum_boole]

/-- **Sampling by residues.** If the tape has at least `log N` bits, a test drawn as the value of
the tape modulo `N` fails with at least half the probability that it fails under the uniform law.
-/
theorem half_prob_le_Pr_residue {N r : ℕ} (hN : 0 < N) (hr : N ≤ 2 ^ r) (bad : Fin N → Bool) :
    prob bad / 2 ≤
      Pr (uniform (Word r)) {ρ | bad ⟨value ρ.list % N, Nat.mod_lt _ hN⟩ = true} := by
  classical
  have h : prob (fun ρ : Word r => bad ⟨value ρ.list % N, Nat.mod_lt _ hN⟩) =
      prob fun v : Fin (2 ^ r) => bad ⟨v.val % N, Nat.mod_lt _ hN⟩ :=
    prob_comp_equiv (valueEquiv r) fun v : Fin (2 ^ r) => bad ⟨v.val % N, Nat.mod_lt _ hN⟩
  rw [Pr_uniform_eq_prob, h]
  unfold prob
  rw [Fintype.card_fin, Fintype.card_fin]
  have hq : 0 < 2 ^ r / N := Nat.div_pos hr hN
  let f : Fin N × Fin (2 ^ r / N) → Fin (2 ^ r) := fun p => ⟨p.1.val + N * p.2.val, by
    have h₁ : N * (p.2.val + 1) ≤ N * (2 ^ r / N) := Nat.mul_le_mul_left _ p.2.isLt
    have h₂ := Nat.mul_div_le (2 ^ r) N
    have h₃ := p.1.isLt
    rw [mul_add, mul_one] at h₁
    omega⟩
  have hcount : #{t | bad t = true} * (2 ^ r / N) ≤
      #{v : Fin (2 ^ r) | bad ⟨v.val % N, Nat.mod_lt _ hN⟩ = true} := by
    have := Finset.card_le_card_of_injOn f
      (s := (univ.filter fun t : Fin N => bad t = true) ×ˢ (univ : Finset (Fin (2 ^ r / N))))
      (t := univ.filter fun v : Fin (2 ^ r) => bad ⟨v.val % N, Nat.mod_lt _ hN⟩ = true)
      (fun p hp => by
        have hp' := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have he : (⟨(f p).val % N, Nat.mod_lt _ hN⟩ : Fin N) = p.1 :=
          Fin.ext (add_mul_mod_of_lt p.1.isLt)
        rw [he]
        exact hp')
      (fun p _ p' _ hpp' => by
        have hv : p.1.val + N * p.2.val = p'.1.val + N * p'.2.val := congrArg Fin.val hpp'
        have h₁ := congrArg (· % N) hv
        have h₂ := congrArg (· / N) hv
        simp only [add_mul_mod_of_lt p.1.isLt, add_mul_mod_of_lt p'.1.isLt] at h₁
        simp only [add_mul_div_of_lt p.1.isLt, add_mul_div_of_lt p'.1.isLt] at h₂
        exact Prod.ext (Fin.ext h₁) (Fin.ext h₂))
    rwa [Finset.card_product, Finset.card_univ, Fintype.card_fin] at this
  have hlt := Nat.lt_mul_div_succ (2 ^ r) hN
  have key : #{t | bad t = true} * 2 ^ r ≤
      #{v : Fin (2 ^ r) | bad ⟨v.val % N, Nat.mod_lt _ hN⟩ = true} * (N * 2) := by
    generalize #{t | bad t = true} = b at hcount ⊢
    generalize #{v : Fin (2 ^ r) | bad ⟨v.val % N, Nat.mod_lt _ hN⟩ = true} = c at hcount ⊢
    generalize 2 ^ r / N = q at hq hcount hlt
    generalize 2 ^ r = P at hlt ⊢
    have h₁ : N ≤ N * q := Nat.le_mul_of_pos_right N hq
    have h₂ : P ≤ 2 * (N * q) := by rw [mul_add, mul_one] at hlt; omega
    calc b * P ≤ b * (2 * (N * q)) := Nat.mul_le_mul_left b h₂
      _ = 2 * N * (b * q) := by ring
      _ ≤ 2 * N * c := Nat.mul_le_mul_left _ hcount
      _ = c * (N * 2) := by ring
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  beta_reduce
  exact_mod_cast key

/-! ### The tests, numbered -/

/-- The tests of the final test, numbered: an edge, and either no copy or a copy. -/
def finalEquiv (nE m nR : ℕ) : Fin nE × Option (Fin m × Fin nR) ≃ Fin (nE * (m * nR + 1)) :=
  (Equiv.prodCongr (Equiv.refl _)
    ((Equiv.optionCongr finProdFinEquiv).trans (finSuccEquiv (m * nR)).symm)).trans
    finProdFinEquiv

/-- The number of a choice of copy: `0` for no copy. -/
def optIdx {m nR : ℕ} (o : Option (Fin m × Fin nR)) : ℕ :=
  o.elim 0 fun c => c.2.val + nR * c.1.val + 1

theorem optIdx_lt {m nR : ℕ} (o : Option (Fin m × Fin nR)) : optIdx o < m * nR + 1 := by
  cases o with
  | none => simp [optIdx]
  | some c =>
    have := NGraph.add_mul_lt_mul c.2.isLt c.1.isLt
    simp only [optIdx, Option.elim_some]
    omega

theorem val_finalEquiv (nE m nR : ℕ) (e : Fin nE) (o : Option (Fin m × Fin nR)) :
    (finalEquiv nE m nR (e, o)).val = optIdx o + (m * nR + 1) * e.val := by
  cases o with
  | none => simp [finalEquiv, optIdx, Equiv.optionCongr]
  | some c => simp [finalEquiv, optIdx, Equiv.optionCongr]

/-! ### The verifier on tables -/

namespace Tab

variable (T : Tab)

/-- The number of choices of a copy, with no copy. -/
def nOptD : ℕ := mD T * nRD T + 1

/-- The number of tests. -/
def nTestD : ℕ := nED T * nOptD T

/-- The position of query `k` of test `t`: the six bits at each end of the edge, then the first bit
at the vertex of the copy and the input bit that the copy holds. -/
def queryD (t k : ℕ) : ℕ :=
  if k < 6 then mD T + 6 * srcD T (t / nOptD T) + k
  else if k < 12 then mD T + 6 * tgtD T (t / nOptD T) + (k - 6)
  else if t % nOptD T = 0 then mD T + 6 * srcD T (t / nOptD T)
  else if k = 12 then mD T + 6 * slotD T ((t % nOptD T - 1) / nRD T) ((t % nOptD T - 1) % nRD T)
  else (t % nOptD T - 1) / nRD T

/-- Six answers as a value. -/
def bitsAt (a : List Bool) (o : ℕ) : FCode Bits := ⟨fun k => a.getD (o + k) false⟩

/-- The verdict of test `t` on the answers `a`: the constraint of the edge holds, and the copy, if
any, holds the input bit. -/
def acceptD (t : ℕ) (a : List Bool) : Bool :=
  (conD T (t / nOptD T)).val (bitsAt a 0).val (bitsAt a 6).val &&
    (t % nOptD T == 0 || a.getD 12 false == a.getD 13 false)

end Tab

theorem getD_map_range {g : ℕ → Bool} {Q k : ℕ} (hk : k < Q) :
    ((List.range Q).map g).getD k false = g k := by
  simp [List.getD_eq_getElem?_getD, hk]

namespace NGraph

open Tab

variable {m : ℕ} (H : NGraph m)

@[simp] theorem nOptD_tab : nOptD H.tab = m * H.nR + 1 := rfl

@[simp] theorem nTestD_tab : nTestD H.tab = H.nE * (m * H.nR + 1) := rfl

/-- The queries of a test are positions of the input or of the proof. -/
theorem queryD_lt (hH : H.Good) {t : ℕ} (ht : t < H.nE * (m * H.nR + 1)) (k : ℕ) :
    queryD H.tab t k < m + 6 * H.nV := by
  have he : t / nOptD H.tab < H.nE := Nat.div_lt_of_lt_mul (by rwa [nOptD_tab, mul_comm])
  have hs : srcD H.tab (t / nOptD H.tab) < H.nV := (srcD_tab H ⟨_, he⟩).trans_lt (Fin.isLt _)
  have hg : tgtD H.tab (t / nOptD H.tab) < H.nV := (tgtD_tab H ⟨_, he⟩).trans_lt (Fin.isLt _)
  have hmod : t % nOptD H.tab < m * H.nR + 1 := Nat.mod_lt _ (Nat.succ_pos _)
  unfold queryD
  split_ifs with h₁ h₂ h₃ h₄
  · simp only [mD_tab]
    omega
  · simp only [mD_tab]
    omega
  · simp only [mD_tab]
    omega
  · have hc : t % nOptD H.tab - 1 < m * H.nR := by omega
    have hj : (t % nOptD H.tab - 1) / H.nR < m := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hr : (t % nOptD H.tab - 1) % H.nR < H.nR := Nat.mod_lt _ hH.copies_pos
    have hv : slotD H.tab ((t % nOptD H.tab - 1) / nRD H.tab) ((t % nOptD H.tab - 1) % nRD H.tab)
        < H.nV := (slotD_tab H ⟨_, hj⟩ ⟨_, hr⟩).trans_lt (Fin.isLt _)
    simp only [mD_tab]
    omega
  · have hc : t % nOptD H.tab - 1 < m * H.nR := by omega
    have hj : (t % nOptD H.tab - 1) / H.nR < m := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    simp only [nRD_tab]
    omega

/-- **The verdict of the verifier on tables** is that of the final test, when the oracle holds the
input and the assignment. -/
theorem acceptD_tab (hH : H.Good) (σ : Fin H.nV → Bits) (y : Fin m → Bool) {f : ℕ → Bool}
    (hy : ∀ j : Fin m, f j = y j) (hσ : ∀ (v : Fin H.nV) (k : Fin 6), f (m + 6 * v + k) = σ v k)
    (e : Fin H.nE) (o : Option (Fin m × Fin H.nR)) :
    acceptD H.tab (finalEquiv H.nE m H.nR (e, o))
        ((List.range 14).map fun k => f (queryD H.tab (finalEquiv H.nE m H.nR (e, o)) k)) =
      !H.graph.finalReject σ y (e, o) := by
  have ht := val_finalEquiv H.nE m H.nR e o
  generalize (finalEquiv H.nE m H.nR (e, o)).val = t at ht ⊢
  have hdiv : t / nOptD H.tab = e := by
    rw [ht, nOptD_tab]
    exact add_mul_div_of_lt (optIdx_lt o)
  have hmod : t % nOptD H.tab = optIdx o := by
    rw [ht, nOptD_tab]
    exact add_mul_mod_of_lt (optIdx_lt o)
  have hα : (bitsAt ((List.range 14).map fun k => f (queryD H.tab t k)) 0).val =
      σ (H.graph.src e) := by
    funext k
    simp only [bitsAt, zero_add]
    rw [getD_map_range (by omega)]
    simp only [queryD, k.isLt, ↓reduceIte, hdiv, srcD_tab, mD_tab]
    exact hσ _ k
  have hβ : (bitsAt ((List.range 14).map fun k => f (queryD H.tab t k)) 6).val =
      σ (H.graph.tgt e) := by
    funext k
    simp only [bitsAt]
    rw [getD_map_range (by omega)]
    simp only [queryD, show ¬6 + k.val < 6 by omega, show 6 + k.val < 12 by omega, ↓reduceIte,
      hdiv, tgtD_tab, mD_tab, Nat.add_sub_cancel_left]
    exact hσ _ k
  simp only [acceptD, hdiv, conD_tab, hα, hβ, hmod]
  cases o with
  | none => simp [optIdx, CGraph.finalReject, CGraph.holds]
  | some c =>
    obtain ⟨j, r⟩ := c
    have hc : optIdx (some (j, r)) - 1 = r.val + H.nR * j.val := by simp [optIdx]
    have hne : optIdx (some (j, r)) ≠ 0 := by simp [optIdx]
    have h₁₂ : ((List.range 14).map fun k => f (queryD H.tab t k)).getD 12 false =
        σ (H.graph.slot (j, r)) 0 := by
      rw [getD_map_range (by omega)]
      simp only [queryD, show ¬12 < 6 by omega, show ¬12 < 12 by omega, ↓reduceIte, hmod, hne,
        hc, add_mul_div_of_lt r.isLt, add_mul_mod_of_lt r.isLt, nRD_tab, mD_tab]
      rw [slotD_tab]
      simpa using hσ (H.graph.slot (j, r)) 0
    have h₁₃ : ((List.range 14).map fun k => f (queryD H.tab t k)).getD 13 false = y j := by
      rw [getD_map_range (by omega)]
      simp only [queryD, show ¬13 < 6 by omega, show ¬13 < 12 by omega, ↓reduceIte, hmod, hne,
        hc, add_mul_div_of_lt r.isLt, nRD_tab, show (13 : ℕ) ≠ 12 by omega]
      exact hy j
    rw [h₁₂, h₁₃]
    simp only [CGraph.finalReject, CGraph.holds, hH.ext, Option.elim_some]
    cases H.graph.con e (σ (H.graph.src e)) (σ (H.graph.tgt e)) <;>
      cases σ (H.graph.slot (j, r)) 0 <;> cases y j <;> rfl

end NGraph

/-! ### Polynomial time -/

section Feasible

variable {α : Type} [Coded α]

theorem feasible_residue {N : Memory × α → ℕ} {ρ : Memory × α → List Bool} (hN : Feasible N)
    (hpos : ∀ x, 0 < N x) (hρ : Feasible ρ) : Feasible fun x => residue (N x) (ρ x) := by
  unfold residue
  have hN' : Feasible fun y : Memory × (α × (Bool × ℕ)) => N (y.1, y.2.1) := hN.under
  refine Feasible.foldr (h := fun x b r => (cond b 1 0 + 2 * r) % N x) ?_ hρ (.const 0)
    (fun x => N x + 1) (by fun_prop) fun x v _ => ?_
  · have h₁ : Feasible fun y : Memory × (α × (Bool × ℕ)) => cond y.2.2.1 1 0 + 2 * y.2.2.2 :=
      (Feasible.cond Feasible.arg.snd.fst (.const 1) (.const 0)).add
        ((Feasible.const 2).mul Feasible.arg.snd.snd)
    exact h₁.mod hN'
  · cases v with
    | nil => simp
    | cons b v =>
      have := Nat.mod_lt (cond b 1 0 + 2 * v.foldr (fun b r => (cond b 1 0 + 2 * r) % N x) 0)
        (hpos x)
      simp only [List.foldr_cons, size_nat]
      omega

namespace Tab

variable {T : Memory × α → Tab}

theorem feasible_nOptD (hT : Feasible T) : Feasible fun x => nOptD (T x) := by
  unfold nOptD; fun_prop

theorem feasible_nTestD (hT : Feasible T) : Feasible fun x => nTestD (T x) := by
  have := feasible_nOptD hT
  unfold nTestD; fun_prop

theorem feasible_queryD (hT : Feasible T) {t k : Memory × α → ℕ} (ht : Feasible t)
    (hk : Feasible k) : Feasible fun x => queryD (T x) (t x) (k x) := by
  have := feasible_nOptD hT
  unfold queryD
  refine .ite (hk.decide_lt (.const 6)) (by fun_prop) (.ite (hk.decide_lt (.const 12))
    (by fun_prop) (.ite ((ht.mod this).decide_natEq (.const 0)) (by fun_prop)
    (.ite (hk.decide_natEq (.const 12)) (by fun_prop) (by fun_prop))))

theorem feasible_bitsAt {a : Memory × α → List Bool} {o : Memory × α → ℕ} (ha : Feasible a)
    (ho : Feasible o) : Feasible fun x => bitsAt (a x) (o x) := by
  have h : Feasible fun x => (List.range 6).map fun k => (a x).getD (o x + k) false :=
    Feasible.map (f := fun x k => (a x).getD (o x + k) false)
      (ha.under.getD (ho.under.add Feasible.arg.snd) (.const false)) (.const _)
  refine (h.bounded (fun l => (⟨fun k => l.getD k false⟩ : FCode Bits)) 25 fun x => ?_).of_eq
    fun x => ?_
  · refine (size_list_le (m := 1) fun b _ => by simp).trans ?_
    simp
  · simp only [bitsAt, FCode.mk.injEq]
    funext k
    simp [List.getD_eq_getElem?_getD, k.isLt]

theorem feasible_acceptD (hT : Feasible T) {t : Memory × α → ℕ} {a : Memory × α → List Bool}
    (ht : Feasible t) (ha : Feasible a) : Feasible fun x => acceptD (T x) (t x) (a x) := by
  have := feasible_nOptD hT
  unfold acceptD
  refine Feasible.and (Feasible.fcode₃ (feasible_conD hT (ht.div this))
    (feasible_bitsAt ha (.const 0)) (feasible_bitsAt ha (.const 6)) fun c u v => c u v) ?_
  exact Feasible.or ((ht.mod this).beq (.const 0))
    ((ha.getD (.const 12) (.const false)).beq (ha.getD (.const 13) (.const false)))

end Tab

end Feasible

end TrulyConcurrentDebate.PCPP
