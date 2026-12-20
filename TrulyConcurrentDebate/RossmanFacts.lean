module

public import TrulyConcurrentDebate.SwitchingProof
public import TrulyConcurrentDebate.Sensitivity
public import TrulyConcurrentDebate.RossmanProcess

/-!
# Decision-tree depth and average sensitivity

The facts about decision trees that Rossman's proof uses (*The average sensitivity of
bounded-depth formulas*, §2.3):

* `treeDepth f` is "the decision-tree depth `D(f)`", and restricting a function does not increase
  it (`treeDepth_fill_le`).
* `switching_gate` is his Lemma 6, the switching lemma for an AND or OR of functions of
  decision-tree depth at most `k`. It follows from `switching_lemma`, with the constant `16` in
  place of `5`.
* `averageSensitivity_le_of_hasTree` is fact (1): "average sensitivity is at most decision-tree
  depth".
* `sum_W_averageSensitivity` is fact (2): `E_{ϱ∼R_p}[as(f↾ϱ)] = p·as(f)`.

A restricted function `f↾ϱ` is written `fun x => f (fill ϱ x)`, a function of all `n` variables that
ignores the fixed ones.
-/

@[expose] public section

namespace TrulyConcurrentDebate

namespace Rossman

open Switching

variable {n : ℕ}

/-! ### Decision-tree depth -/

/-- A function of the variables in `V` has a decision tree that reads them all. -/
theorem hasTree_of_depends {f : Word n → Prop} (V : Finset (Fin n))
    (hf : ∀ x y, (∀ i ∈ V, x i = y i) → (f x ↔ f y)) : HasTree V.card f := by
  have h := hasTree_of_list (j := 0) V.toList (fun π _ => f π)
    (fun π π' h => funext fun _ => propext (hf π π' fun i hi => h i (Finset.mem_toList.mpr hi)))
    fun π => HasTree.const n _
  simpa using h

theorem hasTree_univ (f : Word n → Prop) : HasTree n f := by
  have h := hasTree_of_depends Finset.univ (f := f) fun x y h => by
    rw [show x = y from funext fun i => h i (Finset.mem_univ i)]
  simpa using h

/-- "The decision-tree depth `D(f)` of `f` is the minimum depth of a decision tree which computes
`f`". -/
noncomputable def treeDepth (f : Word n → Prop) : ℕ := sInf {u | HasTree u f}

theorem hasTree_treeDepth (f : Word n → Prop) : HasTree (treeDepth f) f :=
  Nat.sInf_mem (s := {u | HasTree u f}) ⟨n, hasTree_univ f⟩

theorem treeDepth_le {f : Word n → Prop} {u : ℕ} (h : HasTree u f) : treeDepth f ≤ u :=
  Nat.sInf_le h

theorem treeDepth_le_iff {f : Word n → Prop} {u : ℕ} : treeDepth f ≤ u ↔ HasTree u f :=
  ⟨fun h => (hasTree_treeDepth f).mono h, treeDepth_le⟩

theorem le_treeDepth_iff {f : Word n → Prop} {u : ℕ} :
    u ≤ treeDepth f ↔ ¬ ∃ k < u, HasTree k f := by
  constructor
  · rintro h ⟨k, hk, hf⟩
    exact absurd ((treeDepth_le hf).trans_lt hk) (not_lt.mpr h)
  · intro h
    by_contra h'
    exact h ⟨treeDepth f, not_le.mp h', hasTree_treeDepth f⟩

theorem treeDepth_le_card (f : Word n → Prop) : treeDepth f ≤ n := treeDepth_le (hasTree_univ f)

theorem treeDepth_congr {f g : Word n → Prop} (h : ∀ x, f x ↔ g x) : treeDepth f = treeDepth g := by
  rw [show f = g from funext fun x => propext (h x)]

theorem treeDepth_not (f : Word n → Prop) : treeDepth (fun x => ¬ f x) = treeDepth f := by
  refine le_antisymm (treeDepth_le (hasTree_treeDepth f).not) (treeDepth_le ?_)
  exact (hasTree_treeDepth fun x => ¬ f x).not.congr fun x => not_not.symm

/-- The substitution that fills in the fixed variables of `ρ`. -/
def fillSubst (ρ : Partial n) : Substitution n n := fun i =>
  match ρ i with
  | none => .bit i false
  | some b => .const b

theorem apply_fillSubst (ρ : Partial n) (x : Word n) : (fillSubst ρ).apply x = fill ρ x := by
  funext i
  unfold Substitution.apply fillSubst fill
  rcases ρ i with _ | b
  · exact Bool.xor_false _
  · rfl

/-- Restricting a function does not increase its decision-tree depth. -/
theorem hasTree_fill {u : ℕ} {f : Word n → Prop} (h : HasTree u f) (ρ : Partial n) :
    HasTree u fun x => f (fill ρ x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine h.congr fun x => ?_
    rw [show Switching.fill ρ x = x from funext fun i => i.elim0]
  · have : NeZero n := ⟨hn.ne'⟩
    exact (h.comp_apply (fillSubst ρ)).congr fun x => by rw [apply_fillSubst]

theorem treeDepth_fill_le (f : Word n → Prop) (ρ : Partial n) :
    treeDepth (fun x => f (fill ρ x)) ≤ treeDepth f :=
  treeDepth_le (hasTree_fill (hasTree_treeDepth f) ρ)

/-- Restricting further does not increase the decision-tree depth. -/
theorem treeDepth_le_of_refines (f : Word n → Prop) {ρ' ρ : Partial n} (h : Refines ρ' ρ) :
    treeDepth (fun x => f (fill ρ' x)) ≤ treeDepth (fun x => f (fill ρ x)) := by
  have := treeDepth_fill_le (fun x => f (fill ρ x)) ρ'
  simp only [fill_fill_of_refines h] at this
  exact this

/-! ### The switching lemma for an AND or OR of shallow functions -/

/-- An OR of functions with decision trees of depth at most `k` is a DNF of width at most `k`. -/
theorem hasFormula_or {ι : Type} [Finite ι] {g : ι → Word n → Prop} {k : ℕ}
    (hg : ∀ i, HasTree k (g i)) : HasFormula k 2 true 1 fun x => ∃ i, g i x := by
  have := Fintype.ofFinite ι
  choose k' hk' t ht using hg
  choose κ hκ μ hμ l hcard hl using fun i => ReadTree.exists_terms (t i)
  refine ⟨Σ i, κ i, inferInstance, fun _ => 0,
    fun j x => ∀ m, (l j.1 j.2 m).eval x = true, fun j => ?_, by simp, fun x => ?_⟩
  · exact ⟨μ j.1 j.2, hμ j.1 j.2, l j.1 j.2, (hcard j.1 j.2).trans (hk' j.1), fun x => by simp⟩
  · simp only [gate_true, Sigma.exists]
    exact exists_congr fun i => ((ht i x).symm.trans (hl i x))

/-- The probability of an event of the restricted function under a random restriction. -/
theorem Pr_randomRestriction {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (P : Partial n → Prop)
    [DecidablePred P] :
    Pr (randomRestriction n p h₀ h₁) {ρ | P (ofRestriction ρ)} =
      ∑ θ ∈ Finset.univ.filter P, W p θ := by
  classical
  rw [Pr_eq_expect, Finset.sum_filter]
  have h := expect_restriction h₀ h₁ fun τ => if P τ then (1 : ℝ) else 0
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [← h]
  congr 1

/-- **Rossman's Lemma 6** (the switching lemma): "Suppose `f` is the AND or OR of an arbitrary
family `{f_i}` of boolean functions with `D(f_i) ≤ k` for all `i`. Then for all `0 ≤ p ≤ 1/2`,
`P_{ϱ∼R_p}[D(f↾ϱ) ≥ ℓ] ≤ (5pk)^ℓ`." Here with the constant `16` of `switching_lemma`, for all
`0 ≤ p ≤ 1`. -/
theorem switching_gate (c : Bool) {ι : Type} [Finite ι] {g : ι → Word n → Prop} {k : ℕ}
    (hg : ∀ i, HasTree k (g i)) {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (ℓ : ℕ) :
    ∑ θ ∈ Finset.univ.filter (fun θ => ℓ ≤ treeDepth fun x => Gate c fun i => g i (fill θ x)),
      W p θ ≤ (16 * p * k) ^ ℓ := by
  classical
  -- the OR case
  have hor {g : ι → Word n → Prop} (hg : ∀ i, HasTree k (g i)) :
      ∑ θ ∈ Finset.univ.filter (fun θ => ℓ ≤ treeDepth fun x => ∃ i, g i (fill θ x)), W p θ ≤
        (16 * p * k) ^ ℓ := by
    have hs := switching_lemma n k ℓ 1 _ (hasFormula_or hg) p h₀ h₁
    rw [← Pr_randomRestriction h₀ h₁]
    convert hs using 2
    ext ρ
    simp only [Set.mem_ofPred_eq, le_treeDepth_iff, restrict_eq_fill]
  cases c
  · have h := hor fun i => (hg i).not
    simp only [gate_false]
    convert h using 3 with θ
    rw [← treeDepth_not, treeDepth_congr fun x => not_forall]
  · simpa only [gate_true] using hor hg

/-! ### Average sensitivity and decision trees -/

namespace ReadTree

variable {T : Type}

/-- The variables read on the path of `x`. -/
def treePath (x : Word n) : {k : ℕ} → ReadTree n T k → List (Fin n)
  | 0, _ => []
  | _ + 1, t => t.1 :: treePath x (t.2 (x t.1))

theorem length_treePath (x : Word n) : {k : ℕ} → (t : ReadTree n T k) →
    (treePath x t).length = k
  | 0, _ => rfl
  | _ + 1, t => by
    rw [treePath, List.length_cons, length_treePath x (t.2 (x t.1))]

/-- Changing a variable off the path does not change the answer. -/
theorem eval_update_of_notMem (x : Word n) {j : Fin n} (b : Bool) :
    {k : ℕ} → (t : ReadTree n T k) → j ∉ treePath x t → t.eval (Function.update x j b) = t.eval x
  | 0, _, _ => rfl
  | _ + 1, t, h => by
    rw [treePath, List.mem_cons, not_or] at h
    change (t.2 (Function.update x j b t.1)).eval _ = (t.2 (x t.1)).eval x
    rw [Function.update_of_ne (Ne.symm h.1)]
    exact eval_update_of_notMem x b (t.2 (x t.1)) h.2

end ReadTree

/-- "Average sensitivity is at most decision-tree depth" (Rossman's fact (1)). At every word, the
pivotal bits lie on the path of a decision tree. -/
theorem averageSensitivity_le_of_hasTree {F : Word n → Bool} {u : ℕ}
    (h : HasTree u fun x => F x = true) : averageSensitivity F ≤ u := by
  obtain ⟨k, hk, t, ht⟩ := h
  have hF (x : Word n) : F x = t.eval x := by
    have := ht x
    cases hF : F x <;> cases ht' : t.eval x <;> simp_all
  have hpiv (x : Word n) : (pivotal F x).card ≤ u := by
    refine le_trans ?_ ((ReadTree.length_treePath x t).le.trans hk)
    refine (Finset.card_le_card fun j hj => ?_).trans (List.toFinset_card_le _)
    rw [List.mem_toFinset]
    by_contra hj'
    rw [pivotal, Finset.mem_filter, hF, hF, flip, ReadTree.eval_update_of_notMem x _ t hj'] at hj
    exact hj.2 rfl
  rw [averageSensitivity_eq, div_le_iff₀ (by positivity)]
  calc ∑ x, ((pivotal F x).card : ℝ) ≤ ∑ _x : Word n, (u : ℝ) :=
        Finset.sum_le_sum fun x _ => by exact_mod_cast hpiv x
    _ = u * 2 ^ n := by simp [Word, mul_comm]

/-! ### The average sensitivity of a random restriction -/

/-- The number of values of a free or fixed variable that `fill` maps to `b`. -/
def fillCount (v : Option Bool) (b : Bool) : ℝ :=
  match v with
  | none => 1
  | some c => if c = b then 2 else 0

/-- The number of words `x` with `fill θ x = z`. -/
theorem card_fill_eq (θ : Partial n) (z : Word n) :
    ((Finset.univ.filter fun x => fill θ x = z).card : ℝ) = ∏ i, fillCount (θ i) (z i) := by
  classical
  rw [Finset.card_filter, Nat.cast_sum]
  have h (x : Word n) : ((if fill θ x = z then 1 else 0 : ℕ) : ℝ) =
      ∏ i, if (θ i).getD (x i) = z i then (1 : ℝ) else 0 := by
    rw [Finset.prod_boole]
    simp [fill, funext_iff]
  simp only [h]
  rw [← (Fintype.prod_sum fun i b => if (θ i).getD b = z i then (1 : ℝ) else 0)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases θ i with _ | b
  · simp only [Option.getD_none, Fintype.sum_bool, fillCount]
    cases z i <;> simp
  · simp only [Option.getD_some, fillCount]
    split_ifs <;> norm_num

/-- Rossman's fact (2): "`E_{ϱ∼R_p}[as(f↾ϱ)] = p·as(f)` for all `0 ≤ p ≤ 1`". -/
theorem sum_W_averageSensitivity (F : Word n → Bool) (p : ℝ) :
    ∑ θ : Partial n, W p θ * averageSensitivity (fun x => F (fill θ x)) =
      p * averageSensitivity F := by
  classical
  -- the pivotal bits of a restricted function
  have hpiv (θ : Partial n) (x : Word n) (j : Fin n) :
      (F (fill θ (flip x j)) ≠ F (fill θ x)) ↔
        θ j = none ∧ F (flip (fill θ x) j) ≠ F (fill θ x) := by
    rcases hθ : θ j with _ | b
    · have : fill θ (flip x j) = flip (fill θ x) j := by
        funext i
        by_cases hij : i = j
        · subst hij
          simp [fill, flip, hθ]
        · simp [fill, flip, Function.update_of_ne hij]
      simp [this]
    · have : fill θ (flip x j) = fill θ x := by
        funext i
        by_cases hij : i = j
        · subst hij
          simp [fill, hθ]
        · simp [fill, flip, Function.update_of_ne hij]
      simp [this]
  let H (j : Fin n) (z : Word n) : ℝ := if F (flip z j) ≠ F z then 1 else 0
  have has (G : Word n → Bool) : averageSensitivity G =
      (∑ j, ∑ x, if G (flip x j) ≠ G x then (1 : ℝ) else 0) / 2 ^ n := by
    rw [averageSensitivity_eq, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [pivotal, Finset.card_filter, Nat.cast_sum]
    simp
  have hstep (θ : Partial n) (j : Fin n) (x : Word n) :
      (if F (fill θ (flip x j)) ≠ F (fill θ x) then (1 : ℝ) else 0) =
        (if θ j = none then 1 else 0) * H j (fill θ x) := by
    simp only [H]
    by_cases h : θ j = none <;> simp [hpiv, h]
  -- the sum over the words of a function of the filled word
  have hfill (θ : Partial n) (G : Word n → ℝ) :
      ∑ x, G (fill θ x) = ∑ z, G z * ∏ i, fillCount (θ i) (z i) := by
    rw [← Finset.sum_fiberwise Finset.univ (fun x => fill θ x) fun x => G (fill θ x)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2], Finset.sum_const,
      nsmul_eq_mul, card_fill_eq, mul_comm]
  -- the weight of the restrictions that leave `j` free
  have hweight (j : Fin n) (z : Word n) :
      ∑ θ : Partial n, W p θ * (if θ j = none then 1 else 0) * ∏ i, fillCount (θ i) (z i) =
        p := by
    let e (i : Fin n) (v : Option Bool) : ℝ := if i = j then (if v = none then 1 else 0) else 1
    have hind (θ : Partial n) : (if θ j = none then (1 : ℝ) else 0) = ∏ i, e i (θ i) := by
      rw [Finset.prod_eq_single j (fun i _ hij => by simp [e, hij]) (by simp)]
      simp [e]
    have h (θ : Partial n) :
        W p θ * (if θ j = none then 1 else 0) * ∏ i, fillCount (θ i) (z i) =
          ∏ i, (wt p (θ i) * e i (θ i) * fillCount (θ i) (z i)) := by
      rw [hind, W, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    simp only [h]
    rw [← (Fintype.prod_sum fun i v => wt p v * e i v * fillCount v (z i)),
      Finset.prod_eq_single j]
    · simp [wt, e, fillCount]
    · intro i _ hij
      simp only [Fintype.sum_option, Fintype.sum_bool, e, hij, ↓reduceIte, mul_one, wt,
        fillCount]
      cases z i <;> norm_num
    · simp
  -- assemble
  have key : ∑ θ : Partial n, W p θ * ∑ j, ∑ x, (if θ j = none then 1 else 0) * H j (fill θ x) =
      p * ∑ j, ∑ z, H j z := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc ∑ θ : Partial n, ∑ x, W p θ * ((if θ j = none then 1 else 0) * H j (fill θ x))
        = ∑ θ : Partial n, ∑ z,
            H j z * (W p θ * (if θ j = none then 1 else 0) * ∏ i, fillCount (θ i) (z i)) := by
          refine Finset.sum_congr rfl fun θ _ => ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum, hfill θ (H j), Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => by ring
      _ = ∑ z, p * H j z := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← Finset.mul_sum, hweight j z, mul_comm]
  simp only [has, hstep]
  calc ∑ θ, W p θ * ((∑ j, ∑ x, (if θ j = none then 1 else 0) * H j (fill θ x)) / 2 ^ n)
      = (∑ θ, W p θ * ∑ j, ∑ x, (if θ j = none then 1 else 0) * H j (fill θ x)) / 2 ^ n := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun θ _ => (mul_div_assoc _ _ _).symm
    _ = p * ((∑ j, ∑ x, H j x) / 2 ^ n) := by rw [key, mul_div_assoc]

end Rossman

end TrulyConcurrentDebate
