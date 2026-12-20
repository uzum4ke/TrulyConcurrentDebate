module

public import TrulyConcurrentDebate.Margulis

/-!
# Expanders of every size

Dinur's degree reduction needs an expander on every number of vertices (her Lemma 2.2). Her proof
gets them from a family of special sizes: "For n = 2^k − n0 (n0 < 2^{k−1}), one can, for example,
merge n0 pairs of vertices. To make this graph regular one can add arbitrary edges to the non-merged
vertices. Clearly, the edge expansion is maintained up to a constant factor."

Here the special sizes are the squares `c²` of the Margulis–Gabber–Galil graphs. For `k` vertices,
`c` is the least number with `k ≤ c²`, so that `c² ≤ 4k`. The vertices `0, …, c² - 1` of the square
are merged into `k` classes by their remainder mod `k`, so each class has at most four of them. A
vertex of the folded graph has the eight edges of each vertex in its class; the ports of missing
class members are loops. `fold_cut` is the edge expansion: a set `S` of at most half the vertices
has at least `7|S|/80` directed edges leaving it.
-/

@[expose] public section

namespace TrulyConcurrentDebate.Expander.Margulis

open Finset

/-- The side of the square for `k` vertices: the least `c` with `k ≤ c²`. -/
def side (k : ℕ) : ℕ := Nat.sqrt (k - 1) + 1

instance (k : ℕ) : NeZero (side k) := ⟨Nat.succ_ne_zero _⟩

theorem le_side_mul (k : ℕ) : k ≤ side k * side k := by
  have h := Nat.lt_succ_sqrt (k - 1)
  simp only [Nat.succ_eq_add_one] at h
  unfold side
  generalize (Nat.sqrt (k - 1) + 1) * (Nat.sqrt (k - 1) + 1) = c at h ⊢
  omega

theorem side_mul_le {k : ℕ} (hk : 0 < k) : side k * side k ≤ 4 * k := by
  have h₁ := Nat.sqrt_le (k - 1)
  have h₂ := Nat.sqrt_le_self (k - 1)
  unfold side
  have : (Nat.sqrt (k - 1) + 1) * (Nat.sqrt (k - 1) + 1) =
      Nat.sqrt (k - 1) * Nat.sqrt (k - 1) + 2 * Nat.sqrt (k - 1) + 1 := by ring
  rw [this]
  generalize Nat.sqrt (k - 1) * Nat.sqrt (k - 1) = q at h₁ ⊢
  omega

/-- The vertices of the square numbered `0, …, c² - 1`. -/
def code (k : ℕ) : Pt (side k) ≃ Fin (side k * side k) :=
  ((ZMod.finEquiv (side k)).symm.toEquiv.prodCongr (ZMod.finEquiv (side k)).symm.toEquiv).trans
    finProdFinEquiv

theorem step_partner {n : ℕ} (i : Fin 8) (z : Pt n) : step (partner i) (step i z) = z :=
  congrArg Prod.fst ((graph n).rot_rot (z, i))

theorem partner_partner (i : Fin 8) : partner (partner i) = i := by
  fin_cases i <;> rfl

theorem div_lt_four {k : ℕ} (hk : 0 < k) (j : Fin (side k * side k)) : j.val / k < 4 :=
  Nat.div_lt_of_lt_mul (lt_of_lt_of_le j.isLt (by linarith [side_mul_le hk]))

/-- The class of a vertex of the square. -/
def fold {k : ℕ} (hk : 0 < k) (z : Pt (side k)) : Fin k := ⟨(code k z).val % k, Nat.mod_lt _ hk⟩

/-- The place of a vertex of the square in its class. -/
def quot {k : ℕ} (hk : 0 < k) (z : Pt (side k)) : Fin 4 := ⟨(code k z).val / k, div_lt_four hk _⟩

/-- **The folded rotation map.** Port `(i, l)` of `x` is edge `l` of the `i`-th member
`x + i k` of the class of `x`, or a loop if there is no such member. -/
def foldRot (k : ℕ) (e : Fin k × (Fin 4 × Fin 8)) : Fin k × (Fin 4 × Fin 8) :=
  if h : e.1.val + e.2.1.val * k < side k * side k then
    let z := step e.2.2 ((code k).symm ⟨_, h⟩)
    (fold (Nat.zero_lt_of_lt e.1.isLt) z, (quot (Nat.zero_lt_of_lt e.1.isLt) z, partner e.2.2))
  else e

theorem fold_add_quot {k : ℕ} (hk : 0 < k) (z : Pt (side k)) :
    (fold hk z).val + (quot hk z).val * k = (code k z).val := Nat.mod_add_div' _ _

theorem foldRot_lift {k : ℕ} (hk : 0 < k) (z : Pt (side k)) (l : Fin 8) :
    foldRot k (fold hk z, (quot hk z, l)) =
      (fold hk (step l z), (quot hk (step l z), partner l)) := by
  have hlt : (fold hk z).val + (quot hk z).val * k < side k * side k :=
    (fold_add_quot hk z) ▸ (code k z).isLt
  have hz : (code k).symm ⟨_, hlt⟩ = z := by
    rw [Equiv.symm_apply_eq]
    exact Fin.ext (fold_add_quot hk z)
  unfold foldRot
  split_ifs with h'
  · have hz' : (code k).symm ⟨_, h'⟩ = z := hz
    simp only [hz']
  · exact absurd hlt h'

/-- The ports that are not loops come from the square. -/
theorem eq_lift {k : ℕ} (x : Fin k) (i : Fin 4) (l : Fin 8)
    (h : x.val + i.val * k < side k * side k) :
    (x, (i, l)) = (fold (Nat.zero_lt_of_lt x.isLt) ((code k).symm ⟨_, h⟩),
      (quot (Nat.zero_lt_of_lt x.isLt) ((code k).symm ⟨_, h⟩), l)) := by
  have hk := Nat.zero_lt_of_lt x.isLt
  have hc : (code k ((code k).symm ⟨_, h⟩)).val = x.val + i.val * k := by simp
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) rfl)
  · simp only [fold, hc, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.isLt]
  · simp only [quot, hc, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt x.isLt, zero_add]

theorem foldRot_foldRot (k : ℕ) (e : Fin k × (Fin 4 × Fin 8)) : foldRot k (foldRot k e) = e := by
  obtain ⟨x, i, l⟩ := e
  by_cases h : x.val + i.val * k < side k * side k
  · rw [eq_lift x i l h, foldRot_lift, foldRot_lift, step_partner, partner_partner]
  · have h₁ : foldRot k (x, (i, l)) = (x, (i, l)) := by
      unfold foldRot
      split_ifs with h'
      · exact absurd h' h
      · rfl
    rw [h₁, h₁]

/-- **The folded Margulis–Gabber–Galil graph** on `k` vertices, regular of degree 32. -/
def foldGraph (k : ℕ) : RGraph (Fin k) (Fin 4 × Fin 8) where
  rot := foldRot k
  rot_rot := foldRot_foldRot k

/-- **Edge expansion of the folded graph**: a set of at most half the vertices has at least
`7/80` of its size in directed edges leaving it. -/
theorem fold_cut {k : ℕ} (S : Finset (Fin k)) (hS : 2 * #S ≤ k) :
    (7 / 80 : ℝ) * #S ≤ #{e : Fin k × (Fin 4 × Fin 8) | e.1 ∈ S ∧ (foldGraph k).head e ∉ S} := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have : S = ∅ := Finset.eq_empty_of_isEmpty S
    simp [this]
  set c := side k with hc
  set T : Finset (Pt c) := {z | fold hk z ∈ S} with hT
  -- the cut in the square
  have hcut := RGraph.SpectralBound.card_cut (graph c) (by norm_num) spectralBound T
  have hcard : Fintype.card (Pt c) = c * c := by simp [Pt, ZMod.card]
  rw [hcard, Fintype.card_fin] at hcut
  -- it lifts to the folded graph
  have hlift : #{e : Pt c × Fin 8 | e.1 ∈ T ∧ (graph c).head e ∉ T} ≤
      #{e : Fin k × (Fin 4 × Fin 8) | e.1 ∈ S ∧ (foldGraph k).head e ∉ S} := by
    refine card_le_card_of_injOn (fun e => (fold hk e.1, (quot hk e.1, e.2))) ?_ ?_
    · intro e he
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, hT, mem_filter] at he ⊢
      refine ⟨he.1, ?_⟩
      change (foldRot k (fold hk e.1, (quot hk e.1, e.2))).1 ∉ S
      rw [foldRot_lift]
      exact he.2
    · intro e _ e' _ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨h₁, h₂, h₃⟩ := he
      refine Prod.ext ((code k).injective (Fin.ext ?_)) h₃
      rw [← fold_add_quot hk, ← fold_add_quot hk, h₁, h₂]
  -- the classes of `S` and of its complement are at least as large
  have hemb (x : Fin k) : (x.val : ℕ) < c * c := lt_of_lt_of_le x.isLt (le_side_mul k)
  have hfold (x : Fin k) : fold hk ((code k).symm ⟨x.val, hemb x⟩) = x := by
    refine Fin.ext ?_
    simp [fold, Nat.mod_eq_of_lt x.isLt]
  have hST : #S ≤ #T := by
    refine card_le_card_of_injOn (fun x => (code k).symm ⟨x.val, hemb x⟩) ?_ ?_
    · intro x hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, hT, hfold]
      exact hx
    · intro x _ y _ h
      have := congrArg (fold hk) h
      rwa [hfold, hfold] at this
  have hST' : #Sᶜ ≤ #Tᶜ := by
    refine card_le_card_of_injOn (fun x => (code k).symm ⟨x.val, hemb x⟩) ?_ ?_
    · intro x hx
      simp only [coe_compl, Set.mem_compl_iff, mem_coe, hT, mem_filter, mem_univ, true_and,
        hfold] at hx ⊢
      exact hx
    · intro x _ y _ h
      have := congrArg (fold hk) h
      rwa [hfold, hfold] at this
  have hSc : #Sᶜ = k - #S := by rw [card_compl, Fintype.card_fin]
  have hc4 : c * c ≤ 4 * k := side_mul_le hk
  have hTc : (c * c : ℝ) ≤ 8 * #Tᶜ := by
    have : c * c ≤ 8 * #Tᶜ := by omega
    exact_mod_cast this
  have hT₀ : (#S : ℝ) ≤ #T := by exact_mod_cast hST
  have hlift' : (#{e : Pt c × Fin 8 | e.1 ∈ T ∧ (graph c).head e ∉ T} : ℝ) ≤
      #{e : Fin k × (Fin 4 × Fin 8) | e.1 ∈ S ∧ (foldGraph k).head e ∉ S} := by
    exact_mod_cast hlift
  have hcpos : (0 : ℝ) < c * c := by
    have : 0 < c := Nat.pos_of_ne_zero (NeZero.ne c)
    positivity
  push_cast at hcut
  have key : (7 / 80 : ℝ) * #S * (c * c) ≤
      (c * c) * #{e : Fin k × (Fin 4 × Fin 8) | e.1 ∈ S ∧ (foldGraph k).head e ∉ S} := by
    have h₁ : (7 / 80 : ℝ) * #S * (c * c) ≤ (1 - 73 / 80) * 8 * #T * #Tᶜ := by
      have := mul_le_mul_of_nonneg_left hTc (by positivity : (0 : ℝ) ≤ 7 / 80 * #T)
      nlinarith
    linarith [mul_le_mul_of_nonneg_left hlift' hcpos.le]
  nlinarith

end TrulyConcurrentDebate.Expander.Margulis
