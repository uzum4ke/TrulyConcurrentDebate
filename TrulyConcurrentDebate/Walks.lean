module

public import TrulyConcurrentDebate.Expanderize

/-!
# Walks for gap amplification

The bookkeeping of Dinur's powering (her Section 4) with walks given by their labels.

* `revWalk v l` is the walk back from the end of the walk `l` from `v`. Starting at the end of a
  random walk and walking back is again a random walk, which `sum_reroot` states for sums: this is
  how Dinur's analysis looks at a random walk from the middle edge outwards.
* `sum_walk`: the end of a random walk from a random vertex is a random vertex.
* `sum_ofFn_append`: a walk is a walk followed by a walk.
* In the lazy graph a walk is a walk of the original graph, its *non-lazy part* `nl l`, with loops
  in between. `sum_nl`: of a random lazy walk of length `k`, the non-lazy part has length `N` with
  the binomial probability `C(k, N) / 2^k`, and given its length it is a random walk.
-/

@[expose] public section

namespace TrulyConcurrentDebate.Expander

open Finset

namespace RGraph

variable {V L M : Type*} (G : RGraph V L)

/-! ### Walking back -/

/-- The labels of the walk back from the end of the walk `l` from `v`. -/
def revWalk : V → List L → List L
  | _, [] => []
  | v, i :: l => revWalk (G.head (v, i)) l ++ [(G.rot (v, i)).2]

@[simp] theorem revWalk_nil (v : V) : G.revWalk v [] = [] := rfl

theorem revWalk_append (v : V) (l l' : List L) :
    G.revWalk v (l ++ l') = G.revWalk (G.walk v l) l' ++ G.revWalk v l := by
  induction l generalizing v with
  | nil => simp
  | cons i l ih => simp [revWalk, ih]

@[simp] theorem length_revWalk (v : V) (l : List L) : (G.revWalk v l).length = l.length := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih => simp [revWalk, ih]

theorem head_rot (e : V × L) : G.head (G.rot e) = e.1 := by
  rw [head, G.rot_rot]

@[simp] theorem walk_revWalk (v : V) (l : List L) : G.walk (G.walk v l) (G.revWalk v l) = v := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    simp only [walk_cons, revWalk, walk_append, ih, walk_nil]
    exact G.head_rot (v, i)

@[simp] theorem revWalk_revWalk (v : V) (l : List L) :
    G.revWalk (G.walk v l) (G.revWalk v l) = l := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    simp only [walk_cons, revWalk, revWalk_append, walk_revWalk, ih, List.nil_append]
    rw [show ((G.head (v, i), (G.rot (v, i)).2) : V × L) = G.rot (v, i) from rfl, G.rot_rot]
    rfl

/-! ### Sums over walks -/

/-- A sum over sequences of labels as a sum over lists of the length. -/
theorem sum_ofFn_eq_sum_vector {X : Type*} [Fintype X] (a : ℕ) (f : List X → ℝ) :
    ∑ p : Fin a → X, f (List.ofFn p) = ∑ x : List.Vector X a, f x.toList := by
  rw [← (Equiv.vectorEquivFin X a).sum_comp]
  refine sum_congr rfl fun x _ => ?_
  congr 1
  conv_rhs => rw [← List.Vector.ofFn_get x]
  rw [List.Vector.toList_ofFn]
  rfl

/-- A walk is a walk followed by a walk. -/
theorem sum_ofFn_append {X : Type*} [Fintype X] (a b : ℕ) (f : List X → ℝ) :
    ∑ p : Fin (a + b) → X, f (List.ofFn p) =
      ∑ p : Fin a → X, ∑ q : Fin b → X, f (List.ofFn p ++ List.ofFn q) := by
  rw [← (Fin.appendEquiv a b).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [← List.ofFn_fin_append]
  rfl

/-- A walk is a step followed by a walk. -/
theorem sum_ofFn_succ {X : Type*} [Fintype X] (a : ℕ) (f : List X → ℝ) :
    ∑ p : Fin (a + 1) → X, f (List.ofFn p) = ∑ x : X, ∑ p : Fin a → X, f (x :: List.ofFn p) := by
  rw [← (Fin.consEquiv fun _ => X).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv, List.ofFn_succ]

/-- **Re-rooting**: a random walk from a random vertex, read backwards from its end, is a random
walk from a random vertex. -/
theorem sum_reroot [Fintype V] [Fintype L] (a : ℕ) (g : V → List L → ℝ) :
    ∑ v, ∑ p : Fin a → L, g v (List.ofFn p) =
      ∑ v, ∑ p : Fin a → L, g (G.walk v (List.ofFn p)) (G.revWalk v (List.ofFn p)) := by
  have h₁ (v : V) : ∑ p : Fin a → L, g v (List.ofFn p) = ∑ x : List.Vector L a, g v x.toList :=
    sum_ofFn_eq_sum_vector a (g v)
  have h₂ (v : V) : ∑ p : Fin a → L, g (G.walk v (List.ofFn p)) (G.revWalk v (List.ofFn p)) =
      ∑ x : List.Vector L a, g (G.walk v x.toList) (G.revWalk v x.toList) :=
    sum_ofFn_eq_sum_vector a fun l => g (G.walk v l) (G.revWalk v l)
  simp only [h₁, h₂]
  let Φ : V × List.Vector L a → V × List.Vector L a := fun x =>
    (G.walk x.1 x.2.toList, ⟨G.revWalk x.1 x.2.toList, by simp⟩)
  have hΦ : Function.Involutive Φ := by
    rintro ⟨v, x⟩
    simp only [Φ, List.Vector.toList_mk, walk_revWalk, revWalk_revWalk]
    rfl
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
    ← Equiv.sum_comp (Function.Involutive.toPerm Φ hΦ)]
  rfl

/-- **The end of a random walk from a random vertex is a random vertex.** -/
theorem sum_walk [Fintype V] [Fintype L] [Nonempty L] (a : ℕ) (f : V → ℝ) :
    ∑ v, ∑ p : Fin a → L, f (G.walk v (List.ofFn p)) = Fintype.card L ^ a * ∑ v, f v := by
  have hL : (Fintype.card L : ℝ) ^ a ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have h (v : V) : ∑ p : Fin a → L, f (G.walk v (List.ofFn p)) =
      Fintype.card L ^ a * (G.avg^[a] f) v := by
    rw [avg_iterate_eq]
    field_simp
  simp only [h, ← mul_sum, sum_avg_iterate]

/-! ### Lazy walks -/

/-- The non-lazy part of a walk in the lazy graph. -/
def nl : List (Bool × M) → List M := List.filterMap fun x => if x.1 then some x.2 else none

@[simp] theorem nl_nil : nl ([] : List (Bool × M)) = [] := rfl

@[simp] theorem nl_cons_false (i : M) (l : List (Bool × M)) : nl ((false, i) :: l) = nl l := rfl

@[simp] theorem nl_cons_true (i : M) (l : List (Bool × M)) : nl ((true, i) :: l) = i :: nl l := rfl

theorem nl_append (l l' : List (Bool × M)) : nl (l ++ l') = nl l ++ nl l' :=
  List.filterMap_append

theorem length_nl_le (l : List (Bool × M)) : (nl l).length ≤ l.length :=
  List.length_filterMap_le _ _

variable (H : RGraph V M)

/-- A walk in the lazy graph ends where its non-lazy part ends. -/
theorem walk_lazy (v : V) (l : List (Bool × M)) : H.lazy.walk v l = H.walk v (nl l) := by
  induction l generalizing v with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨b, i⟩ := x
    cases b
    · exact ih v
    · exact ih _

/-- Walking back in the lazy graph walks back along the non-lazy part. -/
theorem nl_revWalk_lazy (v : V) (l : List (Bool × M)) :
    nl (H.lazy.revWalk v l) = H.revWalk v (nl l) := by
  induction l generalizing v with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨b, i⟩ := x
    cases b
    · have e : H.lazy.revWalk v ((false, i) :: l) = H.lazy.revWalk v l ++ [(false, i)] := rfl
      rw [e, nl_append, ih]
      simp only [nl_cons_false, nl_nil, List.append_nil]
    · have e : H.lazy.revWalk v ((true, i) :: l) =
          H.lazy.revWalk (H.head (v, i)) l ++ [(true, (H.rot (v, i)).2)] := rfl
      rw [e, nl_append, ih]
      simp only [nl_cons_true, nl_nil]
      rfl

/-- Pascal's rule in a sum. -/
theorem pascal_sum (k : ℕ) (c : ℝ) (S : ℕ → ℝ) :
    ∑ N ∈ range (k + 1), (k.choose N : ℝ) * c ^ (k - N) * S (N + 1) +
      c * ∑ N ∈ range (k + 1), (k.choose N : ℝ) * c ^ (k - N) * S N =
    ∑ N ∈ range (k + 2), ((k + 1).choose N : ℝ) * c ^ (k + 1 - N) * S N := by
  rw [sum_range_succ' _ (k + 1),
    sum_range_succ' (fun N => (k.choose N : ℝ) * c ^ (k - N) * S N) k]
  have h₁ : ∀ N ∈ range (k + 1), ((k + 1).choose (N + 1) : ℝ) * c ^ (k + 1 - (N + 1)) *
      S (N + 1) = (k.choose N : ℝ) * c ^ (k - N) * S (N + 1) +
        (k.choose (N + 1) : ℝ) * c ^ (k - N) * S (N + 1) := fun N _ => by
    rw [Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right]
    ring
  rw [sum_congr rfl h₁, sum_add_distrib,
    sum_range_succ (fun N => (k.choose (N + 1) : ℝ) * c ^ (k - N) * S (N + 1)) k,
    Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul, add_zero, mul_add, mul_sum]
  have h₂ : ∀ N ∈ range k, c * ((k.choose (N + 1) : ℝ) * c ^ (k - (N + 1)) * S (N + 1)) =
      (k.choose (N + 1) : ℝ) * c ^ (k - N) * S (N + 1) := fun N hN => by
    have := mem_range.mp hN
    rw [show k - N = k - (N + 1) + 1 by omega, pow_succ]
    ring
  rw [sum_congr rfl h₂]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_succ]
  ring

/-- **The non-lazy part of a random lazy walk.** Of the `2^k` choices of which steps are lazy,
`C(k, N)` give a non-lazy part of length `N`, and given them it is a random walk. -/
theorem sum_nl [Fintype M] (k : ℕ) (φ : List M → ℝ) :
    ∑ p : Fin k → Bool × M, φ (nl (List.ofFn p)) =
      ∑ N ∈ range (k + 1), (k.choose N : ℝ) * (Fintype.card M : ℝ) ^ (k - N) *
        ∑ q : Fin N → M, φ (List.ofFn q) := by
  induction k generalizing φ with
  | zero => simp
  | succ k ih =>
    rw [sum_ofFn_succ k (fun l => φ (nl l)), Fintype.sum_prod_type, Fintype.sum_bool]
    have hT (i : M) : ∑ p : Fin k → Bool × M, φ (nl ((true, i) :: List.ofFn p)) =
        ∑ N ∈ range (k + 1), (k.choose N : ℝ) * (Fintype.card M : ℝ) ^ (k - N) *
          ∑ q : Fin N → M, φ (i :: List.ofFn q) := ih fun l => φ (i :: l)
    have hF (i : M) : ∑ p : Fin k → Bool × M, φ (nl ((false, i) :: List.ofFn p)) =
        ∑ N ∈ range (k + 1), (k.choose N : ℝ) * (Fintype.card M : ℝ) ^ (k - N) *
          ∑ q : Fin N → M, φ (List.ofFn q) := ih φ
    simp only [hT, hF, sum_const, card_univ, nsmul_eq_mul]
    rw [sum_comm]
    simp only [← mul_sum]
    have hS (N : ℕ) : ∑ x : M, ∑ q : Fin N → M, φ (x :: List.ofFn q) =
        ∑ q : Fin (N + 1) → M, φ (List.ofFn q) := (sum_ofFn_succ N φ).symm
    simp only [hS]
    exact pascal_sum k _ fun N => ∑ q : Fin N → M, φ (List.ofFn q)

/-! ### Steps of a random walk -/

/-- A walk is a walk, a step and a walk. -/
theorem sum_split {X : Type*} [Fintype X] {n : ℕ} (i : ℕ) (hi : i < n) (φ : List X → ℝ) :
    ∑ w : Fin n → X, φ (List.ofFn w) =
      ∑ p : Fin i → X, ∑ x : X, ∑ q : Fin (n - i - 1) → X,
        φ (List.ofFn p ++ x :: List.ofFn q) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = i + (k + 1) := ⟨n - i - 1, by omega⟩
  rw [sum_ofFn_append]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_ofFn_succ k (fun l => φ (List.ofFn p ++ l))]
  have : i + (k + 1) - i - 1 = k := by omega
  rw [this]

variable {X : Type*} (K : RGraph V X)

/-- **One step of a random walk** is a random directed edge. -/
theorem sum_step [Fintype V] [Fintype X] [Nonempty X] (F : V × X → Prop) [DecidablePred F]
    (a b : ℕ) :
    ∑ v, ∑ p : Fin a → X, ∑ x, ∑ _q : Fin b → X,
      (if F (K.walk v (List.ofFn p), x) then (1 : ℝ) else 0) =
    Fintype.card X ^ (a + b) * #{e | F e} := by
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, ← mul_sum,
    Nat.cast_pow]
  rw [K.sum_walk a fun u => ∑ x, if F (u, x) then (1 : ℝ) else 0, natCast_card_filter,
    ← Fintype.sum_prod_type', pow_add]
  ring

/-- **Two steps of a random walk** (Dinur, Proposition 2.4): the probability that the steps `a`
and `a + s + 1` of a random walk both lie in a set `F` of directed edges closed under reversal,
of density `ε`, is at most `ε^2 + λ^s ε`. -/
theorem sum_pair_le [Fintype V] [Fintype X] [Nonempty V] [Nonempty X] {lam : ℝ} (hlam : 0 ≤ lam)
    (hK : K.SpectralBound lam) (F : V × X → Prop) [DecidablePred F]
    (hF : ∀ e, F (K.rot e) ↔ F e) (a s b : ℕ) :
    ∑ v, ∑ p : Fin a → X, ∑ x, ∑ r : Fin s → X, ∑ y, ∑ _q : Fin b → X,
      (if F (K.walk v (List.ofFn p), x) ∧ F (K.walk v (List.ofFn p ++ x :: List.ofFn r), y)
        then (1 : ℝ) else 0) ≤
    Fintype.card X ^ (a + s + b) * ((#{e | F e} : ℝ) ^ 2 / Fintype.card V +
      lam ^ s * Fintype.card X * #{e | F e}) := by
  classical
  set φ : V → ℝ := fun u => ∑ y, if F (u, y) then (1 : ℝ) else 0 with hφ
  have hX : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  -- the last steps do not matter, and the event splits
  have h₁ (v : V) (p : Fin a → X) (x : X) :
      ∑ r : Fin s → X, ∑ y, ∑ _q : Fin b → X,
        (if F (K.walk v (List.ofFn p), x) ∧ F (K.walk v (List.ofFn p ++ x :: List.ofFn r), y)
          then (1 : ℝ) else 0) =
      Fintype.card X ^ (b + s) * ((if F (K.walk v (List.ofFn p), x) then 1 else 0) *
        (K.avg^[s] φ) (K.head (K.walk v (List.ofFn p), x))) := by
    have e₁ : ∑ r : Fin s → X, ∑ y, ∑ _q : Fin b → X,
        (if F (K.walk v (List.ofFn p), x) ∧ F (K.walk v (List.ofFn p ++ x :: List.ofFn r), y)
          then (1 : ℝ) else 0) =
        Fintype.card X ^ b * ((if F (K.walk v (List.ofFn p), x) then 1 else 0) *
          ∑ r : Fin s → X, φ (K.walk (K.head (K.walk v (List.ofFn p), x)) (List.ofFn r))) := by
      simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, mul_sum, hφ, K.walk_append, K.walk_cons]
      refine sum_congr rfl fun r _ => sum_congr rfl fun y _ => ?_
      split_ifs <;> simp_all
    rw [e₁, K.avg_iterate_eq, pow_add]
    field_simp
  simp only [h₁, ← mul_sum]
  rw [K.sum_walk a fun u => ∑ x, (if F (u, x) then (1 : ℝ) else 0) * (K.avg^[s] φ) (K.head (u, x)),
    ← Fintype.sum_prod_type' (f := fun u x =>
      (if F (u, x) then (1 : ℝ) else 0) * (K.avg^[s] φ) (K.head (u, x)))]
  -- reversing the first step
  have h₂ : ∑ e : V × X, (if F e then (1 : ℝ) else 0) * (K.avg^[s] φ) (K.head e) =
      ∑ u, φ u * (K.avg^[s] φ) u := by
    rw [← K.sum_rot]
    simp only [hF, K.head_rot]
    rw [Fintype.sum_prod_type]
    simp only [hφ, sum_mul]
  rw [h₂]
  have h₃ := K.inner_avg_iterate_le hlam hK φ s
  have hsum : ∑ u, φ u = #{e | F e} := by
    rw [natCast_card_filter, ← Fintype.sum_prod_type']
  have hsq : ∑ u, φ u ^ 2 ≤ Fintype.card X * #{e | F e} := by
    rw [← hsum, mul_sum]
    refine sum_le_sum fun u _ => ?_
    have h0 : 0 ≤ φ u := sum_nonneg fun y _ => by split_ifs <;> norm_num
    have h1 : φ u ≤ Fintype.card X := by
      calc φ u ≤ ∑ _y : X, (1 : ℝ) := sum_le_sum fun y _ => by split_ifs <;> norm_num
        _ = _ := by simp
    nlinarith
  rw [hsum] at h₃
  have h₄ : (∑ u, φ u * (K.avg^[s] φ) u) ≤
      (#{e | F e} : ℝ) ^ 2 / Fintype.card V + lam ^ s * Fintype.card X * #{e | F e} := by
    have := mul_le_mul_of_nonneg_left hsq (pow_nonneg hlam s)
    linarith
  have hpos : (0 : ℝ) ≤ Fintype.card X ^ (a + s + b) := by positivity
  calc (Fintype.card X : ℝ) ^ (b + s) * ((Fintype.card X : ℝ) ^ a *
        ∑ u, φ u * (K.avg^[s] φ) u) =
      Fintype.card X ^ (a + s + b) * ∑ u, φ u * (K.avg^[s] φ) u := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₄ hpos

end RGraph

end TrulyConcurrentDebate.Expander
