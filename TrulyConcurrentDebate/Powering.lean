module

public import TrulyConcurrentDebate.Walks
public import TrulyConcurrentDebate.CentralBinomial

/-!
# Powering

Dinur, *The PCP theorem by gap amplification*, Section 3.2: "every vertex specifies values for all
of its neighbors reachable in t/2 steps. One may think of this value as describing v’s opinion of
its neighbors’ values." Her Lemma 3.4, the amplification lemma, gives a constant `β₂` with
`UNSAT(G^t) ≥ β₂ √t · min(UNSAT(G), 1/t)`.

The construction here follows the proof of Arora and Barak (*Computational Complexity*, §22.2), in
which the walks are lazy and the vertices hold opinions on the walks of bounded length rather than
on the vertices. Write `X = Bool × M` for the steps of the lazy graph, where `(false, j)` is a loop.

* An opinion of `v` is an element of `A` for each walk of the graph of length at most `T + Δ` from
  `v` (`Short M (T + Δ)`).
* An edge of the powered graph is a vertex `v`, a type and a lazy walk `w` of length `2T + 1` from
  `v`. On an edge of the first type each step `i` of the window `T - Δ ≤ i ≤ T + Δ` that is not a
  loop is checked: the constraint on it holds for the opinion of `v` on its tail and the opinion of
  the last vertex of `w` on its head (`check`). An edge of the second type compares the opinion of
  `v` on itself with the opinion on `v` of the vertex reached by the first `T` steps of `w`.
* The copies stay at their vertices and read the opinion of the vertex on itself.

**Completeness** (`power_complete`): the opinions of a satisfying assignment satisfy every edge.

**Soundness** (`power_step`): an assignment of opinions decodes to the assignment that gives each
vertex the most common opinion on it among the ends of the lazy walks of length `T` (`decode`).
The number of non-loop steps of a lazy walk of length `k` has the binomial distribution
`Bin(k, 1/2)`, and for `|k - T| ≤ Δ ≪ √T` it is close to `Bin(T, 1/2)` (`CentralBinomial.lean`), so
the decoded value is the opinion of at least `1/(2|A|)` of the walks of every length in the window
(`agree_ge`). With `F` the violated edges of the decoded assignment and `ε` their fraction, each
step of the window is in `F` with probability `ε/2` and is then rejected with probability at least
`1/(4|A|^2)`. Two steps of the window are both in `F` with probability at most `ε^2/4 + λ^s ε/2`
(`sum_pair_le`, Dinur's Proposition 2.4), and the second moment method gives the rejection
probability `|J| min(ε, 1/|J|) / (128 |A|^4 (2 + 1/(1 - λ)))` with `|J| = 2Δ + 1`. The second
type of edge bounds the copies whose own opinion differs from the decoded value.
-/

@[expose] public section

namespace TrulyConcurrentDebate.PCPP

open Finset Expander Binomials

/-- Lists of length at most `n`: the walks along which a vertex holds opinions. -/
abbrev Short (M : Type*) (n : ℕ) := Σ k : Fin (n + 1), List.Vector M k

namespace Short

variable {M : Type*} {n : ℕ}

/-- A list as a short list; lists that are too long become the empty list. -/
def of (l : List M) : Short M n :=
  if h : l.length < n + 1 then ⟨⟨l.length, h⟩, ⟨l, rfl⟩⟩ else ⟨0, List.Vector.nil⟩

theorem toList_of {l : List M} (h : l.length ≤ n) : (of l : Short M n).2.toList = l := by
  unfold of
  rw [apply_dite (fun s : Short M n => s.2.toList)]
  simp [show l.length < n + 1 by omega]

end Short

/-- **The second moment method**: if `Z ≤ N` and `Z > 0` only where `P` holds, then
`(Σ Z)^2 ≤ #P · Σ N^2`. -/
theorem sq_sum_le_card_mul {ι : Type*} [Fintype ι] (Z N : ι → ℝ) (P : ι → Prop)
    [DecidablePred P] (hZ0 : ∀ x, 0 ≤ Z x) (hZN : ∀ x, Z x ≤ N x) (hP : ∀ x, 0 < Z x → P x) :
    (∑ x, Z x) ^ 2 ≤ (∑ x, if P x then (1 : ℝ) else 0) * ∑ x, N x ^ 2 := by
  have h₁ : ∑ x, Z x = ∑ x, (if P x then (1 : ℝ) else 0) * Z x := sum_congr rfl fun x _ => by
    by_cases hx : P x
    · simp [hx]
    · have : Z x = 0 := le_antisymm (not_lt.mp fun h => hx (hP x h)) (hZ0 x)
      simp [hx, this]
  rw [h₁]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  have h₂ : ∑ x, (if P x then (1 : ℝ) else 0) ^ 2 = ∑ x, if P x then (1 : ℝ) else 0 :=
    sum_congr rfl fun x _ => by split_ifs <;> norm_num
  rw [h₂]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_)
    (sum_nonneg fun x _ => by split_ifs <;> norm_num)
  exact pow_le_pow_left₀ (hZ0 x) (hZN x) 2

theorem sum_ite_lt_pow_le {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) (j k : ℕ) :
    ∑ k' ∈ range j, (if k < k' then lam ^ (k' - k - 1) else 0) ≤ 1 / (1 - lam) := by
  rw [← sum_filter]
  have hf : (range j).filter (fun k' => k < k') = Ico (k + 1) j := by
    ext k'
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [hf, sum_Ico_eq_sum_range]
  have e : ∀ s ∈ range (j - (k + 1)), lam ^ (k + 1 + s - k - 1) = lam ^ s := fun s _ => by
    congr 1
    omega
  rw [sum_congr rfl e, le_div_iff₀ (by linarith), geom_sum_mul_neg]
  linarith [pow_nonneg h0 (j - (k + 1))]

/-- A symmetric double sum is at most twice its part on and above the diagonal. -/
theorem sum_sum_le_two_mul (j : ℕ) (x : ℕ → ℕ → ℝ) (hx : ∀ a b, x a b = x b a)
    (h0 : ∀ a b, 0 ≤ x a b) :
    ∑ a ∈ range j, ∑ b ∈ range j, x a b ≤
      2 * ∑ a ∈ range j, ∑ b ∈ range j, if a ≤ b then x a b else 0 := by
  have h₁ : ∑ a ∈ range j, ∑ b ∈ range j, x a b =
      ∑ a ∈ range j, ∑ b ∈ range j, (if a ≤ b then x a b else 0) +
        ∑ a ∈ range j, ∑ b ∈ range j, (if b < a then x a b else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    by_cases h : a ≤ b
    · simp [h, not_lt.mpr h]
    · simp [h, lt_of_not_ge h]
  have h₂ : ∑ a ∈ range j, ∑ b ∈ range j, (if b < a then x a b else 0) ≤
      ∑ a ∈ range j, ∑ b ∈ range j, (if a ≤ b then x a b else 0) := by
    rw [sum_comm]
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    by_cases h : a < b
    · simp [h, h.le, hx]
    · simp only [h, ite_false]
      split_ifs
      · exact h0 a b
      · exact le_rfl
  linarith

/-- The arithmetic at the end of the second moment method. -/
theorem amplify_arith {j K e u c' B : ℝ} (hj : 0 < j) (hK : 0 < K) (he : 0 ≤ e) (hu : 0 ≤ u)
    (hc' : 0 ≤ c') (hB : 0 < B)
    (h : (j * (K * e) / (4 * B)) ^ 2 ≤
      u * (2 * K) * (2 * j * (K * e + j * (K * e ^ 2) + K * e * c'))) :
    j / (128 * B ^ 2 * (2 + c')) * min (2 * e) (1 / j) ≤ u := by
  rcases he.eq_or_lt with he0 | he0
  · rw [← he0, mul_zero, min_eq_left (by positivity), mul_zero]
    exact hu
  have hpos : 0 < 4 * j * K ^ 2 * e := by positivity
  have e₁ : (j * (K * e) / (4 * B)) ^ 2 = j * e / (64 * B ^ 2) * (4 * j * K ^ 2 * e) := by
    field_simp
    ring
  have e₂ : u * (2 * K) * (2 * j * (K * e + j * (K * e ^ 2) + K * e * c')) =
      u * (1 + j * e + c') * (4 * j * K ^ 2 * e) := by ring
  have h₁ : j * e / (64 * B ^ 2) ≤ u * (1 + j * e + c') :=
    le_of_mul_le_mul_right (by rw [← e₁, ← e₂]; exact h) hpos
  have hden : 0 < 1 + j * e + c' := by positivity
  have h₂ : j / (128 * B ^ 2 * (2 + c')) * min (2 * e) (1 / j) * (1 + j * e + c') ≤
      j * e / (64 * B ^ 2) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    rcases le_total (2 * e) (1 / j) with hm | hm
    · rw [min_eq_left hm]
      have : j * e ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hm hj.le
        rw [mul_one_div_cancel hj.ne'] at this
        nlinarith
      have hB2 : 0 < B ^ 2 := by positivity
      nlinarith [mul_pos hj he0, mul_pos (mul_pos hj he0) hB2]
    · rw [min_eq_right hm]
      have hje : 1 ≤ 2 * (j * e) := by
        have := mul_le_mul_of_nonneg_left hm hj.le
        rw [mul_one_div_cancel hj.ne'] at this
        nlinarith
      rw [mul_one_div_cancel hj.ne']
      have hB2 : 0 < B ^ 2 := by positivity
      have : 1 + j * e + c' ≤ 2 * (j * e) * (2 + c') := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 64 * B ^ 2)]
  exact le_of_mul_le_mul_right (h₂.trans h₁) hden

namespace RCGraph

open RGraph (nl nl_append nl_cons_true length_nl_le)

variable {V M A R : Type*} {m : ℕ} (H : RCGraph V M A R m)

/-! ### The construction -/

/-- The test of step `i` of the lazy walk `w` from `v`, for the opinions `a` of its first vertex
and `b` of its last vertex. If the step is not a loop, the constraint on it holds for the opinion
of `a` on its tail and the opinion of `b` on its head. -/
def check {n : ℕ} (v : V) (w : List (Bool × M)) (i : ℕ) (a b : Short M n → A) : Bool :=
  match w.drop i with
  | (true, j) :: suf =>
    H.con (H.walk v (nl (w.take i)), j) (a (.of (nl (w.take i))))
      (b (.of (H.revWalk (H.head (H.walk v (nl (w.take i)), j)) (nl suf))))
  | _ => true

/-- **Powering** (Dinur, Section 3.2, in the form of Arora and Barak). The vertices hold opinions
on the walks of length at most `T + Δ`. The edges are lazy walks of length `2T + 1` of two types:
the first checks the steps of the window `[T - Δ, T + Δ]`, the second compares the opinions of the
two ends of the first `T` steps on the first vertex. -/
def power [DecidableEq A] (T Δ : ℕ) :
    CGraph V (V × Bool × (Fin (2 * T + 1) → Bool × M)) (Short M (T + Δ) → A) R m where
  src e := e.1
  tgt e := H.walk e.1 (nl (bif e.2.1 then (List.ofFn e.2.2).take T else List.ofFn e.2.2))
  con e a b := bif e.2.1 then
      decide (a (.of []) = b (.of (H.revWalk e.1 (nl ((List.ofFn e.2.2).take T)))))
    else (List.range (2 * Δ + 1)).all fun k => H.check e.1 (List.ofFn e.2.2) (T - Δ + k) a b
  slot := H.slot
  ext j a := H.ext j (a (.of []))

/-- The opinions of an assignment: the values it gives the ends of the walks. -/
def opinions {n : ℕ} (σ : V → A) (v : V) (s : Short M n) : A := σ (H.walk v s.2.toList)

theorem opinions_of {n : ℕ} (σ : V → A) (v : V) {l : List M} (h : l.length ≤ n) :
    H.opinions σ v (.of l : Short M n) = σ (H.walk v l) := by
  rw [opinions, Short.toList_of h]

/-- The end of a lazy walk through the non-loop step `i`. -/
theorem walk_nl_of_drop {v : V} {w : List (Bool × M)} {i : ℕ} {j : M} {suf : List (Bool × M)}
    (h : w.drop i = (true, j) :: suf) :
    H.walk v (nl w) = H.walk (H.head (H.walk v (nl (w.take i)), j)) (nl suf) := by
  conv_lhs => rw [← List.take_append_drop i w, h]
  rw [nl_append, nl_cons_true, RGraph.walk_append, RGraph.walk_cons]

theorem length_of_drop {w : List (Bool × M)} {i : ℕ} {x : Bool × M} {suf : List (Bool × M)}
    (h : w.drop i = x :: suf) : suf.length + 1 = w.length - i := by
  have := congrArg List.length h
  simp only [List.length_drop, List.length_cons] at this
  omega

/-! ### Completeness -/

/-- **Completeness**: the opinions of an assignment that satisfies every constraint satisfy every
constraint of the powered graph, and the copies keep their values. -/
theorem power_complete [DecidableEq A] [Fintype V] [Fintype M] [Fintype R] {T Δ : ℕ}
    (hΔ : Δ ≤ T) (σ : V → A) (hσ : H.toC.unsat σ = 0) (w : Fin m → Bool) :
    (H.power T Δ).unsat (H.opinions σ) = 0 ∧
      (H.power T Δ).dist (H.opinions σ) w = H.toC.dist σ w := by
  rw [CGraph.unsat_eq_zero_iff] at hσ
  refine ⟨((H.power T Δ).unsat_eq_zero_iff).mpr ?_, ?_⟩
  · rintro ⟨v, b, p⟩
    cases b
    · simp only [CGraph.holds, power, Bool.cond_false, List.all_eq_true, List.mem_range]
      intro k hk
      unfold check
      split
      · rename_i j suf h
        have hlen := length_of_drop h
        simp only [List.length_ofFn] at hlen
        have h₁ : (nl ((List.ofFn p).take (T - Δ + k))).length ≤ T + Δ :=
          (length_nl_le _).trans (by simp; omega)
        have h₂ : (H.revWalk (H.head (H.walk v (nl ((List.ofFn p).take (T - Δ + k))), j))
            (nl suf)).length ≤ T + Δ := by
          rw [RGraph.length_revWalk]
          exact (length_nl_le _).trans (by omega)
        rw [H.opinions_of σ _ h₁, H.opinions_of σ _ h₂, H.walk_nl_of_drop h,
          RGraph.walk_revWalk]
        exact hσ (_, j)
      · rfl
    · simp only [CGraph.holds, power, Bool.cond_true, decide_eq_true_eq]
      have h₀ : ([] : List M).length ≤ T + Δ := by simp
      have h₁ : (H.revWalk v (nl ((List.ofFn p).take T))).length ≤ T + Δ := by
        rw [RGraph.length_revWalk]
        exact (length_nl_le _).trans (by simp only [List.length_take, List.length_ofFn]; omega)
      rw [H.opinions_of σ v h₀, H.opinions_of σ _ h₁, RGraph.walk_revWalk, RGraph.walk_nil]
  · unfold CGraph.dist
    congr 1

/-! ### Opinions along walks -/

section Opinions

variable [Fintype M] [DecidableEq A] {n : ℕ} (σ' : V → Short M n → A)

/-- The number of lazy walks of length `k` from `u` whose last vertex has the opinion `a` on `u`. -/
noncomputable def agree (k : ℕ) (u : V) (a : A) : ℝ :=
  ∑ p : Fin k → Bool × M, if σ' (H.walk u (nl (List.ofFn p)))
    (.of (H.revWalk u (nl (List.ofFn p)))) = a then 1 else 0

theorem agree_nonneg (k : ℕ) (u : V) (a : A) : 0 ≤ H.agree σ' k u a :=
  sum_nonneg fun _ _ => by split_ifs <;> norm_num

theorem sum_agree [Fintype A] (k : ℕ) (u : V) :
    ∑ a, H.agree σ' k u a = (2 * Fintype.card M : ℝ) ^ k := by
  unfold agree
  rw [sum_comm]
  simp [sum_ite_eq]

/-- **The decoded assignment**: the most common opinion on `u` of the ends of the lazy walks of
length `T` from `u`. -/
noncomputable def decode [Fintype A] [Nonempty A] (T : ℕ) (u : V) : A :=
  Classical.choose ((univ : Finset A).exists_max_image (H.agree σ' T u) univ_nonempty)

theorem agree_le_decode [Fintype A] [Nonempty A] (T : ℕ) (u : V) (a : A) :
    H.agree σ' T u a ≤ H.agree σ' T u (H.decode σ' T u) :=
  (Classical.choose_spec ((univ : Finset A).exists_max_image (H.agree σ' T u)
    univ_nonempty)).2 a (mem_univ a)

theorem agree_decode_ge [Fintype A] [Nonempty A] (T : ℕ) (u : V) :
    (2 * Fintype.card M : ℝ) ^ T / Fintype.card A ≤ H.agree σ' T u (H.decode σ' T u) := by
  have hA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hA, ← H.sum_agree σ' T u]
  calc ∑ a, H.agree σ' T u a ≤ ∑ _a : A, H.agree σ' T u (H.decode σ' T u) :=
        sum_le_sum fun a _ => H.agree_le_decode σ' T u a
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

/-- The fraction of walks of the graph of length `N` from `u` whose last vertex has the opinion
`a` on `u`. -/
noncomputable def agreeFrac (u : V) (a : A) (N : ℕ) : ℝ :=
  (∑ q : Fin N → M, if σ' (H.walk u (List.ofFn q)) (.of (H.revWalk u (List.ofFn q))) = a
    then 1 else 0) / (Fintype.card M : ℝ) ^ N

theorem agreeFrac_nonneg (u : V) (a : A) (N : ℕ) : 0 ≤ H.agreeFrac σ' u a N :=
  div_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by positivity)

theorem agreeFrac_le_one [Nonempty M] (u : V) (a : A) (N : ℕ) : H.agreeFrac σ' u a N ≤ 1 := by
  rw [agreeFrac, div_le_one (by have := Fintype.card_pos (α := M); positivity)]
  calc (∑ q : Fin N → M, if σ' (H.walk u (List.ofFn q)) (.of (H.revWalk u (List.ofFn q))) = a
        then (1 : ℝ) else 0) ≤ ∑ _q : Fin N → M, (1 : ℝ) :=
        sum_le_sum fun _ _ => by split_ifs <;> norm_num
    _ = _ := by simp

/-- The opinions along lazy walks of length `k` mix those along walks of each length `N` with the
binomial weights. -/
theorem agree_eq [Nonempty M] (k : ℕ) (u : V) (a : A) :
    H.agree σ' k u a = (2 * Fintype.card M : ℝ) ^ k *
      ∑ N ∈ range (k + 1), binW k N * H.agreeFrac σ' u a N := by
  have h := RGraph.sum_nl k fun l =>
    if σ' (H.walk u l) (.of (H.revWalk u l) : Short M n) = a then (1 : ℝ) else 0
  rw [agree, h, mul_sum]
  refine sum_congr rfl fun N hN => ?_
  have hN := Nat.lt_succ_iff.mp (mem_range.mp hN)
  have hM : (0 : ℝ) < Fintype.card M := Nat.cast_pos.mpr Fintype.card_pos
  have e : (Fintype.card M : ℝ) ^ k = Fintype.card M ^ (k - N) * Fintype.card M ^ N := by
    rw [← pow_add, Nat.sub_add_cancel hN]
  rw [binW, agreeFrac, mul_pow, e]
  field_simp

/-- **Walks of nearby lengths.** For `|k - T| ≤ Δ` and `T ≥ 4 |A|^2 Δ^2 + Δ`, the decoded value is
the opinion of at least `1/(2|A|)` of the lazy walks of length `k`. -/
theorem agree_ge [Fintype A] [Nonempty A] [Nonempty M] {T Δ k : ℕ} (hΔ : 1 ≤ Δ)
    (hT : 4 * Fintype.card A ^ 2 * Δ ^ 2 + Δ ≤ T) (hk : k ≤ T + Δ) (hk' : T ≤ k + Δ) (u : V) :
    (2 * Fintype.card M : ℝ) ^ k / (2 * Fintype.card A) ≤
      H.agree σ' k u (H.decode σ' T u) := by
  set a := H.decode σ' T u
  set D : ℝ := 2 * Fintype.card M with hDdef
  have hA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hD : (0 : ℝ) < D := by
    have := Fintype.card_pos (α := M)
    positivity
  have hΔ' : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hT₁ := H.agree_decode_ge σ' T u
  rw [H.agree_eq σ' T u a] at hT₁
  set S_T := ∑ N ∈ range (T + 1), binW T N * H.agreeFrac σ' u a N
  have hS_T : 1 / (Fintype.card A : ℝ) ≤ S_T := by
    have : D ^ T * (1 / Fintype.card A) ≤ D ^ T * S_T := by rw [mul_one_div]; exact hT₁
    exact le_of_mul_le_mul_left this (pow_pos hD T)
  rw [H.agree_eq σ' k u a]
  set x : ℝ := 1 / (2 * Fintype.card A * Δ) with hx
  have hx0 : 0 ≤ x := by positivity
  have hmin : 1 ≤ x ^ 2 * (min k T + 1) := by
    have h₁ : (4 * Fintype.card A ^ 2 * Δ ^ 2 : ℝ) ≤ min k T := by
      have : 4 * Fintype.card A ^ 2 * Δ ^ 2 ≤ min k T := le_min (by omega) (by omega)
      exact_mod_cast this
    rw [hx, div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    nlinarith
  have key := sum_binW_ge hk hk' hx0 hmin (H.agreeFrac σ' u a) (H.agreeFrac_nonneg σ' u a)
    (H.agreeFrac_le_one σ' u a)
  have hΔx : (Δ : ℝ) * x = 1 / (2 * Fintype.card A) := by
    rw [hx]
    field_simp
  rw [hΔx] at key
  have e : 1 / (Fintype.card A : ℝ) - 1 / (2 * Fintype.card A) = 1 / (2 * Fintype.card A) := by
    field_simp
    ring
  have hS_k : 1 / (2 * Fintype.card A : ℝ) ≤
      ∑ N ∈ range (k + 1), binW k N * H.agreeFrac σ' u a N := by linarith
  calc D ^ k / (2 * Fintype.card A) = D ^ k * (1 / (2 * Fintype.card A)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hS_k (pow_pos hD k).le

end Opinions

/-! ### Violated steps of a walk -/

section Steps

variable {n : ℕ}

/-- The violated edges of `σ`, as the steps of the lazy graph that are not loops. -/
def violB (σ : V → A) (e : V × (Bool × M)) : Bool := e.2.1 && !H.toC.holds σ (e.1, e.2.2)

theorem violB_rot (σ : V → A) (e : V × (Bool × M)) :
    H.violB σ (H.toRGraph.lazy.rot e) = H.violB σ e := by
  obtain ⟨v, b, j⟩ := e
  cases b
  · rfl
  · change (true && !H.toC.holds σ (H.rot (v, j))) = (true && !H.toC.holds σ (v, j))
    rw [H.holds_rot]

theorem card_violB [Fintype V] [Fintype M] (σ : V → A) :
    (#{e | H.violB σ e = true} : ℝ) = Fintype.card V * Fintype.card M * H.toC.unsat σ := by
  have h := prob_mul_card fun e : V × M => !H.toC.holds σ e
  rw [Fintype.card_prod, Nat.cast_mul] at h
  rw [show (Fintype.card V : ℝ) * Fintype.card M * H.toC.unsat σ =
    H.toC.unsat σ * (Fintype.card V * Fintype.card M) by ring]
  unfold CGraph.unsat
  rw [h, natCast_card_filter, natCast_card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp [violB]

/-- Step `i` of the lazy walk `w` from `v` is a violated edge of `σ`. -/
def hitA (σ : V → A) (i : ℕ) (v : V) (w : List (Bool × M)) : Bool :=
  match w.drop i with
  | x :: _ => H.violB σ (H.toRGraph.lazy.walk v (w.take i), x)
  | [] => false

/-- Step `i` of the lazy walk `w` from `v` is a violated edge of `σ`, and the opinions of the ends
of `w` on the ends of the step are the values of `σ`. -/
def hitB [DecidableEq A] (σ' : V → Short M n → A) (σ : V → A) (i : ℕ) (v : V)
    (w : List (Bool × M)) : Bool :=
  match w.drop i with
  | x :: suf => H.violB σ (H.toRGraph.lazy.walk v (w.take i), x) &&
      decide (σ' v (.of (nl (w.take i))) = σ (H.toRGraph.lazy.walk v (w.take i))) &&
      decide (σ' (H.toRGraph.lazy.walk v w) (.of (H.revWalk (H.toRGraph.lazy.head
        (H.toRGraph.lazy.walk v (w.take i), x)) (nl suf))) =
          σ (H.toRGraph.lazy.head (H.toRGraph.lazy.walk v (w.take i), x)))
  | [] => false

theorem hitA_split (σ : V → A) (v : V) {i : ℕ} (p : List (Bool × M)) (hp : p.length = i)
    (x : Bool × M) (q : List (Bool × M)) :
    H.hitA σ i v (p ++ x :: q) = H.violB σ (H.toRGraph.lazy.walk v p, x) := by
  subst hp
  simp [hitA]

theorem hitB_split [DecidableEq A] (σ' : V → Short M n → A) (σ : V → A) (v : V) {i : ℕ}
    (p : List (Bool × M)) (hp : p.length = i) (x : Bool × M) (q : List (Bool × M)) :
    H.hitB σ' σ i v (p ++ x :: q) = (H.violB σ (H.toRGraph.lazy.walk v p, x) &&
      decide (σ' v (.of (nl p)) = σ (H.toRGraph.lazy.walk v p)) &&
      decide (σ' (H.toRGraph.lazy.walk (H.toRGraph.lazy.head (H.toRGraph.lazy.walk v p, x)) q)
        (.of (H.revWalk (H.toRGraph.lazy.head (H.toRGraph.lazy.walk v p, x)) (nl q))) =
          σ (H.toRGraph.lazy.head (H.toRGraph.lazy.walk v p, x)))) := by
  subst hp
  simp only [hitB, List.drop_left, List.take_left]
  rw [RGraph.walk_append, RGraph.walk_cons]

theorem hitA_of_hitB [DecidableEq A] (σ' : V → Short M n → A) (σ : V → A) (i : ℕ) (v : V)
    (w : List (Bool × M)) (h : H.hitB σ' σ i v w = true) : H.hitA σ i v w = true := by
  unfold hitB at h
  unfold hitA
  rcases hd : w.drop i with _ | ⟨x, suf⟩
  · simp [hd] at h
  · simp only [hd, Bool.and_eq_true] at h ⊢
    exact h.1.1

/-- A step that `hitB` finds fails the test of the step. -/
theorem check_of_hitB [DecidableEq A] (σ' : V → Short M n → A) (σ : V → A) (i : ℕ) (v : V)
    (w : List (Bool × M)) (h : H.hitB σ' σ i v w = true) :
    H.check v w i (σ' v) (σ' (H.walk v (nl w))) = false := by
  unfold hitB at h
  unfold check
  split at h
  · rename_i x suf hd
    obtain ⟨b, j⟩ := x
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
    cases b
    · simp [violB] at h₁
    · simp only [hd]
      simp only [violB, Bool.true_and, Bool.not_eq_eq_eq_not, Bool.not_true] at h₁
      rw [RGraph.walk_lazy] at h₁ h₂ h₃
      rw [RGraph.walk_lazy] at h₃
      change σ' (H.walk v (nl w)) (.of (H.revWalk (H.head (H.walk v (nl (w.take i)), j))
        (nl suf))) = σ (H.head (H.walk v (nl (w.take i)), j)) at h₃
      rw [h₂, h₃]
      exact h₁
  · exact absurd h Bool.false_ne_true

variable [Fintype V] [Fintype M] [Nonempty M]

/-- **One step of the window**: step `i` of a random lazy walk from a random vertex is a violated
edge for `2 |M|^{t-1}` times the number of violated edges of the walks. -/
theorem sum_hitA (σ : V → A) {t i : ℕ} (hi : i < t) :
    ∑ v, ∑ l : Fin t → Bool × M, (if H.hitA σ i v (List.ofFn l) then (1 : ℝ) else 0) =
      (2 * Fintype.card M : ℝ) ^ (t - 1) * #{e | H.violB σ e = true} := by
  have h₁ (v : V) : ∑ l : Fin t → Bool × M, (if H.hitA σ i v (List.ofFn l) then (1 : ℝ) else 0) =
      ∑ p : Fin i → Bool × M, ∑ x, ∑ _q : Fin (t - i - 1) → Bool × M,
        (if H.violB σ (H.toRGraph.lazy.walk v (List.ofFn p), x) then (1 : ℝ) else 0) := by
    rw [RGraph.sum_split i hi (fun l => if H.hitA σ i v l then (1 : ℝ) else 0)]
    simp only [H.hitA_split σ v _ (List.length_ofFn)]
  simp only [h₁]
  rw [RGraph.sum_step H.toRGraph.lazy (fun e => H.violB σ e = true) i (t - i - 1),
    show i + (t - i - 1) = t - 1 by omega]
  simp

/-- **Two steps of the window** are both violated edges with probability at most
`ε^2 + λ^s ε`, for the fraction `ε` of violated steps. -/
theorem sum_hitAA_le [Nonempty V] {lam : ℝ} (hlam : 0 ≤ lam)
    (hG : H.toRGraph.lazy.SpectralBound lam) (σ : V → A) {t i i' : ℕ} (hii : i < i')
    (hi' : i' < t) :
    ∑ v, ∑ l : Fin t → Bool × M, (if H.hitA σ i v (List.ofFn l) = true ∧
      H.hitA σ i' v (List.ofFn l) = true then (1 : ℝ) else 0) ≤
      (2 * Fintype.card M : ℝ) ^ (t - 2) * ((#{e | H.violB σ e = true} : ℝ) ^ 2 /
        Fintype.card V + lam ^ (i' - i - 1) * (2 * Fintype.card M) *
          #{e | H.violB σ e = true}) := by
  have h₁ (v : V) : ∑ l : Fin t → Bool × M, (if H.hitA σ i v (List.ofFn l) = true ∧
      H.hitA σ i' v (List.ofFn l) = true then (1 : ℝ) else 0) =
      ∑ p : Fin i → Bool × M, ∑ x, ∑ r : Fin (i' - i - 1) → Bool × M, ∑ y,
        ∑ _q : Fin (t - i' - 1) → Bool × M,
          (if H.violB σ (H.toRGraph.lazy.walk v (List.ofFn p), x) = true ∧
            H.violB σ (H.toRGraph.lazy.walk v (List.ofFn p ++ x :: List.ofFn r), y) = true
          then (1 : ℝ) else 0) := by
    rw [RGraph.sum_split i' hi' (fun l => if H.hitA σ i v l = true ∧
      H.hitA σ i' v l = true then (1 : ℝ) else 0)]
    rw [RGraph.sum_split i hii (fun l => ∑ y, ∑ q : Fin (t - i' - 1) → Bool × M,
      if H.hitA σ i v (l ++ y :: List.ofFn q) = true ∧
        H.hitA σ i' v (l ++ y :: List.ofFn q) = true then (1 : ℝ) else 0)]
    refine sum_congr rfl fun p _ => sum_congr rfl fun x _ => sum_congr rfl fun r _ =>
      sum_congr rfl fun y _ => sum_congr rfl fun q _ => ?_
    have hl : (List.ofFn p ++ x :: List.ofFn r).length = i' := by simp; omega
    rw [H.hitA_split σ v _ hl, List.append_assoc, List.cons_append,
      H.hitA_split σ v _ List.length_ofFn]
  simp only [h₁]
  refine (RGraph.sum_pair_le H.toRGraph.lazy hlam hG (fun e => H.violB σ e = true)
    (fun e => by rw [H.violB_rot]) i (i' - i - 1) (t - i' - 1)).trans (le_of_eq ?_)
  rw [show i + (i' - i - 1) + (t - i' - 1) = t - 2 by omega]
  simp

end Steps

/-! ### The good steps -/

section Good

variable [DecidableEq A] [Fintype V] [Fintype M] [Nonempty M] [Fintype A] [Nonempty A] {n : ℕ}
  (σ' : V → Short M n → A)

omit [Nonempty M] in
/-- **Re-rooting at the step**: read from step `i`, the two halves of a random lazy walk are
independent random lazy walks from the two ends of the step. -/
theorem sum_hitB_eq {T t i : ℕ} (hi : i < t) :
    ∑ v, ∑ l : Fin t → Bool × M,
        (if H.hitB σ' (H.decode σ' T) i v (List.ofFn l) then (1 : ℝ) else 0) =
      ∑ u, ∑ x, (if H.violB (H.decode σ' T) (u, x) then (1 : ℝ) else 0) *
        (H.agree σ' i u (H.decode σ' T u) *
          H.agree σ' (t - i - 1) (H.toRGraph.lazy.head (u, x))
            (H.decode σ' T (H.toRGraph.lazy.head (u, x)))) := by
  have h₁ (v : V) : ∑ l : Fin t → Bool × M,
      (if H.hitB σ' (H.decode σ' T) i v (List.ofFn l) then (1 : ℝ) else 0) =
      ∑ p : Fin i → Bool × M, ∑ x, ∑ q : Fin (t - i - 1) → Bool × M,
        if (H.violB (H.decode σ' T) (H.toRGraph.lazy.walk v (List.ofFn p), x) &&
          decide (σ' v (.of (nl (List.ofFn p))) =
            H.decode σ' T (H.toRGraph.lazy.walk v (List.ofFn p))) &&
          decide (σ' (H.toRGraph.lazy.walk (H.toRGraph.lazy.head
              (H.toRGraph.lazy.walk v (List.ofFn p), x)) (List.ofFn q))
            (.of (H.revWalk (H.toRGraph.lazy.head (H.toRGraph.lazy.walk v (List.ofFn p), x))
              (nl (List.ofFn q)))) =
              H.decode σ' T (H.toRGraph.lazy.head (H.toRGraph.lazy.walk v (List.ofFn p), x))))
        then (1 : ℝ) else 0 := by
    rw [RGraph.sum_split i hi (fun l => if H.hitB σ' (H.decode σ' T) i v l then (1 : ℝ) else 0)]
    simp only [H.hitB_split σ' _ v _ List.length_ofFn]
  simp only [h₁]
  rw [RGraph.sum_reroot H.toRGraph.lazy i (fun v l => ∑ x, ∑ q : Fin (t - i - 1) → Bool × M,
    if (H.violB (H.decode σ' T) (H.toRGraph.lazy.walk v l, x) &&
      decide (σ' v (.of (nl l)) = H.decode σ' T (H.toRGraph.lazy.walk v l)) &&
      decide (σ' (H.toRGraph.lazy.walk (H.toRGraph.lazy.head (H.toRGraph.lazy.walk v l, x))
          (List.ofFn q))
        (.of (H.revWalk (H.toRGraph.lazy.head (H.toRGraph.lazy.walk v l, x))
          (nl (List.ofFn q)))) =
          H.decode σ' T (H.toRGraph.lazy.head (H.toRGraph.lazy.walk v l, x))))
    then (1 : ℝ) else 0)]
  simp only [RGraph.walk_revWalk, RGraph.nl_revWalk_lazy]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [agree]
  rw [sum_mul_sum]
  simp only [mul_sum, ← RGraph.walk_lazy]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  split_ifs <;> simp_all

/-- **A good step**: step `i` of the window is a violated edge of the decoded assignment on which
both ends of the walk hold the decoded values, for at least `1/(4|A|^2)` of the violated steps. -/
theorem sum_hitB_ge {T Δ t i : ℕ} (hΔ : 1 ≤ Δ) (hT : 4 * Fintype.card A ^ 2 * Δ ^ 2 + Δ ≤ T)
    (hi : i < t) (hi₁ : i ≤ T + Δ) (hi₂ : T ≤ i + Δ) (hj₁ : t - i - 1 ≤ T + Δ)
    (hj₂ : T ≤ t - i - 1 + Δ) :
    (2 * Fintype.card M : ℝ) ^ (t - 1) / (4 * Fintype.card A ^ 2) *
        #{e | H.violB (H.decode σ' T) e = true} ≤
      ∑ v, ∑ l : Fin t → Bool × M,
        (if H.hitB σ' (H.decode σ' T) i v (List.ofFn l) then (1 : ℝ) else 0) := by
  have hc : (2 * Fintype.card M : ℝ) ^ (t - 1) / (4 * Fintype.card A ^ 2) =
      (2 * Fintype.card M : ℝ) ^ i / (2 * Fintype.card A) *
        ((2 * Fintype.card M : ℝ) ^ (t - i - 1) / (2 * Fintype.card A)) := by
    rw [div_mul_div_comm, ← pow_add, show i + (t - i - 1) = t - 1 by omega]
    ring
  rw [H.sum_hitB_eq σ' hi, natCast_card_filter, Fintype.sum_prod_type, mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  have h₁ := H.agree_ge σ' hΔ hT hi₁ hi₂ u
  have h₂ := H.agree_ge σ' hΔ hT hj₁ hj₂ (H.toRGraph.lazy.head (u, x))
  split_ifs
  · rw [hc, mul_one, one_mul]
    exact mul_le_mul h₁ h₂ (by positivity) (H.agree_nonneg _ _ _ _)
  · simp

end Good

/-! ### Soundness -/

section Sound

variable [DecidableEq A] [Fintype V] [Fintype M] [Nonempty M] [Fintype A] [Nonempty A]

omit [Fintype V] [Fintype A] [Nonempty M] [Nonempty A] in
/-- The edges of the second type from `u` that fail: those whose last vertex has another opinion on
`u` than `u` itself. -/
theorem sum_failB {T Δ : ℕ} (σ' : V → Short M (T + Δ) → A) (u : V) :
    ∑ l : Fin (2 * T + 1) → Bool × M,
        (if (H.power T Δ).holds σ' (u, true, l) = false then (1 : ℝ) else 0) =
      (2 * Fintype.card M : ℝ) ^ (T + 1) *
        ((2 * Fintype.card M : ℝ) ^ T - H.agree σ' T u (σ' u (.of []))) := by
  have h₀ (l : Fin (2 * T + 1) → Bool × M) :
      (if (H.power T Δ).holds σ' (u, true, l) = false then (1 : ℝ) else 0) =
      (fun w : List (Bool × M) => if σ' u (.of []) = σ' (H.walk u (nl (w.take T)))
        (.of (H.revWalk u (nl (w.take T)))) then (0 : ℝ) else 1) (List.ofFn l) := by
    simp only [CGraph.holds, power, Bool.cond_true]
    split_ifs <;> simp_all
  rw [sum_congr rfl fun l _ => h₀ l, RGraph.sum_split T (by omega : T < 2 * T + 1)
    (fun w : List (Bool × M) => if σ' u (.of []) = σ' (H.walk u (nl (w.take T)))
      (.of (H.revWalk u (nl (w.take T)))) then (0 : ℝ) else 1)]
  have h₁ (p : Fin T → Bool × M) (x : Bool × M) (q : Fin (2 * T + 1 - T - 1) → Bool × M) :
      (fun w : List (Bool × M) => if σ' u (.of []) = σ' (H.walk u (nl (w.take T)))
        (.of (H.revWalk u (nl (w.take T)))) then (0 : ℝ) else 1)
          (List.ofFn p ++ x :: List.ofFn q) =
      1 - if σ' (H.walk u (nl (List.ofFn p))) (.of (H.revWalk u (nl (List.ofFn p)))) =
        σ' u (.of []) then 1 else 0 := by
    simp only [List.take_left' List.length_ofFn]
    by_cases h : σ' (H.walk u (nl (List.ofFn p))) (.of (H.revWalk u (nl (List.ofFn p)))) =
      σ' u (.of [])
    · simp [h]
    · simp [h, Ne.symm h]
  simp only [h₁, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sum_sub_distrib]
  rw [agree]
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    show 2 * T + 1 - T - 1 = T by omega]
  push_cast
  ring

/-- The good steps of the window on an edge of the first type. -/
noncomputable def goodSteps {n : ℕ} (σ' : V → Short M n → A) (σ : V → A) (T Δ : ℕ)
    (x : V × (Fin (2 * T + 1) → Bool × M)) : ℝ :=
  ∑ k ∈ range (2 * Δ + 1), if H.hitB σ' σ (T - Δ + k) x.1 (List.ofFn x.2) then 1 else 0

/-- The violated steps of the window on an edge of the first type. -/
noncomputable def violSteps (σ : V → A) (T Δ : ℕ) (x : V × (Fin (2 * T + 1) → Bool × M)) : ℝ :=
  ∑ k ∈ range (2 * Δ + 1), if H.hitA σ (T - Δ + k) x.1 (List.ofFn x.2) then 1 else 0

/-- The number of edges of the first type whose steps `T - Δ + k` and `T - Δ + k'` are both
violated. -/
noncomputable def pairCount (σ : V → A) (T Δ k k' : ℕ) : ℝ :=
  ∑ v, ∑ l : Fin (2 * T + 1) → Bool × M, if H.hitA σ (T - Δ + k) v (List.ofFn l) = true ∧
    H.hitA σ (T - Δ + k') v (List.ofFn l) = true then 1 else 0

omit [Fintype V] [Fintype M] [Nonempty M] [Fintype A] [Nonempty A] in
theorem goodSteps_nonneg {n : ℕ} (σ' : V → Short M n → A) (σ : V → A) (T Δ : ℕ)
    (x : V × (Fin (2 * T + 1) → Bool × M)) : 0 ≤ H.goodSteps σ' σ T Δ x :=
  sum_nonneg fun _ _ => by split_ifs <;> norm_num

omit [Fintype V] [Fintype M] [Nonempty M] [Fintype A] [Nonempty A] in
theorem goodSteps_le {n : ℕ} (σ' : V → Short M n → A) (σ : V → A) (T Δ : ℕ)
    (x : V × (Fin (2 * T + 1) → Bool × M)) : H.goodSteps σ' σ T Δ x ≤ H.violSteps σ T Δ x :=
  sum_le_sum fun k _ => by
    by_cases h : H.hitB σ' σ (T - Δ + k) x.1 (List.ofFn x.2) = true
    · rw [ite_eq_left h, ite_eq_left (H.hitA_of_hitB σ' σ _ _ _ h)]
    · rw [ite_eq_right h]
      split_ifs <;> norm_num

omit [Fintype V] [Fintype M] [Nonempty M] [Fintype A] [Nonempty A] in
/-- An edge of the first type with a good step is rejected. -/
theorem holds_of_goodSteps {T Δ : ℕ} (σ' : V → Short M (T + Δ) → A) (σ : V → A)
    (x : V × (Fin (2 * T + 1) → Bool × M)) (hx : 0 < H.goodSteps σ' σ T Δ x) :
    (H.power T Δ).holds σ' (x.1, false, x.2) = false := by
  obtain ⟨k, hk, hkB⟩ : ∃ k ∈ range (2 * Δ + 1),
      H.hitB σ' σ (T - Δ + k) x.1 (List.ofFn x.2) = true := by
    by_contra hne
    push Not at hne
    have : H.goodSteps σ' σ T Δ x = 0 := sum_eq_zero fun k hk => ite_eq_right (hne k hk)
    linarith
  have hck := H.check_of_hitB σ' σ _ x.1 _ hkB
  simp only [CGraph.holds, power, Bool.cond_false]
  rw [Bool.eq_false_iff]
  intro hall
  rw [List.all_eq_true] at hall
  have := hall k (List.mem_range.mpr (mem_range.mp hk))
  rw [hck] at this
  exact Bool.false_ne_true this

omit [DecidableEq A] [Fintype A] [Nonempty A] [Nonempty M] in
/-- The square of the number of violated steps counts pairs of violated steps. -/
theorem sum_violSteps_sq (σ : V → A) (T Δ : ℕ) :
    ∑ x, H.violSteps σ T Δ x ^ 2 =
      ∑ k ∈ range (2 * Δ + 1), ∑ k' ∈ range (2 * Δ + 1), H.pairCount σ T Δ k k' := by
  simp only [violSteps, pairCount, sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k' _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => sum_congr rfl fun l _ => ?_
  split_ifs <;> simp_all

/-- **The good steps**: each of the `2Δ + 1` steps of the window is good for `1/(4|A|^2)` of the
violated edges. -/
theorem sum_goodSteps_ge {T Δ : ℕ} (hΔ : 1 ≤ Δ) (hT : 4 * Fintype.card A ^ 2 * Δ ^ 2 + Δ ≤ T)
    (σ' : V → Short M (T + Δ) → A) :
    (2 * Δ + 1 : ℝ) * ((2 * Fintype.card M : ℝ) ^ (2 * T) / (4 * Fintype.card A ^ 2) *
      #{e | H.violB (H.decode σ' T) e = true}) ≤
      ∑ x, H.goodSteps σ' (H.decode σ' T) T Δ x := by
  have hΔT : Δ ≤ T := le_trans (Nat.le_add_left _ _) hT
  have e₁ : ∑ x, H.goodSteps σ' (H.decode σ' T) T Δ x =
      ∑ k ∈ range (2 * Δ + 1), ∑ v, ∑ l : Fin (2 * T + 1) → Bool × M,
        (if H.hitB σ' (H.decode σ' T) (T - Δ + k) v (List.ofFn l) then (1 : ℝ) else 0) := by
    simp only [goodSteps]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => Fintype.sum_prod_type _
  rw [e₁]
  have hk : ∀ k ∈ range (2 * Δ + 1), (2 * Fintype.card M : ℝ) ^ (2 * T) /
      (4 * Fintype.card A ^ 2) * #{e | H.violB (H.decode σ' T) e = true} ≤
      ∑ v, ∑ l : Fin (2 * T + 1) → Bool × M,
        (if H.hitB σ' (H.decode σ' T) (T - Δ + k) v (List.ofFn l) then (1 : ℝ) else 0) :=
    fun k hk => by
      have hk' := mem_range.mp hk
      have := H.sum_hitB_ge σ' (t := 2 * T + 1) (i := T - Δ + k) hΔ hT (by omega) (by omega)
        (by omega) (by omega) (by omega)
      rwa [show 2 * T + 1 - 1 = 2 * T by omega] at this
  refine le_trans (le_of_eq ?_) (sum_le_sum hk)
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

omit [DecidableEq A] [Fintype A] [Nonempty A] in
/-- **Pairs of violated steps**, from one step of the window: Dinur's Proposition 2.4 and the
geometric series. -/
theorem pairCount_row_le [Nonempty V] {T Δ k : ℕ} {lam : ℝ} (hΔT : Δ ≤ T) (hT1 : 1 ≤ T)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hG : H.toRGraph.lazy.SpectralBound lam) (σ : V → A)
    (hk : k < 2 * Δ + 1) :
    ∑ k' ∈ range (2 * Δ + 1), (if k ≤ k' then H.pairCount σ T Δ k k' else 0) ≤
      (2 * Fintype.card M : ℝ) ^ (2 * T) * #{e | H.violB σ e = true} + (2 * Δ + 1) *
        ((2 * Fintype.card M : ℝ) ^ (2 * T - 1) *
          ((#{e | H.violB σ e = true} : ℝ) ^ 2 / Fintype.card V)) +
      (2 * Fintype.card M : ℝ) ^ (2 * T) * #{e | H.violB σ e = true} * (1 / (1 - lam)) := by
  set c : ℝ := ((#{e | H.violB σ e = true} : ℕ) : ℝ) with hc
  set D : ℝ := 2 * Fintype.card M with hD
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hD0 : 0 < D := by
    have := Fintype.card_pos (α := M)
    positivity
  have hterm : ∀ k' ∈ range (2 * Δ + 1), (if k ≤ k' then H.pairCount σ T Δ k k' else 0) ≤
      (if k = k' then D ^ (2 * T) * c else 0) +
        (D ^ (2 * T - 1) * (c ^ 2 / Fintype.card V) +
          D ^ (2 * T) * c * (if k < k' then lam ^ (k' - k - 1) else 0)) := fun k' hk' => by
    have hk'' := mem_range.mp hk'
    have hb₁ : 0 ≤ D ^ (2 * T - 1) * (c ^ 2 / Fintype.card V) := by positivity
    rcases lt_trichotomy k k' with h | rfl | h
    · have := H.sum_hitAA_le hlam0 hG σ (t := 2 * T + 1) (i := T - Δ + k)
        (i' := T - Δ + k') (by omega) (by omega)
      rw [show T - Δ + k' - (T - Δ + k) - 1 = k' - k - 1 by omega,
        show 2 * T + 1 - 2 = 2 * T - 1 by omega, ← hD, ← hc] at this
      have hpow : D ^ (2 * T - 1) * (lam ^ (k' - k - 1) * D * c) =
          D ^ (2 * T) * c * lam ^ (k' - k - 1) := by
        have e : D ^ (2 * T) = D ^ (2 * T - 1) * D := by
          rw [← pow_succ]
          congr 1
          omega
        rw [e]
        ring
      rw [ite_eq_left h.le, ite_eq_right h.ne, ite_eq_left h, zero_add]
      rw [mul_add, hpow] at this
      exact this
    · have := H.sum_hitA σ (t := 2 * T + 1) (i := T - Δ + k) (by omega)
      rw [show 2 * T + 1 - 1 = 2 * T by omega] at this
      have hXkk : H.pairCount σ T Δ k k = D ^ (2 * T) * c := by
        simp only [pairCount, and_self]
        exact this
      rw [ite_eq_left le_rfl, ite_eq_left rfl, ite_eq_right (lt_irrefl k), mul_zero, add_zero,
        hXkk]
      linarith
    · rw [ite_eq_right (not_le.mpr h), ite_eq_right h.ne', ite_eq_right (not_lt.mpr h.le),
        mul_zero, add_zero, zero_add]
      exact hb₁
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, sum_ite_eq, ite_eq_left (mem_range.mpr hk), sum_add_distrib, sum_const,
    card_range, nsmul_eq_mul, ← mul_sum]
  have hgeo := sum_ite_lt_pow_le hlam0 hlam1 (2 * Δ + 1) k
  have : 0 ≤ D ^ (2 * T) * c := by positivity
  have := mul_le_mul_of_nonneg_left hgeo this
  push_cast
  linarith

omit [DecidableEq A] [Fintype A] [Nonempty A] in
/-- **The second moment**: the expected square of the number of violated steps of the window. -/
theorem sum_violSteps_sq_le [Nonempty V] {T Δ : ℕ} {lam : ℝ} (hΔT : Δ ≤ T) (hT1 : 1 ≤ T)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hG : H.toRGraph.lazy.SpectralBound lam) (σ : V → A) :
    ∑ x, H.violSteps σ T Δ x ^ 2 ≤ 2 * ((2 * Δ + 1) *
      ((2 * Fintype.card M : ℝ) ^ (2 * T) * #{e | H.violB σ e = true} + (2 * Δ + 1) *
        ((2 * Fintype.card M : ℝ) ^ (2 * T - 1) *
          ((#{e | H.violB σ e = true} : ℝ) ^ 2 / Fintype.card V)) +
      (2 * Fintype.card M : ℝ) ^ (2 * T) * #{e | H.violB σ e = true} * (1 / (1 - lam)))) := by
  rw [H.sum_violSteps_sq]
  have hX0 : ∀ a b, 0 ≤ H.pairCount σ T Δ a b := fun a b =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hXs : ∀ a b, H.pairCount σ T Δ a b = H.pairCount σ T Δ b a := fun a b =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [and_comm]
  refine (sum_sum_le_two_mul _ _ hXs hX0).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (sum_le_sum fun k hk => H.pairCount_row_le hΔT hT1 hlam0 hlam1 hG σ
    (mem_range.mp hk)).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

omit [Fintype A] [Nonempty A] [Nonempty M] in
/-- The rejected edges of the powered graph, by type. -/
theorem power_count {T Δ : ℕ} (σ' : V → Short M (T + Δ) → A) :
    (H.power T Δ).unsat σ' * (Fintype.card V * (2 * (2 * Fintype.card M : ℝ) ^ (2 * T + 1))) =
      (∑ v, ∑ l : Fin (2 * T + 1) → Bool × M,
        (if (H.power T Δ).holds σ' (v, false, l) = false then (1 : ℝ) else 0)) +
      ∑ v, ∑ l : Fin (2 * T + 1) → Bool × M,
        (if (H.power T Δ).holds σ' (v, true, l) = false then (1 : ℝ) else 0) := by
  have h := prob_mul_card fun e : V × Bool × (Fin (2 * T + 1) → Bool × M) =>
    !(H.power T Δ).holds σ' e
  have hcard : (Fintype.card (V × Bool × (Fin (2 * T + 1) → Bool × M)) : ℝ) =
      Fintype.card V * (2 * (2 * Fintype.card M : ℝ) ^ (2 * T + 1)) := by
    simp [Fintype.card_prod]
  rw [hcard] at h
  rw [CGraph.unsat, h, natCast_card_filter, Fintype.sum_prod_type, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true]

/-- **Amplification** (Dinur, Lemma 3.4). -/
theorem power_amplify [Nonempty V] {T Δ : ℕ} {lam : ℝ} (hΔ : 1 ≤ Δ)
    (hT : 4 * Fintype.card A ^ 2 * Δ ^ 2 + Δ ≤ T) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hG : H.toRGraph.lazy.SpectralBound lam) (σ' : V → Short M (T + Δ) → A) :
    (2 * Δ + 1 : ℝ) / (128 * Fintype.card A ^ 4 * (2 + 1 / (1 - lam))) *
      min (H.toC.unsat (H.decode σ' T)) (1 / (2 * Δ + 1)) ≤ (H.power T Δ).unsat σ' := by
  have hΔT : Δ ≤ T := le_trans (Nat.le_add_left _ _) hT
  have hT1 : 1 ≤ T := le_trans hΔ hΔT
  have hN0 : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hD0 : (0 : ℝ) < 2 * Fintype.card M := by
    have := Fintype.card_pos (α := M)
    positivity
  have hu0 := (H.power T Δ).unsat_nonneg σ'
  have hcount := H.power_count σ'
  set SA := ∑ v, ∑ l : Fin (2 * T + 1) → Bool × M,
    (if (H.power T Δ).holds σ' (v, false, l) = false then (1 : ℝ) else 0)
  set SB := ∑ v, ∑ l : Fin (2 * T + 1) → Bool × M,
    (if (H.power T Δ).holds σ' (v, true, l) = false then (1 : ℝ) else 0)
  have hSB0 : 0 ≤ SB := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num
  -- the second moment method
  have hsm := sq_sum_le_card_mul (H.goodSteps σ' (H.decode σ' T) T Δ)
    (H.violSteps (H.decode σ' T) T Δ) _ (H.goodSteps_nonneg σ' _ T Δ) (H.goodSteps_le σ' _ T Δ)
    (H.holds_of_goodSteps σ' _)
  rw [Fintype.sum_prod_type (f := fun x => if (H.power T Δ).holds σ' (x.1, false, x.2) = false
    then (1 : ℝ) else 0)] at hsm
  have hZ := H.sum_goodSteps_ge hΔ hT σ'
  have hNN := H.sum_violSteps_sq_le hΔT hT1 hlam0 hlam1 hG (H.decode σ' T)
  -- the arithmetic
  set c : ℝ := ((#{e | H.violB (H.decode σ' T) e = true} : ℕ) : ℝ) with hc
  set D : ℝ := 2 * Fintype.card M with hD
  set N : ℝ := ((Fintype.card V : ℕ) : ℝ) with hN
  set K : ℝ := N * D ^ (2 * T + 1) with hK
  set e : ℝ := c / (N * D) with he
  have hK0 : 0 < K := by positivity
  have hDc : D ^ (2 * T) * c = K * e := by
    rw [hK, he, pow_succ]
    field_simp
  have hDc2 : D ^ (2 * T - 1) * (c ^ 2 / N) = K * e ^ 2 := by
    rw [hK, he, show 2 * T + 1 = 2 * T - 1 + 2 by omega, pow_add]
    field_simp
  have hεe : H.toC.unsat (H.decode σ' T) = 2 * e := by
    rw [he, hc, H.card_violB, hD, hN]
    field_simp
  have hSAu : SA ≤ (H.power T Δ).unsat σ' * (2 * K) := by
    rw [hK]
    nlinarith [hcount]
  have hZ' : (2 * Δ + 1 : ℝ) * (K * e) / (4 * Fintype.card A ^ 2) ≤
      ∑ x, H.goodSteps σ' (H.decode σ' T) T Δ x := by
    rw [← hDc]
    convert hZ using 1
    ring
  have hN' : ∑ x, H.violSteps (H.decode σ' T) T Δ x ^ 2 ≤ 2 * (2 * Δ + 1 : ℝ) *
      (K * e + (2 * Δ + 1) * (K * e ^ 2) + K * e * (1 / (1 - lam))) := by
    rw [← hDc, ← hDc2]
    convert hNN using 1
    ring
  have he0 : 0 ≤ e := by positivity
  have hZpos : 0 ≤ (2 * Δ + 1 : ℝ) * (K * e) / (4 * Fintype.card A ^ 2) := by positivity
  have hmain : ((2 * Δ + 1 : ℝ) * (K * e) / (4 * Fintype.card A ^ 2)) ^ 2 ≤
      (H.power T Δ).unsat σ' * (2 * K) * (2 * (2 * Δ + 1 : ℝ) *
        (K * e + (2 * Δ + 1) * (K * e ^ 2) + K * e * (1 / (1 - lam)))) :=
    calc ((2 * Δ + 1 : ℝ) * (K * e) / (4 * Fintype.card A ^ 2)) ^ 2
        ≤ (∑ x, H.goodSteps σ' (H.decode σ' T) T Δ x) ^ 2 := pow_le_pow_left₀ hZpos hZ' 2
      _ ≤ SA * ∑ x, H.violSteps (H.decode σ' T) T Δ x ^ 2 := hsm
      _ ≤ _ := mul_le_mul hSAu hN' (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hc' : (0 : ℝ) ≤ 1 / (1 - lam) := by
    have : 0 < 1 - lam := by linarith
    positivity
  have key := amplify_arith (j := 2 * Δ + 1) (by positivity) hK0 he0 hu0 hc'
    (by positivity : (0 : ℝ) < Fintype.card A ^ 2) hmain
  rw [hεe]
  convert key using 2
  ring

/-- **The copies** of the opinions: a copy whose vertex has another opinion on itself than the
decoded value fails half of the edges of the second type from its vertex. -/
theorem power_copies [Fintype R] {T Δ : ℕ} (hslot : Function.Injective H.slot)
    (σ' : V → Short M (T + Δ) → A) (w : Fin m → Bool) :
    (H.power T Δ).dist σ' w ≤ H.toC.dist (H.decode σ' T) w +
      4 * Fintype.card V / (m * Fintype.card R) * (H.power T Δ).unsat σ' := by
  classical
  have hD0 : (0 : ℝ) < 2 * Fintype.card M := by
    have := Fintype.card_pos (α := M)
    positivity
  have hcount := H.power_count σ'
  set SA := ∑ v, ∑ l : Fin (2 * T + 1) → Bool × M,
    (if (H.power T Δ).holds σ' (v, false, l) = false then (1 : ℝ) else 0)
  set SB := ∑ v, ∑ l : Fin (2 * T + 1) → Bool × M,
    (if (H.power T Δ).holds σ' (v, true, l) = false then (1 : ℝ) else 0) with hSB
  have hSA0 : 0 ≤ SA := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num
  set σ := H.decode σ' T with hσ
  set D : ℝ := 2 * Fintype.card M with hD
  have hbad (v : V) : (if σ' v (.of []) = σ v then (0 : ℝ) else 1) * (D ^ T / 2) ≤
      D ^ T - H.agree σ' T v (σ' v (.of [])) := by
    have hsum := H.sum_agree σ' T v
    by_cases h : σ' v (.of []) = σ v
    · rw [ite_eq_left h, zero_mul, sub_nonneg, ← hsum]
      exact single_le_sum (fun a _ => H.agree_nonneg σ' T v a) (mem_univ _)
    · rw [ite_eq_right h, one_mul]
      have h₁ := sum_le_sum_of_subset_of_nonneg (subset_univ {σ' v (.of []), σ v})
        (fun a _ _ => H.agree_nonneg σ' T v a)
      rw [sum_pair h, hsum] at h₁
      have h₂ := H.agree_le_decode σ' T v (σ' v (.of []))
      linarith
  have hSBeq : SB = D ^ (T + 1) * ∑ v, (D ^ T - H.agree σ' T v (σ' v (.of []))) := by
    rw [hSB, mul_sum]
    exact sum_congr rfl fun v _ => H.sum_failB σ' v
  have hbadc : (#{v | σ' v (.of []) ≠ σ v} : ℝ) ≤
      4 * Fintype.card V * (H.power T Δ).unsat σ' := by
    have h₁ : (#{v | σ' v (.of []) ≠ σ v} : ℝ) * (D ^ T / 2) ≤
        ∑ v, (D ^ T - H.agree σ' T v (σ' v (.of []))) := by
      rw [natCast_card_filter, sum_mul]
      refine (sum_le_sum fun v _ => ?_).trans (sum_le_sum fun v _ => hbad v)
      by_cases h : σ' v (.of []) = σ v
      · rw [ite_eq_right (not_not.mpr h), ite_eq_left h]
      · rw [ite_eq_left h, ite_eq_right h]
    have h₂ : SB ≤ (H.power T Δ).unsat σ' * (Fintype.card V * (2 * D ^ (2 * T + 1))) := by
      rw [hcount]
      linarith
    rw [hSBeq] at h₂
    have hDT : D ^ (2 * T + 1) = D ^ T * D ^ (T + 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hDT] at h₂
    have hDT0 : 0 < D ^ T * D ^ (T + 1) := by positivity
    have h₃ := mul_le_mul_of_nonneg_left h₁ (pow_pos hD0 (T + 1)).le
    have h₄ : (#{v | σ' v (.of []) ≠ σ v} : ℝ) * (D ^ T * D ^ (T + 1)) ≤
        4 * Fintype.card V * (H.power T Δ).unsat σ' * (D ^ T * D ^ (T + 1)) := by
      nlinarith
    exact le_of_mul_le_mul_right h₄ hDT0
  -- the copies of the opinions and of the decoded assignment
  have hsub : (#{jj : Fin m × R | (H.power T Δ).ext jj (σ' ((H.power T Δ).slot jj)) !=
      w jj.1} : ℝ) ≤ #{jj : Fin m × R | H.toC.ext jj (σ (H.toC.slot jj)) != w jj.1} +
        #{v | σ' v (.of []) ≠ σ v} := by
    have h₁ : #{jj : Fin m × R | (H.power T Δ).ext jj (σ' ((H.power T Δ).slot jj)) !=
        w jj.1} ≤ #{jj : Fin m × R | H.toC.ext jj (σ (H.toC.slot jj)) != w jj.1} +
          #{jj : Fin m × R | σ' (H.slot jj) (.of []) ≠ σ (H.slot jj)} := by
      refine (card_le_card fun jj hjj => ?_).trans (card_union_le _ _)
      simp only [mem_filter, mem_univ, true_and, mem_union] at hjj ⊢
      by_cases h : σ' (H.slot jj) (.of []) = σ (H.slot jj)
      · left
        simpa [power, RCGraph.toC, h] using hjj
      · exact Or.inr h
    have h₂ : #{jj : Fin m × R | σ' (H.slot jj) (.of []) ≠ σ (H.slot jj)} ≤
        #{v | σ' v (.of []) ≠ σ v} :=
      card_le_card_of_injOn H.slot (fun jj hjj => by simpa using hjj)
        (fun a _ b _ hab => hslot hab)
    exact_mod_cast h₁.trans (Nat.add_le_add_left h₂ _)
  have hd' := prob_mul_card fun jj : Fin m × R =>
    (H.power T Δ).ext jj (σ' ((H.power T Δ).slot jj)) != w jj.1
  have hd := prob_mul_card fun jj : Fin m × R => H.toC.ext jj (σ (H.toC.slot jj)) != w jj.1
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hd' hd
  unfold CGraph.dist
  rcases Nat.eq_zero_or_pos (m * Fintype.card R) with h0 | h0
  · have : (m : ℝ) * Fintype.card R = 0 := by exact_mod_cast h0
    rw [this, div_zero, zero_mul, add_zero]
    have hz : prob (fun jj : Fin m × R =>
        (H.power T Δ).ext jj (σ' ((H.power T Δ).slot jj)) != w jj.1) = 0 := by
      unfold prob
      rw [Fintype.card_prod, Fintype.card_fin, h0, Nat.cast_zero, div_zero]
    rw [hz]
    exact prob_nonneg _
  · have hpos : (0 : ℝ) < m * Fintype.card R := by exact_mod_cast h0
    rw [← mul_le_mul_iff_of_pos_right hpos, add_mul, hd', hd]
    have : 4 * (Fintype.card V : ℝ) / (m * Fintype.card R) * (H.power T Δ).unsat σ' *
        (m * Fintype.card R) = 4 * Fintype.card V * (H.power T Δ).unsat σ' := by
      rw [mul_right_comm, div_mul_cancel₀ _ hpos.ne']
    rw [this]
    linarith [hsub, hbadc]

/-- **Powering amplifies the violations** (Dinur, Lemma 3.4, with the gain `|J| = 2Δ + 1` in
place of `√t`). Each assignment of opinions decodes to the assignment of the most common opinions
on the vertices. Its violated edges, capped at `1/(2Δ + 1)`, grow by the factor
`(2Δ + 1) / (128 |A|^4 (2 + 1/(1 - λ)))` in the powered graph, and the copies of the opinions are
at most `4 |V| / (m |R|)` times the new violations farther from any input than those of the
decoded assignment. -/
theorem power_step [Nonempty V] [Fintype R] {T Δ : ℕ} {lam : ℝ} (hΔ : 1 ≤ Δ)
    (hT : 4 * Fintype.card A ^ 2 * Δ ^ 2 + Δ ≤ T) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hG : H.toRGraph.lazy.SpectralBound lam) (hslot : Function.Injective H.slot)
    (σ' : V → Short M (T + Δ) → A) :
    ∃ σ : V → A, (2 * Δ + 1 : ℝ) / (128 * Fintype.card A ^ 4 * (2 + 1 / (1 - lam))) *
        min (H.toC.unsat σ) (1 / (2 * Δ + 1)) ≤ (H.power T Δ).unsat σ' ∧
      ∀ w, (H.power T Δ).dist σ' w ≤ H.toC.dist σ w +
        4 * Fintype.card V / (m * Fintype.card R) * (H.power T Δ).unsat σ' :=
  ⟨H.decode σ' T, H.power_amplify hΔ hT hlam0 hlam1 hG σ', H.power_copies hslot σ'⟩

end Sound

end RCGraph

end TrulyConcurrentDebate.PCPP
