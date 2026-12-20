module

public import TrulyConcurrentDebate.LayerRelation
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The bound for the universal relation

The paper cites Theorem 1 of Kapralov, Nelson, Pachocki, Wang, Woodruff and Yahyazadeh, *Optimal
lower bounds for universal relation, and for samplers and finding duplicates in streams* (2017),
for `k = 1`: a public-coin one-way protocol for the universal relation with failure probability at
most a fixed `δ < 1` uses `Ω(log² n)` bits, already when the receiver's ones are a proper subset of
the sender's and the receiver knows the sender's weight. This file proves that instance,
`UniversalRelationBound`, as `universal_relation_bound`.

The proof reduces augmented indexing to the universal relation, as in the lower bounds for this
relation.

* **Augmented indexing, by counting.** A sender holds `x ∈ [N]^m` and sends one message. A
  receiver who knows `x_j` for `j < i` guesses `x_i`. If the guesses are right on average on
  `h` coordinates, then `h log₂ N ≤ log₂(#messages) + m` (`aug_index`, `mean_mul_log_le`).
  Guessing coordinate by coordinate gives `∑_x t^(hits) = (t + N − 1)^m` for each message
  (`sum_pow_hits`), and Jensen's inequality for `exp` turns this into the bound.
* **The words.** The word `x ∈ [N]^m` with `N = 2^L` and `m = L` is written in `N 2^L ≤ n`
  coordinates. The copies `2^(L−1−i) ≤ c < 2^(L−i)` form block `i`, and the sender's word is one
  at `(x_i, c)` for every copy `c` of block `i`. At stage `i` the receiver's word keeps the copies
  of the blocks before `i`. Block `i` then has more copies in the difference than all later
  blocks together.
* **Hiding the blocks.** Both parties move their words by a common uniform permutation. A
  transposition of two coordinates of the difference shows that the receiver's output, pulled
  back, is equally likely to be any of them (`URProtocol.card_pulled_eq`). So it lies in block
  `i`, and reveals `x_i`, with probability at least half the success probability.
-/

@[expose] public section

open Real (logb)

namespace TrulyConcurrentDebate

/-! ### Augmented indexing -/

namespace UniversalRelation

section AugIndex

variable {N : ℕ}

/-- The number of coordinates that the guesses `g` get right on `x`. -/
def hits {m : ℕ} (g : Fin m → (Fin m → Fin N) → Fin N) (x : Fin m → Fin N) : ℕ :=
  (Finset.univ.filter fun i => g i x = x i).card

/-- The guess for coordinate `i` uses only the coordinates before `i`. -/
def Causal {m : ℕ} (g : Fin m → (Fin m → Fin N) → Fin N) : Prop :=
  ∀ i x x', (∀ j, j < i → x j = x' j) → g i x = g i x'

/-- Guessing coordinate by coordinate: `∑_x t^(hits g x) = (t + N − 1)^m`. -/
theorem sum_pow_hits (hN : 0 < N) (t : ℝ) : ∀ {m : ℕ} (g : Fin m → (Fin m → Fin N) → Fin N),
    Causal g → ∑ x, t ^ hits g x = (t + (N - 1)) ^ m
  | 0, g, _ => by simp [hits]
  | m + 1, g, hg => by
    set g₀ := g 0 fun _ => ⟨0, hN⟩
    have hcausal (a : Fin N) : Causal fun (i : Fin m) y => g i.succ (Fin.cons a y) := by
      intro i y y' h
      refine hg _ _ _ fun j hj => ?_
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        simp only [Fin.cons_succ]
        exact h j (Fin.succ_lt_succ_iff.mp hj)
    have key (a : Fin N) (y : Fin m → Fin N) : t ^ hits g (Fin.cons a y) =
        (if g₀ = a then t else 1) * t ^ hits (fun i y => g i.succ (Fin.cons a y)) y := by
      have h0 : g 0 (Fin.cons a y) = g₀ :=
        hg 0 _ _ fun j hj => absurd hj (Fin.not_lt_zero j)
      rw [hits, Fin.card_filter_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, h0]
      split_ifs <;> simp [hits, pow_succ, mul_comm]
    have hsum : ∑ a : Fin N, (if g₀ = a then t else 1) = t + (N - 1) := by
      have h (a : Fin N) : (if g₀ = a then t else 1) = 1 + if g₀ = a then t - 1 else 0 := by
        split_ifs <;> ring
      simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      ring
    rw [← (Fin.consEquiv fun _ => Fin N).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, key, ← Finset.mul_sum,
      fun a => sum_pow_hits hN t _ (hcausal a), hsum, pow_succ, mul_comm]

/-- **Augmented indexing.** If the receiver's guesses use only the message and the coordinates
before the one guessed, then `∑_x N^(hits) ≤ #messages · (2N)^m`. -/
theorem aug_index {m : ℕ} (hN : 0 < N) {M : Type*} (enc : (Fin m → Fin N) → M)
    (g : M → Fin m → (Fin m → Fin N) → Fin N) (hg : ∀ μ, Causal (g μ)) :
    ∑ x, (N : ℝ) ^ hits (g (enc x)) x ≤ (Set.range enc).ncard * (2 * N) ^ m := by
  classical
  have hfin : (Set.range enc).Finite := Set.finite_range enc
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  calc ∑ x, (N : ℝ) ^ hits (g (enc x)) x ≤ ∑ x, ∑ μ ∈ hfin.toFinset, (N : ℝ) ^ hits (g μ) x :=
        Finset.sum_le_sum fun x _ => Finset.single_le_sum
          (f := fun μ => (N : ℝ) ^ hits (g μ) x) (fun μ _ => by positivity) (by simp)
    _ = ∑ μ ∈ hfin.toFinset, ((N : ℝ) + (N - 1)) ^ m := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun μ _ => sum_pow_hits hN _ _ (hg μ)
    _ ≤ (Set.range enc).ncard * (2 * N) ^ m := by
        rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ hfin]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) m)
          (Nat.cast_nonneg _)

/-- Jensen's inequality for `exp`, in logarithmic form: if the `N^(c x)` average at most `B`, then
the `c x` average at most `log B / log N`. -/
theorem mean_mul_log_le {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → ℕ) {N B : ℝ} (hN : 0 < N)
    (h : ∑ x, N ^ c x ≤ B * Fintype.card ι) :
    (∑ x, (c x : ℝ)) / Fintype.card ι * Real.log N ≤ Real.log B := by
  have hι : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hJ := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun _ : ι => 1 / (Fintype.card ι : ℝ))
    (p := fun x => c x * Real.log N) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp)
    (fun _ _ => Set.mem_univ _)
  have hexp (x : ι) : Real.exp (c x * Real.log N) = N ^ c x := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hN, Real.rpow_natCast]
  simp only [smul_eq_mul, hexp, ← Finset.mul_sum] at hJ
  have hpos : 0 < ∑ x, N ^ c x := Finset.sum_pos (fun x _ => by positivity) Finset.univ_nonempty
  have hB : 0 < B := by
    by_contra hB
    have : B * Fintype.card ι ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hB) hι.le
    linarith
  rw [Real.le_log_iff_exp_le hB]
  calc Real.exp ((∑ x, (c x : ℝ)) / Fintype.card ι * Real.log N)
      = Real.exp (1 / Fintype.card ι * ∑ x, c x * Real.log N) := by
        rw [← Finset.sum_mul]
        ring_nf
    _ ≤ 1 / Fintype.card ι * ∑ x, N ^ c x := hJ
    _ ≤ B := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hι]
        exact h

end AugIndex

end UniversalRelation

open UniversalRelation

/-! ### Hiding the blocks -/

theorem Pr_uniform_mul {α : Type*} [Fintype α] [Nonempty α] (s : Set α)
    [DecidablePred (· ∈ s)] :
    Pr (uniform α) s * Fintype.card α = ∑ a, if a ∈ s then (1 : ℝ) else 0 := by
  have : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [Pr_eq_expect, expect_uniform]
  field_simp

namespace URProtocol

variable {n : ℕ} (P : URProtocol n)

/-- The receiver's output when both words are moved by `π`, pulled back by `π`. -/
def pulled (u v : Word n) (a : Equiv.Perm (Fin n) × Word P.coins) : Fin n :=
  a.1.symm (P.output a.2 (permute a.1 u) (permute a.1 v))

theorem eq_true_of_ne {u v : Word n} (hvu : ∀ k, v k = true → u k = true) {k : Fin n}
    (h : u k ≠ v k) : u k = true ∧ v k = false := by
  cases hu : u k <;> cases hv : v k <;> simp_all

/-- A transposition of two coordinates of the difference shows that the pulled-back output is
equally likely to be any coordinate where the words differ. -/
theorem card_pulled_eq {u v : Word n} (hvu : ∀ k, v k = true → u k = true) {d d' : Fin n}
    (hd : u d ≠ v d) (hd' : u d' ≠ v d') :
    (Finset.univ.filter fun a => P.pulled u v a = d).card =
      (Finset.univ.filter fun a => P.pulled u v a = d').card := by
  obtain ⟨hud, hvd⟩ := eq_true_of_ne hvu hd
  obtain ⟨hud', hvd'⟩ := eq_true_of_ne hvu hd'
  set τ := Equiv.swap d d'
  have hu : permute τ u = u := permute_swap (hud.trans hud'.symm)
  have hv : permute τ v = v := permute_swap (hvd.trans hvd'.symm)
  have key (a : Equiv.Perm (Fin n) × Word P.coins) :
      P.pulled u v (a.1 * τ, a.2) = τ (P.pulled u v a) := by
    simp only [pulled, permute_mul, hu, hv]
    rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap]
  refine Finset.card_equiv ((Equiv.mulRight τ).prodCongr (Equiv.refl _)) fun a => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change _ ↔ P.pulled u v (a.1 * τ, a.2) = d'
  rw [key]
  constructor
  · intro h
    rw [h]
    exact Equiv.swap_apply_left d d'
  · intro h
    rw [← Equiv.swap_apply_left d d'] at h
    exact τ.injective h

/-- The pulled-back output lies in a set `A` of coordinates of the difference with probability
`|A|` times that of any one of them. -/
theorem card_pulled_mem {u v : Word n} (hvu : ∀ k, v k = true → u k = true) {A : Finset (Fin n)}
    (hA : ∀ k ∈ A, u k ≠ v k) {d : Fin n} (hd : u d ≠ v d) :
    (Finset.univ.filter fun a => P.pulled u v a ∈ A).card =
      A.card * (Finset.univ.filter fun a => P.pulled u v a = d).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (s := Finset.univ.filter fun a => P.pulled u v a ∈ A)
    (t := A) (f := P.pulled u v) fun a ha => by simpa using ha]
  rw [Finset.sum_congr rfl fun k hk => ?_, Finset.sum_const, smul_eq_mul]
  rw [Finset.filter_filter]
  rw [show (Finset.univ.filter fun a => P.pulled u v a ∈ A ∧ P.pulled u v a = k) =
      Finset.univ.filter fun a => P.pulled u v a = k from
    Finset.filter_congr fun a _ => ⟨fun h => h.2, fun h => ⟨h ▸ hk, h⟩⟩]
  exact P.card_pulled_eq hvu (hA k hk) hd

/-- The protocol succeeds on a fraction `1 − δ` of the draws of the permutation and the coins. -/
theorem le_card_success {δ : ℝ} (hP : ∀ x y : Word n, x ≠ y → (∀ i, y i = true → x i = true) →
      Pr (uniform (Word P.coins)) {ρ | x (P.output ρ x y) = y (P.output ρ x y)} ≤ δ)
    {u v : Word n} (hne : u ≠ v) (hvu : ∀ k, v k = true → u k = true) :
    (1 - δ) * Fintype.card (Equiv.Perm (Fin n) × Word P.coins) ≤
      (Finset.univ.filter fun a => u (P.pulled u v a) ≠ v (P.pulled u v a)).card := by
  classical
  rw [Finset.natCast_card_filter, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  have hπ (π : Equiv.Perm (Fin n)) : (1 - δ) * Fintype.card (Word P.coins) ≤
      ∑ ρ : Word P.coins,
        if u (P.pulled u v (π, ρ)) ≠ v (P.pulled u v (π, ρ)) then (1 : ℝ) else 0 := by
    have hne' : permute π u ≠ permute π v := fun h => hne (funext fun k => by
      simpa using congrFun h (π k))
    have h := hP (permute π u) (permute π v) hne' fun k hk => hvu _ hk
    have hc := Pr_uniform_mul
      {ρ | permute π u (P.output ρ (permute π u) (permute π v)) =
        permute π v (P.output ρ (permute π u) (permute π v))}
    have hsplit (ρ : Word P.coins) :
        (if u (P.pulled u v (π, ρ)) ≠ v (P.pulled u v (π, ρ)) then (1 : ℝ) else 0) = 1 -
          if ρ ∈ {ρ | permute π u (P.output ρ (permute π u) (permute π v)) =
            permute π v (P.output ρ (permute π u) (permute π v))} then 1 else 0 := by
      simp only [Set.mem_ofPred_eq]
      split_ifs <;> simp_all [pulled, permute]
    rw [Finset.sum_congr rfl fun ρ _ => hsplit ρ, Finset.sum_sub_distrib, ← hc,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have : Pr (uniform (Word P.coins)) _ * Fintype.card (Word P.coins) ≤
        δ * Fintype.card (Word P.coins) := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
    linarith
  calc (1 - δ) * ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) * Fintype.card (Word P.coins))
      = ∑ _π : Equiv.Perm (Fin n), (1 - δ) * (Fintype.card (Word P.coins) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ _ := Finset.sum_le_sum fun π _ => hπ π

end URProtocol

/-! ### The words of the reduction -/

namespace UniversalRelation

section Words

/-- The copies `a ≤ c < b`. -/
def copies (L a b : ℕ) : Finset (Fin (2 ^ L)) := Finset.univ.filter fun c => a ≤ c.val ∧ c.val < b

theorem mem_copies {L a b : ℕ} {c : Fin (2 ^ L)} : c ∈ copies L a b ↔ a ≤ c.val ∧ c.val < b := by
  simp [copies]

theorem card_copies {L a b : ℕ} (hb : b ≤ 2 ^ L) : (copies L a b).card = b - a := by
  rw [← Finset.card_map Fin.valEmbedding]
  have : (copies L a b).map Fin.valEmbedding = Finset.Ico a b := by
    ext k
    simp only [copies, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact hc
    · intro hk
      exact ⟨⟨k, by omega⟩, hk, rfl⟩
  rw [this, Nat.card_Ico]

variable {n L : ℕ} (hL : 0 < L) (e : Fin (2 ^ L) × Fin (2 ^ L) ↪ Fin n)

/-- The block of copy `c`. The copies `2^(L−1−i) ≤ c < 2^(L−i)` form block `i`, so a block has
more copies than all later blocks together. -/
def block (c : ℕ) : Fin L := ⟨L - 1 - Nat.log 2 c, by omega⟩

theorem block_eq {i : Fin L} {c : ℕ} (h₁ : 2 ^ (L - 1 - i) ≤ c) (h₂ : c < 2 ^ (L - i)) :
    block hL c = i := by
  have hc : c ≠ 0 := by
    have := Nat.one_le_two_pow (n := L - 1 - i)
    omega
  have : Nat.log 2 c = L - 1 - i :=
    (Nat.log_eq_iff (Or.inr ⟨one_lt_two, hc⟩)).mpr
      ⟨h₁, by rwa [show L - 1 - i + 1 = L - i by omega]⟩
  ext
  simp only [block, this]
  omega

theorem block_lt {i c : ℕ} (h₁ : 2 ^ (L - i) ≤ c) (h₂ : c < 2 ^ L) : (block hL c).val < i := by
  have hc : c ≠ 0 := by
    have := Nat.one_le_two_pow (n := L - i)
    omega
  have h := Nat.le_log_of_pow_le one_lt_two h₁
  have h' : Nat.log 2 c < L := Nat.log_lt_of_lt_pow hc h₂
  simp only [block]
  omega

/-- Where copy `c` of the symbol of its block is placed. -/
def place (x : Fin L → Fin (2 ^ L)) (c : Fin (2 ^ L)) : Fin n := e (x (block hL c), c)

theorem place_injective (x : Fin L → Fin (2 ^ L)) : Function.Injective (place hL e x) :=
  fun _ _ h => congrArg Prod.snd (e.injective h)

/-- The sender's word: one at `(x_j, c)` for every copy `c` of every block `j`. -/
def senderWord (x : Fin L → Fin (2 ^ L)) : Word n :=
  ofFinset ((copies L 1 (2 ^ L)).image (place hL e x))

/-- The receiver's word at stage `i`: the copies of the blocks before `i`. -/
def receiverWord (x : Fin L → Fin (2 ^ L)) (i : ℕ) : Word n :=
  ofFinset ((copies L (2 ^ (L - i)) (2 ^ L)).image (place hL e x))

theorem weight_senderWord (x : Fin L → Fin (2 ^ L)) : weight (senderWord hL e x) = 2 ^ L - 1 := by
  rw [senderWord, weight_ofFinset, Finset.card_image_of_injective _ (place_injective hL e x),
    card_copies le_rfl]

theorem receiverWord_le (x : Fin L → Fin (2 ^ L)) (i : ℕ) (k : Fin n)
    (hk : receiverWord hL e x i k = true) : senderWord hL e x k = true := by
  simp only [receiverWord, senderWord, ofFinset, decide_eq_true_eq, Finset.mem_image,
    mem_copies] at hk ⊢
  obtain ⟨c, ⟨hc₁, hc₂⟩, rfl⟩ := hk
  exact ⟨c, ⟨(Nat.one_le_two_pow).trans hc₁, hc₂⟩, rfl⟩

/-- The receiver's word at stage `i` depends only on the symbols of the blocks before `i`. -/
theorem receiverWord_congr {x x' : Fin L → Fin (2 ^ L)} {i : Fin L}
    (h : ∀ j, j < i → x j = x' j) : receiverWord hL e x i = receiverWord hL e x' i := by
  unfold receiverWord
  congr 1
  refine Finset.image_congr fun c hc => ?_
  rw [Finset.mem_coe, mem_copies] at hc
  simp only [place, h _ (block_lt hL hc.1 hc.2)]

/-- The copies of block `i` lie in the difference of the two words. -/
theorem ne_of_block {x : Fin L → Fin (2 ^ L)} {i : Fin L} {c : Fin (2 ^ L)}
    (hc : c ∈ copies L (2 ^ (L - 1 - i)) (2 ^ (L - i))) :
    senderWord hL e x (place hL e x c) ≠ receiverWord hL e x i (place hL e x c) := by
  rw [mem_copies] at hc
  have h₁ : 2 ^ (L - i) ≤ 2 ^ L := Nat.pow_le_pow_right two_pos (by omega)
  simp only [senderWord, receiverWord, ofFinset, ne_eq, decide_eq_decide,
    (place_injective hL e x).mem_finset_image, mem_copies]
  have := Nat.one_le_two_pow (n := L - 1 - i)
  omega

/-- The difference of the two words at stage `i` lies in the copies below `2^(L−i)`. -/
theorem card_diff_le (x : Fin L → Fin (2 ^ L)) (i : Fin L) :
    (Finset.univ.filter fun k => senderWord hL e x k ≠ receiverWord hL e x i k).card ≤
      2 ^ (L - i) - 1 := by
  have h₁ : 2 ^ (L - i) ≤ 2 ^ L := Nat.pow_le_pow_right two_pos (by omega)
  calc _ ≤ ((copies L 1 (2 ^ (L - i))).image (place hL e x)).card := by
        refine Finset.card_le_card fun k hk => ?_
        rw [Finset.mem_filter] at hk
        obtain ⟨hs, hr⟩ := URProtocol.eq_true_of_ne (receiverWord_le hL e x i) hk.2
        simp only [senderWord, receiverWord, ofFinset, decide_eq_true_eq, decide_eq_false_iff_not,
          Finset.mem_image, mem_copies, not_exists, not_and] at hs hr ⊢
        obtain ⟨c, ⟨hc₁, hc₂⟩, rfl⟩ := hs
        refine ⟨c, ⟨hc₁, ?_⟩, rfl⟩
        by_contra h
        exact hr c ⟨by omega, hc₂⟩ rfl
    _ ≤ (copies L 1 (2 ^ (L - i))).card := Finset.card_image_le
    _ = 2 ^ (L - i) - 1 := card_copies h₁

/-- The copies of block `i` are at least half of the difference. -/
theorem card_block (x : Fin L → Fin (2 ^ L)) (i : Fin L) :
    ((copies L (2 ^ (L - 1 - i)) (2 ^ (L - i))).image (place hL e x)).card = 2 ^ (L - 1 - i) := by
  rw [Finset.card_image_of_injective _ (place_injective hL e x),
    card_copies (Nat.pow_le_pow_right two_pos (by omega)),
    show L - i = L - 1 - i + 1 by omega, pow_succ]
  omega

/-- The receiver's guess of a symbol from a coordinate: the symbol of the slot placed there. -/
noncomputable def guess (z : Fin n) : Fin (2 ^ L) :=
  open Classical in if h : ∃ p, e p = z then h.choose.1 else ⟨0, Nat.two_pow_pos L⟩

theorem guess_place (x : Fin L → Fin (2 ^ L)) (c : Fin (2 ^ L)) :
    guess e (place hL e x c) = x (block hL c) := by
  have h : ∃ p, e p = place hL e x c := ⟨_, rfl⟩
  rw [guess, dite_eq_left h]
  exact congrArg Prod.fst (e.injective h.choose_spec)

variable (P : URProtocol n)

/-- The sender's message in the reduction, for the shared draw `a` of a permutation and coins. -/
def message (a : Equiv.Perm (Fin n) × Word P.coins) (x : Fin L → Fin (2 ^ L)) : List Bool :=
  P.send a.2 (permute a.1 (senderWord hL e x))

/-- The receiver's guess of `x_i` in the reduction, from the message and the symbols before `i`. -/
noncomputable def guesses (a : Equiv.Perm (Fin n) × Word P.coins) (μ : List Bool) (i : Fin L)
    (x : Fin L → Fin (2 ^ L)) : Fin (2 ^ L) :=
  guess e (a.1.symm (P.out a.2 μ (permute a.1 (receiverWord hL e x i)) (2 ^ L - 1)))

theorem causal_guesses (a : Equiv.Perm (Fin n) × Word P.coins) (μ : List Bool) :
    Causal (guesses hL e P a μ) := fun i x x' h => by
  simp only [guesses, receiverWord_congr hL e h]

theorem guesses_message (a : Equiv.Perm (Fin n) × Word P.coins) (x : Fin L → Fin (2 ^ L))
    (i : Fin L) : guesses hL e P a (message hL e P a x) i x =
      guess e (P.pulled (senderWord hL e x) (receiverWord hL e x i) a) := by
  simp only [guesses, message, URProtocol.pulled, URProtocol.output, weight_permute,
    weight_senderWord]

/-- At every stage the receiver guesses right with probability at least half the success
probability. -/
theorem le_card_correct {δ : ℝ}
    (hP : ∀ x y : Word n, x ≠ y → (∀ i, y i = true → x i = true) →
      Pr (uniform (Word P.coins)) {ρ | x (P.output ρ x y) = y (P.output ρ x y)} ≤ δ)
    (x : Fin L → Fin (2 ^ L)) (i : Fin L) :
    (1 - δ) * Fintype.card (Equiv.Perm (Fin n) × Word P.coins) ≤
      2 * (Finset.univ.filter fun a => guesses hL e P a (message hL e P a x) i x = x i).card := by
  classical
  set u := senderWord hL e x
  set v := receiverWord hL e x i
  set A := (copies L (2 ^ (L - 1 - i)) (2 ^ (L - i))).image (place hL e x)
  set D := Finset.univ.filter fun k => u k ≠ v k
  have hvu := receiverWord_le hL e x i
  have hA : ∀ k ∈ A, u k ≠ v k := by
    intro k hk
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hk
    exact ne_of_block hL e hc
  set c₀ : Fin (2 ^ L) := ⟨2 ^ (L - 1 - i), Nat.pow_lt_pow_right one_lt_two (by omega)⟩
  have hc₀ : c₀ ∈ copies L (2 ^ (L - 1 - i)) (2 ^ (L - i)) := by
    rw [mem_copies]
    exact ⟨le_rfl, Nat.pow_lt_pow_right one_lt_two (by omega)⟩
  have hd := ne_of_block hL e (x := x) hc₀
  have hne : u ≠ v := fun h => hd (congrFun h _)
  have hD : ∀ k ∈ D, u k ≠ v k := fun k hk => (Finset.mem_filter.mp hk).2
  have h₁ := P.card_pulled_mem hvu hA hd
  have h₂ := P.card_pulled_mem hvu hD hd
  have h₃ := P.le_card_success hP hne hvu
  have hDA : D.card ≤ 2 * A.card := by
    rw [card_block hL e x i]
    have : D.card ≤ 2 ^ (L - i) - 1 := card_diff_le hL e x i
    rw [show L - i = L - 1 - i + 1 by omega, pow_succ] at this
    omega
  have hsub : (Finset.univ.filter fun a => P.pulled u v a ∈ A) ⊆
      Finset.univ.filter fun a => guesses hL e P a (message hL e P a x) i x = x i := by
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [guesses_message]
    obtain ⟨c, hc, hca⟩ := Finset.mem_image.mp ha.2
    rw [← hca, guess_place, block_eq hL (mem_copies.mp hc).1 (mem_copies.mp hc).2]
  have hsucc : (Finset.univ.filter fun a => u (P.pulled u v a) ≠ v (P.pulled u v a)) =
      Finset.univ.filter fun a => P.pulled u v a ∈ D := by
    ext a
    simp [D]
  set κ := (Finset.univ.filter fun a => P.pulled u v a = place hL e x c₀).card
  set C := (Finset.univ.filter fun a => guesses hL e P a (message hL e P a x) i x = x i).card
  rw [hsucc, h₂] at h₃
  have h₄ := Finset.card_le_card hsub
  rw [h₁] at h₄
  have h₅ : D.card * κ ≤ 2 * C :=
    (Nat.mul_le_mul_right κ hDA).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 h₄)
  calc (1 - δ) * (Fintype.card (Equiv.Perm (Fin n) × Word P.coins) : ℝ)
      ≤ ((D.card * κ : ℕ) : ℝ) := h₃
    _ ≤ ((2 * C : ℕ) : ℝ) := Nat.cast_le.mpr h₅
    _ = 2 * C := by push_cast; ring

end Words

/-! ### The bound -/

/-- `(1 − δ)/2 · L² ≤ B + 1 + L` for a protocol with messages of at most `B` bits on words of at
least `4^L` bits. -/
theorem sq_le_cost {n L : ℕ} (hL : 0 < L) (e : Fin (2 ^ L) × Fin (2 ^ L) ↪ Fin n)
    (P : URProtocol n) {δ : ℝ}
    (hP : ∀ x y : Word n, x ≠ y → (∀ i, y i = true → x i = true) →
      Pr (uniform (Word P.coins)) {ρ | x (P.output ρ x y) = y (P.output ρ x y)} ≤ δ) :
    (1 - δ) / 2 * L * L ≤ P.cost + 1 + L := by
  classical
  set Ω := Equiv.Perm (Fin n) × Word P.coins
  set X := Fin L → Fin (2 ^ L)
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hX : (Fintype.card X : ℝ) = (2 ^ L) ^ L := by
    simp [X, Fintype.card_fin]
  -- Averaging over the draws, some draw has many correct guesses.
  have htotal : ∑ _a : Ω, (1 - δ) / 2 * L * Fintype.card X ≤
      ∑ a : Ω, ∑ x : X, (hits (guesses hL e P a (message hL e P a x)) x : ℝ) := by
    simp only [hits, Finset.natCast_card_filter]
    rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc (Fintype.card Ω : ℝ) * ((1 - δ) / 2 * L * Fintype.card X)
        = ∑ _x : X, ∑ _i : Fin L, (1 - δ) / 2 * Fintype.card Ω := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ ∑ x : X, ∑ i : Fin L, ∑ a : Ω,
          if guesses hL e P a (message hL e P a x) i x = x i then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => ?_
          rw [← Finset.natCast_card_filter]
          have := le_card_correct hL e P hP x i
          linarith
      _ = ∑ x : X, ∑ a : Ω, ∑ i : Fin L,
          if guesses hL e P a (message hL e P a x) i x = x i then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
  obtain ⟨a, -, ha⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty htotal
  -- Augmented indexing with this draw.
  have hN : 0 < 2 ^ L := Nat.two_pow_pos L
  have haug := aug_index hN (message hL e P a) (guesses hL e P a) (causal_guesses hL e P a)
  have hmsg : (Set.range (message hL e P a)).ncard ≤ 2 ^ (P.cost + 1) - 1 :=
    ncard_le_of_injOn (Set.injOn_id _) (by
      rintro l ⟨x, rfl⟩
      exact length_le_maxLength (fun b : Word P.coins × Word n => P.send b.1 b.2)
        (a.2, permute a.1 (senderWord hL e x)))
  have hmsg' : ((Set.range (message hL e P a)).ncard : ℝ) ≤ 2 ^ (P.cost + 1) := by
    have : (Set.range (message hL e P a)).ncard ≤ 2 ^ (P.cost + 1) := hmsg.trans (Nat.sub_le _ _)
    exact_mod_cast this
  have hmsg₀ : (0 : ℝ) < (Set.range (message hL e P a)).ncard := by
    have : 0 < (Set.range (message hL e P a)).ncard :=
      (Set.ncard_pos (Set.finite_range _)).mpr (Set.range_nonempty _)
    exact_mod_cast this
  have hJ := mean_mul_log_le (fun x : X => hits (guesses hL e P a (message hL e P a x)) x)
    (N := ((2 ^ L : ℕ) : ℝ)) (B := (Set.range (message hL e P a)).ncard * 2 ^ L) (by positivity)
    (haug.trans_eq (by rw [hX]; push_cast; ring))
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hlogN : Real.log ((2 ^ L : ℕ) : ℝ) = L * Real.log 2 := by
    push_cast
    rw [Real.log_pow]
  have hlogB : Real.log ((Set.range (message hL e P a)).ncard * 2 ^ L) ≤
      (P.cost + 1 + L) * Real.log 2 := by
    rw [Real.log_mul hmsg₀.ne' (by positivity), Real.log_pow]
    have := Real.log_le_log hmsg₀ hmsg'
    rw [Real.log_pow] at this
    push_cast at this
    nlinarith
  rw [hlogN] at hJ
  have hmean : (1 - δ) / 2 * L ≤
      (∑ x : X, (hits (guesses hL e P a (message hL e P a x)) x : ℝ)) / Fintype.card X := by
    rw [le_div_iff₀ (by rw [hX]; positivity)]
    exact ha
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have h' : (1 - δ) / 2 * L * L * Real.log 2 ≤ (P.cost + 1 + L) * Real.log 2 :=
    calc (1 - δ) / 2 * L * L * Real.log 2 = (1 - δ) / 2 * L * (L * Real.log 2) := by ring
      _ ≤ _ * (L * Real.log 2) := mul_le_mul_of_nonneg_right hmean (by positivity)
      _ ≤ _ := hJ.trans hlogB
  exact le_of_mul_le_mul_right h' hlog2

end UniversalRelation

/-- **Kapralov, Nelson, Pachocki, Wang, Woodruff and Yahyazadeh 2017, Theorem 1, for `k = 1`.**
"For any δ bounded away from 1 and 1 ≤ k ≤ n, R^{→,pub}_δ(UR_k^⊂) = Θ(min{n, t log²(n/t)})". For
`k = 1` and a fixed `δ < 1` a public-coin one-way protocol that fails with probability at most `δ`
on every pair `y ⊊ x`, with the receiver knowing the weight of `x`, sends `Ω(log² n)` bits. The
constant is `(1 − δ)/64`.

The proof reduces augmented indexing on `L` symbols of `L` bits, with `4^L ≤ n`, and bounds
augmented indexing by counting (`sq_le_cost`). -/
theorem universal_relation_bound : UniversalRelationBound := by
  intro δ hδ
  have hs : 0 < 1 - δ := by linarith
  obtain ⟨M, hM⟩ : ∃ M : ℕ, max 1 (8 / (1 - δ)) ≤ M := ⟨⌈max 1 (8 / (1 - δ))⌉₊, Nat.le_ceil _⟩
  have hM1 : (1 : ℝ) ≤ M := (le_max_left _ _).trans hM
  have hM8 : 8 / (1 - δ) ≤ M := (le_max_right _ _).trans hM
  refine ⟨(1 - δ) / 64, by positivity, 2 ^ (2 * M), fun n hn P hP => ?_⟩
  have hn0 : n ≠ 0 := by
    have := Nat.one_le_two_pow (n := 2 * M)
    omega
  have hlog : 2 * M ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two hn
  have hM1' : 1 ≤ M := by exact_mod_cast hM1
  have hLM : M ≤ Nat.log 2 n / 2 := by omega
  have hL : 0 < Nat.log 2 n / 2 := by omega
  have hcard : Fintype.card (Fin (2 ^ (Nat.log 2 n / 2)) × Fin (2 ^ (Nat.log 2 n / 2))) ≤
      Fintype.card (Fin n) := by
    simp only [Fintype.card_prod, Fintype.card_fin, ← pow_add]
    exact (Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.pow_log_le_self 2 hn0)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hmain := sq_le_cost hL e P hP
  set L := Nat.log 2 n / 2
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  -- `log₂ n < Nat.log 2 n + 1 ≤ 2L + 2 ≤ 4L`.
  have hlogn : logb 2 n ≤ 4 * L := by
    have h₁ : (n : ℝ) < 2 ^ (Nat.log 2 n + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two n
    have h₂ : logb 2 n < Nat.log 2 n + 1 := by
      rw [Real.logb_lt_iff_lt_rpow one_lt_two (by positivity),
        show ((Nat.log 2 n : ℝ) + 1) = ((Nat.log 2 n + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
      exact h₁
    have h₃ : (Nat.log 2 n : ℝ) ≤ 2 * L + 1 := by
      exact_mod_cast (by omega : Nat.log 2 n ≤ 2 * L + 1)
    linarith
  have hlogn0 : 0 ≤ logb 2 n :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0)
  have hLM' : 8 / (1 - δ) ≤ L := hM8.trans (by exact_mod_cast hLM)
  have hsL : 8 ≤ (1 - δ) * L := by rwa [div_le_iff₀ hs, mul_comm] at hLM'
  have hsq : logb 2 n ^ 2 ≤ 16 * L ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hsL (by linarith : (0 : ℝ) ≤ L),
    mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ (1 - δ) / 64)]

end TrulyConcurrentDebate
