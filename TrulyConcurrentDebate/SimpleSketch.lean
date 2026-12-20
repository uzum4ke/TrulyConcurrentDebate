module

public import TrulyConcurrentDebate.RowCode

/-!
# The sketch as a Boolean circuit

Lemma 5.2 needs a small circuit that recomputes a table from the word behind it. Here the parts of a
sketch are written in their natural binary form: the parities of the coarse string one after
another, the counts in binary, and the field elements in a binary basis. Every reported bit then has
logarithmic depth as a function of the word. Some seed makes the coarse string show any given bit of
the word.
-/

@[expose] public section

namespace TrulyConcurrentDebate

/-- Every bit of the sketch has depth at most `d`, and "for address `j` choose a seed" whose coarse
string contains `x_j`. -/
structure Sketch.Simple {N ℓ m c f : ℕ} (S : Sketch N ℓ (Word m) (Word c) (Word f)) (d : ℕ) :
    Prop where
  coarse : ∀ v i, HasDepth d fun x => S.coarse v x i
  fine : ∀ v a i, HasDepth d fun x => S.fine v a x i
  reads : ∀ j, ∃ v i, ∀ x, S.coarse v x i = x j

section Bits

variable {F K : Type} [Field F] [Field K] {N ℓ b : ℕ}

/-- The coarse string, with the parities for one map after those for another. -/
def coarseBits (R ℓ : ℕ) : (Fin R → Fin ℓ → Bool) ↪ Word (R * ℓ) where
  toFun s w := s (finProdFinEquiv.symm w).1 (finProdFinEquiv.symm w).2
  inj' s s' h := by
    funext i a
    simpa using congrFun h (finProdFinEquiv (i, a))

theorem coarseBits_apply {R ℓ : ℕ} (s : Fin R → Fin ℓ → Bool) (i : Fin R) (a : Fin ℓ) :
    coarseBits R ℓ s (finProdFinEquiv (i, a)) = s i a :=
  congrArg (fun w : Fin R × Fin ℓ => s w.1 w.2) (finProdFinEquiv.symm_apply_apply (i, a))

/-- A triple of equation (C.2) in binary. -/
def tripleBits (e : F ≃+ (Fin ℓ → ZMod 2)) (e' : K ≃+ (Fin b → ZMod 2)) (k : ℕ)
    (t : Fin (N + 1) × F × K) : Word (k + ℓ + b) :=
  Fin.addCases (Fin.addCases (fun i => t.1.val.testBit i) fun i => decide (e t.2.1 i = 1))
    fun i => decide (e' t.2.2 i = 1)

theorem decide_eq_one_injective {a a' : ZMod 2} (h : decide (a = 1) = decide (a' = 1)) :
    a = a' := by revert a a'; decide

theorem tripleBits_injective (e : F ≃+ (Fin ℓ → ZMod 2)) (e' : K ≃+ (Fin b → ZMod 2)) {k : ℕ}
    (hk : N + 1 ≤ 2 ^ k) : Function.Injective (tripleBits (N := N) e e' k) := by
  intro t t' h
  refine Prod.ext (Fin.ext (Nat.eq_of_testBit_eq fun i => ?_)) (Prod.ext ?_ ?_)
  · by_cases hi : i < k
    · have := congrFun h (Fin.castAdd b (Fin.castAdd ℓ ⟨i, hi⟩))
      simpa only [tripleBits, Fin.addCases_left] using this
    · have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right two_pos (by omega)
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
  · refine e.injective (funext fun i => decide_eq_one_injective ?_)
    have := congrFun h (Fin.castAdd b (Fin.natAdd k i))
    simpa only [tripleBits, Fin.addCases_left, Fin.addCases_right] using this
  · refine e'.injective (funext fun i => decide_eq_one_injective ?_)
    have := congrFun h (Fin.natAdd (k + ℓ) i)
    simpa only [tripleBits, Fin.addCases_right] using this

/-- A fine block, with one triple after another. -/
def fineBits (e : F ≃+ (Fin ℓ → ZMod 2)) (e' : K ≃+ (Fin b → ZMod 2)) {k : ℕ}
    (hk : N + 1 ≤ 2 ^ k) (R' : ℕ) :
    (Fin R' → Fin (N + 1) × F × K) ↪ Word (R' * (k + ℓ + b)) where
  toFun t w := tripleBits e e' k (t (finProdFinEquiv.symm w).1) (finProdFinEquiv.symm w).2
  inj' t t' h := by
    funext i
    refine tripleBits_injective e e' hk (funext fun a => ?_)
    simpa using congrFun h (finProdFinEquiv (i, a))

theorem fineBits_apply (e : F ≃+ (Fin ℓ → ZMod 2)) (e' : K ≃+ (Fin b → ZMod 2)) {k : ℕ}
    (hk : N + 1 ≤ 2 ^ k) {R' : ℕ} (t : Fin R' → Fin (N + 1) × F × K) (i : Fin R')
    (a : Fin (k + ℓ + b)) : fineBits e e' hk R' t (finProdFinEquiv (i, a)) =
      tripleBits e e' k (t i) a :=
  congrArg (fun w : Fin R' × Fin (k + ℓ + b) => tripleBits e e' k (t w.1) w.2)
    (finProdFinEquiv.symm_apply_apply (i, a))

/-! ### Depth -/

variable (e : F ≃+ (Fin ℓ → ZMod 2))

open Classical in
/-- A sum over the retained ones is linear in the word. -/
theorem apply_sum_retained {G : Type} [AddCommMonoid G] {n : ℕ} (e' : G ≃+ (Fin n → ZMod 2))
    (m : F × F) (a : ℕ) (φ : Fin N → G) (x : Word N) (i : Fin n) :
    e' (∑ j ∈ retained e m a (ones x), φ j) i =
      ∑ j, (if Retains e m a j then e' (φ j) i else 0) * toF₂ (x j) := by
  rw [map_sum, Finset.sum_apply, retained, ones, Finset.filter_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases hx : x j <;> by_cases h : Retains e m a j <;> simp [h]

/-- The depth of a sum over the retained ones. -/
theorem hasDepth_sum_retained {G : Type} [AddCommMonoid G] {n : ℕ} (e' : G ≃+ (Fin n → ZMod 2))
    (hN : N ≤ 2 ^ ℓ) (m : F × F) (a : ℕ) (φ : Fin N → G) (i : Fin n) :
    HasDepth (2 * ℓ) fun x : Word N =>
      decide (e' (∑ j ∈ retained e m a (ones x), φ j) i = 1) := by
  classical
  refine ((hasDepth_linear (d := 0) (fun j (x : Word N) => x j) (fun j =>
    (HasDepth.lit j false).congr fun x => Bool.xor_false _) (by rwa [Fintype.card_fin])
      fun j => if Retains e m a j then e' (φ j) i else 0).mono (by omega)).congr fun x => ?_
  rw [apply_sum_retained]

theorem card_retained_eq (m : F × F) (a : ℕ) (x : Word N) :
    (retained e m a (ones x)).card = ∑ j ∈ retained e m a Finset.univ, (x j).toNat := by
  classical
  rw [retained, retained, ones, Finset.filter_filter, Finset.card_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases hx : x j <;> by_cases h : Retains e m a j <;> simp [h]

/-- The depth of a bit of the number of retained ones. -/
theorem hasDepth_card_retained (hN : N ≤ 2 ^ ℓ) (m : F × F) (a i : ℕ) :
    HasDepth (8 * ℓ + 3 * i + 4) fun x : Word N =>
      (retained e m a (ones x)).card.testBit i := by
  obtain ⟨p, q, hp, hq, h⟩ := exists_two_words (d := 0) (fun j (x : Word N) => x j)
    (fun j => (HasDepth.lit j false).congr fun x => Bool.xor_false _) ℓ
    (retained e m a Finset.univ) ((Finset.card_le_univ _).trans (by rwa [Fintype.card_fin]))
  refine ((BitsDepth.hasDepth_add hp hq i).mono (by omega)).congr fun x => ?_
  rw [h, card_retained_eq]

/-- The depth of a parity of the retained ones. -/
theorem hasDepth_parities (hN : N ≤ 2 ^ ℓ) (m : F × F) (a : ℕ) :
    HasDepth (8 * ℓ + 4) fun x : Word N => decide (Odd (retained e m a (ones x)).card) := by
  refine ((hasDepth_card_retained e hN m a 0).mono (by omega)).congr fun x => ?_
  rw [Nat.testBit_zero]
  exact decide_eq_decide.mpr Nat.odd_iff.symm

end Bits

/-! ### Lemma 4.1 with simple sketches -/

/-- The sketch of Lemma 4.1 with its parts written in binary is simple, for any seed. -/
theorem simple_encode {F K : Type} [Field F] [Field K] [CharP F 2] {N ℓ b : ℕ} [NeZero ℓ]
    (e : F ≃+ (Fin ℓ → ZMod 2)) (e' : K ≃+ (Fin b → ZMod 2)) (hN : 2 * N ≤ 2 ^ ℓ) {R R' k : ℕ}
    (hR : R' ≤ R) (hR₁ : 1 ≤ R) (hk : N + 1 ≤ 2 ^ k) {m : ℕ}
    (seed : Word m ≃ (Fin R → F × F) × K) :
    ((sketch (K := K) e N hR).encode seed (coarseBits R ℓ) (fineBits e e' hk R')).Simple
      (8 * ℓ + 3 * k + 4) := by
  have hℓ : 1 ≤ ℓ := NeZero.one_le
  have hN' : N ≤ 2 ^ ℓ := by omega
  refine ⟨fun v i => ?_, fun v a i => ?_, fun j => ?_⟩
  · exact (hasDepth_parities e hN' ((seed v).1 (finProdFinEquiv.symm i).1)
      ((finProdFinEquiv.symm i).2.val + 1)).mono (by omega)
  · obtain ⟨⟨t, s⟩, rfl⟩ := finProdFinEquiv.surjective i
    have hval (x : Word N) : ((sketch (K := K) e N hR).encode seed (coarseBits R ℓ)
        (fineBits e e' hk R')).fine v a x (finProdFinEquiv (t, s)) =
          tripleBits e e' k (triple e (seed v).2
            (retained e ((seed v).1 (Fin.castLE hR t)) (a.val + 1) (ones x))) s :=
      fineBits_apply e e' hk _ t s
    refine HasDepth.congr ?_ fun x => (hval x).symm
    induction s using Fin.addCases with
    | left s =>
      induction s using Fin.addCases with
      | left s =>
        refine ((hasDepth_card_retained e hN' ((seed v).1 (Fin.castLE hR t)) (a.val + 1)
          s.val).mono (by omega)).congr fun x => ?_
        simp only [tripleBits, Fin.addCases_left]
        rfl
      | right s =>
        refine ((hasDepth_sum_retained e e hN' ((seed v).1 (Fin.castLE hR t)) (a.val + 1)
          (label e) s).mono (by omega)).congr fun x => ?_
        simp only [tripleBits, Fin.addCases_left, Fin.addCases_right]
        rfl
    | right s =>
      refine ((hasDepth_sum_retained e e' hN' ((seed v).1 (Fin.castLE hR t)) (a.val + 1)
        (fun j => (seed v).2 ^ (j.val + 1)) s).mono (by omega)).congr fun x => ?_
      simp only [tripleBits, Fin.addCases_right]
      rfl
  · -- "Choose a seed `v` whose first coarse map has `A = 1` and `B = ι(j)`. At its last level this
    -- map retains just `j`."
    let M : Fin R → F × F := fun _ => (1, label e j)
    refine ⟨seed.symm (M, 0), finProdFinEquiv (⟨0, hR₁⟩, ⟨ℓ - 1, by omega⟩), fun x => ?_⟩
    have hret (i : Fin N) : Retains e (1, label e j) ℓ i ↔ i = j := by
      constructor
      · intro h
        have hj := j.isLt
        refine label_injective e (by omega : N < 2 ^ ℓ) ?_
        have hzero : e (1 * label e i + label e j) = 0 := funext fun a => h a a.isLt
        rw [one_mul, e.map_eq_zero_iff] at hzero
        exact CharTwo.add_eq_zero.mp hzero
      · rintro rfl a -
        rw [one_mul, CharTwo.add_self_eq_zero, map_zero]
        rfl
    have hval : ((sketch (K := K) e N hR).encode seed (coarseBits R ℓ)
        (fineBits e e' hk R')).coarse (seed.symm (M, 0)) x
          (finProdFinEquiv (⟨0, hR₁⟩, ⟨ℓ - 1, by omega⟩)) =
            decide (Odd (retained e (1, label e j) (ℓ - 1 + 1) (ones x)).card) := by
      refine (coarseBits_apply _ _ _).trans ?_
      rw [Equiv.apply_symm_apply]
      rfl
    rw [hval, Nat.sub_add_cancel hℓ]
    cases hx : x j
    · have hempty : retained e (1, label e j) ℓ (ones x) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun i hi => by
          rw [mem_retained, hret, ones, Finset.mem_filter] at hi
          obtain ⟨⟨-, h₁⟩, rfl⟩ := hi
          rw [hx] at h₁
          cases h₁
      rw [hempty]
      rfl
    · have hsingle : retained e (1, label e j) ℓ (ones x) = {j} := by
        ext i
        rw [mem_retained, hret, ones, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨⟨Finset.mem_univ _, h ▸ hx⟩, h⟩⟩
      rw [hsingle, Finset.card_singleton]
      rfl

theorem exists_simple_sketch_of_le {N ℓ R R' b k : ℕ} (hN : 2 * N ≤ 2 ^ ℓ) (hℓ : 1 ≤ ℓ)
    (hb : 1 ≤ b) (hR : R' ≤ R) (hR₁ : 1 ≤ R) (hk : N + 1 ≤ 2 ^ k) :
    ∃ S : Sketch N ℓ (Word (2 * ℓ * R + b)) (Word (R * ℓ)) (Word (R' * (k + ℓ + b))),
      S.Simple (8 * ℓ + 3 * k + 4) ∧ ∀ x x' : Word N, x ≠ x' →
        1 - (lowerTail R (3 / 16) (by norm_num) (by norm_num) +
          upperTail R (1 / 16) (by norm_num) (by norm_num) + 3 * (241 / 256) ^ R' +
            R' * N / 2 ^ b) ≤ Pr (uniform (Word (2 * ℓ * R + b))) {v | S.Recovers v x x'} := by
  classical
  have : NeZero ℓ := ⟨by omega⟩
  let F := GaloisField 2 ℓ
  let K := GaloisField 2 b
  let : Fintype F := Fintype.ofFinite F
  let : Fintype K := Fintype.ofFinite K
  have hF : Fintype.card F = 2 ^ ℓ := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 ℓ (by omega)]
  have hK : Fintype.card K = 2 ^ b := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 b (by omega)]
  let e : F ≃+ (Fin ℓ → ZMod 2) := (LinearEquiv.ofFinrankEq (R := ZMod 2) F (Fin ℓ → ZMod 2) (by
    rw [GaloisField.finrank 2 (by omega), Module.finrank_fin_fun])).toAddEquiv
  let e' : K ≃+ (Fin b → ZMod 2) := (LinearEquiv.ofFinrankEq (R := ZMod 2) K (Fin b → ZMod 2) (by
    rw [GaloisField.finrank 2 (by omega), Module.finrank_fin_fun])).toAddEquiv
  have hseed : Fintype.card (Word (2 * ℓ * R + b)) = Fintype.card ((Fin R → F × F) × K) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, hF, hK]
    ring
  let seed := Fintype.equivOfCardEq hseed
  refine ⟨(sketch (K := K) e N hR).encode seed (coarseBits R ℓ) (fineBits e e' hk R'),
    simple_encode e e' hN hR hR₁ hk seed, fun x x' hx => ?_⟩
  have h := le_Pr_recovers_encode (K := K) e hN hR seed (coarseBits R ℓ) (fineBits e e' hk R') hx
  rw [hK] at h
  push_cast at h
  exact h

/-- **Lemma 4.1** with a sketch whose bits all have depth `O_η(ℓ)`. -/
theorem exists_simple_sketch {η : ℝ} (h₀ : 0 < η) (h₁ : η < 1 / 2) : ∃ K : ℕ, ∀ N : ℕ, 1 ≤ N →
    ∃ m c f : ℕ, m ≤ K * Nat.clog 2 (2 * N) ∧ c ≤ K * Nat.clog 2 (2 * N) ∧
      f ≤ K * Nat.clog 2 (2 * N) ∧
        ∃ S : Sketch N (Nat.clog 2 (2 * N)) (Word m) (Word c) (Word f),
          S.Simple (15 * Nat.clog 2 (2 * N)) ∧ ∀ x x' : Word N, x ≠ x' →
            1 - η ≤ Pr (uniform (Word m)) {v | S.Recovers v x x'} := by
  obtain ⟨K, hK⟩ := exists_sketch_parameters h₀ h₁
  refine ⟨K, fun N hN => ?_⟩
  obtain ⟨R, R', b, hR, hR', hb, hseed, hcoarse, hfine, herr⟩ := hK N hN
  have hℓ : 1 ≤ Nat.clog 2 (2 * N) := Nat.clog_pos one_lt_two (by omega)
  have hk : Nat.clog 2 (N + 1) ≤ Nat.clog 2 (2 * N) := Nat.clog_mono_right 2 (by omega)
  obtain ⟨S, hs, hS⟩ := exists_simple_sketch_of_le (k := Nat.clog 2 (N + 1))
    (Nat.le_pow_clog one_lt_two _) hℓ hb hR (hR'.trans hR) (Nat.le_pow_clog one_lt_two _)
  refine ⟨_, _, _, hseed, hcoarse, hfine, S, ⟨fun v i => (hs.coarse v i).mono (by omega),
    fun v a i => (hs.fine v a i).mono (by omega), hs.reads⟩,
    fun x x' hx => le_trans (by linarith) (hS x x' hx)⟩

end TrulyConcurrentDebate
