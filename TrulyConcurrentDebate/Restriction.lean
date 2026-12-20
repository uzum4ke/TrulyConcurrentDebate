module

public import TrulyConcurrentDebate.Alternating
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# A common centred restriction

The switching lemma, as a hypothesis, Lemma 3.4 and Corollary 3.5. A random restriction simplifies
every formula of a family at once. Conditioned on being centred, it preserves the uniform laws on
the two middle layers, so some outcome also keeps most of the layer gap.
-/

@[expose] public section

open Real (logb)

namespace TrulyConcurrentDebate

/-! ### Substitutions that keep some variables -/

/-- Replace the variable of a literal by its entry in an encoding. -/
def Source.subst {h k : ℕ} (τ : Substitution k h) : Source h → Source k
  | const b => const b
  | bit i c => match τ i with
    | const b => const (xor b c)
    | bit j c' => bit j (xor c' c)

theorem Source.eval_subst {h k : ℕ} (τ : Substitution k h) (x : Word k) (s : Source h) :
    (s.subst τ).eval x = s.eval (τ.apply x) := by
  cases s with
  | const b => rfl
  | bit i c =>
    change _ = xor ((τ i).eval x) c
    rw [Source.subst]
    cases τ i with
    | const b => rfl
    | bit j c' => exact (Bool.xor_assoc _ _ _).symm

namespace Substitution

variable {n h k : ℕ}

/-- The composition of two encodings. -/
def comp (ρ : Substitution h n) (τ : Substitution k h) : Substitution k n := fun i => (ρ i).subst τ

theorem apply_comp (ρ : Substitution h n) (τ : Substitution k h) (x : Word k) :
    (ρ.comp τ).apply x = ρ.apply (τ.apply x) := funext fun i => (ρ i).eval_subst τ x

/-- A restriction: the variable `j` is kept at the position `e j`, and every other position is
fixed. -/
structure Selects (ρ : Substitution h n) (e : Fin h ↪ Fin n) : Prop where
  free : ∀ j, ρ (e j) = .bit j false
  fixed : ∀ i, i ∉ Set.range e → ∃ b, ρ i = .const b

/-- "A centred restriction leaving `H` of `h` bits free fixes `⌈h/2⌉ − ⌈H/2⌉` others to one and the
rest to zero." -/
def IsCentred (ρ : Substitution h n) : Prop :=
  ∃ e : Fin h ↪ Fin n, ρ.Selects e ∧ {i | ρ i = .const true}.ncard + mid h = mid n

theorem Selects.weight_apply {ρ : Substitution h n} {e : Fin h ↪ Fin n} (hρ : ρ.Selects e)
    (x : Word h) : weight (ρ.apply x) = weight (ρ.apply fun _ => false) + weight x := by
  have hpoint (i : Fin n) : (ρ.apply x i).toNat = (ρ.apply (fun _ => false) i).toNat +
      ∑ j, if e j = i then (x j).toNat else 0 := by
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      rw [apply, apply, hρ.free j, Finset.sum_eq_single j
        (fun l _ hl => ite_eq_right fun h => hl (e.injective h)) (by simp)]
      simp [Source.eval]
    · obtain ⟨b, hb⟩ := hρ.fixed i hi
      rw [apply, apply, hb, Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hi ⟨j, h⟩]
      rfl
  rw [weight, Finset.sum_congr rfl fun i _ => hpoint i, Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by simp

theorem Selects.ncard_eq {ρ : Substitution h n} {e : Fin h ↪ Fin n} (hρ : ρ.Selects e) :
    {i | ρ i = .const true}.ncard = weight (ρ.apply fun _ => false) := by
  rw [weight_eq_card, ← Set.ncard_coe_finset]
  congr 1
  ext i
  simp only [Set.mem_ofPred_eq, apply]
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hi
    simp [hρ.free j, Source.eval]
  · obtain ⟨b, hb⟩ := hρ.fixed i hi
    simp [hb, Source.eval]

theorem Selects.isCentred_iff {ρ : Substitution h n} {e : Fin h ↪ Fin n} (hρ : ρ.Selects e) :
    ρ.IsCentred ↔ weight (ρ.apply fun _ => false) + mid h = mid n := by
  rw [← hρ.ncard_eq]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨e, hρ, h⟩⟩

theorem isCentred_id : IsCentred (fun i : Fin n => Source.bit i false) := by
  have : Selects (fun i : Fin n => Source.bit i false) (Function.Embedding.refl _) :=
    ⟨fun _ => rfl, fun i hi => (hi ⟨i, rfl⟩).elim⟩
  rw [this.isCentred_iff]
  simp [weight, apply, Source.eval]

theorem IsCentred.comp {ρ : Substitution h n} {τ : Substitution k h} (hρ : ρ.IsCentred)
    (hτ : τ.IsCentred) : (ρ.comp τ).IsCentred := by
  have hρ' := hρ
  have hτ' := hτ
  obtain ⟨e, he, -⟩ := hρ
  obtain ⟨e', he', -⟩ := hτ
  have hsel : (ρ.comp τ).Selects (e'.trans e) := by
    constructor
    · intro j
      change (ρ (e (e' j))).subst τ = _
      rw [he.free]
      simp only [Source.subst, he'.free]
      rfl
    · intro i hi
      by_cases h₁ : i ∈ Set.range e
      · obtain ⟨j, rfl⟩ := h₁
        obtain ⟨b, hb⟩ := he'.fixed j fun ⟨l, hl⟩ => hi ⟨l, congrArg e hl⟩
        refine ⟨xor b false, ?_⟩
        change (ρ (e j)).subst τ = _
        rw [he.free]
        simp only [Source.subst, hb]
      · obtain ⟨b, hb⟩ := he.fixed i h₁
        refine ⟨b, ?_⟩
        change (ρ i).subst τ = _
        rw [hb]
        rfl
  have h₁ := he.isCentred_iff.mp hρ'
  have h₂ := he'.isCentred_iff.mp hτ'
  rw [hsel.isCentred_iff, apply_comp, he.weight_apply]
  omega

end Substitution

/-! ### Random restrictions -/

section Restrict

variable {n : ℕ}

/-- The word `x` with some coordinates fixed. A restriction is a pair `(R, y)`. It leaves the
coordinates in `R` free and fixes the others as in `y`. -/
def restrict (ρ : Word n × Word n) (x : Word n) : Word n := fun i => if ρ.1 i then x i else ρ.2 i

/-- The random restriction of the proof of Lemma 3.4: "leave each variable free independently
with probability `p=1/(32v)`, fixing the rest to independent fair bits", here for any `p`. -/
noncomputable def randomRestriction (n : ℕ) (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    PMF (Word n × Word n) :=
  (hiddenSet n p h₀ h₁).bind fun R => (uniform (Word n)).map (Prod.mk R)

theorem expect_randomRestriction {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (g : Word n × Word n → ℝ) :
    expect (randomRestriction n p h₀ h₁) g =
      expect (hiddenSet n p h₀ h₁) fun R => expect (uniform (Word n)) fun y => g (R, y) := by
  rw [randomRestriction, expect_bind]
  simp only [expect_map]

/-- **The switching lemma** with constant `c`, for disjunctive normal forms. After a random
restriction that leaves each variable free with probability `p`, a DNF of width at most `v` has
decision-tree depth at least `u` with probability at most `(c p v)^u`.

The paper cites this from Håstad (2014), Lemma 3.3, with `c = 5`. Theorems that use it take
`SwitchingLemma 16` as an explicit hypothesis. That is a weaker assumption than `SwitchingLemma 5`
(`SwitchingLemma.mono`), and it suffices because the proof takes `p = 1/(32v)`. The hypothesis is
proved in `SwitchingProof.lean` (`switching_lemma`), and `Unconditional.lean` restates the
theorems without it. -/
def SwitchingLemma (c : ℝ) : Prop :=
  ∀ (n v u S : ℕ) (f : Word n → Prop), HasFormula v 2 true S f → ∀ (p : ℝ) (h₀ : 0 ≤ p)
    (h₁ : p ≤ 1), Pr (randomRestriction n p h₀ h₁)
      {ρ | ¬ ∃ k < u, HasTree k fun x => f (restrict ρ x)} ≤ (c * p * v) ^ u

theorem SwitchingLemma.mono {c c' : ℝ} (hc : 0 ≤ c) (hcc : c ≤ c') (h : SwitchingLemma c) :
    SwitchingLemma c' := fun n v u S f hf p h₀ h₁ =>
  (h n v u S f hf p h₀ h₁).trans (pow_le_pow_left₀ (by positivity) (by gcongr) u)

/-- The switching lemma for a DNF or a CNF. -/
theorem SwitchingLemma.of_two {c : ℝ} (hs : SwitchingLemma c) {v u S : ℕ} {b : Bool}
    {f : Word n → Prop} (hf : HasFormula v 2 b S f) {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    Pr (randomRestriction n p h₀ h₁) {ρ | ¬ ∃ k < u, HasTree k fun x => f (restrict ρ x)} ≤
      (c * p * v) ^ u := by
  cases b
  · refine (Pr_mono _ fun ρ hρ => ?_).trans (hs n v u S _ hf.not p h₀ h₁)
    rw [Set.mem_ofPred_eq] at hρ ⊢
    exact fun ⟨k, hk, ht⟩ => hρ ⟨k, hk, ht.not.congr fun x => not_not.symm⟩
  · exact hs n v u S f hf p h₀ h₁

/-! ### The free variables of a restriction -/

/-- The ones fixed by a restriction. -/
def fixedOnes (ρ : Word n × Word n) : Word n := fun i => !ρ.1 i && ρ.2 i

/-- An enumeration of the free coordinates. -/
noncomputable def freeEquiv (R : Word n) : Fin (weight R) ≃ {i // R i = true} :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype, weight_eq_card])).symm

/-- A restriction as an encoding of words on the free coordinates. -/
noncomputable def keep (ρ : Word n × Word n) : Substitution (weight ρ.1) n := fun i =>
  if hi : ρ.1 i = true then .bit ((freeEquiv ρ.1).symm ⟨i, hi⟩) false else .const (ρ.2 i)

theorem keep_selects (ρ : Word n × Word n) :
    (keep ρ).Selects ((freeEquiv ρ.1).toEmbedding.trans (Function.Embedding.subtype _)) := by
  constructor
  · intro j
    have hj := (freeEquiv ρ.1 j).property
    change keep ρ (freeEquiv ρ.1 j).val = _
    rw [keep, dite_eq_left hj]
    simp
  · intro i hi
    have : ρ.1 i ≠ true := fun h' => hi ⟨(freeEquiv ρ.1).symm ⟨i, h'⟩, by simp⟩
    exact ⟨ρ.2 i, dite_eq_right this⟩

theorem keep_apply_false (ρ : Word n × Word n) : (keep ρ).apply (fun _ => false) = fixedOnes ρ := by
  funext i
  rw [Substitution.apply, keep, fixedOnes]
  split_ifs with hi
  · simp [Source.eval, hi]
  · simp [Source.eval, hi]

theorem weight_keep (ρ : Word n × Word n) (w : Word (weight ρ.1)) :
    weight ((keep ρ).apply w) = weight (fixedOnes ρ) + weight w := by
  rw [(keep_selects ρ).weight_apply, keep_apply_false]

/-- The restriction is centred. -/
def Centres (ρ : Word n × Word n) : Prop := weight (fixedOnes ρ) + mid (weight ρ.1) = mid n

theorem isCentred_keep {ρ : Word n × Word n} (hρ : Centres ρ) : (keep ρ).IsCentred := by
  rw [(keep_selects ρ).isCentred_iff, keep_apply_false]
  exact hρ

theorem keep_apply_of_fixed (ρ : Word n × Word n) (w : Word (weight ρ.1)) {i : Fin n}
    (hi : ρ.1 i = false) : (keep ρ).apply w i = ρ.2 i := by
  rw [Substitution.apply, keep, dite_eq_right (by simp [hi])]
  rfl

theorem restrict_keep (ρ : Word n × Word n) (w : Word (weight ρ.1)) :
    restrict ρ ((keep ρ).apply w) = (keep ρ).apply w := by
  funext i
  rw [restrict]
  split_ifs with hi
  · rfl
  · exact (keep_apply_of_fixed ρ w (by simpa using hi)).symm

/-- The fillings of the free coordinates at weight `k` are the words of weight `k` plus the number
of fixed ones that agree with the fixed coordinates. -/
theorem sum_keep (ρ : Word n × Word n) (k : ℕ) (G : Word n → ℝ) :
    ∑ w ∈ layer (weight ρ.1) k, G ((keep ρ).apply w) =
      ∑ z with weight z = weight (fixedOnes ρ) + k ∧ ∀ i, ρ.1 i = false → z i = ρ.2 i, G z := by
  refine Finset.sum_nbij' (fun w => (keep ρ).apply w) (fun z j => z (freeEquiv ρ.1 j).val)
    ?_ ?_ ?_ ?_ fun _ _ => rfl
  · intro w hw
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [weight_keep, mem_layer.mp hw],
      fun i hi => keep_apply_of_fixed ρ w hi⟩
  · intro z hz
    have hz' := (Finset.mem_filter.mp hz).2
    have hzz : (keep ρ).apply (fun j => z (freeEquiv ρ.1 j).val) = z := by
      funext i
      cases hi : ρ.1 i
      · rw [keep_apply_of_fixed ρ _ hi, hz'.2 i hi]
      · rw [Substitution.apply, keep, dite_eq_left hi]
        simp [Source.eval]
    have := weight_keep ρ fun j => z (freeEquiv ρ.1 j).val
    rw [hzz, hz'.1] at this
    exact mem_layer.mpr (by omega)
  · intro w _
    funext j
    change (keep ρ ((freeEquiv ρ.1).toEmbedding.trans (Function.Embedding.subtype _) j)).eval w = _
    rw [(keep_selects ρ).free j]
    exact Bool.xor_false _
  · intro z hz
    have hz' := (Finset.mem_filter.mp hz).2
    funext i
    cases hi : ρ.1 i
    · rw [keep_apply_of_fixed ρ _ hi, hz'.2 i hi]
    · rw [Substitution.apply, keep, dite_eq_left hi]
      simp [Source.eval]

end Restrict

/-! ### Both layer laws are preserved -/

section Preserve

variable {n : ℕ} {p : ℝ}

/-- Permute the coordinates of a restriction. -/
def permRestriction (π : Equiv.Perm (Fin n)) : Word n × Word n ≃ Word n × Word n :=
  Equiv.prodCongr (π.arrowCongr (Equiv.refl Bool)).symm (π.arrowCongr (Equiv.refl Bool)).symm

theorem permRestriction_apply (π : Equiv.Perm (Fin n)) (ρ : Word n × Word n) :
    permRestriction π ρ = (ρ.1 ∘ π, ρ.2 ∘ π) := rfl

theorem randomRestriction_apply (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (ρ : Word n × Word n) :
    (randomRestriction n p h₀ h₁ ρ).toReal =
      (∏ i, (coin p h₀ h₁ (ρ.1 i)).toReal) * ((Fintype.card (Word n) : ℝ))⁻¹ := by
  classical
  have h (μ : PMF (Word n × Word n)) :
      (μ ρ).toReal = expect μ fun ρ' => if ρ' = ρ then 1 else 0 := by
    rw [expect_eq_sum]
    simp
  rw [h, expect_randomRestriction, expect_eq_sum, Finset.sum_eq_single ρ.1]
  · congr 1
    · rw [hiddenSet, independent_apply, ENNReal.toReal_prod]
    · rw [expect_uniform, Finset.sum_eq_single ρ.2]
      · simp
      · intro y _ hy
        exact ite_eq_right fun h => hy (congrArg Prod.snd h)
      · simp
  · intro R _ hR
    rw [show (fun y => if (R, y) = ρ then (1 : ℝ) else 0) = fun _ => 0 from
      funext fun y => ite_eq_right fun h => hR (congrArg Prod.fst h), expect_const, mul_zero]
  · simp

theorem randomRestriction_perm (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (π : Equiv.Perm (Fin n))
    (ρ : Word n × Word n) : (randomRestriction n p h₀ h₁ (permRestriction π ρ)).toReal =
      (randomRestriction n p h₀ h₁ ρ).toReal := by
  rw [randomRestriction_apply, randomRestriction_apply, permRestriction_apply]
  congr 1
  exact Equiv.prod_comp π fun i => (coin p h₀ h₁ (ρ.1 i)).toReal

/-- The event `E`: at least half the expected number of variables is free, and the restriction is
centred. -/
def Good (n : ℕ) (p : ℝ) (ρ : Word n × Word n) : Prop := n * p / 2 ≤ weight ρ.1 ∧ Centres ρ

theorem good_perm (π : Equiv.Perm (Fin n)) (ρ : Word n × Word n) :
    Good n p (permRestriction π ρ) ↔ Good n p ρ := by
  have h : fixedOnes (permRestriction π ρ) = fixedOnes ρ ∘ π := rfl
  rw [Good, Good, Centres, Centres, h, permRestriction_apply, weight_comp_perm, weight_comp_perm]

open Classical in
/-- "Conditional on `E`, filling the free positions uniformly at weight `⌈H/2⌉` gives a uniform
upper word on `h` bits by permutation invariance. Filling at weight `⌈H/2⌉ − 1` gives the lower law
under the same restriction distribution." Here `δ` is `0` or `1`. -/
theorem expect_good_layerMean (h₀ : 0 ≤ p) (h₁ : p ≤ 1) {δ : ℕ} (hδ : δ ≤ 1)
    (hpos : ∀ ρ : Word n × Word n, Good n p ρ → 1 ≤ weight ρ.1) (G : Word n → ℝ) :
    expect (randomRestriction n p h₀ h₁) (fun ρ => if Good n p ρ then
      layerMean (mid (weight ρ.1) - δ) (fun w => G ((keep ρ).apply w)) else 0) =
        Pr (randomRestriction n p h₀ h₁) {ρ | Good n p ρ} * layerMean (mid n - δ) G := by
  let q (ρ : Word n × Word n) : ℝ :=
    if Good n p ρ then (randomRestriction n p h₀ h₁ ρ).toReal else 0
  let c (i : (Word n × Word n) × Word n) : ℝ :=
    if weight i.2 = weight (fixedOnes i.1) + (mid (weight i.1.1) - δ) ∧
        ∀ l, i.1.1 l = false → i.2 l = i.1.2 l then
      q i.1 / (weight i.1.1).choose (mid (weight i.1.1) - δ) else 0
  have hsum (F : Word n → ℝ) : ∑ i, c i * F i.2 =
      ∑ ρ, q ρ * layerMean (mid (weight ρ.1) - δ) fun w => F ((keep ρ).apply w) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [layerMean, sum_keep, Finset.sum_filter, mul_div_assoc', mul_comm, Finset.sum_mul,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [c]
    split_ifs <;> ring
  have hmain := sum_eq_of_invariant (fun i : (Word n × Word n) × Word n => i.2) c
    (fun π => Equiv.prodCongr (permRestriction π) (π.arrowCongr (Equiv.refl Bool)).symm)
    (fun π i => rfl) ?_ (k := mid n - δ) ?_ G
  · have hone := hsum fun _ => 1
    simp only [mul_one, layerMean_const ((Nat.sub_le _ δ).trans mid_le)] at hone
    rw [hsum, hone] at hmain
    rw [expect_eq_sum, Pr_eq_expect, expect_eq_sum]
    refine Eq.trans (Finset.sum_congr rfl fun ρ _ => ?_)
      (hmain.trans (congrArg (· * layerMean (mid n - δ) G) (Finset.sum_congr rfl fun ρ _ => ?_)))
    · simp only [q]
      split_ifs <;> ring
    · simp only [q, Set.mem_ofPred_eq]
      split_ifs <;> ring
  · intro π i
    have h₁ : fixedOnes (permRestriction π i.1) = fixedOnes i.1 ∘ π := rfl
    have h₂ : (∀ l, i.1.1 (π l) = false → i.2 (π l) = i.1.2 (π l)) ↔
        ∀ l, i.1.1 l = false → i.2 l = i.1.2 l :=
      ⟨fun h l hl => by simpa using h (π.symm l) (by simpa using hl), fun h l => h (π l)⟩
    have h₃ : q (permRestriction π i.1) = q i.1 := by
      simp only [q, good_perm, randomRestriction_perm]
    change (if weight (i.2 ∘ π) = weight (fixedOnes (permRestriction π i.1)) +
        (mid (weight (i.1.1 ∘ π)) - δ) ∧
          ∀ l, i.1.1 (π l) = false → i.2 (π l) = i.1.2 (π l) then
        q (permRestriction π i.1) / (weight (i.1.1 ∘ π)).choose (mid (weight (i.1.1 ∘ π)) - δ)
          else 0) = _
    rw [h₁, weight_comp_perm, weight_comp_perm, weight_comp_perm, h₃]
    simp only [h₂, c]
  · intro i hi
    simp only [c] at hi
    split_ifs at hi with h
    · have hgood : Good n p i.1 := by
        by_contra hne
        simp [q, hne] at hi
      have h₁ := hpos i.1 hgood
      have h₂ : weight (fixedOnes i.1) + mid (weight i.1.1) = mid n := hgood.2
      have h₃ : 1 ≤ mid (weight i.1.1) := by unfold mid; omega
      rw [h.1]
      omega
    · exact (hi rfl).elim

open Classical in
/-- (3.5) "Take the signed difference of the means before the absolute value." -/
theorem Pr_good_mul_layerGap_le (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (hpos : ∀ ρ : Word n × Word n, Good n p ρ → 1 ≤ weight ρ.1) (G : Word n → ℝ) :
    Pr (randomRestriction n p h₀ h₁) {ρ | Good n p ρ} * layerGap G ≤
      expect (randomRestriction n p h₀ h₁) fun ρ => if Good n p ρ then
        layerGap (fun w => G ((keep ρ).apply w)) else 0 := by
  have h₂ := expect_good_layerMean h₀ h₁ (δ := 0) (by omega) hpos G
  have h₃ := expect_good_layerMean h₀ h₁ (δ := 1) le_rfl hpos G
  have hPr : 0 ≤ Pr (randomRestriction n p h₀ h₁) {ρ | Good n p ρ} := ENNReal.toReal_nonneg
  simp only [Nat.sub_zero] at h₂
  have hmul (a b : ℝ) : Pr (randomRestriction n p h₀ h₁) {ρ | Good n p ρ} * |a - b| =
      |Pr (randomRestriction n p h₀ h₁) {ρ | Good n p ρ} * a -
        Pr (randomRestriction n p h₀ h₁) {ρ | Good n p ρ} * b| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hPr]
  rw [layerGap, hmul, ← h₂, ← h₃, ← expect_sub]
  refine (abs_expect_le _ _).trans (expect_mono _ fun ρ => ?_)
  split_ifs
  · exact le_rfl
  · simp

end Preserve

/-! ### The probability of the event `E` -/

section Probability

variable {n : ℕ}

theorem two_pow_le_mul_choose (T : ℕ) {m : ℕ} (hm : m = T / 2 ∨ m = (T + 1) / 2) :
    2 ^ T ≤ (T + 1) * T.choose m := by
  have hmid : T.choose m = T.choose (T / 2) := by
    rcases hm with rfl | rfl
    · rfl
    · exact Nat.choose_symm_of_eq_add (by omega)
  rw [hmid, ← Nat.sum_range_choose]
  refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => Nat.choose_le_middle k T).trans_eq ?_
  rw [Finset.card_range, smul_eq_mul]

theorem card_fixedOnes (R : Word n) (m : ℕ) :
    (Finset.univ.filter fun y : Word n => weight (fixedOnes (R, y)) = m).card =
      2 ^ weight R * (n - weight R).choose m := by
  classical
  set P : Finset (Fin n) := Finset.univ.filter fun i => R i = true with hP
  have hPcard : P.card = weight R := (weight_eq_card R).symm
  have hcompl : Pᶜ.card = n - weight R := by rw [Finset.card_compl, hPcard, Fintype.card_fin]
  rw [← hPcard, ← Finset.card_powerset, hPcard, ← hcompl, ← Finset.card_powersetCard,
    ← Finset.card_product]
  refine Finset.card_nbij' (fun y => (P.filter fun i => y i = true, Pᶜ.filter fun i => y i = true))
    (fun s => ofFinset (s.1 ∪ s.2)) ?_ ?_ ?_ ?_
  · intro y hy
    have hy' : weight (fixedOnes (R, y)) = m := (Finset.mem_filter.mp hy).2
    refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
      Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, ?_⟩⟩
    rw [← hy', weight_eq_card]
    congr 1
    ext i
    simp [hP, fixedOnes]
  · rintro ⟨s, t⟩ hst
    obtain ⟨hs, ht⟩ := Finset.mem_product.mp hst
    rw [Finset.mem_powerset] at hs
    obtain ⟨ht, htm⟩ := Finset.mem_powersetCard.mp ht
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [weight_eq_card, ← htm]
    congr 1
    ext i
    have h₁ : i ∈ s → R i = true := fun h => by simpa [hP] using hs h
    have h₂ : i ∈ t → R i = false := fun h => by simpa [hP] using ht h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, fixedOnes, ofFinset, Finset.mem_union]
    cases hR : R i <;> simp_all
  · intro y _
    funext i
    by_cases hi : i ∈ P <;> cases hy : y i <;> simp [ofFinset, hi, hy]
  · rintro ⟨s, t⟩ hst
    obtain ⟨hs, ht⟩ := Finset.mem_product.mp hst
    rw [Finset.mem_powerset] at hs
    obtain ⟨ht, -⟩ := Finset.mem_powersetCard.mp ht
    have h₂ (i) (h : i ∈ t) : i ∉ P := Finset.mem_compl.mp (ht h)
    refine Prod.ext ?_ ?_
    · ext i
      simp only [Finset.mem_filter, ofFinset, Finset.mem_union, decide_eq_true_eq]
      exact ⟨fun ⟨h, h'⟩ => h'.resolve_right fun h' => h₂ i h' h, fun h => ⟨hs h, .inl h⟩⟩
    · ext i
      simp only [Finset.mem_filter, ofFinset, Finset.mem_union, decide_eq_true_eq]
      exact ⟨fun ⟨h, h'⟩ => h'.resolve_left fun h' => Finset.mem_compl.mp h (hs h'),
        fun h => ⟨ht h, .inr h⟩⟩

/-- "Given the free set, the prescribed number of ones is a mode of the binomial law with `h − H`
fair trials and has mass at least" `1/(h − H + 1)`. -/
theorem le_Pr_centres {R : Word n} (hR : 1 ≤ weight R) :
    1 / (n : ℝ) ≤ Pr (uniform (Word n)) {y | Centres (R, y)} := by
  classical
  have hRn := weight_le R
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hmid : mid (weight R) ≤ mid n := by unfold mid; omega
  have hset : (Finset.univ.filter fun y : Word n => Centres (R, y)) =
      Finset.univ.filter fun y => weight (fixedOnes (R, y)) = mid n - mid (weight R) := by
    ext y
    have : Centres (R, y) ↔ weight (fixedOnes (R, y)) + mid (weight R) = mid n := Iff.rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, this]
    omega
  have hcard := card_fixedOnes R (mid n - mid (weight R))
  rw [← hset] at hcard
  have hchoose := two_pow_le_mul_choose (n - weight R) (m := mid n - mid (weight R))
    (by unfold mid; omega)
  have hle : 2 ^ n ≤ n * (Finset.univ.filter fun y : Word n => Centres (R, y)).card := by
    rw [hcard]
    calc 2 ^ n = 2 ^ weight R * 2 ^ (n - weight R) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ weight R * ((n - weight R + 1) * (n - weight R).choose (mid n - mid (weight R))) :=
        Nat.mul_le_mul_left _ hchoose
      _ ≤ 2 ^ weight R * (n * (n - weight R).choose (mid n - mid (weight R))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by ring
  rw [Pr_eq_expect, expect_uniform]
  simp only [Set.mem_ofPred_eq, Finset.sum_boole]
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, div_le_div_iff₀ hn (by positivity)]
  rw [one_mul, mul_comm]
  exact_mod_cast hle

/-- "Since `hp ≥ 8`, Chebyshev bounds the first failure probability by `4/(hp) ≤ 1/2`." -/
theorem le_Pr_good {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (hnp : 8 ≤ n * p) :
    1 / (2 * (n : ℝ)) ≤ Pr (randomRestriction n p h₀ h₁) {ρ | Good n p ρ} := by
  classical
  have hn : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · norm_num at hnp
    · exact Nat.cast_pos.mpr h
  have hfew : Pr (hiddenSet n p h₀ h₁) {R | (weight R : ℝ) < n * p / 2} ≤ 1 / 2 := by
    have h := Pr_sum_lt_half_le (ι := Fin n) (coin p h₀ h₁) (φ := bit)
      (fun b => by cases b <;> simp) (fun b => by cases b <;> simp) (m := n * p)
      (by rw [expect_coin, Fintype.card_fin]; simp) (by linarith)
    simp only [← cast_weight] at h
    refine le_trans h ?_
    rw [div_le_div_iff₀ (by linarith) two_pos]
    linarith
  have hmany : 1 / 2 ≤ Pr (hiddenSet n p h₀ h₁) {R | (n * p / 2 : ℝ) ≤ weight R} := by
    have h := Pr_compl (hiddenSet n p h₀ h₁) {R | (weight R : ℝ) < n * p / 2}
    have hset : {R : Word n | (weight R : ℝ) < n * p / 2}ᶜ = {R | (n * p / 2 : ℝ) ≤ weight R} := by
      ext R
      simp
    rw [hset] at h
    linarith
  rw [Pr_eq_expect, expect_randomRestriction]
  calc 1 / (2 * (n : ℝ)) ≤ 1 / n * Pr (hiddenSet n p h₀ h₁) {R | (n * p / 2 : ℝ) ≤ weight R} := by
        rw [show 1 / (2 * (n : ℝ)) = 1 / n * (1 / 2) by ring]
        exact mul_le_mul_of_nonneg_left hmany (by positivity)
    _ ≤ _ := by
        rw [Pr_eq_expect, ← expect_const_mul]
        refine expect_mono _ fun R => ?_
        simp only [Set.mem_ofPred_eq]
        split_ifs with hR
        · have hR₁ : 1 ≤ weight R := by
            have : (0 : ℝ) < weight R := by linarith
            exact_mod_cast this
          refine (mul_one _).trans_le ((le_Pr_centres hR₁).trans_eq ?_)
          rw [Pr_eq_expect]
          refine congrArg (expect _) (funext fun y => ?_)
          simp only [Set.mem_ofPred_eq, Good, hR, true_and]
        · rw [mul_zero]
          exact expect_nonneg _ fun y => by split_ifs <;> norm_num

end Probability

/-! ### One switch -/

/-- One step of Lemma 3.4. If `h ≥ 256 v`, some centred restriction leaves at least `h/(64v)`
variables, loses at most `θ` of the layer gap, and gives each of at most `S` formulae of depth two
and width at most `v` a decision tree of depth at most `u`. -/
theorem SwitchingLemma.exists_switch (hs : SwitchingLemma 16) {h v u S : ℕ} (hv : 1 ≤ v)
    (hh : 256 * v ≤ h) {G : Word h → ℝ} (hG₀ : ∀ x, 0 ≤ G x) (hG₁ : ∀ x, G x ≤ 1) {ι : Type}
    [Fintype ι] {φ : ι → Word h → Prop} (hφ : ∀ i, ∃ c S', HasFormula v 2 c S' (φ i))
    (hcard : Fintype.card ι ≤ S) {θ : ℝ} (hθ₀ : 0 < θ) (hθ : 2 * ((h : ℝ) + 1) * S ≤ θ * 2 ^ u)
    (hgap : θ < layerGap G) : ∃ (h' : ℕ) (ρ : Substitution h' h), ρ.IsCentred ∧ h ≤ 64 * v * h' ∧
      1 ≤ h' ∧ layerGap G - θ ≤ layerGap (fun w => G (ρ.apply w)) ∧
        ∀ i, HasTree u fun w => φ i (ρ.apply w) := by
  classical
  have hv' : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hh' : 256 * (v : ℝ) ≤ h := by exact_mod_cast hh
  have hhpos : (0 : ℝ) < h := by linarith
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 1 / (32 * v) := ⟨_, rfl⟩
  have hp₀ : 0 ≤ p := by rw [hp]; positivity
  have hp₁ : p ≤ 1 := by
    have : (1 : ℝ) ≤ v := Nat.one_le_cast.mpr hv
    rw [hp, div_le_one (by positivity)]
    linarith
  have hhp : h * p = h / (32 * v) := by rw [hp]; ring
  have hhp₈ : 8 ≤ h * p := by
    rw [hhp, le_div_iff₀ (by positivity)]
    linarith
  have hfree (ρ : Word h × Word h) (hρ : Good h p ρ) : 1 ≤ weight ρ.1 := by
    have : (0 : ℝ) < weight ρ.1 := lt_of_lt_of_le (by linarith) hρ.1
    exact_mod_cast this
  set μ := randomRestriction h p hp₀ hp₁ with hμ
  set F : Set (Word h × Word h) :=
    {ρ | ∃ i ∈ Finset.univ, ρ ∈ {ρ | ¬ ∃ k < u, HasTree k fun x => φ i (restrict ρ x)}} with hF
  have hFle : Pr μ F ≤ S * (1 / 2) ^ u := by
    refine (Pr_exists_le μ _ _).trans ((Finset.sum_le_card_nsmul _ _ ((1 / 2 : ℝ) ^ u)
      fun i _ => ?_).trans ?_)
    · obtain ⟨c, S', hi⟩ := hφ i
      refine (hs.of_two hi hp₀ hp₁).trans_eq ?_
      congr 1
      rw [hp]
      field_simp
      norm_num
    · rw [nsmul_eq_mul, Finset.card_univ]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
  have hE := le_Pr_good hp₀ hp₁ hhp₈
  have hFE : Pr μ F < θ * Pr μ {ρ | Good h p ρ} := by
    have h₁ : S * (1 / 2 : ℝ) ^ u ≤ θ / (2 * (h + 1)) := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h₂ : θ / (2 * (h + 1)) < θ * (1 / (2 * h)) := by
      rw [mul_one_div]
      exact div_lt_div_of_pos_left hθ₀ (by positivity) (by linarith)
    exact (hFle.trans h₁).trans_lt (h₂.trans_le (mul_le_mul_of_nonneg_left hE hθ₀.le))
  -- "By (3.5) some outcome in `E ∖ F` therefore has gap at least `D_h(G₀) − θ`."
  let D (ρ : Word h × Word h) : ℝ := layerGap fun w => G ((keep ρ).apply w)
  have hD₁ (ρ) : D ρ ≤ 1 := layerGap_le_one (fun w => hG₀ _) fun w => hG₁ _
  have hpos : 0 < expect μ fun ρ => (if Good h p ρ then D ρ else 0) +
      (θ - layerGap G) * (if Good h p ρ then 1 else 0) - (if ρ ∈ F then 1 else 0) := by
    rw [expect_sub, expect_add, expect_const_mul, ← Pr_eq_expect μ F]
    have h₁ := Pr_good_mul_layerGap_le hp₀ hp₁ hfree G
    have h₂ : Pr μ {ρ | Good h p ρ} = expect μ fun ρ => if Good h p ρ then 1 else 0 := by
      rw [Pr_eq_expect]
      rfl
    rw [← h₂]
    change Pr μ {ρ | Good h p ρ} * layerGap G ≤
      expect μ fun ρ => if Good h p ρ then D ρ else 0 at h₁
    linarith
  obtain ⟨ρ, hρ⟩ := exists_le_expect μ fun ρ => (if Good h p ρ then D ρ else 0) +
      (θ - layerGap G) * (if Good h p ρ then 1 else 0) - (if ρ ∈ F then 1 else 0)
  have hρ' := hpos.trans_le hρ
  have hgood : Good h p ρ := by
    by_contra hne
    simp only [hne, ite_false, mul_zero, zero_add, zero_sub] at hρ'
    split_ifs at hρ' <;> linarith
  simp only [hgood, ite_true, mul_one] at hρ'
  have hnot : ρ ∉ F := fun hmem => by
    simp only [hmem, ite_true] at hρ'
    linarith [hD₁ ρ]
  simp only [hnot, ite_false, sub_zero] at hρ'
  have : NeZero (weight ρ.1) := ⟨by have := hfree ρ hgood; omega⟩
  refine ⟨weight ρ.1, keep ρ, isCentred_keep hgood.2, ?_, hfree ρ hgood, by
    change _ ≤ D ρ
    linarith, fun i => ?_⟩
  · have h₁ := hgood.1
    rw [hhp, div_div, div_le_iff₀ (by positivity)] at h₁
    have : (h : ℝ) ≤ (64 * v * weight ρ.1 : ℕ) := by
      push_cast
      linarith
    exact_mod_cast this
  · have hi : ∃ k < u, HasTree k fun x => φ i (restrict ρ x) := by
      by_contra hne
      exact hnot ⟨i, Finset.mem_univ i, hne⟩
    obtain ⟨k, hk, ht⟩ := hi
    refine ((ht.mono hk.le).comp_apply (keep ρ)).congr fun w => ?_
    rw [restrict_keep]

/-! ### Lemma 3.4 -/

theorem HasFormula.two_size {n w S : ℕ} {c : Bool} {f : Word n → Prop}
    (h : HasFormula w 2 c S f) : HasFormula w 2 c 1 f := by
  obtain ⟨ι, hι, s, g, hg, -, hf⟩ := h
  refine ⟨ι, hι, fun _ => 0, g, fun i => ?_, by simp, hf⟩
  obtain ⟨κ, hκ, l, hl, hgi⟩ := hg i
  exact ⟨κ, hκ, l, hl, hgi⟩

/-- The induction in the proof of Lemma 3.4, with `m + 1` switches left. -/
theorem SwitchingLemma.exists_restriction (hs : SwitchingLemma 16) {n S u : ℕ} {θ g : ℝ}
    (hθ₀ : 0 < θ) (hθ : 2 * ((n : ℝ) + 1) * S ≤ θ * 2 ^ u) (hu : 1 ≤ u) (hg : 0 < g) : (m : ℕ) →
    {h v : ℕ} → h ≤ n → 1 ≤ v → {G : Word h → ℝ} → (∀ x, 0 ≤ G x) → (∀ x, G x ≤ 1) →
      {J : Type} → [Fintype J] → {c : J → Bool} → {s : J → ℕ} → {f : J → Word h → Prop} →
        (∀ j, HasFormula v (m + 3) (c j) (s j) (f j)) → ∑ j, s j ≤ S →
          (m + 1) * θ + g ≤ layerGap G → h ≤ 256 * v * (64 * u) ^ m ∨
            ∃ (h' : ℕ) (ρ : Substitution h' h), ρ.IsCentred ∧
              h ≤ 64 * v * (64 * u) ^ m * h' ∧ g ≤ layerGap (fun w => G (ρ.apply w)) ∧
                ∀ j, HasFormula u 2 (c j) 1 fun w => f j (ρ.apply w)
  | m, h, v, hhn, hv, G, hG₀, hG₁, J, _, c, s, f, hf, hsum, hgap => by
    have hpow : 1 ≤ (64 * u) ^ m := Nat.one_le_pow _ _ (by omega)
    by_cases hearly : 256 * v ≤ h
    swap
    · left
      have := Nat.le_mul_of_pos_right (256 * v) hpow
      omega
    choose ι hι φ hcard hφ hcoll using fun j => (hf j).exists_collapse m
    have hm : 0 ≤ (m : ℝ) * θ := by positivity
    obtain ⟨h₁, ρ₁, hcen₁, hle₁, hh₁, hgap₁, htree⟩ := hs.exists_switch (S := S) hv hearly hG₀ hG₁
      (φ := fun x : Σ j, ι j => φ x.1 x.2) (fun x => hφ x.1 x.2)
      (by rw [Fintype.card_sigma]; exact (Finset.sum_le_sum fun j _ => hcard j).trans hsum)
      hθ₀ (le_trans (by gcongr) hθ) (by linarith)
    have hf₁ (j : J) : HasFormula u (m + 2) (c j) (s j) fun w => f j (ρ₁.apply w) :=
      hcoll j ρ₁.apply u fun i => htree ⟨j, i⟩
    have hh₁n : h₁ ≤ n := by
      obtain ⟨e, -, -⟩ := hcen₁
      have := Fintype.card_le_of_embedding e
      rw [Fintype.card_fin, Fintype.card_fin] at this
      exact this.trans hhn
    cases m with
    | zero =>
      right
      refine ⟨h₁, ρ₁, hcen₁, by simpa using hle₁, ?_, fun j => (hf₁ j).two_size⟩
      push_cast at hgap
      linarith
    | succ m =>
      rcases hs.exists_restriction hθ₀ hθ hu hg m hh₁n hu (G := fun w => G (ρ₁.apply w))
        (fun w => hG₀ _) (fun w => hG₁ _) hf₁ hsum (by push_cast at hgap; linarith) with
        h₂ | ⟨h₂, ρ₂, hcen₂, hle₂, hgap₂, hf₂⟩
      · left
        calc h ≤ 64 * v * h₁ := hle₁
          _ ≤ 64 * v * (256 * u * (64 * u) ^ m) := Nat.mul_le_mul_left _ h₂
          _ = 256 * v * (64 * u) ^ (m + 1) := by ring
      · right
        refine ⟨h₂, ρ₁.comp ρ₂, hcen₁.comp hcen₂, ?_, ?_, fun j => ?_⟩
        · calc h ≤ 64 * v * h₁ := hle₁
            _ ≤ 64 * v * (64 * u * (64 * u) ^ m * h₂) := Nat.mul_le_mul_left _ hle₂
            _ = 64 * v * (64 * u) ^ (m + 1) * h₂ := by ring
        · simpa only [Substitution.apply_comp] using hgap₂
        · simpa only [Substitution.apply_comp] using hf₂ j

/-- The width `u = ⌈log(4dS(n+1)/λ)⌉` of Lemma 3.4 and Corollary 3.5. -/
noncomputable def switchWidth (d S n : ℕ) (lam : ℝ) : ℕ :=
  ⌈logb 2 (4 * d * S * (n + 1) / lam)⌉₊

theorem le_two_pow_switchWidth {d S n : ℕ} {lam : ℝ} (hd : 1 ≤ d) (hS : 1 ≤ S) (h₀ : 0 < lam) :
    4 * d * S * (n + 1) / lam ≤ 2 ^ switchWidth d S n lam := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow one_lt_two (by positivity)]
  exact Nat.le_ceil _

theorem one_le_switchWidth {d S n : ℕ} {lam : ℝ} (hd : 1 ≤ d) (hS : 1 ≤ S) (h₀ : 0 < lam)
    (h₁ : lam ≤ 1) : 1 ≤ switchWidth d S n lam := by
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hS' : (1 : ℝ) ≤ S := Nat.one_le_cast.mpr hS
  refine Nat.ceil_pos.mpr (Real.logb_pos one_lt_two ?_)
  rw [lt_div_iff₀ h₀]
  have h₂ : 1 ≤ (d : ℝ) * S := one_le_mul_of_one_le_of_one_le hd' hS'
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- **Lemma 3.4** (a common centred restriction), assuming the switching lemma. Let
`G : {0,1}^n → [0,1]` have `D_n(G) ≥ λ > 0`. Consider a finite family of alternating formulae on the
same variables, of depth `d ≥ 3`, bottom width at most `w ≥ 1` and at most `S ≥ 1` gates above the
bottom in total. Put `u = ⌈log(4dS(n+1)/λ)⌉`. Either `n ≤ 256w(64u)^{d−3}`, or a single centred
restriction `ρ` leaves `h` free variables with `h ≥ n/(64w(64u)^{d−3})` and `D_h(G|_ρ) ≥ λ/2`, and
reduces every formula to depth two with width at most `u`. An AND at the root gives a CNF and an OR
gives a DNF. -/
theorem common_centred_restriction (hs : SwitchingLemma 16) {n d w S : ℕ} (hd : 3 ≤ d)
    (hw : 1 ≤ w) (hS : 1 ≤ S) {G : Word n → ℝ} (hG₀ : ∀ x, 0 ≤ G x) (hG₁ : ∀ x, G x ≤ 1) {lam : ℝ}
    (h₀ : 0 < lam) (hgap : lam ≤ layerGap G) {J : Type} [Fintype J] {c : J → Bool} {s : J → ℕ}
    {f : J → Word n → Prop} (hf : ∀ j, HasFormula w d (c j) (s j) (f j)) (hsum : ∑ j, s j ≤ S) :
    n ≤ 256 * w * (64 * switchWidth d S n lam) ^ (d - 3) ∨
      ∃ (h : ℕ) (ρ : Substitution h n), ρ.IsCentred ∧
        n ≤ 64 * w * (64 * switchWidth d S n lam) ^ (d - 3) * h ∧
          lam / 2 ≤ layerGap (fun x => G (ρ.apply x)) ∧
            ∀ j, HasFormula (switchWidth d S n lam) 2 (c j) 1 fun x => f j (ρ.apply x) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 3 := ⟨d - 3, by omega⟩
  have h₁ : lam ≤ 1 := hgap.trans (layerGap_le_one hG₀ hG₁)
  have hd' : (0 : ℝ) < (m + 3 : ℕ) := by positivity
  rw [Nat.add_sub_cancel]
  refine hs.exists_restriction (θ := lam / (2 * (m + 3 : ℕ))) (by positivity) ?_
    (one_le_switchWidth (by omega) hS h₀ h₁) (half_pos h₀) m le_rfl hw hG₀ hG₁ hf hsum ?_
  · have h := le_two_pow_switchWidth (n := n) (d := m + 3) (by omega) hS h₀
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ h₀] at h
    linarith
  · refine le_trans ?_ hgap
    have : (m + 1) * (lam / (2 * (m + 3 : ℕ))) ≤ lam / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      push_cast
      nlinarith
    linarith

/-! ### Corollary 3.5 -/

open Classical in
/-- The indicator `[f]` of a Boolean function. -/
noncomputable def indicator {n : ℕ} (f : Word n → Prop) (x : Word n) : ℝ := if f x then 1 else 0

theorem indicator_nonneg {n : ℕ} (f : Word n → Prop) (x : Word n) : 0 ≤ indicator f x := by
  unfold indicator
  split_ifs <;> norm_num

theorem indicator_le_one {n : ℕ} (f : Word n → Prop) (x : Word n) : indicator f x ≤ 1 := by
  unfold indicator
  split_ifs <;> norm_num

/-- "For a DNF of width `v`, fix a satisfied term at each true endpoint." A change to false must
touch that term, so the gap is at most `2v/h`. "Complementation handles a CNF." -/
theorem HasFormula.mul_le_of_layerGap {n v S : ℕ} {c : Bool} {f : Word n → Prop}
    (hf : HasFormula v 2 c S f) {lam : ℝ} (h₀ : 0 < lam) (hgap : lam ≤ layerGap (indicator f)) :
    lam * n ≤ 2 * v := by
  classical
  have dnf {f : Word n → Prop} (hf : HasFormula v 2 true S f)
      (hgap : lam ≤ layerGap (indicator f)) : lam * n ≤ 2 * v := by
    obtain ⟨-, β, k, hk, hdeg, hdrop⟩ := exists_orientation h₀ hgap
    have hpoint (x : Word n) :
        ∑ j with x j = β, (indicator f x - indicator f (Function.update x j !β)) ≤ v := by
      by_cases hx : f x
      · obtain ⟨C, hC, hcert⟩ := hf.exists_certificate hx
        calc _ ≤ ∑ j with x j = β, (if j ∈ C then (1 : ℝ) else 0) :=
              Finset.sum_le_sum fun j _ => ?_
          _ ≤ ∑ j, (if j ∈ C then (1 : ℝ) else 0) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun j _ _ => by split_ifs <;> norm_num
          _ = C.card := by simp
          _ ≤ v := Nat.cast_le.mpr hC
        split_ifs with hj
        · linarith [indicator_le_one f x, indicator_nonneg f (Function.update x j !β)]
        · have : f (Function.update x j !β) := hcert _ fun l hl =>
            Function.update_of_ne (fun h : l = j => hj (h ▸ hl)) _ _
          simp [indicator, hx, this]
      · refine le_trans (Finset.sum_nonpos fun j _ => ?_) (Nat.cast_nonneg v)
        have : indicator f x = 0 := by simp [indicator, hx]
        linarith [indicator_nonneg f (Function.update x j !β)]
    have hkn : k ≤ n := by
      rcases hk with rfl | rfl
      exacts [mid_le, (Nat.sub_le _ _).trans mid_le]
    have hchoose : (0 : ℝ) < n.choose k := Nat.cast_pos.mpr (Nat.choose_pos hkn)
    have h₁ : lam * (n.choose k * degree n k β) ≤ n.choose k * v := by
      refine hdrop.trans ((Finset.sum_le_sum fun x _ => hpoint x).trans_eq ?_)
      rw [Finset.sum_const, card_layer, nsmul_eq_mul]
    have h₂ : lam * degree n k β ≤ v := by
      refine le_of_mul_le_mul_left ?_ hchoose
      linarith
    have h₃ : (n : ℝ) ≤ 2 * degree n k β := by exact_mod_cast hdeg
    nlinarith
  cases c
  · refine dnf hf.not ?_
    rwa [show (indicator fun x => ¬ f x) = fun x => 1 - indicator f x from funext fun x => by
      by_cases hx : f x <;> simp [indicator, hx], layerGap_one_sub]
  · exact dnf hf hgap

/-- **Corollary 3.5** (distinguishing the middle layers), assuming the switching lemma. Let `G` be
an alternating Boolean formula of depth `d ≥ 2`, bottom width `w ≥ 1` and at most `S ≥ 1` gates
above the bottom. For `0 < λ ≤ 1`, put `u = ⌈log(4dS(n+1)/λ)⌉`. If `D_n(G) ≥ λ` then
`n ≤ max{256, 4/λ} w (64u)^{d−2}`. -/
theorem distinguishing_middle_layers (hs : SwitchingLemma 16) {n d w S : ℕ} (hd : 2 ≤ d)
    (hw : 1 ≤ w) (hS : 1 ≤ S) {c : Bool} {f : Word n → Prop} (hf : HasFormula w d c S f) {lam : ℝ}
    (h₀ : 0 < lam) (h₁ : lam ≤ 1) (hgap : lam ≤ layerGap (indicator f)) :
    (n : ℝ) ≤ max 256 (4 / lam) * w * (64 * switchWidth d S n lam) ^ (d - 2) := by
  have hw' : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  have hmax : 4 / lam ≤ max 256 (4 / lam) := le_max_right _ _
  rcases hd.eq_or_lt with rfl | hd
  · have h₂ := hf.mul_le_of_layerGap h₀ hgap
    rw [Nat.sub_self, pow_zero, mul_one]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hmax hw')
    rw [div_mul_eq_mul_div, le_div_iff₀ h₀]
    linarith
  · have hu := one_le_switchWidth (n := n) (d := d) (by omega) hS h₀ h₁
    set u := switchWidth d S n lam with hudef
    have hu' : (1 : ℝ) ≤ u := Nat.one_le_cast.mpr hu
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 3 := ⟨d - 3, by omega⟩
    rw [show m + 3 - 2 = m + 1 by omega]
    rcases common_centred_restriction hs (by omega) hw hS (indicator_nonneg f) (indicator_le_one f)
      h₀ hgap (J := Unit) (fun _ => hf) (by simp) with h₂ | ⟨h, ρ, -, hn, hgap', hf'⟩
    · have h₃ : (n : ℝ) ≤ 256 * w * (64 * u) ^ m := by
        rw [← hudef, Nat.add_sub_cancel] at h₂
        exact_mod_cast h₂
      refine h₃.trans ?_
      have : (256 : ℝ) * w ≤ max 256 (4 / lam) * w :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hw'
      refine mul_le_mul this (pow_le_pow_right₀ (by linarith) (Nat.le_succ m)) (by positivity)
        (by positivity)
    · have h₃ := (hf' ()).mul_le_of_layerGap (half_pos h₀) hgap'
      rw [← hudef] at h₃ hn
      rw [Nat.add_sub_cancel] at hn
      have h₄ : (n : ℝ) ≤ 64 * w * (64 * u) ^ m * h := by exact_mod_cast hn
      have h₅ : (h : ℝ) ≤ 4 * u / lam := by
        rw [le_div_iff₀ h₀]
        linarith
      calc (n : ℝ) ≤ 64 * w * (64 * u) ^ m * h := h₄
        _ ≤ 64 * w * (64 * u) ^ m * (4 * u / lam) := mul_le_mul_of_nonneg_left h₅ (by positivity)
        _ = 4 / lam * w * (64 * u) ^ (m + 1) := by ring
        _ ≤ _ := by gcongr

end TrulyConcurrentDebate
