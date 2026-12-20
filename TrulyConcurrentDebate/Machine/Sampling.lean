module

public import TrulyConcurrentDebate.Machine.Simulate
public import TrulyConcurrentDebate.FiniteLaw
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Randomized programs in expected polynomial time

The first claim of Proposition 7.3: "For fixed `ε` the honest plans in both constructions can be
prepared in expected polynomial time in `N+S`." Programs flip coins (`Program.lean`), and the coins
are independent fair bits, `coinLaw`. A program runs in *expected polynomial time* with a given law
of outputs, `ExpectedPolyTime`, if every output has the probability that the law gives it and the
expected number of steps is polynomial in the size of the input, whatever the memory.

The honest plans draw from finite menus. "Sampling finite menus by rejection from the next power of
two takes fewer than two attempts in expectation." Here the menus whose sizes are not powers of two
are drawn jointly, as one menu `Fin K`, by rejection from `2 ^ ⌈log K⌉` (`expectedPolyTime_draw`,
`lintegral_attempts_lt_two`). The other draws are words of coins.
-/

@[expose] public section

namespace TrulyConcurrentDebate.Machine

open MeasureTheory
open scoped ENNReal

/-! ### The law of the coins -/

/-- The law of the coins: independent fair bits. -/
noncomputable def coinLaw : Measure Coins := Measure.infinitePi fun _ => (uniform Bool).toMeasure

instance : IsProbabilityMeasure coinLaw := by
  unfold coinLaw
  infer_instance

/-- The coins after the first `k`. -/
def shiftCoins (ω : Coins) (k : ℕ) : Coins := fun i => ω (i + k)

theorem shiftCoins_shiftCoins (ω : Coins) (k l : ℕ) :
    shiftCoins (shiftCoins ω k) l = shiftCoins ω (l + k) := by
  funext i
  simp only [shiftCoins, Nat.add_assoc]

theorem uniform_apply {X : Type} [Fintype X] [Nonempty X] (x : X) :
    uniform X x = (Fintype.card X : ℝ≥0∞)⁻¹ := rfl

theorem measurable_coins {ι : Type} (e : ι → ℕ) : Measurable fun ω : Coins => fun i => ω (e i) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (e i)

/-- Finitely many distinct coins take given values with probability `2^{-n}`. -/
theorem coinLaw_eq {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → ℕ}
    (he : Function.Injective e) (z : ι → Bool) :
    coinLaw {ω | ∀ i, ω (e i) = z i} = uniform (ι → Bool) z := by
  classical
  let t : ℕ → Set Bool := fun n => {b | ∀ i, e i = n → b = z i}
  have hset : {ω : Coins | ∀ i, ω (e i) = z i} = Set.pi ↑(Finset.univ.image e) t := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range, t]
    constructor
    · rintro h _ ⟨i, rfl⟩ i' hi'
      rw [he hi']
      exact h i
    · intro h i
      exact h (e i) ⟨i, rfl⟩ i rfl
  have ht (i : ι) : t (e i) = {z i} := by
    ext b
    simp only [t, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h => h i rfl, fun h i' hi' => by rw [he hi', h]⟩
  rw [hset, coinLaw, Measure.infinitePi_pi _ fun _ _ => (Set.toFinite _).measurableSet,
    Finset.prod_image fun i _ j _ h => he h]
  simp only [ht, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), uniform_apply,
    Finset.prod_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fun]
  rw [Nat.cast_pow, ENNReal.inv_pow]

/-- The law of finitely many distinct coins is uniform. -/
theorem coinLaw_map {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → ℕ}
    (he : Function.Injective e) :
    coinLaw.map (fun ω i => ω (e i)) = (uniform (ι → Bool)).toMeasure := by
  refine Measure.ext_iff_singleton.mpr fun z => ?_
  rw [Measure.map_apply (measurable_coins e) (measurableSet_singleton z),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z), ← coinLaw_eq he z]
  congr 1
  ext ω
  simp [funext_iff]

/-- Blocks of distinct coins are independent and uniform. -/
theorem coinLaw_blocks {C : Type} [Fintype C] (width : C → ℕ)
    (e : (c : C) → Fin (width c) → ℕ)
    (he : Function.Injective fun p : (c : C) × Fin (width c) => e p.1 p.2)
    (T : (c : C) → Set (Word (width c))) :
    coinLaw {ω | ∀ c, (fun k => ω (e c k)) ∈ T c} =
      ∏ c, (uniform (Word (width c))).toMeasure (T c) := by
  classical
  have hm : Measurable fun ω : Coins => fun c (k : Fin (width c)) => ω (e c k) :=
    measurable_pi_iff.mpr fun c => measurable_pi_iff.mpr fun k => measurable_pi_apply _
  have hmap : coinLaw.map (fun ω : Coins => fun c (k : Fin (width c)) => ω (e c k)) =
      Measure.pi fun c => (uniform (Word (width c))).toMeasure := by
    refine Measure.ext_iff_singleton.mpr fun g => ?_
    rw [Measure.map_apply hm (measurableSet_singleton g), ← Set.univ_pi_singleton g,
      Measure.pi_pi]
    have h₁ : (fun ω : Coins => fun c (k : Fin (width c)) => ω (e c k)) ⁻¹'
        Set.univ.pi (fun c => {g c}) =
          {ω | ∀ p : (c : C) × Fin (width c), ω (e p.1 p.2) = g p.1 p.2} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_singleton_iff, funext_iff,
        Set.mem_ofPred_eq, Sigma.forall]
    rw [h₁, coinLaw_eq he]
    simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), uniform_apply,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_sigma, Fintype.card_fin]
    push_cast
    simp only [ENNReal.inv_pow]
    exact (Finset.prod_pow_eq_pow_sum _ _ _).symm
  have h₂ : {ω : Coins | ∀ c, (fun k => ω (e c k)) ∈ T c} =
      (fun ω : Coins => fun c (k : Fin (width c)) => ω (e c k)) ⁻¹' Set.univ.pi T := by
    ext ω
    simp
  rw [h₂, ← Measure.map_apply hm (MeasurableSet.univ_pi fun c => (Set.toFinite _).measurableSet),
    hmap, Measure.pi_pi]

/-! ### Values of words -/

theorem value_lt (l : List Bool) : value l < 2 ^ l.length := by
  induction l with
  | nil => simp [value]
  | cons b l ih =>
    simp only [value, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

theorem value_injective {l l' : List Bool} (h : l.length = l'.length) (hv : value l = value l') :
    l = l' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons b l' => simp at h
  | cons b l ih =>
    cases l' with
    | nil => simp at h
    | cons b' l' =>
      simp only [value] at hv
      have hb : b = b' := by
        cases b <;> cases b' <;> simp only [Bool.toNat_false, Bool.toNat_true] at hv <;>
          first | rfl | omega
      subst hb
      have : value l = value l' := by
        cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] at hv <;> omega
      rw [ih (by simpa using h) this]

/-- Words of `w` bits are the numbers below `2 ^ w`. -/
noncomputable def valueEquiv (w : ℕ) : Word w ≃ Fin (2 ^ w) :=
  Equiv.ofBijective (fun z => ⟨value (List.ofFn z), by simpa using value_lt (List.ofFn z)⟩) <| by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun z z' h => ?_, by simp⟩
    have h' := value_injective (by simp) (congrArg Fin.val h)
    exact List.ofFn_injective h'

theorem valueEquiv_apply (w : ℕ) (z : Word w) : (valueEquiv w z).val = value (List.ofFn z) := rfl

theorem uniform_toMeasure {X : Type} [Fintype X] [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (S : Set X) [DecidablePred (· ∈ S)] :
    (uniform X).toMeasure S = ((Finset.univ.filter (· ∈ S)).card : ℝ≥0∞) / Fintype.card X := by
  rw [PMF.toMeasure_apply_fintype, div_eq_mul_inv]
  simp only [Set.indicator_apply, uniform_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

theorem card_value_lt (w K : ℕ) (hK : K ≤ 2 ^ w) :
    (Finset.univ.filter fun z : Word w => value (List.ofFn z) < K).card = K := by
  rw [Finset.card_equiv (valueEquiv w) (t := Finset.univ.filter fun m : Fin (2 ^ w) => m.val < K)
    fun z => by simp [valueEquiv_apply]]
  rw [Fin.card_filter_val_lt]
  omega

theorem card_value_eq (w y : ℕ) (hy : y < 2 ^ w) :
    (Finset.univ.filter fun z : Word w => value (List.ofFn z) = y).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨(valueEquiv w).symm ⟨y, hy⟩, Finset.ext fun z => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rw [Equiv.eq_symm_apply, Fin.ext_iff, valueEquiv_apply]

theorem uniform_singleton (n : ℕ) (x : Word n) :
    (uniform (Word n)).toMeasure {x} = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), uniform_apply]
  simp

theorem two_pow_clog_lt {K : ℕ} (hK : 0 < K) : 2 ^ Nat.clog 2 K < 2 * K := by
  rcases Nat.lt_or_ge K 2 with h | h
  · obtain rfl : K = 1 := by omega
    simp
  · have h₁ := Nat.pow_pred_clog_lt_self 2 h
    have h₂ : 1 ≤ Nat.clog 2 K := Nat.clog_pos one_lt_two h
    have : 2 ^ Nat.clog 2 K = 2 * 2 ^ (Nat.clog 2 K).pred := by
      rw [← pow_succ']
      exact congrArg _ (Nat.succ_pred_eq_of_pos h₂).symm
    omega

/-! ### Rejection from the next power of two -/

section Rejection

variable (K w : ℕ)

/-- The value of the `j`-th block of `w` coins after the first `o`, read as a number in binary
with the first coin as the lowest bit. -/
def blockValue (o j : ℕ) (ω : Coins) : ℕ := value (List.ofFn fun k : Fin w => ω (o + j * w + k))

/-- Some block after the first `o` coins is accepted, that is, has a value below `K`. -/
abbrev Found (o : ℕ) (ω : Coins) : Prop := ∃ j, blockValue w o j ω < K

open Classical in
/-- The number of rejected attempts before the first accepted block. -/
noncomputable def attempts (o : ℕ) (ω : Coins) : ℕ :=
  if h : Found K w o ω then Nat.find h else 0

/-- The value drawn, that of the first accepted block. -/
noncomputable def drawn (o : ℕ) (ω : Coins) : ℕ := blockValue w o (attempts K w o ω) ω

/-- The words of `w` bits that are rejected. -/
def rejected : Set (Word w) := {z | K ≤ value (List.ofFn z)}

variable {K w}

theorem attempts_spec {o : ℕ} {ω : Coins} (h : Found K w o ω) :
    (∀ i < attempts K w o ω, K ≤ blockValue w o i ω) ∧ blockValue w o (attempts K w o ω) ω < K := by
  classical
  rw [attempts, dite_eq_left h]
  exact ⟨fun i hi => not_lt.mp (Nat.find_min h hi), Nat.find_spec h⟩

theorem le_of_lt_attempts {o : ℕ} {ω : Coins} {i : ℕ} (hi : i < attempts K w o ω) :
    K ≤ blockValue w o i ω := by
  classical
  by_cases h : Found K w o ω
  · exact (attempts_spec h).1 i hi
  · rw [attempts, dite_eq_right h] at hi
    omega

theorem attempts_eq {o j : ℕ} {ω : Coins} (h₁ : ∀ i < j, K ≤ blockValue w o i ω)
    (h₂ : blockValue w o j ω < K) : Found K w o ω ∧ attempts K w o ω = j := by
  classical
  have h : Found K w o ω := ⟨j, h₂⟩
  refine ⟨h, ?_⟩
  rw [attempts, dite_eq_left h, Nat.find_eq_iff]
  exact ⟨h₂, fun i hi => not_lt.mpr (h₁ i hi)⟩

theorem block_inj {o a a' : ℕ} {k k' : Fin w} (h : o + a * w + k = o + a' * w + k') :
    a = a' ∧ k = k' := by
  have hw : 0 < w := k.pos
  have h' : (k : ℕ) + w * a = k' + w * a' := by
    have := h
    rw [Nat.mul_comm a, Nat.mul_comm a'] at this
    omega
  have h₁ := congrArg (· / w) h'
  have h₂ := congrArg (· % w) h'
  simp only [Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt k.isLt, Nat.div_eq_of_lt k'.isLt,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt, Nat.mod_eq_of_lt k'.isLt] at h₁ h₂
  exact ⟨by omega, Fin.ext h₂⟩

theorem measurable_blockValue (o j : ℕ) : Measurable (blockValue w o j) :=
  (measurable_of_countable fun z : Word w => value (List.ofFn z)).comp
    (measurable_coins fun k : Fin w => o + j * w + k)

theorem measurableSet_rejects (o j : ℕ) :
    MeasurableSet {ω : Coins | ∀ i < j, K ≤ blockValue w o i ω} := by
  have : {ω : Coins | ∀ i < j, K ≤ blockValue w o i ω} =
      ⋂ i ∈ Finset.range j, blockValue w o i ⁻¹' {m | K ≤ m} := by
    ext ω
    simp
  rw [this]
  exact Finset.measurableSet_biInter _ fun i _ =>
    measurable_blockValue o i (Set.to_countable _).measurableSet

theorem measurableSet_prefix (n : ℕ) (x : Word n) :
    MeasurableSet {ω : Coins | ∀ i : Fin n, ω i = x i} := by
  have : {ω : Coins | ∀ i : Fin n, ω i = x i} =
      (fun ω : Coins => fun i : Fin n => ω i) ⁻¹' {x} := by
    ext ω
    simp [funext_iff]
  rw [this]
  exact measurable_coins _ (measurableSet_singleton x)

/-- The first `j` attempts after the first `o` coins are all rejected with probability `r ^ j`. -/
theorem coinLaw_rejects (o j : ℕ) :
    coinLaw {ω | ∀ i < j, K ≤ blockValue w o i ω} =
      (uniform (Word w)).toMeasure (rejected K w) ^ j := by
  rcases Nat.eq_zero_or_pos w with hw | hw
  · subst hw
    have : rejected K 0 = if K = 0 then Set.univ else ∅ := by
      ext z
      split_ifs with hK <;> simp [rejected, value, hK]
    have h₂ : {ω : Coins | ∀ i < j, K ≤ blockValue 0 o i ω} =
        if K = 0 ∨ j = 0 then Set.univ else ∅ := by
      ext ω
      split_ifs with hK
      · rcases hK with hK | hK <;> simp [blockValue, value, hK]
      · simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
        simp only [not_or] at hK
        exact ⟨0, Nat.pos_of_ne_zero hK.2, by simp [blockValue, value]; omega⟩
    rw [h₂, this]
    by_cases hK : K = 0 <;> by_cases hj : j = 0 <;> simp [hK, hj]
  have h := coinLaw_blocks (C := Fin j) (fun _ => w) (fun a k => o + a * w + k)
    (by
      rintro ⟨a, k⟩ ⟨a', k'⟩ h
      obtain ⟨h₁, h₂⟩ := block_inj (w := w) h
      obtain rfl : a = a' := Fin.ext h₁
      obtain rfl := h₂
      rfl) fun _ => rejected K w
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [← h]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, rejected, blockValue]
  exact ⟨fun h a => h a a.isLt, fun h i hi => h ⟨i, hi⟩⟩

/-- The first `n` coins are `x`, the first `j` attempts after them are rejected and the next one
has the value `y`. -/
theorem coinLaw_attempt (n j : ℕ) (x : Word n) (y : ℕ) :
    coinLaw {ω | (∀ i : Fin n, ω i = x i) ∧ (∀ i < j, K ≤ blockValue w n i ω) ∧
      blockValue w n j ω = y} =
      (uniform (Word n)).toMeasure {x} * ((uniform (Word w)).toMeasure (rejected K w) ^ j *
        (uniform (Word w)).toMeasure {z | value (List.ofFn z) = y}) := by
  classical
  let width : Option (Fin (j + 1)) → ℕ := fun c => c.elim n fun _ => w
  let e : (c : Option (Fin (j + 1))) → Fin (width c) → ℕ := fun c => match c with
    | none => fun i => (i : ℕ)
    | some a => fun k => n + a * w + k
  let T : (c : Option (Fin (j + 1))) → Set (Word (width c)) := fun c => match c with
    | none => ({x} : Set (Word n))
    | some a => if (a : ℕ) < j then rejected K w else {z | value (List.ofFn z) = y}
  have he : Function.Injective fun p : (c : Option (Fin (j + 1))) × Fin (width c) => e p.1 p.2 := by
    rintro ⟨c, k⟩ ⟨c', k'⟩ h
    cases c with
    | none =>
      cases c' with
      | none =>
        have h' : (k : ℕ) = k' := h
        exact Sigma.ext rfl (heq_of_eq (Fin.ext h'))
      | some a' =>
        have h' : (k : ℕ) = n + a' * w + k' := h
        have hk : (k : ℕ) < n := k.isLt
        omega
    | some a =>
      cases c' with
      | none =>
        have h' : n + a * w + k = (k' : ℕ) := h
        have hk : (k' : ℕ) < n := k'.isLt
        omega
      | some a' =>
        have h' : n + a * w + (k : Fin w) = n + a' * w + (k' : Fin w) := h
        obtain ⟨h₁, h₂⟩ := block_inj (w := w) h'
        obtain rfl : a = a' := Fin.ext h₁
        obtain rfl := h₂
        rfl
  have h := coinLaw_blocks width e he T
  rw [Fintype.prod_option, Fin.prod_univ_castSucc] at h
  have h₀ : (uniform (Word (width none))).toMeasure (T none) =
      (uniform (Word n)).toMeasure {x} := rfl
  have h₁ (a : Fin j) : (uniform (Word (width (some a.castSucc)))).toMeasure (T (some a.castSucc)) =
      (uniform (Word w)).toMeasure (rejected K w) := by
    change (uniform (Word w)).toMeasure
      (if (a : ℕ) < j then rejected K w else {z : Word w | value (List.ofFn z) = y}) = _
    rw [ite_eq_left a.isLt]
  have h₂ : (uniform (Word (width (some (Fin.last j))))).toMeasure (T (some (Fin.last j))) =
      (uniform (Word w)).toMeasure {z | value (List.ofFn z) = y} := by
    change (uniform (Word w)).toMeasure
      (if j < j then rejected K w else {z : Word w | value (List.ofFn z) = y}) = _
    rw [ite_eq_right (lt_irrefl j)]
  rw [h₀, Finset.prod_congr rfl fun a _ => h₁ a, h₂, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at h
  rw [← h]
  congr 1
  ext ω
  constructor
  · rintro ⟨hx, hr, hy⟩ c
    cases c with
    | none => exact funext hx
    | some a =>
      change (fun k : Fin w => ω (n + a * w + k)) ∈
        (if (a : ℕ) < j then rejected K w else {z : Word w | value (List.ofFn z) = y})
      split_ifs with ha
      · exact hr a ha
      · have haj : (a : ℕ) = j := by omega
        change value (List.ofFn fun k : Fin w => ω (n + a * w + k)) = y
        rw [haj]
        exact hy
  · intro hω
    refine ⟨fun i => congrFun (hω none) i, fun i hi => ?_, ?_⟩
    · have h' : (fun k : Fin w => ω (n + i * w + k)) ∈
          (if i < j then rejected K w else {z : Word w | value (List.ofFn z) = y}) :=
        hω (some ⟨i, by omega⟩)
      rw [ite_eq_left hi] at h'
      exact h'
    · have h' : (fun k : Fin w => ω (n + j * w + k)) ∈
          (if j < j then rejected K w else {z : Word w | value (List.ofFn z) = y}) :=
        hω (some (Fin.last j))
      rw [ite_eq_right (lt_irrefl j)] at h'
      exact h'

theorem card_word (w : ℕ) : (Fintype.card (Word w) : ℝ≥0∞) = 2 ^ w := by
  simp

theorem card_word' (w : ℕ) : Fintype.card (Word w) = 2 ^ w := by
  simp

theorem one_sub_rejected (hK : K ≤ 2 ^ w) :
    1 - (uniform (Word w)).toMeasure (rejected K w) = K / 2 ^ w := by
  classical
  rw [← prob_compl_eq_one_sub (Set.toFinite _).measurableSet, uniform_toMeasure, card_word]
  have : (Finset.univ.filter (· ∈ (rejected K w)ᶜ)) =
      Finset.univ.filter fun z : Word w => value (List.ofFn z) < K := by
    ext z
    simp [rejected]
  rw [this, card_value_lt w K hK]

theorem rejected_lt_one (hK : K ≤ 2 ^ w) (hK₀ : 0 < K) :
    (uniform (Word w)).toMeasure (rejected K w) < 1 := by
  have h := one_sub_rejected hK
  have hpos : (0 : ℝ≥0∞) < K / 2 ^ w :=
    ENNReal.div_pos (by exact_mod_cast hK₀.ne') (by simp)
  rw [← h] at hpos
  exact tsub_pos_iff_lt.mp hpos

/-- Almost surely some attempt is accepted. -/
theorem coinLaw_not_found (hK : K ≤ 2 ^ w) (hK₀ : 0 < K) (o : ℕ) :
    coinLaw {ω | ¬Found K w o ω} = 0 := by
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (rejected_lt_one hK hK₀)) fun j => ?_) bot_le
  rw [← coinLaw_rejects o j]
  refine measure_mono fun ω hω i _ => ?_
  simp only [Set.mem_ofPred_eq, not_exists, not_lt] at hω
  exact hω i

theorem found_drawn_eq (n : ℕ) (x : Word n) {y : ℕ} (hy : y < K) :
    {ω | Found K w n ω ∧ (∀ i : Fin n, ω i = x i) ∧ drawn K w n ω = y} =
      ⋃ j, {ω | (∀ i : Fin n, ω i = x i) ∧ (∀ i < j, K ≤ blockValue w n i ω) ∧
        blockValue w n j ω = y} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨hf, hx, hy'⟩
    exact ⟨attempts K w n ω, hx, (attempts_spec hf).1, hy'⟩
  · rintro ⟨j, hx, h₁, h₂⟩
    obtain ⟨hf, hj⟩ := attempts_eq h₁ (h₂ ▸ hy)
    exact ⟨hf, hx, by rw [drawn, hj, h₂]⟩

theorem measurableSet_found_drawn (n : ℕ) (x : Word n) {y : ℕ} (hy : y < K) :
    MeasurableSet {ω | Found K w n ω ∧ (∀ i : Fin n, ω i = x i) ∧ drawn K w n ω = y} := by
  rw [found_drawn_eq n x hy]
  exact MeasurableSet.iUnion fun j => (measurableSet_prefix n x).inter
    ((measurableSet_rejects n j).inter (measurable_blockValue n j (measurableSet_singleton y)))

theorem measurableSet_found (o : ℕ) : MeasurableSet {ω | Found K w o ω} := by
  have : {ω | Found K w o ω} = ⋃ j, blockValue w o j ⁻¹' {m | m < K} := by
    ext ω
    simp
  rw [this]
  exact MeasurableSet.iUnion fun j => measurable_blockValue o j (Set.to_countable _).measurableSet

/-- **The law of the draw.** The first `n` coins and the value drawn after them by rejection are
independent and uniform. -/
theorem coinLaw_drawn (hK : K ≤ 2 ^ w) (n : ℕ) (x : Word n) (y : ℕ) (hy : y < K) :
    coinLaw {ω | Found K w n ω ∧ (∀ i : Fin n, ω i = x i) ∧ drawn K w n ω = y} =
      ((2 : ℝ≥0∞) ^ n)⁻¹ * (K : ℝ≥0∞)⁻¹ := by
  let A : ℕ → Set Coins := fun j => {ω | (∀ i : Fin n, ω i = x i) ∧
    (∀ i < j, K ≤ blockValue w n i ω) ∧ blockValue w n j ω = y}
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    intro j j' hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨-, h₁, h₂⟩ ⟨-, h₁', h₂'⟩
    rcases lt_or_gt_of_ne hne with h | h
    · have := h₁' j h
      omega
    · have := h₁ j' h
      omega
  have hmeas (j : ℕ) : MeasurableSet (A j) :=
    (measurableSet_prefix n x).inter ((measurableSet_rejects n j).inter
      (measurable_blockValue n j (measurableSet_singleton y)))
  have hy' : y < 2 ^ w := hy.trans_le hK
  rw [found_drawn_eq n x hy, measure_iUnion hdisj hmeas]
  simp only [A, coinLaw_attempt]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, one_sub_rejected hK,
    uniform_singleton, uniform_toMeasure, card_word]
  congr 1
  have hc : (Finset.univ.filter (· ∈ {z : Word w | value (List.ofFn z) = y})) =
      Finset.univ.filter fun z : Word w => value (List.ofFn z) = y := rfl
  rw [hc, card_value_eq w y hy', Nat.cast_one, ENNReal.inv_div (by simp) (by simp),
    div_eq_mul_inv, one_div, mul_right_comm, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

theorem sum_range_odd (m : ℕ) : ∑ j ∈ Finset.range m, (2 * j + 1) = m ^ 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Each attempt up to the accepted one comes after rejected ones only. -/
theorem attempts_le_tsum (o : ℕ) (ω : Coins) (f : ℕ → ℝ≥0∞) :
    ∑ j ∈ Finset.range (attempts K w o ω + 1), f j ≤
      ∑' j, f j * {ω | ∀ i < j, K ≤ blockValue w o i ω}.indicator 1 ω := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)) (sum_le_tsum _)
  rw [Set.indicator_of_mem, Pi.one_apply, mul_one]
  intro i hi
  exact le_of_lt_attempts (hi.trans_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

theorem lintegral_tsum_rejects (o : ℕ) (f : ℕ → ℝ≥0∞) :
    ∫⁻ ω, ∑' j, f j * {ω | ∀ i < j, K ≤ blockValue w o i ω}.indicator 1 ω ∂coinLaw =
      ∑' j, f j * (uniform (Word w)).toMeasure (rejected K w) ^ j := by
  rw [lintegral_tsum fun j => ((measurable_one.indicator (measurableSet_rejects o j)).const_mul
    _).aemeasurable]
  refine tsum_congr fun j => ?_
  rw [lintegral_const_mul _ (measurable_one.indicator (measurableSet_rejects o j)),
    lintegral_indicator_one (measurableSet_rejects o j), coinLaw_rejects]

theorem lintegral_attempts_le (o : ℕ) :
    ∫⁻ ω, (attempts K w o ω + 1 : ℝ≥0∞) ∂coinLaw ≤
      (1 - (uniform (Word w)).toMeasure (rejected K w))⁻¹ := by
  calc ∫⁻ ω, (attempts K w o ω + 1 : ℝ≥0∞) ∂coinLaw
      ≤ ∫⁻ ω, ∑' j, 1 * {ω | ∀ i < j, K ≤ blockValue w o i ω}.indicator 1 ω ∂coinLaw := by
        refine lintegral_mono fun ω => le_trans (le_of_eq ?_) (attempts_le_tsum o ω fun _ => 1)
        simp
    _ = _ := by
        rw [lintegral_tsum_rejects]
        simp [ENNReal.tsum_geometric]

/-- "Sampling finite menus by rejection from the next power of two takes fewer than two attempts
in expectation." The menu is `Fin K`, and an attempt reads `⌈log K⌉` coins. -/
theorem lintegral_attempts_lt_two (hK : 0 < K) (o : ℕ) :
    ∫⁻ ω, (attempts K (Nat.clog 2 K) o ω + 1 : ℝ≥0∞) ∂coinLaw < 2 := by
  have hle : K ≤ 2 ^ Nat.clog 2 K := Nat.le_pow_clog one_lt_two K
  have hlt : 2 ^ Nat.clog 2 K < 2 * K := two_pow_clog_lt hK
  refine (lintegral_attempts_le o).trans_lt ?_
  rw [one_sub_rejected hle, ENNReal.inv_div (by simp) (by simp),
    ENNReal.div_lt_iff (Or.inl (by exact_mod_cast hK.ne')) (Or.inl (by simp))]
  exact_mod_cast hlt

theorem rejected_le_half (hK : K ≤ 2 ^ w) (h₂ : 2 ^ w ≤ 2 * K) :
    (uniform (Word w)).toMeasure (rejected K w) ≤ 2⁻¹ := by
  have h := one_sub_rejected hK
  have hr : (uniform (Word w)).toMeasure (rejected K w) ≤ 1 := prob_le_one
  rw [← ENNReal.sub_sub_cancel ENNReal.one_ne_top hr, h, ← ENNReal.one_sub_inv_two]
  refine tsub_le_tsub_left ?_ 1
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp))]
  calc (2⁻¹ : ℝ≥0∞) * 2 ^ w ≤ 2⁻¹ * (2 * K) := by gcongr; exact_mod_cast h₂
    _ = K := by rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

theorem tsum_odd_mul_half : ∑' j : ℕ, (2 * j + 1 : ℝ≥0∞) * 2⁻¹ ^ j = 6 := by
  have hr : ‖(2⁻¹ : ℝ)‖ < 1 := by norm_num
  have hs₁ : Summable fun j : ℕ => (j : ℝ) * 2⁻¹ ^ j :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable
  have hs₂ : Summable fun j : ℕ => (2⁻¹ : ℝ) ^ j :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hfun : (fun j : ℕ => (2 * j + 1 : ℝ) * 2⁻¹ ^ j) =
      fun j : ℕ => 2 * ((j : ℝ) * 2⁻¹ ^ j) + 2⁻¹ ^ j := by
    funext j
    ring
  have hsum : Summable fun j : ℕ => (2 * j + 1 : ℝ) * 2⁻¹ ^ j := by
    rw [hfun]
    exact (hs₁.mul_left 2).add hs₂
  have hreal : ∑' j : ℕ, (2 * j + 1 : ℝ) * 2⁻¹ ^ j = 6 := by
    rw [hfun, (hs₁.mul_left 2).tsum_add hs₂, tsum_mul_left,
      tsum_coe_mul_geometric_of_norm_lt_one hr, tsum_geometric_inv_two]
    norm_num
  have h6 : (6 : ℝ≥0∞) = ENNReal.ofReal 6 := by simp
  rw [h6, ← hreal, ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum]
  refine tsum_congr fun j => ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_inv_of_pos (by norm_num)]
  congr 1
  · rw [show (2 * j + 1 : ℝ) = ((2 * j + 1 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
    push_cast
    rfl
  · simp

/-- The second moment of the number of attempts is at most `6` when `2 ^ w ≤ 2K`. -/
theorem lintegral_attempts_sq_le (hK : K ≤ 2 ^ w) (h₂ : 2 ^ w ≤ 2 * K) (o : ℕ) :
    ∫⁻ ω, (attempts K w o ω + 1 : ℝ≥0∞) ^ 2 ∂coinLaw ≤ 6 := by
  calc ∫⁻ ω, (attempts K w o ω + 1 : ℝ≥0∞) ^ 2 ∂coinLaw
      ≤ ∫⁻ ω, ∑' j : ℕ, (2 * (j : ℝ≥0∞) + 1) *
          {ω | ∀ i < j, K ≤ blockValue w o i ω}.indicator 1 ω ∂coinLaw := by
        refine lintegral_mono fun ω => le_trans (le_of_eq ?_)
          (attempts_le_tsum o ω fun j => 2 * (j : ℝ≥0∞) + 1)
        have := sum_range_odd (attempts K w o ω + 1)
        exact_mod_cast this.symm
    _ = ∑' j : ℕ, (2 * (j : ℝ≥0∞) + 1) * (uniform (Word w)).toMeasure (rejected K w) ^ j :=
        lintegral_tsum_rejects o _
    _ ≤ ∑' j : ℕ, (2 * (j : ℝ≥0∞) + 1) * 2⁻¹ ^ j :=
        tsum_le_tsum fun j => by gcongr; exact rejected_le_half hK h₂
    _ = 6 := tsum_odd_mul_half

end Rejection

/-! ### The sampler as a command -/

namespace Command

/-- Flip a coin and push it onto register `r`. -/
def flipPush (r : ℕ) : Command := flip (push r false) (push r true)

/-- Replace the word in register `0` by as many coins, the first coin first. -/
def flips : Command := seq (loop 0 (flipPush 1) (flipPush 1)) (move 1 0)

/-- One attempt of rejection sampling: flip `m` more coins after the coins `acc`, then push the code
of the value read onto register `0` if it is below `K`, and otherwise push a one onto register `1`
to ask for another attempt. -/
def attempt (K : ℕ) : List Bool → ℕ → Command
  | acc, 0 => if value acc < K then pushes 0 (enc (value acc)) else push 1 true
  | acc, m + 1 => flip (attempt K (acc ++ [false]) m) (attempt K (acc ++ [true]) m)

/-- **Rejection sampling.** Attempts of `w` coins until one is accepted. The loop on register `1`
runs once more for each rejected attempt. -/
def reject (K w : ℕ) : Command := seq (push 1 true) (loop 1 skip (attempt K [] w))

end Command

section Runs

variable {mem : Memory}

theorem shiftCoins_zero (ω : Coins) : shiftCoins ω 0 = ω := rfl

theorem Runs.flip {z o : Command} {n : ℕ} {s s' : Store}
    (h : Runs mem (bif s.coins 0 then o else z) n s.flipped s') :
    Runs mem (.flip z o) (n + 1) s s' := by
  obtain ⟨t, ht, h⟩ := h
  cases hc : s.coins 0
  · rw [hc, Bool.cond_false] at h
    exact ⟨t + 1, by omega, .flip_zero hc h⟩
  · rw [hc, Bool.cond_true] at h
    exact ⟨t + 1, by omega, .flip_one hc h⟩

/-- A command on some registers runs the same above others. -/
theorem Runs.shift_st {c : Command} {n : ℕ} {ws ws' : List (List Bool)} {ω ω' : Coins}
    (h : Runs mem c n (st ws ω) (st ws' ω')) (pre : List (List Bool)) :
    Runs mem (c.shift pre.length) n (st (pre ++ ws) ω) (st (pre ++ ws') ω') := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨t, ht, ?_⟩
  rw [← above_st, ← above_st]
  exact h.shift pre

theorem runs_flipPush {r : ℕ} {ws : List (List Bool)} (hr : r < ws.length) (ω : Coins) :
    Runs mem (Command.flipPush r) 2 (st ws ω)
      (st (ws.set r (ω 0 :: ws.getD r [])) (shiftCoins ω 1)) := by
  refine Runs.flip ?_
  change Runs mem (bif ω 0 then Command.push r true else Command.push r false) 1
    (st ws (shiftCoins ω 1)) _
  have h := Runs.push (mem := mem) r (ω 0) (st ws (shiftCoins ω 1))
  rw [st_regs, st_set hr] at h
  revert h
  cases ω 0 <;> exact id

theorem runs_flipsLoop (u acc : List Bool) (ω : Coins) :
    Runs mem (.loop 0 (Command.flipPush 1) (Command.flipPush 1)) (3 * u.length + 1)
      (st [u, acc] ω)
      (st [[], (List.ofFn fun i : Fin u.length => ω i).reverse ++ acc]
        (shiftCoins ω u.length)) := by
  induction u generalizing acc ω with
  | nil => exact .loop_empty rfl
  | cons b u ih =>
    have h₁ : Runs mem (if b then Command.flipPush 1 else Command.flipPush 1) 2
        ((st [b :: u, acc] ω).set 0 u) (st [u, ω 0 :: acc] (shiftCoins ω 1)) := by
      rw [st_set (by simp)]
      have := runs_flipPush (mem := mem) (r := 1) (ws := [u, acc]) (by simp) ω
      cases b <;> simpa using this
    have h := Runs.loop_cons (r := 0) (b := b) (w := u) rfl h₁ (ih (ω 0 :: acc) (shiftCoins ω 1))
    rw [shiftCoins_shiftCoins] at h
    have e : (List.ofFn fun i : Fin u.length => shiftCoins ω 1 i).reverse ++ ω 0 :: acc =
        (List.ofFn fun i : Fin (b :: u).length => ω i).reverse ++ acc := by
      simp [List.ofFn_succ, shiftCoins]
    rw [e] at h
    exact h.mono (by simp; omega)

theorem runs_flips (u : List Bool) (ω : Coins) :
    Runs mem Command.flips (5 * u.length + 2) (st [u] ω)
      (st [List.ofFn fun i : Fin u.length => ω i] (shiftCoins ω u.length)) := by
  have h₁ := runs_flipsLoop (mem := mem) u [] ω
  simp only [List.append_nil] at h₁
  have h₂ := runs_move_st (mem := mem) (a := 1) (b := 0) (by decide)
    (ws := [[], (List.ofFn fun i : Fin u.length => ω i).reverse ++ []]) (by simp) (by simp)
    (shiftCoins ω u.length)
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.append_nil, List.reverse_reverse,
    List.set_cons_zero, List.set_cons_succ] at h₂
  have e₁ : st [u] ω = st [u, []] ω := st_ext (by rintro (_ | _ | r) <;> rfl) ω
  have e₂ : st [List.ofFn fun i : Fin u.length => ω i, []] (shiftCoins ω u.length) =
      st [List.ofFn fun i : Fin u.length => ω i] (shiftCoins ω u.length) :=
    st_ext (by rintro (_ | _ | r) <;> rfl) _
  rw [e₁, ← e₂]
  refine (h₁.seq h₂).mono ?_
  simp
  omega

theorem runs_flips_of_length {u : List Bool} {n : ℕ} (hu : u.length = n) (ω : Coins) :
    Runs mem Command.flips (5 * n + 2) (st [u] ω)
      (st [List.ofFn fun i : Fin n => ω i] (shiftCoins ω n)) := by
  subst hu
  exact runs_flips u ω

theorem runs_attempt (K : ℕ) (acc : List Bool) (m : ℕ) (ω : Coins) :
    Runs mem (Command.attempt K acc m) (m + K + 2) (st [[], []] ω)
      (if value (acc ++ List.ofFn fun i : Fin m => ω i) < K then
        st [enc (value (acc ++ List.ofFn fun i : Fin m => ω i)), []] (shiftCoins ω m)
      else st [[], [true]] (shiftCoins ω m)) := by
  induction m generalizing acc ω with
  | zero =>
    simp only [List.ofFn_zero, List.append_nil, shiftCoins_zero, Command.attempt]
    split_ifs with h
    · have h₁ := runs_pushes (mem := mem) 0 (enc (value acc)) (st [[], []] ω)
      rw [st_regs, st_set (by simp)] at h₁
      simp only [List.getD_cons_zero, List.append_nil, List.set_cons_zero] at h₁
      refine h₁.mono ?_
      simp [enc]
      omega
    · have h₁ := Runs.push (mem := mem) 1 true (st [[], []] ω)
      rw [st_regs, st_set (by simp)] at h₁
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero,
        List.set_cons_succ] at h₁
      exact h₁.mono (by omega)
  | succ m ih =>
    have e : ∀ b : Bool, acc ++ (List.ofFn fun i : Fin (m + 1) => ω i) =
        (acc ++ [ω 0]) ++ List.ofFn fun i : Fin m => shiftCoins ω 1 i := by
      intro _
      simp [List.ofFn_succ, shiftCoins]
    rw [e true, ← shiftCoins_shiftCoins]
    refine (Runs.flip (n := m + K + 2) ?_).mono (by omega)
    change Runs mem (bif ω 0 then Command.attempt K (acc ++ [true]) m
      else Command.attempt K (acc ++ [false]) m) _ (st [[], []] (shiftCoins ω 1)) _
    have h := ih (acc ++ [ω 0]) (shiftCoins ω 1)
    revert h
    cases ω 0 <;> exact id

theorem blockValue_shift (w o j : ℕ) (ω : Coins) :
    blockValue w o j ω = blockValue w 0 j (shiftCoins ω o) :=
  congrArg value (congrArg List.ofFn (funext fun k => congrArg ω (by ring)))

theorem blockValue_succ (w j : ℕ) (ω : Coins) :
    blockValue w 0 (j + 1) ω = blockValue w 0 j (shiftCoins ω w) :=
  congrArg value (congrArg List.ofFn (funext fun k => congrArg ω (by ring)))

theorem runs_rejectLoop (K w j : ℕ) (ω : Coins) (h₁ : ∀ i < j, K ≤ blockValue w 0 i ω)
    (h₂ : blockValue w 0 j ω < K) :
    Runs mem (.loop 1 .skip (Command.attempt K [] w)) ((j + 1) * (w + K + 4)) (st [[], [true]] ω)
      (st [enc (blockValue w 0 j ω), []] (shiftCoins ω ((j + 1) * w))) := by
  have hv (ω : Coins) : value ([] ++ List.ofFn fun i : Fin w => ω i) = blockValue w 0 0 ω := by
    simp [blockValue]
  induction j generalizing ω with
  | zero =>
    have ha := runs_attempt (mem := mem) K [] w ω
    rw [hv, ite_eq_left h₂] at ha
    have h := Runs.loop_cons (mem := mem) (r := 1) (z := .skip) (o := Command.attempt K [] w)
      (b := true) (w := []) (s := st [[], [true]] ω) rfl
      (by rw [st_set (by simp)]; exact ha) (Runs.loop_empty rfl)
    simpa using h.mono (by omega)
  | succ j ih =>
    have ha := runs_attempt (mem := mem) K [] w ω
    rw [hv, ite_eq_right (not_lt.mpr (h₁ 0 (by omega)))] at ha
    have hrest := ih (shiftCoins ω w) (fun i hi => by rw [← blockValue_succ]; exact h₁ _ (by omega))
      (by rw [← blockValue_succ]; exact h₂)
    have h := Runs.loop_cons (mem := mem) (r := 1) (z := .skip) (o := Command.attempt K [] w)
      (b := true) (w := []) (s := st [[], [true]] ω) rfl
      (by rw [st_set (by simp)]; exact ha) hrest
    rw [← blockValue_succ, shiftCoins_shiftCoins] at h
    have e : (j + 1) * w + w = (j + 1 + 1) * w := by ring
    rw [e] at h
    refine h.mono ?_
    nlinarith

theorem runs_reject (K w j : ℕ) (ω : Coins) (h₁ : ∀ i < j, K ≤ blockValue w 0 i ω)
    (h₂ : blockValue w 0 j ω < K) :
    Runs mem (Command.reject K w) ((j + 1) * (w + K + 4) + 1) (st [[]] ω)
      (st [enc (blockValue w 0 j ω)] (shiftCoins ω ((j + 1) * w))) := by
  have e₁ : st [[]] ω = st [[], []] ω := st_ext (by rintro (_ | _ | r) <;> rfl) ω
  have e₂ : st [enc (blockValue w 0 j ω)] (shiftCoins ω ((j + 1) * w)) =
      st [enc (blockValue w 0 j ω), []] (shiftCoins ω ((j + 1) * w)) :=
    st_ext (by rintro (_ | _ | r) <;> rfl) _
  rw [e₁, e₂]
  have h₀ := Runs.push (mem := mem) 1 true (st [[], []] ω)
  rw [st_regs, st_set (by simp)] at h₀
  simp only [List.getD_cons_succ, List.getD_cons_zero, List.set_cons_succ,
    List.set_cons_zero] at h₀
  exact (h₀.seq (runs_rejectLoop K w j ω h₁ h₂)).mono (by omega)

end Runs

/-! ### Expected polynomial time -/

/-- The running time of a program on an input and coins: the least number of steps within which it
outputs, or `⊤` if it never halts. -/
noncomputable def Program.time (p : Program) (mem : Memory) (w : List Bool) (ω : Coins) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : ∃ o, p.Outputs mem w ω t o), (t : ℕ∞)

theorem Program.time_le {p : Program} {mem : Memory} {w o : List Bool} {ω : Coins} {t : ℕ}
    (h : p.Outputs mem w ω t o) : (p.time mem w ω : ℝ≥0∞) ≤ t := by
  have : p.time mem w ω ≤ t := iInf₂_le t ⟨o, h⟩
  calc (p.time mem w ω : ℝ≥0∞) ≤ ((t : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_le.mpr this
    _ = t := ENat.toENNReal_coe t

/-- **Expected polynomial time.** On the input `a` the program outputs `b` with the probability
`μ a b` that the law gives it, whatever the memory, and its expected number of steps is at most a
fixed power of the size of `a`. -/
def ExpectedPolyTime {α β : Type} [Coded α] [Coded β] (μ : α → PMF β) : Prop :=
  ∃ (p : Program) (k : ℕ), ∀ mem a,
    (∀ b, coinLaw {ω | ∃ t, p.Outputs mem (enc a) ω t (enc b)} = μ a b) ∧
    ∫⁻ ω, (p.time mem (enc a) ω : ℝ≥0∞) ∂coinLaw ≤ ((size a + 2) ^ k : ℕ)

/-- A function computed in polynomial time is computed in expected polynomial time. -/
theorem PolyTime.expectedPolyTime {α β : Type} [Coded α] [Coded β] {f : α → β}
    (hf : PolyTime f) : ExpectedPolyTime fun a => PMF.pure (f a) := by
  classical
  obtain ⟨p, k, hp⟩ := hf
  refine ⟨p, k, fun mem a => ⟨fun b => ?_, ?_⟩⟩
  · rw [PMF.pure_apply]
    split_ifs with hb
    · subst hb
      rw [show {ω | ∃ t, p.Outputs mem (enc a) ω t (enc (f a))} = Set.univ from
        Set.eq_univ_of_forall fun ω => ⟨_, hp mem ω a⟩, measure_univ]
    · have : {ω | ∃ t, p.Outputs mem (enc a) ω t (enc b)} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨t, ht⟩
        exact hb (Coded.enc_injective (ht.unique (hp mem ω a)))
      rw [this, measure_empty]
  · calc ∫⁻ ω, (p.time mem (enc a) ω : ℝ≥0∞) ∂coinLaw
        ≤ ∫⁻ _, (((size a + 2) ^ k : ℕ) : ℝ≥0∞) ∂coinLaw :=
          lintegral_mono fun ω => Program.time_le (hp mem ω a)
      _ = _ := by simp

section Draw

variable {α β : Type} [Coded α] [Coded β]

/-- The sampler: from `a`, the word of `B a` ones, then as many coins, then an element of `Fin K`
by rejection with attempts of `w` coins, then `F`. -/
def drawCommand (cA cD : Command) (K w : ℕ) : Command :=
  .seq cA (.seq .unpacking (.seq (Command.flips.shift 1) (.seq ((Command.reject K w).shift 2)
    (.seq (Command.packing.shift 1) (.seq .packing cD)))))

theorem arith_bound (S G c : ℕ) : S + ((G + 1) * c + 1) ≤ (S + (c + 1)) * (G + 1) := by
  nlinarith

/-- **Joint rejection sampling.** Draw `B a` free coins and a uniform element of `Fin K` by
rejection from the next power of two, then compute `F` deterministically. -/
theorem expectedPolyTime_draw {B : α → ℕ} (hB : PolyTime B) (K : ℕ) [NeZero K]
    {F : α × (List Bool × ℕ) → β} (hF : PolyTime F) :
    ExpectedPolyTime fun a =>
      (uniform (Word (B a) × Fin K)).map fun x => F (a, (List.ofFn x.1, x.2.val)) := by
  classical
  set w := Nat.clog 2 K with hw
  have hK₀ : 0 < K := NeZero.pos K
  have hK : K ≤ 2 ^ w := Nat.le_pow_clog one_lt_two K
  have hK₂ : 2 ^ w ≤ 2 * K := (two_pow_clog_lt hK₀).le
  have hB' : Feasible fun x : Memory × α => B x.2 := hB.feasible
  obtain ⟨b, hb, hbB⟩ := Feasible.poly_bound hB'
  have hAf : Feasible fun x : Memory × α => (x.2, Raw.mk (List.replicate (B x.2) true)) :=
    Feasible.arg.pair (Feasible.raw (Feasible.replicate hB' (Feasible.const true)))
  have hDf : Feasible fun x : Memory × (α × (Raw × ℕ)) => F (x.2.1, (x.2.2.1.word, x.2.2.2)) :=
    hF.feasible.comp (Feasible.arg.fst.pair (Feasible.arg.snd.fst.word.pair Feasible.arg.snd.snd))
  obtain ⟨cA, kA, hA⟩ := hAf
  obtain ⟨cD, kD, hD⟩ := hDf
  obtain ⟨p, Kc, hp⟩ := exists_program_of_command (drawCommand cA cD K w)
  let Q : ℕ → ℕ := fun s => (s + 2) ^ kA + (5 * (2 * s + b s + 1) + 5) + (5 * b s + 2) +
    (7 * (2 * b s + K + 2) + 6) + (7 * (2 * s + 2 * b s + K + 3) + 6) +
    (2 * s + 2 * b s + K + 3 + 2) ^ kD + (w + K + 4 + 1)
  have hQ : Poly Q := by
    have h₁ : Poly fun s => 2 * s + 2 * b s + K + 3 :=
      ((((Poly.const 2).mul .id).add ((Poly.const 2).mul hb)).add (.const K)).add (.const 3)
    exact ((((((Poly.pow kA).add (((Poly.const 5).mul ((((Poly.const 2).mul .id).add hb).add
      (.const 1))).add (.const 5))).add (((Poly.const 5).mul hb).add (.const 2))).add
      (((Poly.const 7).mul ((((Poly.const 2).mul hb).add (.const K)).add (.const 2))).add
        (.const 6))).add (((Poly.const 7).mul ((((((Poly.const 2).mul .id).add
          ((Poly.const 2).mul hb)).add (.const K)).add (.const 3)))).add (.const 6))).add
      ((Poly.pow kD).comp h₁)).add (.const _)
  have hR : Poly fun s => Kc * (s + Q s + 1) ^ 2 * 6 := by
    have h₁ : Poly fun s => s + Q s + 1 := (Poly.id.add hQ).add (.const 1)
    exact (((Poly.const Kc).mul (h₁.mul h₁)).mul (.const 6)).mono fun s => le_of_eq (by ring)
  obtain ⟨k, hk⟩ := hR
  refine ⟨p, k, fun mem a => ?_⟩
  set n := B a with hn
  set s := size a with hs
  have hnb : n ≤ b s := hbB (mem, a)
  /- The run on coins with an accepted attempt. -/
  have hrun : ∀ ω, Found K w n ω → p.Outputs mem (enc a) ω
      (Kc * (s + Q s + 1) ^ 2 * (attempts K w n ω + 1) ^ 2)
      (enc (F (a, (List.ofFn fun i : Fin n => ω i, drawn K w n ω)))) := by
    intro ω hf
    obtain ⟨h₁, h₂⟩ := attempts_spec hf
    set G := attempts K w n ω with hG
    set v := drawn K w n ω with hv
    have hvK : v < K := h₂
    set L := List.ofFn fun i : Fin n => ω i with hL
    set ω₁ := shiftCoins ω n with hω₁
    set ω₂ := shiftCoins ω₁ ((G + 1) * w) with hω₂
    have r₁ := hA mem ω a
    have r₂ := runs_unpacking (mem := mem) (enc a) (List.replicate n true) ω
    have r₃ := (runs_flips_of_length (mem := mem) (u := List.replicate n true)
      List.length_replicate ω).shift [enc a] rfl
    have r₄ := (runs_reject (mem := mem) K w G ω₁
      (fun i hi => by rw [← blockValue_shift]; exact h₁ i hi)
      (by rw [← blockValue_shift]; exact h₂)).shift [enc a, L] rfl
    rw [← blockValue_shift] at r₄
    have e₄ : st [enc a, L] ω₁ = st ([enc a, L] ++ [[]]) ω₁ :=
      st_ext (by rintro (_ | _ | _ | r) <;> rfl) _
    rw [← e₄] at r₄
    have r₅ := (runs_packing (mem := mem) L (enc v) ω₂).shift_st [enc a]
    have r₆ := runs_packing (mem := mem) (enc a) (pack L (enc v)) ω₂
    have r₇ := hD mem ω₂ (a, (Raw.mk L, v))
    have hc := r₁.seq (r₂.seq (r₃.seq (r₄.seq (r₅.seq (r₆.seq r₇)))))
    obtain ⟨t, ht, hexec⟩ := hc
    have hout := hp mem (enc a) ω t _ (by rw [input_eq_st]; exact hexec)
    refine hout.mono ?_
    have hsize : size (a, (Raw.mk L, v)) = 2 * s + (2 * n + (v + 1) + 1) + 1 := by
      simp [hL, hs]
    have hlen₁ : (pack (enc a) (List.replicate n true)).length = 2 * s + n + 1 := by
      rw [length_pack, List.length_replicate]
      rfl
    have hlen₂ : (pack L (enc v)).length = 2 * n + (v + 1) + 1 := by
      rw [length_pack, hL, List.length_ofFn]
      simp [enc]
    have hlen₃ : (pack (enc a) (pack L (enc v))).length = 2 * s + (2 * n + (v + 1) + 1) + 1 := by
      rw [length_pack, hlen₂]
      rfl
    rw [hsize, hlen₁, hlen₂, hlen₃] at ht
    have hpow : (2 * s + (2 * n + (v + 1) + 1) + 1 + 2) ^ kD ≤
        (2 * s + 2 * b s + K + 3 + 2) ^ kD := Nat.pow_le_pow_left (by omega) kD
    have hT : t ≤ Q s * (G + 1) := by
      refine ht.trans ((le_of_eq ?_).trans ((Nat.add_le_add_right (show
        (s + 2) ^ kA + (5 * (2 * s + n + 1) + 5) + (5 * n + 2) +
          (7 * (2 * n + (v + 1) + 1) + 6) + (7 * (2 * s + (2 * n + (v + 1) + 1) + 1) + 6) +
            (2 * s + (2 * n + (v + 1) + 1) + 1 + 2) ^ kD ≤
        (s + 2) ^ kA + (5 * (2 * s + b s + 1) + 5) + (5 * b s + 2) +
          (7 * (2 * b s + K + 2) + 6) + (7 * (2 * s + 2 * b s + K + 3) + 6) +
            (2 * s + 2 * b s + K + 3 + 2) ^ kD by omega) _).trans
        (arith_bound _ G (w + K + 4))))
      ring
    have hlen : (enc a).length = s := rfl
    rw [hlen]
    calc Kc * (s + t + 1) ^ 2 ≤ Kc * ((s + Q s + 1) * (G + 1)) ^ 2 := by
          gcongr
          nlinarith
      _ = Kc * (s + Q s + 1) ^ 2 * (G + 1) ^ 2 := by ring
  have hFm := measurableSet_found (K := K) (w := w) n
  refine ⟨fun y => ?_, ?_⟩
  · /- The law. -/
    let g : Word n × Fin K → β := fun z => F (a, (List.ofFn z.1, z.2.val))
    let E : Word n × Fin K → Set Coins := fun z =>
      {ω | Found K w n ω ∧ (∀ i : Fin n, ω i = z.1 i) ∧ drawn K w n ω = z.2.val}
    have hO : {ω | ∃ t, p.Outputs mem (enc a) ω t (enc y)} ∩ {ω | Found K w n ω} =
        ⋃ z ∈ Finset.univ.filter fun z => g z = y, E z := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, exists_prop, E, g]
      constructor
      · rintro ⟨⟨t, ht⟩, hf⟩
        refine ⟨(fun i => ω i, ⟨drawn K w n ω, (attempts_spec hf).2⟩), ?_, hf, fun i => rfl, rfl⟩
        exact Coded.enc_injective ((hrun ω hf).unique ht)
      · rintro ⟨z, hz, hf, hx, hd⟩
        have h := hrun ω hf
        have : (fun i : Fin n => ω i) = z.1 := funext hx
        rw [this, hd, hz] at h
        exact ⟨⟨_, h⟩, hf⟩
    have hnull : coinLaw ({ω | ∃ t, p.Outputs mem (enc a) ω t (enc y)} \ {ω | Found K w n ω}) = 0 :=
      measure_mono_null (fun ω h => h.2) (coinLaw_not_found hK hK₀ n)
    rw [← measure_inter_add_sdiff _ hFm, hnull, add_zero, hO]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter fun z => g z = y)) E := by
      intro z _ z' _ hne
      refine Set.disjoint_left.mpr fun ω ⟨_, hx, hd⟩ ⟨_, hx', hd'⟩ => hne ?_
      exact Prod.ext (funext fun i => (hx i).symm.trans (hx' i)) (Fin.ext (hd.symm.trans hd'))
    rw [measure_biUnion_finset hdisj fun z _ => measurableSet_found_drawn n z.1 z.2.isLt]
    simp only [E, coinLaw_drawn hK n _ _ (Fin.isLt _)]
    rw [PMF.map_apply, tsum_fintype, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr (Finset.filter_congr fun z _ => eq_comm) fun z _ => ?_
    rw [uniform_apply, Fintype.card_prod, card_word', Fintype.card_fin, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), Nat.cast_pow, Nat.cast_ofNat]
  · /- The expected time. -/
    have hae : ∀ᵐ ω ∂coinLaw, Found K w n ω := by
      rw [ae_iff]
      exact coinLaw_not_found hK hK₀ n
    calc ∫⁻ ω, (p.time mem (enc a) ω : ℝ≥0∞) ∂coinLaw
        ≤ ∫⁻ ω, ((Kc * (s + Q s + 1) ^ 2 : ℕ) : ℝ≥0∞) *
            (attempts K w n ω + 1 : ℝ≥0∞) ^ 2 ∂coinLaw := by
          refine lintegral_mono_ae (hae.mono fun ω hf => ?_)
          refine (Program.time_le (hrun ω hf)).trans (le_of_eq ?_)
          push_cast
          ring
      _ = ((Kc * (s + Q s + 1) ^ 2 : ℕ) : ℝ≥0∞) *
            ∫⁻ ω, (attempts K w n ω + 1 : ℝ≥0∞) ^ 2 ∂coinLaw :=
          lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)
      _ ≤ ((Kc * (s + Q s + 1) ^ 2 : ℕ) : ℝ≥0∞) * 6 := by
          gcongr
          exact lintegral_attempts_sq_le hK hK₂ n
      _ = ((Kc * (s + Q s + 1) ^ 2 * 6 : ℕ) : ℝ≥0∞) := by push_cast; ring
      _ ≤ ((s + 2) ^ k : ℕ) := by exact_mod_cast hk s

end Draw

end TrulyConcurrentDebate.Machine
