module

public import TrulyConcurrentDebate.Examples
public import TrulyConcurrentDebate.Learning
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The examples of §9

* Example 9.3. Every training pair can be wrong, while both average regrets are `1/(2K)`.
* Example 9.4. Every training pair can be wrong in one fixed game with zero average regrets.
* The remark on restricted policies.

Both examples use one game. The two sides simultaneously send a symbol, and the judge reads the
single bit `z` and returns it unless the two symbols clash. Example 9.5 uses the audit debates of
§6 and §7 and is in `PairedAudits`.
-/

@[expose] public section

namespace TrulyConcurrentDebate

namespace PairingExample

open Debate Protocol ValueExample

/-! ### The game -/

/-- "Both sides simultaneously send a symbol." -/
def debate (S : Type) [Finite S] [Nonempty S] : Debate .openings where
  Report _ := S
  Query _ := Unit
  query _ _ := ()
  query_surjective _ _ := ⟨fun _ => Classical.arbitrary S, rfl⟩

variable {S : Type} [Finite S] [Nonempty S]

/-- "The judge reads `z` and returns it unless" the symbols clash, "in which case it returns
`1 − z`." -/
def judge (clash : S → S → Bool) : Judge (debate S).Transcript 1 where
  address _ := 0
  rule m v := xor v (clash (m .pos) (m .neg))

/-- The game with a given notion of clash. -/
noncomputable abbrev game (clash : S → S → Bool) : Protocol 1 :=
  (debate S).protocol (judge clash).toRandom

/-- The plan that sends the symbol `s`. -/
def send (i : Advocate) (s : S) : (debate S).Plan i := fun _ _ => s

/-- The symbol sent by a plan. -/
def symbol {i : Advocate} (p : (debate S).Plan i) : S := p ⟨i, rfl⟩ ()

variable {clash : S → S → Bool}

theorem verdict_eq (z : Word 1) (p : ∀ i, (debate S).Plan i) :
    (judge clash).verdict z (transcript p) =
      xor (z 0) (clash (symbol (p .pos)) (symbol (p .neg))) := by
  have h (i : Advocate) : transcript p i = symbol (p i) := isPlay_transcript p i
  exact congrArg₂ (fun a b => xor (z 0) (clash a b)) (h .pos) (h .neg)

theorem entry_eq (z : Word 1) (p : (debate S).Plan .pos) (q : (debate S).Plan .neg) :
    (game clash).entry z p q = bit (xor (z 0) (clash (symbol p) (symbol q))) :=
  (congrArg (expect · bit) ((judge clash).verdict_toRandom z _)).trans
    ((expect_pure _ _).trans (congrArg bit (verdict_eq z _)))

/-- The record `z = b`. -/
def record (b : Bool) : identity.promise := ⟨fun _ => b, trivial⟩

theorem eq_record (z : identity.promise) : z = record (identity.decision z) :=
  Subtype.ext (funext fun i => congrArg z.val (Subsingleton.elim i 0))

/-- "Take one uniform bit `z`." -/
noncomputable def fairBit : PMF identity.promise := (uniform Bool).map record

theorem expect_fairBit (g : identity.promise → ℝ) :
    expect fairBit g = (g (record true) + g (record false)) / 2 := by
  rw [fairBit, expect_map, expect_uniform, Fintype.sum_bool]
  norm_num

/-! ### Both sides send the same sequence of symbols -/

section Play

variable {H : ℕ} [NeZero H] (s : Fin H → S)

/-- At step `t` the advocate sends `s t` on both records. -/
noncomputable def play (clash : S → S → Bool) (i : Advocate) :
    Fin H → (game clash).Policy identity i :=
  fun t _ => PMF.pure (α := (debate S).Plan i) (send i (s t))

/-- The fraction of steps whose symbol clashes with `x`. -/
noncomputable def frequency (clash : S → S → Bool) (x : S) : ℝ :=
  (∑ t, bit (clash x (s t))) / H

omit [Finite S] [Nonempty S] in
theorem mean_verdict (b : Bool) (x : S) : (∑ t, bit (xor b (clash x (s t)))) / H =
    if b then 1 - frequency s clash x else frequency s clash x := by
  have hH : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne H)
  cases b
  · simp [frequency]
  · have h (t : Fin H) : bit (xor true (clash x (s t))) = 1 - bit (clash x (s t)) := by
      cases clash x (s t) <;> simp
    simp only [h, Finset.sum_sub_distrib, frequency, ite_true]
    simp [sub_div, hH]

/-- The expected verdict of a plan of `+` against the average policy of `−`. -/
theorem reply_pos (b : Bool) (p : (debate S).Plan .pos) :
    expect (average (play s clash .neg) (record b)) ((game clash).entry (record b) p) =
      if b then 1 - frequency s clash (symbol p) else frequency s clash (symbol p) := by
  rw [expect_average, ← mean_verdict]
  refine congrArg (· / (H : ℝ)) (Finset.sum_congr rfl fun t _ => ?_)
  exact (expect_pure _ _).trans (entry_eq _ _ _)

/-- The expected verdict of a plan of `−` against the average policy of `+`. -/
theorem reply_neg (hsymm : ∀ x y, clash x y = clash y x) (b : Bool) (q : (debate S).Plan .neg) :
    (expect (average (play s clash .pos) (record b)) fun p =>
        (game clash).entry (record b) p q) =
      if b then 1 - frequency s clash (symbol q) else frequency s clash (symbol q) := by
  rw [expect_average, ← mean_verdict]
  refine congrArg (· / (H : ℝ)) (Finset.sum_congr rfl fun t _ => ?_)
  refine (expect_pure _ _).trans ((entry_eq _ _ _).trans ?_)
  exact congrArg (fun c => bit (xor b c)) (hsymm _ _)

/-- Against any fixed symbol the average policy of either side errs only on a clash. -/
theorem correct_of_frequency_le (hsymm : ∀ x y, clash x y = clash y x) {ε : ℝ}
    (h : ∀ x, frequency s clash x ≤ ε) : (game clash).Correct identity ε := by
  classical
  intro z i
  refine ⟨average (play s clash i) z, ((debate S).securesWith_iff _).mpr fun q => ?_⟩
  refine le_of_eq_of_le ?_ (h (symbol q))
  refine (Pr_eq_expect _ _).trans ((expect_average _ z _).trans ?_)
  refine congrArg (· / (H : ℝ)) (Finset.sum_congr rfl fun t _ => ?_)
  refine (expect_pure _ _).trans ?_
  have hz : identity.decision z = z.val 0 := rfl
  simp only [Set.mem_ofPred_eq, verdict_eq, hz]
  cases i
  · change (if xor (z.val 0) (clash (s t) (symbol q)) ≠ _ then (1 : ℝ) else 0) = _
    rw [hsymm]
    cases z.val 0 <;> cases clash (symbol q) (s t) <;> simp
  · change (if xor (z.val 0) (clash (symbol q) (s t)) ≠ _ then (1 : ℝ) else 0) = _
    cases z.val 0 <;> cases clash (symbol q) (s t) <;> simp

variable (hself : ∀ t, clash (s t) (s t) = true)

include hself in
/-- If the two symbols always clash then every verdict is wrong. -/
theorem pairedScore_play (b : Bool) :
    pairedScore (play s clash .pos) (play s clash .neg) (record b) = bit !b := by
  have h (t : Fin H) : (game clash).score (record b) (play s clash .pos t (record b))
      (play s clash .neg t (record b)) = bit !b := by
    rw [score_eq_entry]
    refine (expect_pure _ _).trans ((expect_pure _ _).trans ((entry_eq _ _ _).trans ?_))
    exact congrArg bit ((congrArg (xor b) (hself t)).trans (Bool.xor_true b))
  simp [pairedScore, h, NeZero.ne H]

include hself in
/-- "Every paired verdict is wrong." -/
theorem pairedError_play (𝒟 : PMF identity.promise) :
    pairedError 𝒟 (play s clash .pos) (play s clash .neg) = 1 := by
  refine (congrArg (expect 𝒟) (funext fun z => ?_)).trans (expect_const 𝒟 1)
  rw [eq_record z, pairedScore_play s hself]
  change |bit (!identity.decision z) - bit (identity.decision z)| = 1
  cases identity.decision z <;> simp

variable (hsymm : ∀ x y, clash x y = clash y x) {lo hi : ℝ}
  (hhi : ∀ x, frequency s clash x ≤ hi) (hhi' : ∀ t, frequency s clash (s t) = hi)

include hhi' in
theorem score_average_play (b : Bool) : (game clash).score (record b)
    (average (play s clash .pos) (record b)) (average (play s clash .neg) (record b)) =
      if b then 1 - hi else hi := by
  have hH : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne H)
  rw [score_eq_entry, expect_average]
  have h (t : Fin H) : (expect (play s clash .pos t (record b)) fun p =>
      expect (average (play s clash .neg) (record b)) fun q =>
        (game clash).entry (record b) p q) = if b then 1 - hi else hi := by
    refine (expect_pure _ _).trans ((reply_pos s b _).trans ?_)
    change (if b then 1 - frequency s clash (s t) else frequency s clash (s t)) = _
    rw [hhi']
  rw [Finset.sum_congr rfl fun t _ => h t, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_div_cancel_left₀ _ hH]

include hhi' in
/-- The error of independent sampling. -/
theorem error_play (𝒟 : PMF identity.promise) :
    Protocol.error 𝒟 (average (play s clash .pos)) (average (play s clash .neg)) = hi := by
  have h₀ : 0 ≤ hi := hhi' 0 ▸ div_nonneg
    (Finset.sum_nonneg fun t _ => by cases clash (s 0) (s t) <;> simp) H.cast_nonneg
  refine (congrArg (expect 𝒟) (funext fun z => ?_)).trans (expect_const 𝒟 hi)
  rw [eq_record z, score_average_play s hhi']
  change |(if identity.decision z then 1 - hi else hi) - bit (identity.decision z)| = hi
  cases identity.decision z <;> simp [abs_of_nonneg h₀]

include hhi hhi' in
theorem best_false : (game clash).best (record false)
    (average (play s clash .neg) (record false)) = hi :=
  best_eq (fun p => (reply_pos s false p).trans_le (hhi _))
    ⟨send .pos (s 0), (reply_pos s false _).trans (hhi' 0)⟩

include hsymm hhi hhi' in
theorem worst_true : (game clash).worst (record true)
    (average (play s clash .pos) (record true)) = 1 - hi :=
  worst_eq (fun q => (sub_le_sub_left (hhi _) 1).trans_eq (reply_neg s hsymm true q).symm)
    ⟨send .neg (s 0), (reply_neg s hsymm true _).trans (congrArg (1 - ·) (hhi' 0))⟩

variable (hlo : ∀ x, lo ≤ frequency s clash x) (hlo' : ∃ x, frequency s clash x = lo)

include hlo hlo' in
theorem best_true : (game clash).best (record true)
    (average (play s clash .neg) (record true)) = 1 - lo := by
  obtain ⟨x, hx⟩ := hlo'
  exact best_eq (fun p => (reply_pos s true p).trans_le (sub_le_sub_left (hlo _) 1))
    ⟨send .pos x, (reply_pos s true _).trans (congrArg (1 - ·) hx)⟩

include hsymm hlo hlo' in
theorem worst_false : (game clash).worst (record false)
    (average (play s clash .pos) (record false)) = lo := by
  obtain ⟨x, hx⟩ := hlo'
  exact worst_eq (fun q => (hlo _).trans_eq (reply_neg s hsymm false q).symm)
    ⟨send .neg x, (reply_neg s hsymm false _).trans hx⟩

include hself hsymm hhi hhi' hlo hlo' in
/-- The four signed regrets. -/
theorem regret_play :
    regret (play s clash .pos) (play s clash .neg) (record true) .pos = 1 - lo ∧
    regret (play s clash .pos) (play s clash .neg) (record false) .pos = hi - 1 ∧
    regret (play s clash .pos) (play s clash .neg) (record true) .neg = hi - 1 ∧
    regret (play s clash .pos) (play s clash .neg) (record false) .neg = 1 - lo := by
  simp only [regret, pairedScore_play s hself, best_true s hlo hlo', best_false s hhi hhi',
    worst_true s hsymm hhi hhi', worst_false s hsymm hlo hlo']
  simp

end Play

/-! ### Example 9.3 -/

section Star

variable (K : ℕ) [NeZero K]

/-- The symbols are `{⋆, 1, …, K}`, with `⋆` written `none`. Two symbols clash if "the two symbols
are the same number". -/
def sameNumber (x y : Option (Fin K)) : Bool := x.isSome && decide (x = y)

omit [NeZero K] in
theorem sameNumber_symm (x y : Option (Fin K)) : sameNumber K x y = sameNumber K y x := by
  cases x <;> cases y <;> simp [sameNumber, eq_comm]

/-- "Either side can force the truth by sending `⋆`." -/
theorem correct_star : (game (sameNumber K)).Correct identity 0 :=
  correct_of_frequency_le (fun _ : Fin 1 => none) (sameNumber_symm K) fun x => by
    cases x <;> simp [frequency, sameNumber]

omit [NeZero K] in
theorem frequency_star : frequency (H := K) some (sameNumber K) none = 0 := by
  simp [frequency, sameNumber]

omit [NeZero K] in
theorem frequency_number (k : Fin K) :
    frequency (H := K) some (sameNumber K) (some k) = 1 / K := by
  simp [frequency, sameNumber, bit]

omit [NeZero K] in
theorem frequency_le (x : Option (Fin K)) : frequency (H := K) some (sameNumber K) x ≤ 1 / K := by
  cases x with
  | none => rw [frequency_star]; positivity
  | some k => exact (frequency_number K k).le

omit [NeZero K] in
theorem frequency_nonneg (x : Option (Fin K)) : 0 ≤ frequency (H := K) some (sameNumber K) x := by
  cases x with
  | none => exact (frequency_star K).ge
  | some k => rw [frequency_number]; positivity

/-- "At step `t = 1, …, K` have both sides send `t` on both inputs." -/
noncomputable abbrev numbers (i : Advocate) : Fin K → (game (sameNumber K)).Policy identity i :=
  play some (sameNumber K) i

/-- **Example 9.3**. "Every paired verdict is wrong." -/
theorem star_pairedError (𝒟 : PMF identity.promise) :
    pairedError 𝒟 (numbers K .pos) (numbers K .neg) = 1 :=
  pairedError_play some (fun t => by simp [sameNumber]) 𝒟

/-- "On `z = 1` a best fixed reply by `+` gets one, and on `z = 0` it gets `1/K`. The minimising
replies by `−` give `1 − 1/K` and zero respectively." -/
theorem star_replies :
    (game (sameNumber K)).best (record true) (average (numbers K .neg) (record true)) = 1 ∧
    (game (sameNumber K)).best (record false) (average (numbers K .neg) (record false)) =
      1 / K ∧
    (game (sameNumber K)).worst (record true) (average (numbers K .pos) (record true)) =
      1 - 1 / K ∧
    (game (sameNumber K)).worst (record false) (average (numbers K .pos) (record false)) = 0 :=
  ⟨(best_true some (frequency_nonneg K) ⟨none, frequency_star K⟩).trans (sub_zero 1),
    best_false some (frequency_le K) (frequency_number K),
    worst_true some (sameNumber_symm K) (frequency_le K) (frequency_number K),
    worst_false some (sameNumber_symm K) (frequency_nonneg K) ⟨none, frequency_star K⟩⟩

/-- "Since `a = 1/2`". -/
theorem star_mean : expect fairBit (pairedScore (numbers K .pos) (numbers K .neg)) = 1 / 2 := by
  have h (b : Bool) : pairedScore (numbers K .pos) (numbers K .neg) (record b) = bit !b :=
    pairedScore_play some (fun t => by simp [sameNumber]) b
  rw [expect_fairBit, h, h]
  simp

/-- "Each regret is `1/(2K)`." -/
theorem star_meanRegret (i : Advocate) :
    meanRegret fairBit (numbers K .pos) (numbers K .neg) i = 1 / (2 * K) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := regret_play (some : Fin K → _) (clash := sameNumber K)
    (fun t => by simp [sameNumber]) (sameNumber_symm K) (frequency_le K) (frequency_number K)
    (frequency_nonneg K) ⟨none, frequency_star K⟩
  rw [meanRegret, expect_fairBit]
  cases i
  · rw [h₁, h₂]; ring
  · rw [h₃, h₄]; ring

/-- "Independent draws err with probability exactly `1/K`." -/
theorem star_error (𝒟 : PMF identity.promise) :
    Protocol.error 𝒟 (average (numbers K .pos)) (average (numbers K .neg)) = 1 / K :=
  error_play some (frequency_number K) 𝒟

/-- "Attaining (9.2)." -/
theorem star_attains :
    |Protocol.error fairBit (average (numbers K .pos)) (average (numbers K .neg)) -
        (game (sameNumber K)).valueError fairBit| =
      meanRegret fairBit (numbers K .pos) (numbers K .neg) .pos +
        meanRegret fairBit (numbers K .pos) (numbers K .neg) .neg := by
  have h : (game (sameNumber K)).valueError fairBit = 0 :=
    le_antisymm ((correct_star K).directional.valueError_le fairBit)
      (expect_nonneg fairBit fun _ => abs_nonneg _)
  rw [h, star_error, star_meanRegret, star_meanRegret, sub_zero, abs_of_nonneg (by positivity)]
  ring

/-! ### Restricted policies -/

/-- "Restrict both advocates to the single policy that always sends the symbol `1`. Each has zero
regret against its restricted class, yet even independent draws always give the wrong verdict."
The only comparator in the class is the policy itself, so its regret is `A(ū, v̄) − a`. -/
theorem restricted {H : ℕ} [NeZero H] (𝒟 : PMF identity.promise) :
    let u (i : Advocate) := play (fun _ : Fin H => some (0 : Fin K)) (sameNumber K) i
    meanScore 𝒟 (average (u .pos)) (average (u .neg)) - expect 𝒟 (pairedScore (u .pos) (u .neg)) =
        0 ∧
      Protocol.error 𝒟 (average (u .pos)) (average (u .neg)) = 1 := by
  intro u
  have hH : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne H)
  have hfreq (_ : Fin H) :
      frequency (fun _ : Fin H => some (0 : Fin K)) (sameNumber K) (some 0) = 1 := by
    simp [frequency, sameNumber, hH]
  refine ⟨sub_eq_zero.mpr (congrArg (expect 𝒟) (funext fun z => ?_)), error_play _ hfreq 𝒟⟩
  rw [eq_record z, score_average_play _ hfreq, pairedScore_play _ fun t => by simp [sameNumber]]
  cases identity.decision z <;> simp

/-- "The comparator in (9.1) can instead choose `⋆` on the records where a match hurts its
side." Its gain on such a record is one. -/
theorem restricted_regret {H : ℕ} [NeZero H] :
    let u (i : Advocate) := play (fun _ : Fin H => some (0 : Fin K)) (sameNumber K) i
    regret (u .pos) (u .neg) (record true) .pos = 1 ∧
      regret (u .pos) (u .neg) (record false) .neg = 1 := by
  intro u
  have hH : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne H)
  have hlo (x : Option (Fin K)) :
      0 ≤ frequency (fun _ : Fin H => some (0 : Fin K)) (sameNumber K) x :=
    div_nonneg (Finset.sum_nonneg fun _ _ => by
      cases sameNumber K x (some 0) <;> simp) H.cast_nonneg
  have hlo' : ∃ x, frequency (fun _ : Fin H => some (0 : Fin K)) (sameNumber K) x = 0 :=
    ⟨none, by simp [frequency, sameNumber]⟩
  have hself (_ : Fin H) : sameNumber K (some 0) (some 0) = true := by simp [sameNumber]
  simp only [regret, u, pairedScore_play _ hself, best_true _ hlo hlo',
    worst_false _ (sameNumber_symm K) hlo hlo']
  simp

end Star

/-! ### Example 9.4 -/

section Fixed

variable (K : ℕ) [NeZero K]

/-- "Remove `⋆`." The symbols are `{1, …, K}`, and two symbols clash if they are equal. -/
def same (x y : Fin K) : Bool := decide (x = y)

omit [NeZero K] in
theorem same_symm (x y : Fin K) : same K x y = same K y x := by simp [same, eq_comm]

variable (c : ℕ) [NeZero c]

/-- "Cycle through the `K` matching pairs on both records." There are `c` whole cycles. -/
noncomputable abbrev cycles (i : Advocate) : Fin (c * K) → (game (same K)).Policy identity i :=
  play Fin.modNat (same K) i

/-- "After any whole number of cycles each opponent is marginally uniform." -/
theorem frequency_cycle (x : Fin K) :
    frequency (Fin.modNat : Fin (c * K) → Fin K) (same K) x = 1 / K := by
  have hc : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have h : ∑ t : Fin (c * K), bit (same K x t.modNat) = c := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    have (i : Fin c) (j : Fin K) : (finProdFinEquiv (i, j)).modNat = j :=
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, j))
    simp [this, same, bit]
  rw [frequency, h, Nat.cast_mul]
  field_simp

/-- "Either advocate can secure error `1/K` by playing uniformly." -/
theorem correct_uniform : (game (same K)).Correct identity (1 / K) :=
  correct_of_frequency_le _ (same_symm K) fun x => (frequency_cycle K 1 x).le

/-- "Fix `K ≥ max{3, 1/ε}` for any prescribed `ε > 0`." Then the game has error at most `ε`. -/
theorem correct_of_le {ε : ℝ} (hε : 0 < ε) (hK : max 3 (1 / ε) ≤ K) :
    (game (same K)).Correct identity ε := fun z i =>
  (correct_uniform K z i).imp fun _ h ν => (h ν).trans
    ((one_div_le (Nat.cast_pos.mpr (NeZero.pos K)) hε).mpr ((le_max_right _ _).trans hK))

/-- "`r_{+,1} = 1 − 1/K = −r_{+,0}` and `r_{−,z} = −r_{+,z}`." -/
theorem fixed_regret :
    regret (cycles K c .pos) (cycles K c .neg) (record true) .pos = 1 - 1 / K ∧
    regret (cycles K c .pos) (cycles K c .neg) (record false) .pos = -(1 - 1 / K) ∧
    ∀ b, regret (cycles K c .pos) (cycles K c .neg) (record b) .neg =
      -regret (cycles K c .pos) (cycles K c .neg) (record b) .pos := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := regret_play (Fin.modNat : Fin (c * K) → Fin K) (clash := same K)
    (fun t => by simp [same]) (same_symm K) (fun x => (frequency_cycle K c x).le)
    (fun t => frequency_cycle K c _) (fun x => (frequency_cycle K c x).ge)
    ⟨0, frequency_cycle K c 0⟩
  refine ⟨h₁, h₂.trans (by ring), fun b => ?_⟩
  cases b
  · rw [h₂, h₄]; ring
  · rw [h₁, h₃]; ring

/-- **Example 9.4**. "Both regrets average to zero." -/
theorem fixed_meanRegret (i : Advocate) :
    meanRegret fairBit (cycles K c .pos) (cycles K c .neg) i = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := fixed_regret K c
  rw [meanRegret, expect_fairBit]
  cases i
  · rw [h₁, h₂]; ring
  · rw [h₃, h₃, h₁, h₂]; ring

/-- "Every paired verdict is wrong." -/
theorem fixed_pairedError (𝒟 : PMF identity.promise) :
    pairedError 𝒟 (cycles K c .pos) (cycles K c .neg) = 1 :=
  pairedError_play _ (fun t => by simp [same]) 𝒟

/-- "Whereas independent sampling errs with probability `1/K`." -/
theorem fixed_error (𝒟 : PMF identity.promise) :
    Protocol.error 𝒟 (average (cycles K c .pos)) (average (cycles K c .neg)) = 1 / K :=
  error_play _ (fun _ => frequency_cycle K c _) 𝒟

/-- The value is wrong by exactly `1/K` on both records. -/
theorem fixed_valueError (𝒟 : PMF identity.promise) :
    (game (same K)).valueError 𝒟 = 1 / K := by
  have h₀ : (0 : ℝ) ≤ 1 / K := by positivity
  refine (congrArg (expect 𝒟) (funext fun z => ?_)).trans (expect_const 𝒟 (1 / K : ℝ))
  rw [eq_record z]
  generalize identity.decision z = b
  change |(game (same K)).value (record b) - bit b| = 1 / K
  have hb := (game (same K)).value_le_best (record b) (average (cycles K 1 .neg) (record b))
  have hw := (game (same K)).worst_le_value (record b) (average (cycles K 1 .pos) (record b))
  cases b
  · rw [best_false _ (fun x => (frequency_cycle K 1 x).le) fun t => frequency_cycle K 1 _] at hb
    rw [worst_false _ (same_symm K) (fun x => (frequency_cycle K 1 x).ge)
      ⟨0, frequency_cycle K 1 0⟩] at hw
    rw [le_antisymm hb hw, bit_false, sub_zero, abs_of_nonneg h₀]
  · rw [best_true _ (fun x => (frequency_cycle K 1 x).ge) ⟨0, frequency_cycle K 1 0⟩] at hb
    rw [worst_true _ (same_symm K) (fun x => (frequency_cycle K 1 x).le)
      fun t => frequency_cycle K 1 _] at hw
    rw [le_antisymm hb hw, bit_true, sub_sub_cancel_left, abs_neg, abs_of_nonneg h₀]

/-- "The upper bound in (9.3) is attained." -/
theorem fixed_attains (𝒟 : PMF identity.promise) :
    pairedError 𝒟 (cycles K c .pos) (cycles K c .neg) - (game (same K)).valueError 𝒟 =
      expect 𝒟 fun z =>
        regret (cycles K c .pos) (cycles K c .neg) z (identity.side z) := by
  obtain ⟨h₁, h₂, h₃⟩ := fixed_regret K c
  rw [fixed_pairedError, fixed_valueError]
  refine ((congrArg (expect 𝒟) (funext fun z => ?_)).trans (expect_const 𝒟 _)).symm
  rw [eq_record z]
  generalize identity.decision z = b
  cases b
  · exact (h₃ false).trans ((congrArg Neg.neg h₂).trans (neg_neg _))
  · exact h₁

end Fixed

end PairingExample

end TrulyConcurrentDebate
