module

public import TrulyConcurrentDebate.Independent
public import TrulyConcurrentDebate.Encoding
public import TrulyConcurrentDebate.Tasks
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# One-way protocols and the universal relation

"In a public-coin one-way protocol a sender and a receiver can use shared random bits. Only the
sender communicates, and the receiver must output the answer. We measure the maximum message length
over the inputs and coins." For the universal relation "two parties holding distinct words seek any
differing coordinate".

The lower bound of Kapralov et al. for the universal relation is cited by the paper. It is stated
here in their model, as the hypothesis `UniversalRelationBound`, and never as an axiom.

The reductions of Proposition 4.3, Lemma 8.5, Proposition 8.6 and Theorem 8.8 are easier to write
with randomness that is not a string of fair bits: a uniform permutation, a draw from a mixed
policy, private draws of either party. `OneWay` allows all of these, and `ur_lower_bound` transfers
the cited bound to it. Private draws are made public by drawing in advance one for every input, and
finite laws are approximated by dyadic ones, as in the proof of Proposition 8.6: "All sampling can
use separate parts of a public random string. Finite distributions can also be approximated by
dyadic laws to arbitrarily small total variation error in this finite simulation."
-/

@[expose] public section

namespace TrulyConcurrentDebate

open Real (logb)

/-! ### The cited theorem -/

/-- A public-coin one-way protocol for the universal relation on `n` bits, in the model of
Kapralov et al. The shared random bits are a uniform string of `coins` bits. The sender sends one
bit string. The receiver, who also knows the weight of the sender's word, outputs an index. -/
structure URProtocol (n : ℕ) where
  /-- The number of shared random bits. -/
  coins : ℕ
  /-- The sender's message. -/
  send : Word coins → Word n → List Bool
  /-- The receiver's answer from the message, its own word and the sender's weight. -/
  out : Word coins → List Bool → Word n → ℕ → Fin n

namespace URProtocol

variable {n : ℕ} (P : URProtocol n)

/-- "We measure the maximum message length over the inputs and coins." -/
noncomputable def cost : ℕ := maxLength fun a : Word P.coins × Word n => P.send a.1 a.2

/-- The index output on the words `x` of the sender and `y` of the receiver. -/
def output (ρ : Word P.coins) (x y : Word n) : Fin n := P.out ρ (P.send ρ x) y (weight x)

end URProtocol

/-- Kapralov, Nelson, Pachocki, Wang, Woodruff and Yahyazadeh, *Optimal lower bounds for universal
relation, and for samplers and finding duplicates in streams* (2017), Theorem 1, for `k = 1`.

"For any δ bounded away from 1 and 1 ≤ k ≤ n, R^{→,pub}_δ(UR_k^⊂) = Θ(min{n, t log²(n/t)})", where
`t = max{k, log(1/δ)}`, and `UR^⊂` is the variant "when promised support(y)⊂support(x), and also Bob
knows ‖x‖_0". For `k = 1` and a fixed `δ < 1` the bound is `Ω(log² n)`, which is what is recorded:
for each `δ < 1` there are `c > 0` and `n₀` such that for `n ≥ n₀` every protocol that fails with
probability at most `δ` on every pair `y ⊊ x` has a message of at least `c log² n` bits.

The paper uses it as "Theorem 1 of Kapralov et al. gives the lower bound even when the receiver's
set of ones is a proper subset of the sender's and the receiver knows the sender's Hamming weight",
and as "Theorem 1 of Kapralov et al. applies for `k = 1` and any failure probability bounded away
from one, already on the subset promise". -/
def UniversalRelationBound : Prop :=
  ∀ δ : ℝ, δ < 1 → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ P : URProtocol n,
    (∀ x y : Word n, x ≠ y → (∀ i, y i = true → x i = true) →
      Pr (uniform (Word P.coins)) {ρ | x (P.output ρ x y) = y (P.output ρ x y)} ≤ δ) →
    c * logb 2 n ^ 2 ≤ P.cost

/-! ### Dyadic laws -/

/-- "Finite distributions can also be approximated by dyadic laws to arbitrarily small total
variation error." A map from a uniform string of bits loses at most `η` on every event. -/
theorem exists_dyadic {C : Type} [Finite C] (μ : PMF C) {η : ℝ} (hη : 0 < η) :
    ∃ (r : ℕ) (g : Word r → C), ∀ S : Set C, Pr μ S - η ≤ Pr (uniform (Word r)) (g ⁻¹' S) := by
  classical
  have := Fintype.ofFinite C
  have hC : Nonempty C := ⟨μ.support_nonempty.some⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (Fintype.card C : ℝ) / η < 2 ^ r :=
    pow_unbounded_of_one_lt _ one_lt_two
  have hM : (0 : ℝ) < 2 ^ r := by positivity
  have hr' : (Fintype.card C : ℝ) / 2 ^ r ≤ η := by
    rw [div_lt_iff₀ hη] at hr
    rw [div_le_iff₀ hM]
    linarith
  let w : C → ℕ := fun c => ⌊(μ c).toReal * 2 ^ r⌋₊
  have hsum : ∑ c, w c ≤ 2 ^ r := by
    have h : (∑ c, (w c : ℝ)) ≤ 2 ^ r := by
      calc (∑ c, (w c : ℝ)) ≤ ∑ c, (μ c).toReal * 2 ^ r :=
            Finset.sum_le_sum fun c _ => Nat.floor_le (by positivity)
        _ = 2 ^ r := by rw [← Finset.sum_mul, sum_toReal, one_mul]
    exact_mod_cast h
  obtain ⟨ι⟩ : Nonempty ((Σ c, Fin (w c)) ↪ Word r) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
    exact hsum)
  let g : Word r → C := fun ρ => if h : ∃ a, ι a = ρ then h.choose.1 else hC.some
  have hg (a : Σ c, Fin (w c)) : g (ι a) = a.1 := by
    have h : ∃ a', ι a' = ι a := ⟨a, rfl⟩
    simp only [g, h, ↓reduceDIte]
    exact congrArg Sigma.fst (ι.injective h.choose_spec)
  refine ⟨r, g, fun S => ?_⟩
  obtain ⟨ind, hind_def⟩ : ∃ f : C → ℝ, f = fun c => if c ∈ S then 1 else 0 := ⟨_, rfl⟩
  have hind (c : C) : 0 ≤ ind c := by rw [hind_def]; dsimp only; split_ifs <;> norm_num
  have hind₁ (c : C) : ind c ≤ 1 := by rw [hind_def]; dsimp only; split_ifs <;> norm_num
  have hPr : Pr μ S = ∑ c, (μ c).toReal * ind c := by
    rw [Pr_eq_expect, expect_eq_sum, hind_def]
  have hcard : (Fintype.card (Word r) : ℝ) = 2 ^ r := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rfl
  have hPr' : Pr (uniform (Word r)) (g ⁻¹' S) = (∑ ρ, ind (g ρ)) / 2 ^ r := by
    rw [Pr_eq_expect, expect_uniform, hcard, hind_def]
    rfl
  have hcount : ∑ c, (w c : ℝ) * ind c ≤ ∑ ρ, ind (g ρ) := by
    calc ∑ c, (w c : ℝ) * ind c = ∑ a : Σ c, Fin (w c), ind a.1 := by
          rw [Fintype.sum_sigma]
          simp
      _ = ∑ a : Σ c, Fin (w c), ind (g (ι a)) := by simp only [hg]
      _ = ∑ ρ ∈ Finset.univ.map ι, ind (g ρ) :=
          (Finset.sum_map Finset.univ ι fun ρ => ind (g ρ)).symm
      _ ≤ ∑ ρ, ind (g ρ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ρ _ _ => hind _
  have hlow (c : C) : (μ c).toReal * ind c - ind c / 2 ^ r ≤ (w c : ℝ) * ind c / 2 ^ r := by
    have h₁ : (μ c).toReal * 2 ^ r - 1 ≤ w c := by
      have := Nat.lt_floor_add_one ((μ c).toReal * 2 ^ r)
      change (μ c).toReal * 2 ^ r - 1 ≤ (⌊(μ c).toReal * 2 ^ r⌋₊ : ℝ)
      linarith
    rw [le_div_iff₀ hM, sub_mul, div_mul_cancel₀ _ hM.ne']
    nlinarith [hind c]
  rw [hPr, hPr']
  calc ∑ c, (μ c).toReal * ind c - η
      ≤ ∑ c, (μ c).toReal * ind c - ∑ c, ind c / 2 ^ r := by
        refine sub_le_sub_left ((Finset.sum_le_sum fun c _ =>
          div_le_div_of_nonneg_right (hind₁ c) hM.le).trans ?_) _
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
        exact hr'
    _ = ∑ c, ((μ c).toReal * ind c - ind c / 2 ^ r) := by rw [Finset.sum_sub_distrib]
    _ ≤ ∑ c, (w c : ℝ) * ind c / 2 ^ r := Finset.sum_le_sum fun c _ => hlow c
    _ = (∑ c, (w c : ℝ) * ind c) / 2 ^ r := by rw [Finset.sum_div]
    _ ≤ (∑ ρ, ind (g ρ)) / 2 ^ r := div_le_div_of_nonneg_right hcount hM.le

/-! ### One-way protocols with private randomness -/

/-- A one-way protocol from a sender holding `x : X` to a receiver holding `y : Y`, who outputs an
address in `Fin n`. Both see public coins drawn from `law`. Each may also draw privately. The
message is an element of the finite set `Msg`. -/
structure OneWay (X Y : Type) (n : ℕ) where
  /-- The public coins. -/
  Coins : Type
  [fintypeCoins : Fintype Coins]
  /-- Their law. -/
  law : PMF Coins
  /-- The possible messages. -/
  Msg : Type
  [fintypeMsg : Fintype Msg]
  /-- The law of the message, given the coins and the sender's input. -/
  send : Coins → X → PMF Msg
  /-- The law of the answer, given the coins, the message and the receiver's input. -/
  out : Coins → Msg → Y → PMF (Fin n)

namespace OneWay

attribute [instance] fintypeCoins fintypeMsg

variable {X Y : Type} {n : ℕ} (P : OneWay X Y n)

/-- The law of the answer on the inputs `x` and `y`. -/
noncomputable def output (x : X) (y : Y) : PMF (Fin n) :=
  P.law.bind fun c => (P.send c x).bind fun m => P.out c m y

/-- The length of a message written in binary with a fixed width. -/
noncomputable def bits : ℕ := Nat.clog 2 (Fintype.card P.Msg)

theorem nonempty_msg [Nonempty X] : Nonempty P.Msg :=
  ⟨(P.send P.law.support_nonempty.some (Classical.arbitrary X)).support_nonempty.some⟩

section Public

variable [Fintype X] [Fintype Y]

/-- "All sampling can use separate parts of a public random string." The private draws are made
in advance, one message for each input of the sender and one answer for each message and input of
the receiver. -/
noncomputable def publicLaw : PMF (P.Coins × (X → P.Msg) × (P.Msg × Y → Fin n)) :=
  P.law.bind fun c => (independent fun x => P.send c x).bind fun f =>
    (independent fun my : P.Msg × Y => P.out c my.1 my.2).map fun g => (c, f, g)

theorem Pr_publicLaw (x : X) (y : Y) (s : Set (Fin n)) :
    Pr P.publicLaw {ω | ω.2.2 (ω.2.1 x, y) ∈ s} = Pr (P.output x y) s := by
  classical
  simp only [Pr_eq_expect, publicLaw, output, expect_bind, expect_map, Set.mem_ofPred_eq]
  refine congrArg (expect P.law) (funext fun c => ?_)
  have h (f : X → P.Msg) : expect (independent fun my : P.Msg × Y => P.out c my.1 my.2)
      (fun g => if g (f x, y) ∈ s then 1 else 0) =
        expect (P.out c (f x) y) fun o => if o ∈ s then 1 else 0 :=
    expect_independent_eval (fun my : P.Msg × Y => P.out c my.1 my.2) (f x, y)
      (fun o => if o ∈ s then 1 else 0)
  simp only [h]
  exact expect_independent_eval (fun x => P.send c x) x
    (fun m => expect (P.out c m y) fun o => if o ∈ s then 1 else 0)

end Public

/-- A protocol of `OneWay` gives one in the model of the cited theorem, with messages of `bits`
bits, whose answers differ from its own with probability at most `η` on every pair. -/
theorem exists_urProtocol (P : OneWay (Word n) (Word n) n) {η : ℝ} (hη : 0 < η) :
    ∃ Q : URProtocol n, Q.cost ≤ P.bits ∧ ∀ x y : Word n,
      Pr (P.output x y) {i | x i ≠ y i} - η ≤
        Pr (uniform (Word Q.coins)) {ρ | x (Q.output ρ x y) ≠ y (Q.output ρ x y)} := by
  classical
  obtain ⟨r, g, hg⟩ := exists_dyadic P.publicLaw hη
  have := P.nonempty_msg
  obtain ⟨emb⟩ : Nonempty (P.Msg ↪ Word P.bits) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.le_pow_clog one_lt_two _)
  let enc : P.Msg → List Bool := fun m => List.ofFn (emb m)
  have henc : Function.Injective enc := fun m m' h => emb.injective (List.ofFn_injective h)
  let dec : List Bool → P.Msg := Function.invFun enc
  have hdec (m : P.Msg) : dec (enc m) = m := Function.leftInverse_invFun henc m
  refine ⟨⟨r, fun ρ x => enc ((g ρ).2.1 x), fun ρ l y _ => (g ρ).2.2 (dec l, y)⟩, ?_,
    fun x y => ?_⟩
  · exact maxLength_le fun a => by simp [enc]
  · have h := hg {ω | x (ω.2.2 (ω.2.1 x, y)) ≠ y (ω.2.2 (ω.2.1 x, y))}
    rw [show Pr P.publicLaw {ω | x (ω.2.2 (ω.2.1 x, y)) ≠ y (ω.2.2 (ω.2.1 x, y))} =
      Pr (P.output x y) {i | x i ≠ y i} from P.Pr_publicLaw x y {i | x i ≠ y i}] at h
    refine h.trans_eq (congrArg _ (Set.ext fun ρ => ?_))
    simp [URProtocol.output, hdec]

end OneWay

/-! ### The cited bound for one-way protocols -/

theorem le_logb_of_two_pow_le {N K : ℕ} (h : 2 ^ K ≤ N) : (K : ℝ) ≤ logb 2 N := by
  have hN : (0 : ℝ) < 2 ^ K := by positivity
  calc (K : ℝ) = logb 2 ((2 : ℝ) ^ K) := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two,
        mul_one]
    _ ≤ logb 2 N := Real.logb_le_logb_of_le one_lt_two hN (by exact_mod_cast h)

/-- The cited bound for every one-way protocol that finds a differing coordinate of every pair
of distinct words with a fixed positive probability. -/
theorem ur_lower_bound (hUR : UniversalRelationBound) {s : ℝ} (hs : 0 < s) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ P : OneWay (Word n) (Word n) n,
      (∀ x y : Word n, x ≠ y → s ≤ Pr (P.output x y) {i | x i ≠ y i}) →
      c * logb 2 n ^ 2 ≤ P.bits := by
  obtain ⟨c, hc, n₀, h⟩ := hUR (1 - s / 2) (by linarith)
  refine ⟨c, hc, n₀, fun n hn P hP => ?_⟩
  obtain ⟨Q, hQ, hPQ⟩ := P.exists_urProtocol (half_pos hs)
  refine (h n hn Q fun x y hxy _ => ?_).trans (by exact_mod_cast hQ)
  have h₁ := (hP x y hxy).trans' (le_refl s)
  have h₂ := hPQ x y
  have h₃ : {ρ | x (Q.output ρ x y) = y (Q.output ρ x y)} =
      {ρ | x (Q.output ρ x y) ≠ y (Q.output ρ x y)}ᶜ := by
    ext ρ; simp
  rw [h₃, Pr_compl]
  linarith

/-! ### Proposition 4.3 -/

/-- The number of distinct summaries of at most `L` bits. -/
theorem clog_card_range_le {V W : Type} [Fintype V] [Fintype W] (S : V → W → List Bool) :
    Nat.clog 2 (Fintype.card (Finset.univ.image fun a : V × W => S a.1 a.2)) ≤
      maxLength (fun a : V × W => S a.1 a.2) + 1 := by
  classical
  refine (Nat.clog_le_iff_le_pow one_lt_two).mpr ?_
  have h := ncard_le_of_injOn (bits := id)
    (s := ((Finset.univ.image fun a : V × W => S a.1 a.2 : Finset _) : Set (List Bool)))
    (Set.injOn_id _) (B := maxLength fun a : V × W => S a.1 a.2) (by
      intro l hl
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hl
      exact length_le_maxLength (fun a : V × W => S a.1 a.2) a)
  rw [Set.ncard_coe_finset] at h
  rw [Fintype.card_coe]
  exact h.trans (Nat.sub_le _ _)

/-- **Proposition 4.3** (The cost of sending the entire sketch). "Suppose a common public seed `v`
and two summaries `S_v(x)`, `S'_v(x')` suffice to recover a differing coordinate for every pair
`x≠x'`, with fixed error below `1/2`. Each summary requires `Ω(log² N)` bits in the worst case."

The seed is drawn from any law on a finite set, and the decoder sees the seed and both summaries.
The bound is on the largest number of bits of each summary. -/
theorem summary_length (hUR : UniversalRelationBound) {δ : ℝ} (hδ : δ < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (V : Type) [Fintype V] (μ : PMF V)
      (S S' : V → Word N → List Bool) (decode : V → List Bool → List Bool → Fin N),
      (∀ x x' : Word N, x ≠ x' → Pr μ {v | x (decode v (S v x) (S' v x')) =
        x' (decode v (S v x) (S' v x'))} ≤ δ) →
      c * logb 2 N ^ 2 ≤ maxLength (fun a : V × Word N => S a.1 a.2) ∧
        c * logb 2 N ^ 2 ≤ maxLength (fun a : V × Word N => S' a.1 a.2) := by
  classical
  obtain ⟨c, hc, n₀, h⟩ := ur_lower_bound hUR (show 0 < 1 - δ by linarith)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 2 / c + 1 ≤ K := ⟨⌈2 / c + 1⌉₊, Nat.le_ceil _⟩
  refine ⟨c / 2, half_pos hc, max n₀ (2 ^ K), fun N hN V _ μ S S' decode hdec => ?_⟩
  have hlog : (K : ℝ) ≤ logb 2 N := le_logb_of_two_pow_le (le_of_max_le_right hN)
  have hK₁ : 1 ≤ logb 2 N := by
    have : (0 : ℝ) ≤ 2 / c := by positivity
    linarith
  have hK₂ : 2 / c ≤ logb 2 N := by linarith
  -- `c log² N ≥ 2 log N ≥ 2`, so one bit can be absorbed.
  have habsorb (L : ℕ) (hL : c * logb 2 N ^ 2 ≤ (L + 1 : ℕ)) : c / 2 * logb 2 N ^ 2 ≤ L := by
    have h₁ : 2 ≤ c * logb 2 N := by
      rw [div_le_iff₀ hc] at hK₂
      linarith
    have h₂ : 2 ≤ c * logb 2 N ^ 2 := by nlinarith
    push_cast at hL
    nlinarith
  -- The sender holds `x` and sends `S_v(x)`, or holds `x'` and sends `S'_v(x')`.
  have hpair (x x' : Word N) (hxx : x ≠ x') : 1 - δ ≤ Pr μ {v | x (decode v (S v x) (S' v x')) ≠
      x' (decode v (S v x) (S' v x'))} := by
    have h₁ := hdec x x' hxx
    have h₂ : {v | x (decode v (S v x) (S' v x')) = x' (decode v (S v x) (S' v x'))} =
        {v | x (decode v (S v x) (S' v x')) ≠ x' (decode v (S v x) (S' v x'))}ᶜ := by
      ext v; simp
    rw [h₂, Pr_compl] at h₁
    linarith
  constructor
  · let P : OneWay (Word N) (Word N) N :=
      { Coins := V, law := μ, Msg := Finset.univ.image fun a : V × Word N => S a.1 a.2
        send := fun v x => PMF.pure ⟨S v x, Finset.mem_image.mpr ⟨(v, x), Finset.mem_univ _, rfl⟩⟩
        out := fun v m x' => PMF.pure (decode v m.val (S' v x')) }
    have hP := h N (le_of_max_le_left hN) P fun x x' hxx => by
      refine (hpair x x' hxx).trans_eq ?_
      simp only [OneWay.output, P, PMF.pure_bind]
      rw [show (fun a => PMF.pure (decode a (S a x) (S' a x'))) =
        PMF.pure ∘ fun a => decode a (S a x) (S' a x') from rfl, PMF.bind_pure_comp, Pr_map]
      rfl
    exact habsorb _ (hP.trans (by exact_mod_cast clog_card_range_le S))
  · let P : OneWay (Word N) (Word N) N :=
      { Coins := V, law := μ, Msg := Finset.univ.image fun a : V × Word N => S' a.1 a.2
        send := fun v x' => PMF.pure ⟨S' v x', Finset.mem_image.mpr ⟨(v, x'), Finset.mem_univ _,
          rfl⟩⟩
        out := fun v m x => PMF.pure (decode v (S v x) m.val) }
    have hP := h N (le_of_max_le_left hN) P fun x' x hxx => by
      refine (hpair x x' hxx.symm).trans_eq ?_
      simp only [OneWay.output, P, PMF.pure_bind]
      rw [show (fun a => PMF.pure (decode a (S a x) (S' a x'))) =
        PMF.pure ∘ fun a => decode a (S a x) (S' a x') from rfl, PMF.bind_pure_comp, Pr_map]
      refine congrArg _ (Set.ext fun v => ?_)
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      exact ne_comm
    exact habsorb _ (hP.trans (by exact_mod_cast clog_card_range_le S'))

end TrulyConcurrentDebate
