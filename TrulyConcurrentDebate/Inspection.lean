module

public import TrulyConcurrentDebate.Judge
public import TrulyConcurrentDebate.PublicDebate

/-!
# Inspectable addresses

The first step in the proof of Proposition 8.1. The securing strategy of `+` for a positive record
`x` is played against that of `−` for a negative record `y`. The same plans are used on both
records, so the plays agree, and the verdicts can only differ if the judge reads a coordinate where
`x` and `y` differ.

The paper fixes the public and judging tapes `ω` and counts the set `U_ω` of addresses that are
inspectable at those tapes. Here the tapes are averaged out. `Protocol.Inspects` bounds the
probability that an address is read by a weight that does not depend on the plans. The total weight
is at most the expected size of `U_ω`, hence at most `2^(B+1) − 1`.
-/

@[expose] public section

namespace TrulyConcurrentDebate

variable {N : ℕ}

namespace Protocol

/-- The verdict is computed from at most one read. `L p` is the law of the address and of the unary
rule when the plans are `p`. It does not depend on the record. -/
def Reads (P : Protocol N) (L : (∀ i, P.Plan i) → PMF (Fin N × (Bool → Bool))) : Prop :=
  ∀ z p, P.verdict z p = (L p).map fun r => r.2 (z r.1)

/-- The protocol makes at most one read, and whatever the plans it reads the address `j` with
probability at most `K j`. -/
def Inspects (P : Protocol N) (K : Fin N → ℝ) : Prop :=
  ∃ L, P.Reads L ∧ ∀ p j, Pr (L p) {r | r.1 = j} ≤ K j

/-- **Couple the two plays.** If `x` is positive and `y` is negative, then some pair of policies
reads an address where `x` and `y` differ with probability at least `1 − 2ε`. -/
theorem Reads.exists_le_expect {P : Protocol N} {L} (hL : P.Reads L) {x y : Word N} {ε : ℝ}
    (hx : P.Secures x .pos true ε) (hy : P.Secures y .neg false ε) :
    ∃ (μ : PMF (P.Plan .pos)) (ν : PMF (P.Plan .neg)), 1 - 2 * ε ≤
      expect μ fun p => expect ν fun q =>
        Pr (L (Advocate.pair .pos p q)) {r | x r.1 ≠ y r.1} := by
  classical
  obtain ⟨μ, hμ⟩ := hx
  obtain ⟨ν, hν⟩ := hy
  refine ⟨μ, ν, ?_⟩
  have h₁ := hμ ν
  have h₂ := hν μ
  rw [outcome_neg] at h₂
  rw [Pr_outcome] at h₁ h₂
  have key (p : P.Plan .pos) (q : P.Plan .neg) :
      1 - (Pr (P.verdict x (Advocate.pair .pos p q)) {v | v ≠ true} +
        Pr (P.verdict y (Advocate.pair .pos p q)) {v | v ≠ false}) ≤
          Pr (L (Advocate.pair .pos p q)) {r | x r.1 ≠ y r.1} := by
    rw [hL, hL, Pr_map, Pr_map, sub_le_iff_le_add]
    simp only [Pr_eq_expect, ← expect_add]
    refine le_expect _ fun r => ?_
    by_cases h : x r.1 = y r.1
    · cases hv : r.2 (y r.1) <;> simp [h, hv]
    · simp only [Set.mem_ofPred_eq, ne_eq, h, not_false_eq_true, ite_true, Set.mem_preimage]
      split_ifs <;> norm_num
  calc 1 - 2 * ε ≤ 1 - ((expect μ fun p => expect ν fun q =>
          Pr (P.verdict x (Advocate.pair .pos p q)) {v | v ≠ true}) +
        expect μ fun p => expect ν fun q =>
          Pr (P.verdict y (Advocate.pair .pos p q)) {v | v ≠ false}) := by linarith
    _ = expect μ fun p => expect ν fun q =>
        1 - (Pr (P.verdict x (Advocate.pair .pos p q)) {v | v ≠ true} +
          Pr (P.verdict y (Advocate.pair .pos p q)) {v | v ≠ false}) := by
      simp only [expect_const_sub, expect_add]
    _ ≤ _ := expect_mono _ fun p => expect_mono _ fun q => key p q

/-- The probability of reading an address in `D(x, y) = {j : x_j ≠ y_j}`. -/
theorem Inspects.one_sub_le_sum {P : Protocol N} {K : Fin N → ℝ} (hK : P.Inspects K)
    {x y : Word N} {ε : ℝ} (hx : P.Secures x .pos true ε) (hy : P.Secures y .neg false ε) :
    1 - 2 * ε ≤ ∑ j with x j ≠ y j, K j := by
  classical
  obtain ⟨L, hL, hLK⟩ := hK
  obtain ⟨μ, ν, h⟩ := hL.exists_le_expect hx hy
  refine h.trans (expect_le _ fun p => expect_le _ fun q => ?_)
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun j _ => hLK (Advocate.pair .pos p q) j)
  simp only [Pr_eq_expect, ← expect_finset_sum]
  congr 1
  funext r
  simp [Finset.sum_ite_eq]

theorem Inspects.nonneg {P : Protocol N} {K : Fin N → ℝ} (hK : P.Inspects K) (j : Fin N) :
    0 ≤ K j := by
  obtain ⟨L, -, h⟩ := hK
  exact (Pr_nonneg _ _).trans (h (Classical.arbitrary _) j)

/-- A free initial public draw averages the weights. -/
theorem Inspects.initialDraw {Ω : Type} [Finite Ω] (law : PMF Ω) {P : Ω → Protocol N}
    {K : Ω → Fin N → ℝ} (hK : ∀ ω, (P ω).Inspects (K ω)) :
    (initialDraw law P).Inspects fun j => expect law fun ω => K ω j := by
  choose L hL hLK using hK
  refine ⟨fun p => law.bind fun ω => L ω fun i => p i ω, fun z p => ?_, fun p j => ?_⟩
  · refine (congrArg law.bind (funext fun ω => hL ω z _)).trans ?_
    exact (PMF.map_bind _ _ _).symm
  · rw [Pr_bind]
    exact expect_mono _ fun ω => hLK ω _ j

end Protocol

/-- The probabilities of the possible addresses add up to one. -/
theorem sum_Pr_address (μ : PMF (Fin N × (Bool → Bool))) : ∑ j, Pr μ {r | r.1 = j} = 1 := by
  classical
  simp only [Pr_eq_expect, ← expect_finset_sum]
  simp

/-! ### Debates on a partial order -/

namespace Debate

variable {O : LabelledOrder} (D : Debate O)

/-- The weight of an address is the sum over all transcripts of the probability that the judge
reads it there. -/
noncomputable def addressWeight (J : RandomJudge D.Transcript N) (j : Fin N) : ℝ :=
  have := Fintype.ofFinite D.Transcript
  ∑ m, Pr (J m) {r | r.1 = j}

theorem inspects (J : RandomJudge D.Transcript N) : (D.protocol J).Inspects (D.addressWeight J) :=
  ⟨fun p => J (transcript p), fun _ _ => rfl, fun p j =>
    let := Fintype.ofFinite D.Transcript
    Finset.single_le_sum (f := fun m => Pr (J m) {r | r.1 = j}) (fun _ _ => Pr_nonneg _ _)
      (Finset.mem_univ (transcript p))⟩

/-- Each transcript leads to at most one read. -/
theorem sum_addressWeight_le (J : RandomJudge D.Transcript N) (E : Encoding D.Transcript) :
    ∑ j, D.addressWeight J j ≤ 2 ^ (E.cost + 1) - 1 := by
  let := Fintype.ofFinite D.Transcript
  have h : ∑ j, D.addressWeight J j = Nat.card D.Transcript := by
    simp only [addressWeight]
    rw [Finset.sum_comm]
    simp only [sum_Pr_address, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card]
    rfl
  exact h.trans_le (natCast_le_two_pow_sub_one E.card_le)

end Debate

/-! ### Public debates -/

namespace PublicDebate

/-- The sum of `g` over the plays, where each play is weighted by the probability of its public
draws. -/
noncomputable def total : {r : ℕ} → (D : PublicDebate r) → (D.Path → ℝ) → ℝ
  | _, stop, g => g ()
  | _, round A C next, g =>
    have := Fintype.ofFinite A
    have := Fintype.ofFinite C
    ∑ a, ∑ b, total (next a b) fun h => g ⟨a, b, h⟩
  | _, lottery _ law next, g => expect law fun ω => total (next ω) fun h => g ⟨ω, h⟩

theorem total_mono : {r : ℕ} → (D : PublicDebate r) → {g g' : D.Path → ℝ} →
    (∀ h, g h ≤ g' h) → D.total g ≤ D.total g'
  | _, stop, _, _, h => h ()
  | _, round _ _ next, _, _, h => by
    simp only [total]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      total_mono (next a b) fun _ => h _
  | _, lottery _ _ next, _, _, h => by
    simp only [total]
    exact expect_mono _ fun ω => total_mono (next ω) fun _ => h _

theorem total_finset_sum {ι : Type*} (s : Finset ι) : {r : ℕ} → (D : PublicDebate r) →
    (g : ι → D.Path → ℝ) → D.total (fun h => ∑ i ∈ s, g i h) = ∑ i ∈ s, D.total (g i)
  | _, stop, _ => rfl
  | _, round _ _ next, g => by
    simp only [total, total_finset_sum s (next _ _)]
    exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
  | _, lottery _ _ next, g => by
    simp only [total, total_finset_sum s (next _)]
    exact expect_finset_sum _ _ _

theorem total_nonneg {r : ℕ} (D : PublicDebate r) {g : D.Path → ℝ} (h : ∀ m, 0 ≤ g m) :
    0 ≤ D.total g := by
  have h₀ := total_finset_sum (∅ : Finset Unit) D fun _ => g
  simp only [Finset.sum_empty] at h₀
  exact h₀.symm.trans_le (D.total_mono h)

/-- Whatever the plans, a play is at most as likely as its public draws. -/
theorem expect_play_le : {r : ℕ} → (D : PublicDebate r) → (p : ∀ i, D.Plan i) →
    {g : D.Path → ℝ} → (∀ h, 0 ≤ g h) → expect (D.play p) g ≤ D.total g
  | _, stop, _, g, _ => (expect_pure (α := Unit) () g).le
  | _, round A C next, p, g, hg => by
    let := Fintype.ofFinite A
    let := Fintype.ofFinite C
    refine (expect_map _ _ _).trans_le ((expect_play_le _ _ fun _ => hg _).trans ?_)
    simp only [total]
    refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b, total (next a b)
      fun h => g ⟨a, b, h⟩) (fun a _ => Finset.sum_nonneg fun b _ => total_nonneg _ fun _ => hg _)
      (Finset.mem_univ (p .pos).1))
    exact Finset.single_le_sum (f := fun b => total (next (p .pos).1 b) fun h => g ⟨_, b, h⟩)
      (fun b _ => total_nonneg _ fun _ => hg _) (Finset.mem_univ (p .neg).1)
  | _, lottery _ law next, p, g, hg => by
    refine (expect_bind _ _ _).trans_le (expect_mono _ fun ω => ?_)
    exact (expect_map _ _ _).trans_le (expect_play_le (next ω) _ fun _ => hg _)

/-- "Fix one draw at each possible public history." Some table of draws has at least the average
number of plays. -/
theorem exists_total_one_le : {r : ℕ} → (D : PublicDebate r) →
    ∃ t : D.Table, D.total (fun _ => 1) ≤ Nat.card {h // D.Agrees t h}
  | r, stop => by
    refine ⟨(), ?_⟩
    have hne : Nonempty {h : (stop : PublicDebate r).Path // Agrees stop () h} :=
      ⟨⟨(), by simp only [Agrees]⟩⟩
    have hpos : 0 < Nat.card {h : (stop : PublicDebate r).Path // Agrees stop () h} := Nat.card_pos
    simp only [total]
    exact_mod_cast hpos
  | _, round A C next => by
    let := Fintype.ofFinite A
    let := Fintype.ofFinite C
    choose t ht using fun a b => exists_total_one_le (next a b)
    refine ⟨t, ?_⟩
    let e : {h : (round A C next).Path // Agrees (round A C next) t h} ≃
        Σ (a : A) (b : C), {h // Agrees (next a b) (t a b) h} :=
      { toFun := fun h => ⟨h.val.1, h.val.2.1, h.val.2.2, h.property⟩
        invFun := fun h => ⟨⟨h.1, h.2.1, h.2.2.val⟩, h.2.2.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_sigma]
    simp only [total, Nat.card_sigma]
    push_cast
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ht a b
  | _, lottery Ω law next => by
    have := Fintype.ofFinite Ω
    have : Nonempty Ω := ⟨law.support_nonempty.some⟩
    choose t ht using fun ω => exists_total_one_le (next ω)
    obtain ⟨ω, hω⟩ := Finite.exists_max fun ω => Nat.card {h // Agrees (next ω) (t ω) h}
    refine ⟨⟨ω, t⟩, ?_⟩
    let e (h : {h // Agrees (next ω) (t ω) h}) :
        {h : (lottery Ω law next).Path // Agrees (lottery Ω law next) ⟨ω, t⟩ h} :=
      ⟨⟨ω, h.val⟩, rfl, h.property⟩
    have he : Function.Injective e := fun h h' hh =>
      Subtype.ext (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val hh)).2)
    refine le_trans ?_ (Nat.cast_le.mpr (Nat.card_le_card_of_injective e he))
    simp only [total]
    exact expect_le _ fun ω' => (ht ω').trans (Nat.cast_le.mpr (hω ω'))

variable {r : ℕ} (D : PublicDebate r)

/-- The weight of an address sums the probability of reading it over all plays. -/
noncomputable def addressWeight (J : RandomJudge D.Path N) (j : Fin N) : ℝ :=
  D.total fun h => Pr (J h) {r | r.1 = j}

theorem inspects (J : RandomJudge D.Path N) : (D.protocol J).Inspects (D.addressWeight J) :=
  ⟨fun p => (D.play p).bind J, fun _ _ => (PMF.map_bind _ _ _).symm, fun p j => by
    rw [Pr_bind]
    exact D.expect_play_le p fun _ => Pr_nonneg _ _⟩

/-- For each table of draws there are at most `2^(B+1) − 1` plays, each with at most one read. -/
theorem sum_addressWeight_le (J : RandomJudge D.Path N) (E : D.PaidBits) :
    ∑ j, D.addressWeight J j ≤ 2 ^ (E.cost + 1) - 1 := by
  have h : ∑ j, D.addressWeight J j = D.total fun _ => 1 := by
    simp only [addressWeight]
    rw [← total_finset_sum]
    simp only [sum_Pr_address]
  obtain ⟨t, ht⟩ := D.exists_total_one_le
  rw [h]
  exact ht.trans (natCast_le_two_pow_sub_one (E.ncard_le t))

end PublicDebate

end TrulyConcurrentDebate
