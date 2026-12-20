module

public import TrulyConcurrentDebate.Circuit
public import TrulyConcurrentDebate.Forcing
public import TrulyConcurrentDebate.Tasks
public import Mathlib.Algebra.Order.Floor.Div

/-!
# Public circuit descent

Lemma 8.3. Each advocate announces the output bit of a circuit. If they disagree, one claims that
the circuit returns one and the other that it returns zero. At an OR gate the claimant of one
chooses an input, at an AND gate the claimant of zero does, and after `k` levels of the circuit in
each round they reach a literal, which the judge reads.
-/

@[expose] public section

namespace TrulyConcurrentDebate

namespace Formula

variable {N : ℕ}

/-- One bit at a gate that the advocate controls, nothing at a gate that it does not. -/
@[reducible] def Pick : Bool → Type
  | true => Bool
  | false => Unit

instance (b : Bool) : Finite (Pick b) := by cases b <;> infer_instance
instance (b : Bool) : Nonempty (Pick b) := by cases b <;> infer_instance

/-- "Each advocate sends its choices for all nodes it controls in this tree." These are the choices,
in the top `k` levels of a formula, of the advocate who claims that its value is `c`. The claimant
of one controls the OR gates and the claimant of zero the AND gates. -/
def Choices (c : Bool) : ℕ → Formula N → Type
  | 0, _ => Unit
  | _ + 1, lit _ _ => Unit
  | _ + 1, const _ => Unit
  | k + 1, or φ ψ => Pick c × Choices c k φ × Choices c k ψ
  | k + 1, and φ ψ => Pick (!c) × Choices c k φ × Choices c k ψ

instance finite_choices (c : Bool) : (k : ℕ) → (φ : Formula N) → Finite (Choices c k φ)
  | 0, _ => inferInstanceAs (Finite Unit)
  | _ + 1, lit _ _ => inferInstanceAs (Finite Unit)
  | _ + 1, const _ => inferInstanceAs (Finite Unit)
  | k + 1, or φ ψ =>
    have := finite_choices c k φ
    have := finite_choices c k ψ
    inferInstanceAs (Finite (Pick c × Choices c k φ × Choices c k ψ))
  | k + 1, and φ ψ =>
    have := finite_choices c k φ
    have := finite_choices c k ψ
    inferInstanceAs (Finite (Pick (!c) × Choices c k φ × Choices c k ψ))

instance nonempty_choices (c : Bool) : (k : ℕ) → (φ : Formula N) → Nonempty (Choices c k φ)
  | 0, _ => inferInstanceAs (Nonempty Unit)
  | _ + 1, lit _ _ => inferInstanceAs (Nonempty Unit)
  | _ + 1, const _ => inferInstanceAs (Nonempty Unit)
  | k + 1, or φ ψ =>
    have := nonempty_choices c k φ
    have := nonempty_choices c k ψ
    inferInstanceAs (Nonempty (Pick c × Choices c k φ × Choices c k ψ))
  | k + 1, and φ ψ =>
    have := nonempty_choices c k φ
    have := nonempty_choices c k ψ
    inferInstanceAs (Nonempty (Pick (!c) × Choices c k φ × Choices c k ψ))

/-- The number of gates that the claimant of `c` controls in the top `k` levels. -/
def controlled (c : Bool) : ℕ → Formula N → ℕ
  | 0, _ => 0
  | _ + 1, lit _ _ => 0
  | _ + 1, const _ => 0
  | k + 1, or φ ψ => c.toNat + (controlled c k φ + controlled c k ψ)
  | k + 1, and φ ψ => (!c).toNat + (controlled c k φ + controlled c k ψ)

theorem card_pick (b : Bool) : Nat.card (Pick b) = 2 ^ b.toNat := by
  cases b <;> simp [Pick]

theorem card_choices (c : Bool) : (k : ℕ) → (φ : Formula N) →
    Nat.card (Choices c k φ) = 2 ^ controlled c k φ
  | 0, _ => Nat.card_unique (α := Unit)
  | _ + 1, lit _ _ => Nat.card_unique (α := Unit)
  | _ + 1, const _ => Nat.card_unique (α := Unit)
  | k + 1, or φ ψ => by
    refine (Nat.card_prod (Pick c) (Choices c k φ × Choices c k ψ)).trans ?_
    rw [Nat.card_prod, card_pick, card_choices c k φ, card_choices c k ψ, controlled, pow_add,
      pow_add]
  | k + 1, and φ ψ => by
    refine (Nat.card_prod (Pick !c) (Choices c k φ × Choices c k ψ)).trans ?_
    rw [Nat.card_prod, card_pick, card_choices c k φ, card_choices c k ψ, controlled, pow_add,
      pow_add]

theorem fieldWidth_choices (c : Bool) (k : ℕ) (φ : Formula N) :
    fieldWidth (Choices c k φ) = controlled c k φ := by
  rw [fieldWidth, card_choices, Nat.clog_pow 2 _ one_lt_two]

/-- "There are at most `2^k − 1` internal nodes altogether." -/
theorem controlled_add_le (c : Bool) : (k : ℕ) → (φ : Formula N) →
    controlled c k φ + controlled (!c) k φ + 1 ≤ 2 ^ k
  | 0, _ => by simp [controlled]
  | _ + 1, lit _ _ => by simp [controlled, Nat.one_le_two_pow]
  | _ + 1, const _ => by simp [controlled, Nat.one_le_two_pow]
  | k + 1, or φ ψ => by
    have h₁ := controlled_add_le c k φ
    have h₂ := controlled_add_le c k ψ
    rw [pow_succ]
    simp only [controlled]
    cases c <;>
      simp only [Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at * <;> omega
  | k + 1, and φ ψ => by
    have h₁ := controlled_add_le c k φ
    have h₂ := controlled_add_le c k ψ
    rw [pow_succ]
    simp only [controlled]
    cases c <;>
      simp only [Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at * <;> omega

/-- "Following the indicated path", from the choices of the claimant of one and those of the
claimant of zero. -/
def follow : (k : ℕ) → (φ : Formula N) → Choices true k φ → Choices false k φ → Formula N
  | 0, φ, _, _ => φ
  | _ + 1, lit j b, _, _ => lit j b
  | _ + 1, const b, _, _ => const b
  | k + 1, or φ ψ, x, y =>
    if (show Bool from x.1) = true then follow k φ x.2.1 y.2.1 else follow k ψ x.2.2 y.2.2
  | k + 1, and φ ψ, x, y =>
    if (show Bool from y.1) = true then follow k φ x.2.1 y.2.1 else follow k ψ x.2.2 y.2.2

theorem depth_follow : (k : ℕ) → (φ : Formula N) → (x : Choices true k φ) →
    (y : Choices false k φ) → (follow k φ x y).depth ≤ φ.depth - k
  | 0, _, _, _ => le_rfl
  | _ + 1, lit _ _, _, _ => Nat.zero_le _
  | _ + 1, const _, _, _ => Nat.zero_le _
  | k + 1, or φ ψ, x, y => by
    have h₁ := depth_follow k φ x.2.1 y.2.1
    have h₂ := depth_follow k ψ x.2.2 y.2.2
    simp only [follow, depth]
    split_ifs <;> omega
  | k + 1, and φ ψ, x, y => by
    have h₁ := depth_follow k φ x.2.1 y.2.1
    have h₂ := depth_follow k ψ x.2.2 y.2.2
    simp only [follow, depth]
    split_ifs <;> omega

/-- The honest claimant of one. "Wherever it chooses, some child has that value. Wherever the
opponent chooses, both children do." -/
theorem exists_choices_true (z : Word N) : (k : ℕ) → (φ : Formula N) → φ.eval z = true →
    ∃ x, ∀ y, (follow k φ x y).eval z = true
  | 0, _, h => ⟨(), fun _ => h⟩
  | _ + 1, lit _ _, h => ⟨(), fun _ => h⟩
  | _ + 1, const _, h => ⟨(), fun _ => h⟩
  | k + 1, or φ ψ, h => by
    by_cases hφ : φ.eval z = true
    · obtain ⟨x, hx⟩ := exists_choices_true z k φ hφ
      exact ⟨⟨true, x, Classical.arbitrary _⟩, fun y => by simpa [follow] using hx y.2.1⟩
    · have hψ : ψ.eval z = true := by simpa [eval, hφ] using h
      obtain ⟨x, hx⟩ := exists_choices_true z k ψ hψ
      exact ⟨⟨false, Classical.arbitrary _, x⟩, fun y => by simpa [follow] using hx y.2.2⟩
  | k + 1, and φ ψ, h => by
    obtain ⟨hφ, hψ⟩ : φ.eval z = true ∧ ψ.eval z = true := by simpa [eval] using h
    obtain ⟨x, hx⟩ := exists_choices_true z k φ hφ
    obtain ⟨x', hx'⟩ := exists_choices_true z k ψ hψ
    refine ⟨⟨(), x, x'⟩, fun y => ?_⟩
    simp only [follow]
    split_ifs
    exacts [hx _, hx' _]

/-- The honest claimant of zero. -/
theorem exists_choices_false (z : Word N) : (k : ℕ) → (φ : Formula N) → φ.eval z = false →
    ∃ y, ∀ x, (follow k φ x y).eval z = false
  | 0, _, h => ⟨(), fun _ => h⟩
  | _ + 1, lit _ _, h => ⟨(), fun _ => h⟩
  | _ + 1, const _, h => ⟨(), fun _ => h⟩
  | k + 1, or φ ψ, h => by
    obtain ⟨hφ, hψ⟩ : φ.eval z = false ∧ ψ.eval z = false := by simpa [eval] using h
    obtain ⟨y, hy⟩ := exists_choices_false z k φ hφ
    obtain ⟨y', hy'⟩ := exists_choices_false z k ψ hψ
    refine ⟨⟨(), y, y'⟩, fun x => ?_⟩
    simp only [follow]
    split_ifs
    exacts [hy _, hy' _]
  | k + 1, and φ ψ, h => by
    by_cases hφ : φ.eval z = false
    · obtain ⟨y, hy⟩ := exists_choices_false z k φ hφ
      exact ⟨⟨true, y, Classical.arbitrary _⟩, fun x => by simpa [follow] using hy x.2.1⟩
    · have hψ : ψ.eval z = false := by simpa [eval, hφ] using h
      obtain ⟨y, hy⟩ := exists_choices_false z k ψ hψ
      exact ⟨⟨false, Classical.arbitrary _, y⟩, fun x => by simpa [follow] using hy x.2.2⟩

/-- The address read at a literal, with a default for other formulas. -/
def address [NeZero N] : Formula N → Fin N
  | lit j _ => j
  | _ => 0

/-- The verdict rule at a literal or constant. -/
def rule : Formula N → Bool → Bool
  | lit _ b => fun v => v == b
  | const b => fun _ => b
  | _ => fun _ => false

/-- "A literal or constant, which the judge evaluates with at most one read." -/
theorem rule_address [NeZero N] {φ : Formula N} (h : φ.depth = 0) (z : Word N) :
    φ.rule (z φ.address) = φ.eval z := by
  cases φ with
  | lit j b => rfl
  | const b => rfl
  | and φ ψ => simp [depth] at h
  | or φ ψ => simp [depth] at h

/-! ### The debate -/

/-- The next formula, when `+` claims that the current one has value `σ` and `−` that it has the
other value. -/
def next (k : ℕ) (φ : Formula N) : (σ : Bool) → Choices σ k φ → Choices (!σ) k φ → Formula N
  | true, x, y => follow k φ x y
  | false, y, x => follow k φ x y

theorem depth_next (k : ℕ) (φ : Formula N) (σ : Bool) (a : Choices σ k φ) (b : Choices (!σ) k φ) :
    (next k φ σ a b).depth ≤ φ.depth - k := by
  cases σ <;> exact depth_follow _ _ _ _

/-- The descent in `r` rounds, `k` levels in each. Advocate `+` claims the value `σ`. -/
noncomputable def descent (σ : Bool) (k : ℕ) : (r : ℕ) → Formula N → PublicDebate r
  | 0, _ => .stop
  | r + 1, φ => .round (Choices σ k φ) (Choices (!σ) k φ) fun a b => descent σ k r (next k φ σ a b)

/-- The formula reached by a play. -/
def reached (σ : Bool) (k : ℕ) : (r : ℕ) → (φ : Formula N) → (descent σ k r φ).Path → Formula N
  | 0, φ, _ => φ
  | r + 1, φ, h => reached σ k r (next k φ σ h.1 h.2.1) h.2.2

theorem depth_reached (σ : Bool) (k : ℕ) : (r : ℕ) → (φ : Formula N) → φ.depth ≤ k * r →
    (h : (descent σ k r φ).Path) → (reached σ k r φ h).depth = 0
  | 0, _, hφ, _ => Nat.le_zero.mp hφ
  | r + 1, φ, hφ, h => by
    refine depth_reached σ k r _ ((depth_next k φ σ h.1 h.2.1).trans ?_) h.2.2
    rw [Nat.mul_succ] at hφ
    omega

theorem isBasic_descent (σ : Bool) (k : ℕ) : (r : ℕ) → (φ : Formula N) →
    (descent σ k r φ).IsBasic
  | 0, _ => by simp only [descent, PublicDebate.IsBasic]
  | r + 1, φ => by
    simp only [descent, PublicDebate.IsBasic]
    exact fun a b => isBasic_descent σ k r _

/-- The value claimed by each advocate when `+` claims `σ`. -/
def claim (σ : Bool) : Advocate → Bool
  | .pos => σ
  | .neg => !σ

/-- "The honest claim stays true down to a literal or constant." -/
theorem forces_descent (z : Word N) (σ : Bool) (k : ℕ) (i : Advocate) : (r : ℕ) →
    (φ : Formula N) → φ.eval z = claim σ i →
      (descent σ k r φ).Forces i fun h => (reached σ k r φ h).eval z = claim σ i
  | 0, φ, hφ => by
    simp only [descent, PublicDebate.Forces]
    exact hφ
  | r + 1, φ, hφ => by
    have ih := forces_descent z σ k i r
    simp only [descent, PublicDebate.Forces]
    cases i <;> cases σ
    · obtain ⟨y, hy⟩ := exists_choices_false z k φ hφ
      exact ⟨y, fun x => ih _ (hy x)⟩
    · obtain ⟨x, hx⟩ := exists_choices_true z k φ hφ
      exact ⟨x, fun y => ih _ (hx y)⟩
    · obtain ⟨x, hx⟩ := exists_choices_true z k φ hφ
      exact ⟨x, fun y => ih _ (hx y)⟩
    · obtain ⟨y, hy⟩ := exists_choices_false z k φ hφ
      exact ⟨y, fun x => ih _ (hy x)⟩

theorem length_descent (σ : Bool) (k : ℕ) : (r : ℕ) → (φ : Formula N) →
    (h : (descent σ k r φ).Path) → ((descent σ k r φ).fieldBits h).length ≤ (2 ^ k - 1) * r
  | 0, _, _ => by simp [descent, PublicDebate.fieldBits]
  | r + 1, φ, h => by
    have ih := length_descent σ k r (next k φ σ h.1 h.2.1) h.2.2
    have hc := controlled_add_le σ k φ
    simp only [descent, PublicDebate.fieldBits, List.length_append, length_field,
      fieldWidth_choices]
    rw [Nat.mul_succ]
    refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left ih _) _) ?_
    omega

/-- After both advocates announce the output bit, they stop on agreement and descend otherwise. -/
noncomputable def dispute (k r : ℕ) (φ : Formula N) : Bool → Bool → PublicDebate r
  | true, true => .stop
  | false, false => .stop
  | true, false => descent true k r φ
  | false, true => descent false k r φ

/-- The formula whose value is the verdict. On agreement it is the common bit. -/
def settled (k r : ℕ) (φ : Formula N) : (a b : Bool) → (dispute k r φ a b).Path → Formula N
  | true, true, _ => const true
  | false, false, _ => const false
  | true, false, h => reached true k r φ h
  | false, true, h => reached false k r φ h

/-- The debate of Lemma 8.3. -/
noncomputable def debate (k r : ℕ) (φ : Formula N) : PublicDebate (r + 1) :=
  .round Bool Bool (dispute k r φ)

/-- The judge of Lemma 8.3 evaluates the literal or constant that is reached. -/
def judge [NeZero N] (k r : ℕ) (φ : Formula N) : Judge (debate k r φ).Path N where
  address h := (settled k r φ h.1 h.2.1 h.2.2).address
  rule h := (settled k r φ h.1 h.2.1 h.2.2).rule

theorem verdict_judge [NeZero N] {k r : ℕ} {φ : Formula N} (hφ : φ.depth ≤ k * r) (z : Word N)
    (h : (debate k r φ).Path) :
    (judge k r φ).verdict z h = (settled k r φ h.1 h.2.1 h.2.2).eval z := by
  refine rule_address ?_ z
  obtain ⟨a, b, h⟩ := h
  cases a <;> cases b
  · rfl
  · exact depth_reached _ _ _ _ hφ h
  · exact depth_reached _ _ _ _ hφ h
  · rfl

theorem isBasic_debate (k r : ℕ) (φ : Formula N) : (debate k r φ).IsBasic := by
  simp only [debate, PublicDebate.IsBasic]
  intro a b
  cases a <;> cases b
  · simp only [dispute, PublicDebate.IsBasic]
  · exact isBasic_descent _ _ _ _
  · exact isBasic_descent _ _ _ _
  · simp only [dispute, PublicDebate.IsBasic]

theorem forces_debate (k r : ℕ) (φ : Formula N) (z : Word N) (i : Advocate) :
    (debate k r φ).Forces i fun h => (settled k r φ h.1 h.2.1 h.2.2).eval z = φ.eval z := by
  simp only [debate, PublicDebate.Forces]
  cases hv : φ.eval z <;> cases i
  · refine ⟨false, fun b => ?_⟩
    cases b
    · simp only [Advocate.pair, dispute, PublicDebate.Forces, settled, eval]
    · exact forces_descent z false k .pos r φ hv
  · refine ⟨false, fun a => ?_⟩
    cases a
    · simp only [Advocate.pair, dispute, PublicDebate.Forces, settled, eval]
    · exact forces_descent z true k .neg r φ hv
  · refine ⟨true, fun b => ?_⟩
    cases b
    · exact forces_descent z true k .pos r φ hv
    · simp only [Advocate.pair, dispute, PublicDebate.Forces, settled, eval]
  · refine ⟨true, fun a => ?_⟩
    cases a
    · exact forces_descent z false k .neg r φ hv
    · simp only [Advocate.pair, dispute, PublicDebate.Forces, settled, eval]

theorem correct_debate [NeZero N] {k r : ℕ} {φ : Formula N} (hφ : φ.depth ≤ k * r) :
    ((debate k r φ).protocol (judge k r φ).toRandom).Correct (.total φ.eval) 0 := by
  refine PublicDebate.correct_of_forces fun z i => ?_
  simp only [verdict_judge hφ]
  exact forces_debate k r φ z i

theorem cost_debate_le (k r : ℕ) (φ : Formula N) :
    (debate k r φ).fixedFields.cost ≤ 2 + (2 ^ k - 1) * r := by
  refine maxLength_le fun h => ?_
  obtain ⟨a, b, h⟩ := h
  have hd : ((dispute k r φ a b).fieldBits h).length ≤ (2 ^ k - 1) * r := by
    cases a <;> cases b
    · simp [dispute, PublicDebate.fieldBits]
    · exact length_descent _ _ _ _ h
    · exact length_descent _ _ _ _ h
    · simp [dispute, PublicDebate.fieldBits]
  simp only [debate, PublicDebate.fixedFields, PublicDebate.fieldBits, List.length_append,
    length_field, fieldWidth_bool]
  omega

end Formula

/-- **Lemma 8.3** (public circuit descent). A circuit of depth `d` with binary AND and OR gates
above literals and constants admits, for every `k ≥ 1`, an exact public debate with at most one
read, at most `1 + ⌈d/k⌉` rounds and at most `2 + (2^k − 1) ⌈d/k⌉` bits. -/
theorem Circuit.exists_descent {N : ℕ} [NeZero N] (C : Circuit N) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (D : PublicDebate (C.depth ⌈/⌉ k + 1)) (J : Judge D.Path N), D.IsBasic ∧
      (D.protocol J.toRandom).Correct (.total C.eval) 0 ∧
      ∃ E : D.PaidBits, E.cost ≤ 2 + (2 ^ k - 1) * (C.depth ⌈/⌉ k) := by
  have hd : C.unfold.depth ≤ k * (C.depth ⌈/⌉ k) := by
    rw [C.depth_unfold]
    exact (ceilDiv_le_iff_le_mul hk).mp le_rfl
  refine ⟨_, Formula.judge k _ C.unfold, Formula.isBasic_debate _ _ _, ?_, _,
    Formula.cost_debate_le _ _ _⟩
  have := Formula.correct_debate hd
  rwa [show C.unfold.eval = C.eval from funext C.eval_unfold] at this

/-- "In particular `k = 1` gives at most `d + 2` bits." -/
theorem Formula.exists_descent {N : ℕ} [NeZero N] (φ : Formula N) {d : ℕ} (hd : φ.depth ≤ d) :
    ∃ (D : PublicDebate (d + 1)) (J : Judge D.Path N), D.IsBasic ∧
      (D.protocol J.toRandom).Correct (.total fun z => φ.eval z) 0 ∧
      ∃ E : D.PaidBits, E.cost ≤ d + 2 :=
  ⟨_, judge 1 d φ, isBasic_debate _ _ _, correct_debate (by omega), _,
    (cost_debate_le 1 d φ).trans (by omega)⟩

end TrulyConcurrentDebate
