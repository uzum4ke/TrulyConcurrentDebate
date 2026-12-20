module

public import TrulyConcurrentDebate.Alternating
public import TrulyConcurrentDebate.OneRound

/-!
# Descent through disputed parities

The protocol for parity in Appendix A. The record is padded by zeros to `b^r` bits. "In each round
both advocates send the parities of the `b` equal parts of the current block." They descend to the
first subblock on which they differ, and the judge reads the bit that is reached. The protocol is
exact and costs `2rb` bits.
-/

@[expose] public section

namespace TrulyConcurrentDebate

variable {N b : ℕ}

/-- The address to read in order to evaluate a literal, with a default for constants. -/
def Source.address [NeZero N] : Source N → Fin N
  | const _ => 0
  | bit j _ => j

/-- The verdict rule that evaluates a literal or constant. -/
def Source.rule : Source N → Bool → Bool
  | const c => fun _ => c
  | bit _ c => fun v => xor v c

theorem Source.rule_address [NeZero N] (s : Source N) (z : Word N) :
    s.rule (z s.address) = s.eval z := by
  cases s <;> rfl

/-- A deterministic judge that evaluates a literal or constant chosen from the play. -/
def Judge.ofSource [NeZero N] {T : Type*} (s : T → Source N) : Judge T N where
  address m := (s m).address
  rule m := (s m).rule

theorem Judge.verdict_ofSource [NeZero N] {T : Type*} (s : T → Source N) (z : Word N) (m : T) :
    (ofSource s).verdict z m = (s m).eval z := (s m).rule_address z

theorem fieldWidth_word (b : ℕ) : fieldWidth (Word b) = b := by
  rw [fieldWidth, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.clog_pow 2 _ one_lt_two]

namespace DisputedParities

/-! ### Blocks -/

/-- A block of `b^k` bits, divided into `b` equal parts at each level. -/
def Block (b N : ℕ) : ℕ → Type
  | 0 => Source N
  | k + 1 => Fin b → Block b N k

/-- The parity of a block. -/
def value (z : Word N) : {k : ℕ} → Block b N k → Bool
  | 0, s => Source.eval z s
  | _ + 1, B => parity fun i => value z (B i)

/-- The block of `b^k` entries of a sequence that starts at `o`. -/
def blockOf (f : ℕ → Source N) : (k : ℕ) → ℕ → Block b N k
  | 0, o => f o
  | k + 1, o => fun i => blockOf f k (o + i * b ^ k)

theorem bodd_sum_toNat {m : ℕ} (S : ℕ → ℕ) :
    (∑ i ∈ Finset.range m, ((S i).bodd).toNat).bodd = (∑ i ∈ Finset.range m, S i).bodd := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.bodd_add, Nat.bodd_add, ih]
    cases (S m).bodd <;> rfl

theorem sum_range_mul {m c : ℕ} (F : ℕ → ℕ) :
    ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range c, F (i * c + j) =
      ∑ j ∈ Finset.range (m * c), F j := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]

theorem value_blockOf (f : ℕ → Source N) (z : Word N) : (k o : ℕ) →
    value z (blockOf (b := b) f k o) =
      (∑ j ∈ Finset.range (b ^ k), ((f (o + j)).eval z).toNat).bodd
  | 0, o => by
    simp only [value, blockOf, pow_zero, Finset.range_one, Finset.sum_singleton, add_zero]
    cases (f o).eval z <;> rfl
  | k + 1, o => by
    simp only [value, blockOf, value_blockOf f z k]
    rw [parity_eq_bodd, weight]
    let S (i : ℕ) : ℕ := ∑ j ∈ Finset.range (b ^ k), ((f (o + i * b ^ k + j)).eval z).toNat
    refine (congrArg Nat.bodd (Finset.sum_range fun i => ((S i).bodd).toNat)).symm.trans ?_
    rw [bodd_sum_toNat]
    simp only [S, add_assoc]
    rw [sum_range_mul fun j => ((f (o + j)).eval z).toNat, pow_succ, mul_comm]

/-- "Pad by public zeros to `b^r` bits." -/
def padded (N b r : ℕ) : Block b N r :=
  blockOf (fun j => if h : j < N then .bit ⟨j, h⟩ false else .const false) r 0

theorem value_padded {r : ℕ} (h : N ≤ b ^ r) (z : Word N) :
    value z (padded N b r) = parity z := by
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le h
  rw [padded, value_blockOf, parity_eq_bodd, hq, Finset.sum_range_add, weight]
  refine congrArg Nat.bodd ?_
  rw [Finset.sum_eq_zero (s := Finset.range q), Nat.add_zero, Finset.sum_range]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [Source.eval]
  · intro j _
    simp [Source.eval]

/-! ### The debate -/

/-- Both advocates send `b` bits in each round. Play is padded after stopping. -/
def rounds (b : ℕ) : (k : ℕ) → PublicDebate k
  | 0 => .stop
  | k + 1 => .round (Word b) (Word b) fun _ _ => rounds b k

theorem isBasic_rounds : (k : ℕ) → (rounds b k).IsBasic
  | 0 => by simp only [rounds, PublicDebate.IsBasic]
  | k + 1 => by
    simp only [rounds, PublicDebate.IsBasic]
    exact fun _ _ => isBasic_rounds k

theorem length_fieldBits : (k : ℕ) → (h : (rounds b k).Path) →
    ((rounds b k).fieldBits h).length = 2 * k * b
  | 0, _ => by simp [rounds, PublicDebate.fieldBits]
  | k + 1, h => by
    have ih := length_fieldBits k h.2.2
    simp only [rounds, PublicDebate.fieldBits, List.length_append, length_field, fieldWidth_word]
    rw [ih]
    ring

/-- The claim of each advocate about a block when `+` claims `σ` and `−` claims the opposite. -/
def claim (σ : Bool) : Advocate → Bool
  | .pos => σ
  | .neg => !σ

variable [NeZero b]

/-- The literal or constant that settles the dispute about a block, when `+` has claimed `σ` for
it and the claims at the root were `ρ` and its opposite. "At each later round check each XOR against
that advocate's parent claim. A sole failure loses and two failures give zero. If both pass, the
vectors still differ. Follow their first difference. At a leaf return the root claim of the advocate
matching the actual or padded bit." -/
def settle (ρ : Bool) : (k : ℕ) → Block b N k → Bool → (rounds b k).Path → Source N
  | 0, s, σ, _ => if σ = ρ then s else s.neg
  | k + 1, B, σ, h =>
    if parity h.1 = σ then
      if parity h.2.1 = !σ then
        settle ρ k (B (OneRound.firstDifference h.1 h.2.1))
          (h.1 (OneRound.firstDifference h.1 h.2.1)) h.2.2
      else .const ρ
    else if parity h.2.1 = !σ then .const !ρ else .const false

/-- "Each first-round vector has XOR equal to that advocate's root claim. Return the common claim on
agreement. Otherwise descend to the first disputed subblock." -/
def settleRoot {k : ℕ} (B : Block b N (k + 1)) (h : (rounds b (k + 1)).Path) : Source N :=
  if parity h.1 = parity h.2.1 then .const (parity h.1)
  else settle (parity h.1) (k + 1) B (parity h.1) h

/-- The true parities of the parts of a block. -/
def truth (z : Word N) {k : ℕ} (B : Block b N (k + 1)) : Word b := fun i => value z (B i)

section Honest

variable {z : Word N} {ρ σ : Bool} {k : ℕ}

theorem eval_leaf (s : Source N) :
    (if σ = ρ then s else s.neg).eval z = xor (s.eval z) (xor σ ρ) := by
  split_ifs with h
  · rw [h, Bool.xor_self, Bool.xor_false]
  · rw [Source.eval_neg, Bool.eq_not.mpr h, Bool.not_xor_self, Bool.xor_true]

theorem settleRoot_agree {B : Block b N (k + 1)} {v v' : Word b} (hv : parity v = parity v')
    (h : (rounds b k).Path) : (settleRoot B ⟨v, v', h⟩).eval z = parity v := by
  simp only [settleRoot, hv, ite_true, Source.eval]

theorem settleRoot_differ {B : Block b N (k + 1)} {v v' : Word b} (hv : parity v ≠ parity v')
    (h : (rounds b k).Path) : settleRoot B ⟨v, v', h⟩ =
      settle (parity v) (k + 1) B (parity v) ⟨v, v', h⟩ := by
  simp only [settleRoot, hv, ite_false]

theorem settle_pass {B : Block b N (k + 1)} {v v' : Word b} (h₁ : parity v = σ)
    (h₂ : parity v' = !σ) (h : (rounds b k).Path) :
    settle ρ (k + 1) B σ ⟨v, v', h⟩ =
      settle ρ k (B (OneRound.firstDifference v v')) (v (OneRound.firstDifference v v')) h := by
  simp only [settle, h₁, h₂, ite_true]

/-- "If both pass, the vectors still differ." -/
theorem differ_of_parity {v v' : Word b} (h₁ : parity v = σ) (h₂ : parity v' = !σ) :
    v' (OneRound.firstDifference v v') = !v (OneRound.firstDifference v v') := by
  have hne : v ≠ v' := fun h => Bool.not_ne_self σ (by rw [← h₂, ← h, h₁])
  have := OneRound.firstDifference_spec hne
  cases h : v (OneRound.firstDifference v v') <;>
    cases h' : v' (OneRound.firstDifference v v') <;> simp [h, h'] at this ⊢

/-- The true parities survive every message of `−` if the claim `σ` of `+` is true. "A truthful
advocate passes every check and wins." -/
theorem forces_step_pos (ih : ∀ (B : Block b N k) (σ : Bool), value z B = σ →
      (rounds b k).Forces .pos fun h => (settle ρ k B σ h).eval z = ρ)
    {B : Block b N (k + 1)} (hB : value z B = σ) (m : Word b) :
    (rounds b k).Forces .pos fun h => (settle ρ (k + 1) B σ ⟨truth z B, m, h⟩).eval z = ρ := by
  have h₁ : parity (truth z B) = σ := hB
  by_cases h₂ : parity m = !σ
  · exact (ih _ _ rfl).mono fun h hh => by rw [settle_pass h₁ h₂]; exact hh
  · exact PublicDebate.forces_of_forall fun h => by
      simp only [settle, h₁, h₂, ite_true, ite_false, Source.eval]

/-- The true parities survive every message of `+` if the claim `σ` of `+` is false. -/
theorem forces_step_neg (ih : ∀ (B : Block b N k) (σ : Bool), value z B = (!σ) →
      (rounds b k).Forces .neg fun h => (settle ρ k B σ h).eval z = !ρ)
    {B : Block b N (k + 1)} (hB : value z B = !σ) (m : Word b) :
    (rounds b k).Forces .neg fun h => (settle ρ (k + 1) B σ ⟨m, truth z B, h⟩).eval z = !ρ := by
  have h₂ : parity (truth z B) = !σ := hB
  by_cases h₁ : parity m = σ
  · exact (ih _ _ (differ_of_parity h₁ h₂)).mono fun h hh => by rw [settle_pass h₁ h₂]; exact hh
  · exact PublicDebate.forces_of_forall fun h => by
      simp only [settle, h₁, h₂, ite_true, ite_false, Source.eval]

theorem forces_settle_pos : (k : ℕ) → (B : Block b N k) → (σ : Bool) → value z B = σ →
    (rounds b k).Forces .pos fun h => (settle ρ k B σ h).eval z = ρ
  | 0, s, σ, hs => PublicDebate.forces_of_forall fun _ =>
    (eval_leaf s).trans (by rw [show Source.eval z s = σ from hs]; cases σ <;> cases ρ <;> rfl)
  | k + 1, B, σ, hB => by
    simp only [rounds, PublicDebate.Forces]
    exact ⟨truth z B, fun m => forces_step_pos (forces_settle_pos k) hB m⟩

theorem forces_settle_neg : (k : ℕ) → (B : Block b N k) → (σ : Bool) → value z B = (!σ) →
    (rounds b k).Forces .neg fun h => (settle ρ k B σ h).eval z = !ρ
  | 0, s, σ, hs => PublicDebate.forces_of_forall fun _ =>
    (eval_leaf s).trans (by rw [show Source.eval z s = !σ from hs]; cases σ <;> cases ρ <;> rfl)
  | k + 1, B, σ, hB => by
    simp only [rounds, PublicDebate.Forces]
    exact ⟨truth z B, fun m => forces_step_neg (forces_settle_neg k) hB m⟩

theorem forces_settleRoot (B : Block b N (k + 1)) (i : Advocate) :
    (rounds b (k + 1)).Forces i fun h => (settleRoot B h).eval z = value z B := by
  have hB : parity (truth z B) = value z B := rfl
  simp only [rounds, PublicDebate.Forces]
  cases i
  · refine ⟨truth z B, fun (m : Word b) => ?_⟩
    by_cases h : parity (truth z B) = parity m
    · exact PublicDebate.forces_of_forall fun h' => (settleRoot_agree h h').trans hB
    · exact (forces_step_pos (ρ := parity (truth z B)) (forces_settle_pos k) rfl m).mono
        fun h' hh => (congrArg (Source.eval z) (settleRoot_differ h h')).trans hh
  · refine ⟨truth z B, fun (m : Word b) => ?_⟩
    by_cases h : parity m = parity (truth z B)
    · exact PublicDebate.forces_of_forall fun h' => (settleRoot_agree h h').trans h
    · have h₁ : value z B = !parity m := Bool.eq_not.mpr (Ne.symm h)
      exact (forces_step_neg (ρ := parity m) (forces_settle_neg k) h₁ m).mono
        fun h' hh => ((congrArg (Source.eval z) (settleRoot_differ h h')).trans hh).trans h₁.symm

end Honest

/-! ### The cost of parity -/

/-- The protocol is exact for parity once `N ≤ b^r`. -/
theorem correct [NeZero N] {k : ℕ} (h : N ≤ b ^ (k + 1)) : ((rounds b (k + 1)).protocol
    (Judge.ofSource (settleRoot (padded N b (k + 1)))).toRandom).Correct (.total parity) 0 := by
  refine PublicDebate.correct_of_forces fun z i => ?_
  refine (forces_settleRoot (z := z.val) (padded N b (k + 1)) i).mono fun m hm => ?_
  rw [Judge.verdict_ofSource, hm, value_padded h]
  rfl

omit [NeZero b] in
theorem cost_rounds_le (k : ℕ) : (rounds b k).fixedFields.cost ≤ 2 * k * b :=
  maxLength_le fun h => (length_fieldBits k h).le

end DisputedParities

open DisputedParities in
/-- **Disputed parities.** Parity on `N ≤ b^r` bits has an exact public debate in `r` rounds. "This
costs at most `2rb` bits, with fixed fields on a round order". -/
theorem publicCost_parity_le [NeZero N] {r b : ℕ} (hr : 1 ≤ r) (h : N ≤ b ^ r) :
    PublicDebate.publicCost r 0 (.total (parity (N := N))) ≤ (2 * r * b : ℕ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have : NeZero b := ⟨by
    rintro rfl
    rw [zero_pow k.succ_ne_zero] at h
    exact NeZero.ne N (Nat.le_zero.mp h)⟩
  exact (PublicDebate.publicCost_le (isBasic_rounds _) (correct h) _).trans
    (Nat.cast_le.mpr (cost_rounds_le _))

/-- "In particular `b = 2` suffices for `r = ⌈log N⌉` when `N ≥ 2`." -/
theorem publicCost_parity_log_le (hN : 2 ≤ N) :
    PublicDebate.publicCost (Nat.clog 2 N) 0 (.total (parity (N := N))) ≤
      (4 * Nat.clog 2 N : ℕ) := by
  have : NeZero N := ⟨by omega⟩
  refine (publicCost_parity_le (Nat.clog_pos one_lt_two hN) (Nat.le_pow_clog one_lt_two N)).trans ?_
  exact Nat.cast_le.mpr (by ring_nf; omega)

end TrulyConcurrentDebate
