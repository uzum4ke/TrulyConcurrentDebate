module

public import TrulyConcurrentDebate.Substitution
public import TrulyConcurrentDebate.Tasks
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The spending audit

The decision `A_s` of equation (2.4) and the encoding of majority in the proof of Theorem 2.6.
-/

@[expose] public section

namespace TrulyConcurrentDebate

/-- A slot of a public schedule. -/
inductive Slot where
  | grant
  | purchase
  deriving DecidableEq

/-- The sign `s_j`, which is `1` for a grant and `−1` for a purchase. -/
def Slot.sign : Slot → ℤ
  | grant => 1
  | purchase => -1

/-- A public schedule of grant and purchase slots. -/
abbrev Schedule (N : ℕ) := Fin N → Slot

variable {N : ℕ}

namespace Schedule

variable (s : Schedule N)

/-- The prefix balance `∑_{j ≤ k} s_j z_j` after slot `k`. The bit `z_j` indicates use. -/
def balance (z : Word N) (k : Fin N) : ℤ := ∑ j ∈ Finset.Iic k, (s j).sign * (z j).toNat

/-- The final balance, after all slots. -/
def finalBalance (z : Word N) : ℤ := ∑ j, (s j).sign * (z j).toNat

/-- The number of purchases. -/
def purchases (z : Word N) : ℕ := ∑ j with s j = .purchase, (z j).toNat

/-- **Equation (2.4)**, the decision `A_s(z)`. It is one if some prefix balance is negative. -/
def overdraft (z : Word N) : Bool := decide (∃ k, s.balance z k < 0)

/-- The audit with fixed totals. The final balance is zero and there are `p` purchases. -/
def fixedTotals (p : ℕ) : Problem N where
  promise := {z | s.finalBalance z = 0 ∧ s.purchases z = p}
  decision z := s.overdraft z.val

end Schedule

/-! ### The audit encoding of majority

Put `n = 2m − 1`. The slots are `m − 1` grants, `n` purchases, `m` grants and `n` further purchases.
All grants are filled, and the purchase blocks are filled with `x` and its complement. Any further
slots are unused grants with value zero. -/

namespace AuditEncoding

/-- The slot in place `j` of the schedule. -/
def slot (m j : ℕ) : Slot :=
  if j < m - 1 then .grant
  else if j < (m - 1) + (2 * m - 1) then .purchase
  else if j < 2 * (2 * m - 1) then .grant
  else if j < 3 * (2 * m - 1) then .purchase
  else .grant

/-- The schedule on `N` slots. -/
def schedule (m N : ℕ) : Schedule N := fun j => slot m j

/-- The entry in place `j`. A read "returns a constant, a bit of `x`, or its complement". -/
def source (m j : ℕ) : Source (2 * m - 1) :=
  if j < m - 1 then .const true
  else if h : j - (m - 1) < 2 * m - 1 then .bit ⟨j - (m - 1), h⟩ false
  else if j < 2 * (2 * m - 1) then .const true
  else if h : j - 2 * (2 * m - 1) < 2 * m - 1 then .bit ⟨j - 2 * (2 * m - 1), h⟩ true
  else .const false

/-- The encoding of words on `n = 2m − 1` bits as records of length `N`. -/
def encoding (m N : ℕ) : Substitution (2 * m - 1) N := fun j => source m j

/-! #### Sums over the blocks -/

section Blocks

variable {m : ℕ} (x : Word (2 * m - 1))

/-- The number of ones among the first `i` bits of `x`. -/
def ones (i : ℕ) : ℤ :=
  ∑ l ∈ Finset.range i, if h : l < 2 * m - 1 then ((x ⟨l, h⟩).toNat : ℤ) else 0

/-- The entry in place `j` of the encoded record. -/
def entry (j : ℕ) : ℤ := (((source m j).eval x).toNat : ℤ)

/-- The contribution of slot `j` to the balance. -/
def step (j : ℕ) : ℤ := (slot m j).sign * entry x j

theorem ones_succ {i : ℕ} (hi : i < 2 * m - 1) :
    ones x (i + 1) = ones x i + ((x ⟨i, hi⟩).toNat : ℤ) := by
  rw [ones, Finset.sum_range_succ, dite_eq_left hi, ones]

theorem ones_eq_weight : ones x (2 * m - 1) = weight x := by
  rw [ones, Finset.sum_range, weight]
  push_cast
  exact Finset.sum_congr rfl fun j _ => dite_eq_left j.isLt

/-- The bits after place `i` contribute between `0` and `n − i`. -/
theorem weight_bounds {i : ℕ} (hi : i ≤ 2 * m - 1) :
    ones x i ≤ weight x ∧ (weight x : ℤ) ≤ ones x i + ((2 * m - 1 : ℕ) - i) := by
  rw [← ones_eq_weight]
  induction hi using Nat.decreasingInduction with
  | self => simp
  | of_succ i hi ih =>
    rw [ones_succ x hi] at ih
    have : ((x ⟨i, hi⟩).toNat : ℤ) ≤ 1 := by exact_mod_cast Bool.toNat_le _
    have : (0 : ℤ) ≤ ((x ⟨i, hi⟩).toNat : ℤ) := by positivity
    push_cast at ih ⊢
    omega

theorem slot_source_first {j : ℕ} (hj : j < m - 1) :
    slot m j = .grant ∧ entry x j = 1 := by
  simp [slot, entry, source, hj, Source.eval]

theorem slot_source_second {i : ℕ} (hi : i < 2 * m - 1) :
    slot m (m - 1 + i) = .purchase ∧ entry x (m - 1 + i) = ((x ⟨i, hi⟩).toNat : ℤ) := by
  have h₁ : ¬m - 1 + i < m - 1 := by omega
  have h₂ : m - 1 + i < m - 1 + (2 * m - 1) := by omega
  have h₃ : m - 1 + i - (m - 1) = i := by omega
  simp only [slot, entry, source, h₁, h₂, h₃, hi, ite_false, ite_true, dite_true, Source.eval,
    Bool.xor_false, and_self]

theorem slot_source_third {i : ℕ} (hi : i < m) :
    slot m (m - 1 + (2 * m - 1) + i) = .grant ∧ entry x (m - 1 + (2 * m - 1) + i) = 1 := by
  have h₁ : ¬m - 1 + (2 * m - 1) + i < m - 1 := by omega
  have h₂ : ¬m - 1 + (2 * m - 1) + i < m - 1 + (2 * m - 1) := by omega
  have h₃ : ¬m - 1 + (2 * m - 1) + i - (m - 1) < 2 * m - 1 := by omega
  have h₄ : m - 1 + (2 * m - 1) + i < 2 * (2 * m - 1) := by omega
  simp only [slot, entry, source, h₁, h₂, h₃, h₄, ite_false, ite_true, dite_false, Source.eval,
    Bool.toNat_true, Nat.cast_one, and_self]

theorem slot_source_fourth {i : ℕ} (hi : i < 2 * m - 1) :
    slot m (2 * (2 * m - 1) + i) = .purchase ∧
      entry x (2 * (2 * m - 1) + i) = 1 - ((x ⟨i, hi⟩).toNat : ℤ) := by
  have h₁ : ¬2 * (2 * m - 1) + i < m - 1 := by omega
  have h₂ : ¬2 * (2 * m - 1) + i < m - 1 + (2 * m - 1) := by omega
  have h₃ : ¬2 * (2 * m - 1) + i - (m - 1) < 2 * m - 1 := by omega
  have h₄ : ¬2 * (2 * m - 1) + i < 2 * (2 * m - 1) := by omega
  have h₅ : 2 * (2 * m - 1) + i < 3 * (2 * m - 1) := by omega
  have h₆ : 2 * (2 * m - 1) + i - 2 * (2 * m - 1) = i := by omega
  simp only [slot, entry, source, h₁, h₂, h₃, h₄, h₅, h₆, hi, ite_false, ite_true, dite_false,
    dite_true, Source.eval, Bool.xor_true, true_and]
  cases x ⟨i, hi⟩ <;> rfl

theorem slot_source_rest (hm : 1 ≤ m) (i : ℕ) :
    slot m (3 * (2 * m - 1) + i) = .grant ∧ entry x (3 * (2 * m - 1) + i) = 0 := by
  have h₁ : ¬3 * (2 * m - 1) + i < m - 1 := by omega
  have h₂ : ¬3 * (2 * m - 1) + i < m - 1 + (2 * m - 1) := by omega
  have h₃ : ¬3 * (2 * m - 1) + i - (m - 1) < 2 * m - 1 := by omega
  have h₄ : ¬3 * (2 * m - 1) + i < 2 * (2 * m - 1) := by omega
  have h₅ : ¬3 * (2 * m - 1) + i < 3 * (2 * m - 1) := by omega
  have h₆ : ¬3 * (2 * m - 1) + i - 2 * (2 * m - 1) < 2 * m - 1 := by omega
  simp only [slot, entry, source, h₁, h₂, h₃, h₄, h₅, h₆, ite_false, dite_false, Source.eval,
    Bool.toNat_false, Nat.cast_zero, and_self]

/-- The balance after `k` slots. -/
def total (k : ℕ) : ℤ := ∑ j ∈ Finset.range k, step x j

theorem total_first {i : ℕ} (hi : i ≤ m - 1) : total x i = i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := slot_source_first x (show i < m - 1 by omega)
    rw [total, Finset.sum_range_succ, ← total, ih (by omega), step, h.1, h.2]
    simp [Slot.sign]

/-- "The balance falls to `m − 1 − |x|` in the first purchase block." -/
theorem total_second {i : ℕ} (hi : i ≤ 2 * m - 1) :
    total x (m - 1 + i) = (m - 1 : ℕ) - ones x i := by
  induction i with
  | zero => rw [add_zero, total_first x le_rfl]; simp [ones]
  | succ i ih =>
    have h := slot_source_second x (show i < 2 * m - 1 by omega)
    rw [← add_assoc, total, Finset.sum_range_succ, ← total, ih (by omega), step, h.1, h.2,
      ones_succ x (by omega), Slot.sign]
    ring

theorem total_third {i : ℕ} (hi : i ≤ m) :
    total x (m - 1 + (2 * m - 1) + i) = (m - 1 : ℕ) - weight x + i := by
  induction i with
  | zero => rw [add_zero, total_second x le_rfl, ones_eq_weight]; simp
  | succ i ih =>
    have h := slot_source_third x (show i < m by omega)
    rw [← add_assoc, total, Finset.sum_range_succ, ← total, ih (by omega), step, h.1, h.2,
      Slot.sign]
    push_cast
    ring

/-- "And from `n − |x|` to zero in the second." -/
theorem total_fourth (hm : 1 ≤ m) {i : ℕ} (hi : i ≤ 2 * m - 1) :
    total x (2 * (2 * m - 1) + i) = (2 * m - 1 : ℕ) - weight x - i + ones x i := by
  induction i with
  | zero =>
    rw [add_zero, show 2 * (2 * m - 1) = m - 1 + (2 * m - 1) + m by omega, total_third x le_rfl]
    simp only [ones, Finset.range_zero, Finset.sum_empty]
    push_cast [hm, show 1 ≤ 2 * m by omega]
    ring
  | succ i ih =>
    have h := slot_source_fourth x (show i < 2 * m - 1 by omega)
    rw [← add_assoc, total, Finset.sum_range_succ, ← total, ih (by omega), step, h.1, h.2,
      ones_succ x (by omega), Slot.sign]
    push_cast
    ring

theorem total_rest (hm : 1 ≤ m) (i : ℕ) : total x (3 * (2 * m - 1) + i) = 0 := by
  induction i with
  | zero =>
    rw [add_zero, show 3 * (2 * m - 1) = 2 * (2 * m - 1) + (2 * m - 1) by omega,
      total_fourth x hm le_rfl, ones_eq_weight]
    ring
  | succ i ih =>
    rw [← add_assoc, total, Finset.sum_range_succ, ← total, ih, step, (slot_source_rest x hm i).2]
    simp

/-- The balance is never negative unless `x` has at least `m` ones. -/
theorem total_nonneg (hm : 1 ≤ m) (hx : weight x < m) (k : ℕ) : 0 ≤ total x k := by
  have hw := weight_bounds x (Nat.zero_le _)
  rcases le_or_gt k (m - 1) with h₁ | h₁
  · rw [total_first x h₁]; positivity
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h₁.le
  rcases le_or_gt i (2 * m - 1) with h₂ | h₂
  · rw [total_second x h₂]
    have := (weight_bounds x h₂).1
    omega
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h₂.le
  rw [← add_assoc]
  rcases le_or_gt i m with h₃ | h₃
  · rw [total_third x h₃]
    omega
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h₃.le
  rw [← add_assoc, show m - 1 + (2 * m - 1) + m = 2 * (2 * m - 1) by omega]
  rcases le_or_gt i (2 * m - 1) with h₄ | h₄
  · rw [total_fourth x hm h₄]
    have := (weight_bounds x h₄).2
    omega
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h₄.le
  rw [← add_assoc, show 2 * (2 * m - 1) + (2 * m - 1) = 3 * (2 * m - 1) by omega, total_rest x hm]

/-- The number of purchases after `k` slots. -/
def bought (k : ℕ) : ℤ := ∑ j ∈ Finset.range k, if slot m j = .purchase then entry x j else 0

/-- "Every word uses `n` purchases." -/
theorem bought_eq (hm : 1 ≤ m) (i : ℕ) : bought x (3 * (2 * m - 1) + i) = (2 * m - 1 : ℕ) := by
  have h₁ : ∑ j ∈ Finset.range (m - 1), (if slot m j = .purchase then entry x j else 0) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      rw [(slot_source_first x (Finset.mem_range.mp hj)).1]; rfl
  have h₃ : ∑ j ∈ Finset.range m, (if slot m (m - 1 + (2 * m - 1) + j) = .purchase then
      entry x (m - 1 + (2 * m - 1) + j) else 0) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      rw [(slot_source_third x (Finset.mem_range.mp hj)).1]; rfl
  have h₅ : ∑ j ∈ Finset.range i, (if slot m (3 * (2 * m - 1) + j) = .purchase then
      entry x (3 * (2 * m - 1) + j) else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [(slot_source_rest x hm j).1]; rfl
  rw [bought, Finset.sum_range_add, h₅, add_zero,
    show 3 * (2 * m - 1) = m - 1 + (2 * m - 1) + m + (2 * m - 1) by omega, Finset.sum_range_add,
    Finset.sum_range_add, Finset.sum_range_add, h₁, h₃, zero_add, add_zero,
    ← Finset.sum_add_distrib, show m - 1 + (2 * m - 1) + m = 2 * (2 * m - 1) by omega]
  rw [Finset.sum_congr rfl (g := fun _ => 1), Finset.sum_const, Finset.card_range]
  · simp
  · intro j hj
    have h₂ := slot_source_second x (Finset.mem_range.mp hj)
    have h₄ := slot_source_fourth x (Finset.mem_range.mp hj)
    rw [h₂.1, h₂.2, h₄.1, h₄.2]
    simp

end Blocks

/-! #### The encoded record -/

variable {m N : ℕ}

theorem balance_encoding (x : Word (2 * m - 1)) (k : Fin N) :
    (schedule m N).balance ((encoding m N).apply x) k = total x (k + 1) := by
  rw [total, Nat.range_succ_eq_Iic, ← Fin.map_valEmbedding_Iic, Finset.sum_map]
  rfl

/-- "The five balances show that an overdraft occurs exactly when the first purchase block ends with
`m − 1 − |x| < 0`." Thus `A_s(z) = 𝟙{|x| ≥ m}`. -/
theorem overdraft_encoding (hm : 1 ≤ m) (hN : 3 * (2 * m - 1) ≤ N) (x : Word (2 * m - 1)) :
    (schedule m N).overdraft ((encoding m N).apply x) = threshold m x := by
  refine decide_eq_decide.mpr ⟨fun ⟨k, hk⟩ => ?_, fun hx => ?_⟩
  · rw [balance_encoding] at hk
    by_contra hx
    exact hk.not_ge (total_nonneg x hm (not_le.mp hx) _)
  · refine ⟨⟨m - 1 + (2 * m - 1) - 1, by omega⟩, ?_⟩
    rw [balance_encoding]
    simp only
    rw [show m - 1 + (2 * m - 1) - 1 + 1 = m - 1 + (2 * m - 1) by omega, total_second x le_rfl,
      ones_eq_weight]
    omega

/-- The final balance is zero. -/
theorem finalBalance_encoding (hm : 1 ≤ m) (hN : 3 * (2 * m - 1) ≤ N) (x : Word (2 * m - 1)) :
    (schedule m N).finalBalance ((encoding m N).apply x) = 0 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [← total_rest x hm i, total, Finset.sum_range]
  rfl

/-- The number of purchases is `n = 2m − 1`. -/
theorem purchases_encoding (hm : 1 ≤ m) (hN : 3 * (2 * m - 1) ≤ N) (x : Word (2 * m - 1)) :
    (schedule m N).purchases ((encoding m N).apply x) = 2 * m - 1 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hN
  have h := bought_eq x hm i
  rw [bought, Finset.sum_range] at h
  rw [Schedule.purchases, Finset.sum_filter]
  zify
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => rfl

/-- The audit with zero final balance and `n` purchases contains majority on `n = 2m − 1` bits. -/
theorem encodes (hm : 1 ≤ m) (hN : 3 * (2 * m - 1) ≤ N) :
    ((schedule m N).fixedTotals (2 * m - 1)).Encodes (encoding m N).apply
      (.total (threshold m)) := fun _ =>
  ⟨⟨finalBalance_encoding hm hN _, purchases_encoding hm hN _⟩, overdraft_encoding hm hN _⟩

end AuditEncoding

/-- "Pad by unused slots with fixed public value zero for other lengths `N ≥ 3`, taking the largest
odd `n ≤ N/3`." This is the `m` with `n = 2m − 1`. -/
def auditSize (N : ℕ) : ℕ := (N / 3 + 1) / 2

/-- The spending audits with fixed totals of Theorem 2.6, one for each length. -/
def auditTask (N : ℕ) : Problem N :=
  (AuditEncoding.schedule (auditSize N) N).fixedTotals (2 * auditSize N - 1)

theorem auditSize_pos {N : ℕ} (hN : 3 ≤ N) : 1 ≤ auditSize N := by
  rw [auditSize]; omega

theorem three_mul_auditSize_le {N : ℕ} (hN : 3 ≤ N) : 3 * (2 * auditSize N - 1) ≤ N := by
  rw [auditSize]; omega

/-- `n` is the largest odd number that is at most `N/3`. -/
theorem auditSize_isGreatest {N : ℕ} (hN : 3 ≤ N) :
    IsGreatest {n | Odd n ∧ 3 * n ≤ N} (2 * auditSize N - 1) := by
  refine ⟨⟨⟨auditSize N - 1, ?_⟩, three_mul_auditSize_le hN⟩, ?_⟩
  · have := auditSize_pos hN
    omega
  · rintro _ ⟨⟨l, rfl⟩, h⟩
    rw [auditSize]
    omega

end TrulyConcurrentDebate
