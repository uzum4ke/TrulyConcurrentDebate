module

public import TrulyConcurrentDebate.Forcing
import Mathlib.Data.Nat.Log

/-!
# The one-round upper bound

"All three tasks also have a `2N`-bit public upper bound in one round. Both sides send the entire
record." This is part of the proof of Theorem 1.1 and holds for every decision.
-/

@[expose] public section

namespace TrulyConcurrentDebate.OneRound

variable {N : ℕ}

/-- The decision on a word, "with a fixed default outside the promise". -/
noncomputable def answer (f : Problem N) (w : Word N) : Bool := by
  classical exact if h : w ∈ f.promise then f.decision ⟨w, h⟩ else false

/-- "Both sides send the entire record." -/
def debate (N : ℕ) : PublicDebate 1 := .round (Word N) (Word N) fun _ _ => .stop

/-- "The first differing bit", with a default when the words agree. -/
def firstDifference [NeZero N] (a b : Word N) : Fin N :=
  if h : (Finset.univ.filter fun j => a j ≠ b j).Nonempty then Finset.min' _ h else 0

theorem firstDifference_spec [NeZero N] {a b : Word N} (h : a ≠ b) :
    a (firstDifference a b) ≠ b (firstDifference a b) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h
  have hne : (Finset.univ.filter fun j => a j ≠ b j).Nonempty := ⟨j, by simpa using hj⟩
  rw [firstDifference, dite_eq_left hne]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2

/-- "On disagreement the judge authenticates the first differing bit and retains the word matching
it. On agreement it takes the common word. It returns the decision on that word." -/
noncomputable def judge [NeZero N] (f : Problem N) : Judge (debate N).Path N where
  address h := firstDifference h.1 h.2.1
  rule h v := if v = h.1 (firstDifference h.1 h.2.1) then answer f h.1 else answer f h.2.1

/-- "One truthful report suffices." -/
theorem correct [NeZero N] (f : Problem N) :
    ((debate N).protocol (judge f).toRandom).Correct f 0 := by
  refine PublicDebate.correct_of_forces fun z i => ?_
  have hz : answer f z = f.decision z := dite_eq_left z.property
  simp only [debate, PublicDebate.Forces]
  cases i
  · refine ⟨z.val, fun b => ?_⟩
    change (if z.val (firstDifference z.val b) = z.val (firstDifference z.val b) then
      answer f z else answer f b) = _
    rw [ite_eq_left rfl, hz]
  · refine ⟨z.val, fun a => ?_⟩
    change (if z.val (firstDifference a z.val) = a (firstDifference a z.val) then
      answer f a else answer f z) = _
    by_cases ha : a = z.val
    · rw [ha, ite_eq_left rfl, hz]
    · rw [ite_eq_right (firstDifference_spec ha).symm, hz]

theorem cost_eq (N : ℕ) : (debate N).fixedFields.cost = 2 * N := by
  have hwidth : fieldWidth (Word N) = N := by
    rw [fieldWidth, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.clog_pow 2 _ one_lt_two]
  have h (m : (debate N).Path) : ((debate N).fixedFields.bits m).length = 2 * N := by
    simp only [debate, PublicDebate.fixedFields, PublicDebate.fieldBits, List.length_append,
      length_field, hwidth, List.length_nil]
    omega
  refine le_antisymm (maxLength_le fun m => (h m).le) ?_
  exact (h ⟨fun _ => false, fun _ => false, ()⟩).symm.trans_le
    (PublicDebate.PaidBits.length_le_cost _ _)

/-- Every decision on `N ≥ 1` bits has an exact public debate in one round with `2N` bits. -/
theorem publicCost_le [NeZero N] (f : Problem N) : PublicDebate.publicCost 1 0 f ≤ (2 * N : ℕ) := by
  rw [← cost_eq N]
  refine PublicDebate.publicCost_le ?_ (correct f) _
  simp only [debate, PublicDebate.IsBasic, implies_true]

end TrulyConcurrentDebate.OneRound
