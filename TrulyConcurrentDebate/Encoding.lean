module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.InformationTheory.Coding.PrefixFree
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators

/-!
# Binary encodings and their cost

The communication cost of Definition 2.2. Bits sent on a play, including the framing needed to
recover the reports, are an injective binary encoding of the play. `Encoding` records such an
encoding, and its `cost` is the largest number of bits used. Two concrete encodings are built:
prefix codes sent one after another, and fixed-width fields.
-/

@[expose] public section

namespace TrulyConcurrentDebate

open InformationTheory (IsPrefixFree)

/-- An injective binary encoding of the plays `T`. -/
structure Encoding (T : Type*) where
  /-- The bits sent on a play, including any framing. -/
  bits : T → List Bool
  /-- The bits determine the play. -/
  injective : Function.Injective bits

/-- The largest number of bits sent on a play. -/
noncomputable def maxLength {T : Type*} (bits : T → List Bool) : ℕ := ⨆ m, (bits m).length

theorem length_le_maxLength {T : Type*} [Finite T] (bits : T → List Bool) (m : T) :
    (bits m).length ≤ maxLength bits :=
  le_ciSup (f := fun m => (bits m).length) (Set.finite_range _).bddAbove m

theorem maxLength_le {T : Type*} {bits : T → List Bool} {B : ℕ}
    (h : ∀ m, (bits m).length ≤ B) : maxLength bits ≤ B := by
  rcases isEmpty_or_nonempty T with _ | _
  · simp [maxLength]
  · exact ciSup_le h

/-- There are `2^(B+1) − 1` binary words of length at most `B`. A set of plays that the bits
tell apart has at most that many elements. -/
theorem ncard_le_of_injOn {T : Type*} {bits : T → List Bool} {s : Set T} {B : ℕ}
    (hinj : Set.InjOn bits s) (hB : ∀ m ∈ s, (bits m).length ≤ B) :
    s.ncard ≤ 2 ^ (B + 1) - 1 := by
  let word (m : T) : Σ k : Fin (B + 1), (Fin k → Bool) :=
    if h : (bits m).length < B + 1 then ⟨⟨(bits m).length, h⟩, (bits m).get⟩ else ⟨0, Fin.elim0⟩
  have hword : Set.InjOn word s := by
    intro m hm m' hm' h
    refine hinj hm hm' ?_
    simp only [word, dite_eq_left (Nat.lt_succ_of_le (hB m hm)),
      dite_eq_left (Nat.lt_succ_of_le (hB m' hm'))] at h
    rw [Sigma.mk.injEq, Fin.mk.injEq] at h
    exact List.ext_get h.1 fun n h₁ h₂ => by
      have hn : (⟨n, h₁⟩ : Fin _) ≍ (⟨n, h₂⟩ : Fin _) := (Fin.heq_ext_iff h.1).mpr rfl
      exact congr_heq h.2 hn
  have hcard : Fintype.card (Σ k : Fin (B + 1), (Fin k → Bool)) = 2 ^ (B + 1) - 1 := by
    simp only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range fun k => 2 ^ k, Nat.geomSum_eq le_rfl]
    simp
  calc s.ncard = (word '' s).ncard := hword.ncard_image.symm
    _ ≤ Nat.card (Σ k : Fin (B + 1), (Fin k → Bool)) := Set.ncard_le_card _
    _ = 2 ^ (B + 1) - 1 := by rw [Nat.card_eq_fintype_card, hcard]

theorem natCast_le_two_pow_sub_one {n B : ℕ} (h : n ≤ 2 ^ (B + 1) - 1) :
    (n : ℝ) ≤ 2 ^ (B + 1) - 1 := by
  refine (Nat.cast_le.mpr h).trans_eq ?_
  rw [Nat.cast_sub Nat.one_le_two_pow]
  norm_num

namespace Encoding

variable {T : Type*}

/-- **Definition 2.2**, the communication cost `B`, the largest number of bits sent on a play. -/
noncomputable def cost (E : Encoding T) : ℕ := maxLength E.bits

theorem length_le_cost [Finite T] (E : Encoding T) (m : T) : (E.bits m).length ≤ E.cost :=
  length_le_maxLength E.bits m

/-- **Definition 2.2**. "The total number of possible transcripts is at most `2^(B+1) − 1`." -/
theorem card_le [Finite T] (E : Encoding T) : Nat.card T ≤ 2 ^ (E.cost + 1) - 1 := by
  rw [← Set.ncard_univ]
  exact ncard_le_of_injOn E.injective.injOn fun m _ => E.length_le_cost m

end Encoding

/-! ### Fixed-width fields -/

/-- The width `⌈log₂ |α|⌉` of a fixed field for an element of `α`. -/
noncomputable def fieldWidth (α : Type*) : ℕ := Nat.clog 2 (Nat.card α)

@[simp] theorem fieldWidth_bool : fieldWidth Bool = 1 := by
  rw [fieldWidth, Nat.card_eq_fintype_card, Fintype.card_bool]
  exact Nat.clog_eq_one le_rfl le_rfl

theorem exists_field (α : Type*) [Finite α] :
    ∃ c : α → List Bool, Function.Injective c ∧ ∀ a, (c a).length = fieldWidth α := by
  have := Fintype.ofFinite α
  have h : Fintype.card α ≤ Fintype.card (Fin (fieldWidth α) → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact Nat.le_pow_clog one_lt_two _
  obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨fun a => List.ofFn (c a), fun a b hab => c.injective (List.ofFn_injective hab),
    fun a => List.length_ofFn⟩

/-- The content of a fixed field naming an element of a finite set. -/
noncomputable def field {α : Type*} [Finite α] : α → List Bool := (exists_field α).choose

theorem field_injective {α : Type*} [Finite α] : Function.Injective (field (α := α)) :=
  (exists_field α).choose_spec.1

@[simp] theorem length_field {α : Type*} [Finite α] (a : α) : (field a).length = fieldWidth α :=
  (exists_field α).choose_spec.2 a

/-- A fixed field can be read off the front of a message. -/
theorem field_append_inj {α : Type*} [Finite α] {a b : α} {s t : List Bool}
    (h : field a ++ s = field b ++ t) : a = b ∧ s = t := by
  obtain ⟨h₁, h₂⟩ := List.append_inj h (by simp)
  exact ⟨field_injective h₁, h₂⟩

theorem isPrefixFree_field (α : Type*) [Finite α] :
    IsPrefixFree (Set.range (field (α := α))) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
  exact h.eq_of_length (by simp)

/-! ### Codes sent report by report -/

section Reports

variable {E : Type*} {M : E → Type*}

theorem flatMap_inj_of_isPrefixFree {code : ∀ e, M e → List Bool}
    (hinj : ∀ e, Function.Injective (code e)) (hfree : ∀ e, IsPrefixFree (Set.range (code e)))
    {m m' : ∀ e, M e} : ∀ l : List E,
      (l.flatMap fun e => code e (m e)) = (l.flatMap fun e => code e (m' e)) →
        ∀ e ∈ l, m e = m' e
  | [], _, _, h => by cases h
  | d :: l, h, e, he => by
    rw [List.flatMap_cons, List.flatMap_cons] at h
    have hd : code d (m d) = code d (m' d) := by
      have h₁ := List.prefix_append (code d (m d)) (l.flatMap fun e => code e (m e))
      rw [h] at h₁
      rcases List.prefix_or_prefix_of_prefix h₁ (List.prefix_append _ _) with hp | hp
      · exact hfree d _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ hp
      · exact (hfree d _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ hp).symm
    rcases List.mem_cons.mp he with rfl | he
    · exact hinj e hd
    · rw [hd] at h
      exact flatMap_inj_of_isPrefixFree hinj hfree l (List.append_cancel_left h) e he

variable [Fintype E]

/-- Prefix codes for the separate reports, sent one after another, encode the whole tuple. The
codes carry their own framing. -/
noncomputable def Encoding.ofPrefixCodes (code : ∀ e, M e → List Bool)
    (hinj : ∀ e, Function.Injective (code e)) (hfree : ∀ e, IsPrefixFree (Set.range (code e))) :
    Encoding (∀ e, M e) where
  bits m := Finset.univ.toList.flatMap fun e => code e (m e)
  injective _ _ h := funext fun e =>
    flatMap_inj_of_isPrefixFree hinj hfree _ h e (Finset.mem_toList.mpr (Finset.mem_univ e))

/-- Every report is charged once. -/
theorem Encoding.length_ofPrefixCodes (code : ∀ e, M e → List Bool)
    (hinj : ∀ e, Function.Injective (code e)) (hfree : ∀ e, IsPrefixFree (Set.range (code e)))
    (m : ∀ e, M e) :
    ((ofPrefixCodes code hinj hfree).bits m).length = ∑ e, (code e (m e)).length := by
  rw [ofPrefixCodes, List.length_flatMap, Finset.sum_map_toList]

variable (M) [∀ e, Finite (M e)]

omit [Fintype E] in
/-- One fixed field for every report. -/
noncomputable def Encoding.fixedFields [Finite E] : Encoding (∀ e, M e) :=
  have := Fintype.ofFinite E
  ofPrefixCodes (fun _ => field) (fun _ => field_injective) fun _ => isPrefixFree_field _

/-- Fixed fields cost `∑ₑ ⌈log₂ |Mₑ|⌉`. -/
theorem Encoding.cost_fixedFields [∀ e, Nonempty (M e)] :
    (Encoding.fixedFields M).cost = ∑ e, fieldWidth (M e) := by
  have h (m : ∀ e, M e) : ((fixedFields M).bits m).length = ∑ e, fieldWidth (M e) := by
    refine (@length_ofPrefixCodes E M (Fintype.ofFinite E) (fun _ => field)
      (fun _ => field_injective) (fun _ => isPrefixFree_field _) m).trans ?_
    simp only [length_field]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  refine le_antisymm (maxLength_le fun m => (h m).le) ?_
  exact (h fun _ => Classical.arbitrary _).symm.trans_le (length_le_cost _ _)

end Reports

end TrulyConcurrentDebate
