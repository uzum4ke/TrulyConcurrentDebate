module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.DeriveFintype

/-!
# Records, decisions and advocates

The notation that opens §2 of the paper.
-/

@[expose] public section

namespace TrulyConcurrentDebate

/-- The two advocates, written `+` and `−` in §2. -/
inductive Advocate where
  | pos
  | neg
  deriving DecidableEq, Fintype

namespace Advocate

/-- The opponent `ī` of `i`. -/
@[reducible] def opp : Advocate → Advocate
  | pos => neg
  | neg => pos

@[simp] theorem opp_pos : pos.opp = neg := rfl
@[simp] theorem opp_neg : neg.opp = pos := rfl
@[simp] theorem opp_opp (i : Advocate) : i.opp.opp = i := by cases i <;> rfl

theorem opp_eq_iff {i j : Advocate} : i.opp = j ↔ i = j.opp := by
  cases i <;> cases j <;> simp

/-- The answer that an advocate argues for. "`+` forces one on positive records and `−` forces zero
on negative records." -/
def answer : Advocate → Bool
  | pos => true
  | neg => false

/-- A pair with one entry for each advocate, listed as `i`'s entry and then its opponent's. -/
def pair {P : Advocate → Type*} : (i : Advocate) → P i → P i.opp → ∀ j, P j
  | pos, p, q => fun | pos => p | neg => q
  | neg, p, q => fun | pos => q | neg => p

@[simp] theorem pair_self {P : Advocate → Type*} (i : Advocate) (p : P i) (q : P i.opp) :
    pair i p q i = p := by cases i <;> rfl

@[simp] theorem pair_opp {P : Advocate → Type*} (i : Advocate) (p : P i) (q : P i.opp) :
    pair i p q i.opp = q := by cases i <;> rfl

theorem pair_eta {P : Advocate → Type*} (i : Advocate) (p : ∀ j, P j) :
    pair i (p i) (p i.opp) = p := by
  cases i <;> funext j <;> cases j <;> rfl

theorem pair_neg {P : Advocate → Type*} (p : P pos) (q : P neg) :
    pair (P := P) neg q p = pair pos p q := by
  funext j; cases j <;> rfl

end Advocate

/-- A record of length `N`: a word in `{0,1}^N`. Addresses `[N]` are `Fin N`. -/
abbrev Word (N : ℕ) := Fin N → Bool

/-- A decision `f : 𝒵 → {0,1}` on a set `𝒵 ⊆ {0,1}^N` of allowed records (the promise).
A record is positive if its decision is `true` and negative if it is `false`. -/
structure Problem (N : ℕ) where
  /-- The allowed records `𝒵`. -/
  promise : Set (Word N)
  /-- The decision `f`. It is only defined on the promise. -/
  decision : promise → Bool

/-- The number `0` or `1` named by a bit. -/
def bit (b : Bool) : ℝ := if b then 1 else 0

@[simp] theorem bit_true : bit true = 1 := rfl
@[simp] theorem bit_false : bit false = 0 := by simp [bit]

end TrulyConcurrentDebate
