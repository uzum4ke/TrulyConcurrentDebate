module

public import TrulyConcurrentDebate.Protocol
public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.Set.Card

/-!
# Parity, thresholds and relevant coordinates

The decisions studied in §3 and §8. The spending audits are in `TrulyConcurrentDebate.Audit`.
-/

@[expose] public section

namespace TrulyConcurrentDebate

variable {N : ℕ}

instance : Std.Commutative xor := ⟨Bool.xor_comm⟩
instance : Std.Associative xor := ⟨Bool.xor_assoc⟩

/-- A total decision, with every record allowed. -/
def Problem.total (g : Word N → Bool) : Problem N where
  promise := Set.univ
  decision z := g z

/-- The Hamming weight `|x|`. -/
def weight (x : Word N) : ℕ := ∑ j, (x j).toNat

/-- The parity `⊕_j z_j`. -/
def parity (z : Word N) : Bool := Finset.univ.fold xor false z

/-- The threshold `𝟙{|z| ≥ t}`. -/
def threshold (t : ℕ) (z : Word N) : Bool := decide (t ≤ weight z)

/-- The separated threshold `F_{a,b}` of Corollary 3.7. It is zero on weights at most `a` and one
on weights at least `b`, with the intermediate weights excluded. -/
def gapThreshold (N a b : ℕ) : Problem N where
  promise := {z | weight z ≤ a ∨ b ≤ weight z}
  decision z := decide (b ≤ weight z.val)

/-- "A coordinate of a total Boolean function is relevant if two inputs differing only at that
coordinate have opposite labels." -/
def Relevant (g : Word N → Bool) (j : Fin N) : Prop :=
  ∃ x y : Word N, (∀ i, i ≠ j → x i = y i) ∧ g x ≠ g y

/-- The word whose ones are the elements of a set. -/
def ofFinset (s : Finset (Fin N)) : Word N := fun j => decide (j ∈ s)

@[simp] theorem weight_ofFinset (s : Finset (Fin N)) : weight (ofFinset s) = s.card := by
  simp only [weight, ofFinset]
  rw [Finset.card_eq_sum_ones, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ s)]
  rw [Finset.sum_congr rfl (g := fun _ => 1), Finset.sum_congr (s₁ := Finset.univ.filter (· ∉ s))
    rfl (g := fun _ => 0)]
  · simp
  · intro j hj
    simp [(Finset.mem_filter.mp hj).2]
  · intro j hj
    simp [(Finset.mem_filter.mp hj).2]

theorem weight_le (x : Word N) : weight x ≤ N := by
  refine (Finset.sum_le_sum fun j _ => Bool.toNat_le (x j)).trans ?_
  simp

theorem weight_update (x : Word N) (j : Fin N) (b : Bool) :
    weight (Function.update x j b) + (x j).toNat = weight x + b.toNat := by
  have h (y : Word N) := (Finset.add_sum_erase Finset.univ (fun i => (y i).toNat)
    (Finset.mem_univ j)).symm
  have h' : ∑ i ∈ Finset.univ.erase j, (Function.update x j b i).toNat =
      ∑ i ∈ Finset.univ.erase j, (x i).toNat := Finset.sum_congr rfl fun i hi => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [weight, weight, h, h x, h', Function.update_self]
  omega

/-- Every coordinate is relevant for parity. -/
theorem relevant_parity (j : Fin N) : Relevant parity j := by
  refine ⟨fun _ => false, Function.update (fun _ => false) j true,
    fun i hi => by rw [Function.update_of_ne hi], ?_⟩
  have h (y : Word N) : parity y =
      xor (y j) ((Finset.univ.erase j).fold xor false y) := by
    rw [parity, ← Finset.insert_erase (Finset.mem_univ j),
      Finset.fold_insert (Finset.notMem_erase j _), Finset.erase_insert (Finset.notMem_erase j _)]
  have hfold : (Finset.univ.erase j).fold xor false (Function.update (fun _ => false) j true) =
      (Finset.univ.erase j).fold xor false fun _ => false :=
    Finset.fold_congr fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [h, h, Function.update_self, hfold]
  simp

/-- Every coordinate is relevant for a threshold `1 ≤ t ≤ N`. -/
theorem relevant_threshold {t : ℕ} (ht : 1 ≤ t) (htN : t ≤ N) (j : Fin N) :
    Relevant (threshold (N := N) t) j := by
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq
    (show t - 1 ≤ (Finset.univ.erase j).card by simp; omega)
  have hj : j ∉ s := fun h => Finset.notMem_erase j _ (hs h)
  refine ⟨ofFinset s, ofFinset (insert j s), fun i hi => by simp [ofFinset, hi], ?_⟩
  simp only [threshold, weight_ofFinset, Finset.card_insert_of_notMem hj, hcard]
  rw [decide_eq_false (by omega), decide_eq_true (by omega)]
  exact Bool.false_ne_true

end TrulyConcurrentDebate
