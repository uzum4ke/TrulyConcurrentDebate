module

public import TrulyConcurrentDebate.Folding
public import TrulyConcurrentDebate.ConstraintGraph

/-!
# Expanderizing

Dinur, Lemma 3.3: "The idea is to add to G self-loops and edges of an expander and put void
constraints on these new edges (i.e., constraints that are satisfied always)." The fraction of
violated constraints drops by the factor by which the number of edges grows, and the new graph has
a second eigenvalue bounded away from its degree.

Here the expander is the Margulis–Gabber–Galil graph on `Z_c × Z_c`, so the vertices are first
padded to the square `c²` with `c² ≤ 4|V|`; the new vertices have loops in place of the old edges.
The loops are as many as all the other edges together: the new graph is the *lazy* version of the
union of the old graph and the expander, which stays at its vertex with probability one half. Dinur
adds one loop per vertex and bounds the eigenvalue through edge expansion (her Lemma 2.3); here the
eigenvalue is bounded directly from the quadratic forms, which the many loops keep nonnegative.
-/

@[expose] public section

namespace TrulyConcurrentDebate

open Finset

namespace Expander

/-- An injection of `V` into `W` with a partial inverse. -/
structure Pad (V W : Type*) where
  /-- The injection. -/
  emb : V → W
  /-- Its partial inverse. -/
  inv : W → Option V
  inv_emb : ∀ v, inv (emb v) = some v
  emb_of_inv : ∀ w v, inv w = some v → emb v = w

namespace RGraph

variable {V W L M : Type*}

theorem card_mul_avg [Fintype L] (G : RGraph V L) (f : V → ℝ) (v : V) :
    Fintype.card L * G.avg f v = ∑ i, f (G.head (v, i)) := by
  unfold avg
  rcases Nat.eq_zero_or_pos (Fintype.card L) with h | h
  · have : IsEmpty L := Fintype.card_eq_zero_iff.mp h
    simp
  · have : (Fintype.card L : ℝ) ≠ 0 := by positivity
    field_simp

/-- Two graphs on the same vertices, side by side. -/
def union (G : RGraph V L) (H : RGraph V M) : RGraph V (L ⊕ M) where
  rot
    | (v, .inl l) => ((G.rot (v, l)).1, .inl (G.rot (v, l)).2)
    | (v, .inr i) => ((H.rot (v, i)).1, .inr (H.rot (v, i)).2)
  rot_rot := by
    rintro ⟨v, l | i⟩
    · simp only [Prod.mk.eta, G.rot_rot]
    · simp only [Prod.mk.eta, H.rot_rot]

theorem avg_union [Fintype L] [Fintype M] (G : RGraph V L) (H : RGraph V M) (f : V → ℝ)
    (v : V) : (Fintype.card L + Fintype.card M) * (G.union H).avg f v =
      Fintype.card L * G.avg f v + Fintype.card M * H.avg f v := by
  have h := (G.union H).card_mul_avg f v
  rw [Fintype.card_sum, Nat.cast_add, Fintype.sum_sum_type] at h
  rw [h, card_mul_avg, card_mul_avg]
  rfl

/-- **The lazy graph**: a loop for each edge. -/
def lazy (G : RGraph V M) : RGraph V (Bool × M) where
  rot
    | (v, (false, i)) => (v, (false, i))
    | (v, (true, i)) => ((G.rot (v, i)).1, (true, (G.rot (v, i)).2))
  rot_rot := by
    rintro ⟨v, b, i⟩
    cases b
    · rfl
    · simp only [Prod.mk.eta, G.rot_rot]

theorem avg_lazy [Fintype M] [Nonempty M] (G : RGraph V M) (f : V → ℝ) (v : V) :
    G.lazy.avg f v = (f v + G.avg f v) / 2 := by
  have h := G.lazy.card_mul_avg f v
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.sum_prod_type, Fintype.sum_bool] at h
  have hM : (0 : ℝ) < Fintype.card M := Nat.cast_pos.mpr Fintype.card_pos
  have h' := G.card_mul_avg f v
  have e₁ : ∑ i, f (G.lazy.head (v, (true, i))) = ∑ i, f (G.head (v, i)) := rfl
  have e₂ : ∑ i, f (G.lazy.head (v, (false, i))) = Fintype.card M * f v := by
    simp [head, lazy]
  rw [e₁, e₂, ← h'] at h
  push_cast at h
  field_simp
  nlinarith

/-- A graph padded with new vertices that have only loops. -/
def pad (G : RGraph V L) (P : Pad V W) : RGraph W L where
  rot e := (P.inv e.1).elim e fun v => (P.emb (G.rot (v, e.2)).1, (G.rot (v, e.2)).2)
  rot_rot := by
    rintro ⟨w, l⟩
    rcases h : P.inv w with _ | v
    · simp [h]
    · simp only [Option.elim_some, P.inv_emb, Prod.mk.eta, G.rot_rot]
      rw [P.emb_of_inv w v h]

end RGraph

end Expander

namespace PCPP

open Expander

namespace RCGraph

variable {V W L M A R : Type*} {m : ℕ}

/-! ### Padding, adding void edges and loops -/

/-- The graph padded with new vertices that have only void loops. -/
def pad (G : RCGraph V L A R m) (P : Pad V W) : RCGraph W L A R m where
  toRGraph := G.toRGraph.pad P
  con e := (P.inv e.1).elim (fun _ _ => true) fun v => G.con (v, e.2)
  con_rot := by
    rintro ⟨w, l⟩ a b
    rcases h : P.inv w with _ | v
    · simp [RGraph.pad, h]
    · simp only [RGraph.pad, h, Option.elim_some, P.inv_emb, Prod.mk.eta, G.con_rot]
  slot j := P.emb (G.slot j)
  ext := G.ext

/-- The graph with the edges of `H` added, with void constraints. -/
def addVoid (G : RCGraph V L A R m) (H : RGraph V M) : RCGraph V (L ⊕ M) A R m where
  toRGraph := G.toRGraph.union H
  con
    | (v, .inl l) => G.con (v, l)
    | (_, .inr _) => fun _ _ => true
  con_rot := by
    rintro ⟨v, l | i⟩ a b
    · simp only [RGraph.union, Prod.mk.eta, G.con_rot]
    · rfl
  slot := G.slot
  ext := G.ext

/-- The lazy graph, with a void loop for each edge. -/
def lazy (G : RCGraph V M A R m) : RCGraph V (Bool × M) A R m where
  toRGraph := G.toRGraph.lazy
  con
    | (_, (false, _)) => fun _ _ => true
    | (v, (true, i)) => G.con (v, i)
  con_rot := by
    rintro ⟨v, b, i⟩ a b'
    cases b
    · rfl
    · simp only [RGraph.lazy, Prod.mk.eta, G.con_rot]
  slot := G.slot
  ext := G.ext

/-! ### Violations and copies -/

section Measures

theorem dist_pad [Fintype R] (G : RCGraph V L A R m) (P : Pad V W)
    (σ' : W → A) (w : Fin m → Bool) : (G.pad P).toC.dist σ' w = G.toC.dist (σ' ∘ P.emb) w := rfl

theorem dist_addVoid [Fintype R] (G : RCGraph V L A R m)
    (H : RGraph V M) (σ : V → A) (w : Fin m → Bool) :
    (G.addVoid H).toC.dist σ w = G.toC.dist σ w := rfl

theorem dist_lazy [Fintype R] (G : RCGraph V M A R m) (σ : V → A)
    (w : Fin m → Bool) : G.lazy.toC.dist σ w = G.toC.dist σ w := rfl

/-- The violated edges of the padded graph are those of the old graph. -/
theorem unsat_pad [Fintype V] [Fintype L] [Fintype W] (G : RCGraph V L A R m) (P : Pad V W)
    (σ' : W → A) : Fintype.card W * (G.pad P).toC.unsat σ' =
      Fintype.card V * G.toC.unsat (σ' ∘ P.emb) := by
  have hcount : #{e : W × L | !(G.pad P).toC.holds σ' e} =
      #{e : V × L | !G.toC.holds (σ' ∘ P.emb) e} := by
    symm
    refine card_bij (fun e _ => (P.emb e.1, e.2)) (fun e he => ?_) (fun e _ e' _ h => ?_)
      (fun e he => ?_)
    · simp only [mem_filter, mem_univ, true_and] at he ⊢
      simpa [CGraph.holds, RCGraph.toC, RGraph.head, pad, RGraph.pad, P.inv_emb] using he
    · simp only [Prod.mk.injEq] at h
      have := congrArg P.inv h.1
      simp only [P.inv_emb, Option.some.injEq] at this
      exact Prod.ext this h.2
    · simp only [mem_filter, mem_univ, true_and] at he
      rcases hv : P.inv e.1 with _ | v
      · simp [CGraph.holds, RCGraph.toC, RGraph.head, pad, RGraph.pad, hv] at he
      · refine ⟨(v, e.2), ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and]
          have he' := he
          simp only [CGraph.holds, RCGraph.toC, RGraph.head, pad, RGraph.pad, hv,
            Option.elim_some] at he'
          rw [← P.emb_of_inv e.1 v hv] at he'
          simpa [CGraph.holds, RCGraph.toC, RGraph.head] using he'
        · exact Prod.ext (P.emb_of_inv e.1 v hv) rfl
  have h₁ := prob_mul_card fun e : W × L => !(G.pad P).toC.holds σ' e
  have h₂ := prob_mul_card fun e : V × L => !G.toC.holds (σ' ∘ P.emb) e
  rw [hcount, ← h₂, Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul] at h₁
  unfold CGraph.unsat
  rcases Nat.eq_zero_or_pos (Fintype.card L) with hL | hL
  · have : IsEmpty L := Fintype.card_eq_zero_iff.mp hL
    simp [prob]
  · have : (0 : ℝ) < Fintype.card L := by exact_mod_cast hL
    nlinarith

/-- Void edges do not add violations. -/
theorem unsat_addVoid [Fintype V] [Fintype L] [Fintype M] (G : RCGraph V L A R m)
    (H : RGraph V M) (σ : V → A) :
    (Fintype.card L + Fintype.card M) * (G.addVoid H).toC.unsat σ =
      Fintype.card L * G.toC.unsat σ := by
  have h₁ := prob_mul_card fun e : V × (L ⊕ M) => !(G.addVoid H).toC.holds σ e
  have h₂ := prob_mul_card fun e : V × L => !G.toC.holds σ e
  have hcount : #{e : V × (L ⊕ M) | !(G.addVoid H).toC.holds σ e} =
      #{e : V × L | !G.toC.holds σ e} := by
    symm
    refine card_bij (fun e _ => (e.1, .inl e.2)) (fun e he => ?_) (fun e _ e' _ h => ?_)
      (fun e he => ?_)
    · simpa [CGraph.holds, RCGraph.toC, RGraph.head, addVoid, RGraph.union] using he
    · simp only [Prod.mk.injEq, Sum.inl.injEq] at h
      exact Prod.ext h.1 h.2
    · obtain ⟨v, l | i⟩ := e
      · exact ⟨(v, l), by simpa [CGraph.holds, RCGraph.toC, RGraph.head, addVoid,
          RGraph.union] using he, rfl⟩
      · simp [CGraph.holds, RCGraph.toC, addVoid] at he
  rw [hcount, ← h₂] at h₁
  simp only [Fintype.card_prod, Fintype.card_sum, Nat.cast_mul, Nat.cast_add] at h₁
  unfold CGraph.unsat
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hV | hV
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    simp [prob]
  · have : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
    nlinarith

/-- Void loops halve the fraction of violations. -/
theorem unsat_lazy [Fintype V] [Fintype M] (G : RCGraph V M A R m) (σ : V → A) :
    2 * G.lazy.toC.unsat σ = G.toC.unsat σ := by
  have h₁ := prob_mul_card fun e : V × (Bool × M) => !G.lazy.toC.holds σ e
  have h₂ := prob_mul_card fun e : V × M => !G.toC.holds σ e
  have hcount : #{e : V × (Bool × M) | !G.lazy.toC.holds σ e} =
      #{e : V × M | !G.toC.holds σ e} := by
    symm
    refine card_bij (fun e _ => (e.1, (true, e.2))) (fun e he => ?_) (fun e _ e' _ h => ?_)
      (fun e he => ?_)
    · simpa [CGraph.holds, RCGraph.toC, RGraph.head, lazy, RGraph.lazy] using he
    · simp only [Prod.mk.injEq, true_and] at h
      exact Prod.ext h.1 h.2
    · obtain ⟨v, b, i⟩ := e
      cases b
      · simp [CGraph.holds, RCGraph.toC, lazy] at he
      · exact ⟨(v, i), by simpa [CGraph.holds, RCGraph.toC, RGraph.head, lazy,
          RGraph.lazy] using he, rfl⟩
  rw [hcount, ← h₂] at h₁
  simp only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul] at h₁
  unfold CGraph.unsat
  rcases Nat.eq_zero_or_pos (Fintype.card V * Fintype.card M) with h0 | h0
  · rcases Nat.mul_eq_zero.mp h0 with h | h
    · have : IsEmpty V := Fintype.card_eq_zero_iff.mp h
      simp [prob]
    · have : IsEmpty M := Fintype.card_eq_zero_iff.mp h
      simp [prob]
  · have : (0 : ℝ) < Fintype.card V * Fintype.card M := by exact_mod_cast h0
    push_cast at h₁
    nlinarith

end Measures

/-! ### Expanderizing -/

/-- The vertices numbered `0, …, n - 1` among the `c²` vertices of the square. -/
def expPad {n : ℕ} (e : V ≃ Fin n) : Pad V (Margulis.Pt (Margulis.side n)) where
  emb v := (Margulis.code n).symm ⟨(e v).val, lt_of_lt_of_le (e v).isLt (Margulis.le_side_mul n)⟩
  inv z := if h : (Margulis.code n z).val < n then some (e.symm ⟨_, h⟩) else none
  inv_emb v := by simp
  emb_of_inv z v h := by
    by_cases h' : (Margulis.code n z).val < n
    · simp only [h', ↓reduceDIte, Option.some.injEq] at h
      subst h
      simp
    · simp [h'] at h

/-- **Expanderizing** (Dinur, Lemma 3.3): pad to a square, add the Margulis–Gabber–Galil graph
with void constraints, and add a void loop for each edge. -/
def expanderize {n : ℕ} (G : RCGraph V L A R m) (e : V ≃ Fin n) :
    RCGraph (Margulis.Pt (Margulis.side n)) (Bool × (L ⊕ Fin 8)) A R m :=
  ((G.pad (expPad e)).addVoid (Margulis.graph _)).lazy

/-- **The second eigenvalue of the expanderized graph.** -/
theorem spectralBound_expanderize [Fintype L] [Nonempty L] {n : ℕ} (G : RCGraph V L A R m)
    (e : V ≃ Fin n) :
    (G.expanderize e).toRGraph.SpectralBound (1 - 7 / (20 * ((Fintype.card L : ℝ) + 8))) := by
  set d : ℝ := (Fintype.card L : ℝ) with hd
  have hd0 : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  set G₁ := (G.toRGraph.pad (expPad e)).union (Margulis.graph (Margulis.side n)) with hG₁
  have hlazy : (G.expanderize e).toRGraph = G₁.lazy := rfl
  rw [hlazy]
  refine G₁.lazy.spectralBound_of_quadratic (by
    rw [sub_pos, div_lt_one (by positivity)]
    linarith) fun g hg => ?_
  set S := ∑ v, g v ^ 2 with hS
  have hS0 : 0 ≤ S := sum_nonneg fun v _ => sq_nonneg _
  set Qp := ∑ v, g v * (G.toRGraph.pad (expPad e)).avg g v
  set QM := ∑ v, g v * (Margulis.graph (Margulis.side n)).avg g v
  have hQp : |Qp| ≤ S := (G.toRGraph.pad (expPad e)).abs_sum_mul_avg_le g
  have hQM : |QM| ≤ 73 / 80 * S :=
    RGraph.SpectralBound.abs_sum_mul_avg_le (Margulis.graph (Margulis.side n)) (by norm_num)
      Margulis.spectralBound g hg
  have hsplit : 2 * (d + 8) * ∑ v, g v * G₁.lazy.avg g v = (d + 8) * S + d * Qp + 8 * QM := by
    have h₁ (v : _) : 2 * (d + 8) * (g v * G₁.lazy.avg g v) =
        (d + 8) * g v ^ 2 + d * (g v * (G.toRGraph.pad (expPad e)).avg g v) +
          8 * (g v * (Margulis.graph (Margulis.side n)).avg g v) := by
      have := (G.toRGraph.pad (expPad e)).avg_union (Margulis.graph (Margulis.side n)) g v
      simp only [Fintype.card_fin] at this
      rw [← hd, ← hG₁] at this
      push_cast at this
      rw [RGraph.avg_lazy, show 2 * (d + 8) * (g v * ((g v + G₁.avg g v) / 2)) =
        (d + 8) * g v ^ 2 + g v * ((d + 8) * G₁.avg g v) by ring, this]
      ring
    rw [mul_sum]
    simp only [h₁, sum_add_distrib, ← mul_sum]
    rfl
  rw [abs_le] at hQp hQM
  have hpos : 0 < 2 * (d + 8) := by positivity
  have hc : (1 - 7 / (20 * (d + 8))) * (2 * (d + 8)) = 2 * (d + 8) - 7 / 10 := by
    field_simp
    ring
  have hdQ₁ : d * Qp ≤ d * S := mul_le_mul_of_nonneg_left hQp.2 hd0.le
  have hdQ₂ : -(d * S) ≤ d * Qp := by nlinarith [mul_le_mul_of_nonneg_left hQp.1 hd0.le]
  set T := ∑ v, g v * G₁.lazy.avg g v
  rw [abs_le]
  constructor
  · rw [← mul_le_mul_iff_of_pos_right hpos]
    have : -((1 - 7 / (20 * (d + 8))) * S) * (2 * (d + 8)) = -(S * (2 * (d + 8) - 7 / 10)) := by
      rw [← hc]
      ring
    rw [this]
    nlinarith
  · rw [← mul_le_mul_iff_of_pos_right hpos]
    have : (1 - 7 / (20 * (d + 8))) * S * (2 * (d + 8)) = S * (2 * (d + 8) - 7 / 10) := by
      rw [← hc]
      ring
    rw [this]
    nlinarith

/-- **Expanderizing keeps soundness**, losing the factor `d / (8 (d + 8))`. -/
theorem expanderize_step [Fintype V] [Fintype L] [Fintype R] (G : RCGraph V L A R m)
    (e : V ≃ Fin (Fintype.card V)) (σ' : Margulis.Pt (Margulis.side (Fintype.card V)) → A) :
    Fintype.card L / (8 * (Fintype.card L + 8)) * min (G.toC.unsat (σ' ∘ (expPad e).emb)) 1 ≤
        (G.expanderize e).toC.unsat σ' ∧
      ∀ w, (G.expanderize e).toC.dist σ' w ≤ G.toC.dist (σ' ∘ (expPad e).emb) w +
        0 * (G.expanderize e).toC.unsat σ' := by
  refine ⟨?_, fun w => by rw [zero_mul, add_zero]; rfl⟩
  have h₁ := ((G.pad (expPad e)).addVoid (Margulis.graph _)).unsat_lazy σ'
  have h₂ := (G.pad (expPad e)).unsat_addVoid (Margulis.graph _) σ'
  have h₃ := G.unsat_pad (expPad e) σ'
  have hu := G.toC.unsat_nonneg (σ' ∘ (expPad e).emb)
  have hu' := (G.pad (expPad e)).toC.unsat_nonneg σ'
  simp only [Fintype.card_fin, Margulis.Pt, Fintype.card_prod, ZMod.card] at h₂ h₃
  refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans ?_
  change _ ≤ ((G.pad (expPad e)).addVoid (Margulis.graph _)).lazy.toC.unsat σ'
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn | hn
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
    have : G.toC.unsat (σ' ∘ (expPad e).emb) = 0 := by
      unfold CGraph.unsat prob
      simp
    rw [this, mul_zero]
    exact CGraph.unsat_nonneg _ _
  have hc4 : (Margulis.side (Fintype.card V) * Margulis.side (Fintype.card V) : ℝ) ≤
      4 * Fintype.card V := by
    exact_mod_cast Margulis.side_mul_le hn
  have hn' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  push_cast at h₂ h₃
  set d : ℝ := (Fintype.card L : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hP : G.toC.unsat (σ' ∘ (expPad e).emb) ≤ 4 * (G.pad (expPad e)).toC.unsat σ' := by
    have : (Fintype.card V : ℝ) * G.toC.unsat (σ' ∘ (expPad e).emb) ≤
        Fintype.card V * (4 * (G.pad (expPad e)).toC.unsat σ') := by
      nlinarith [mul_le_mul_of_nonneg_right hc4 hu']
    exact le_of_mul_le_mul_left this hn'
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hP hd]

end RCGraph

end PCPP

end TrulyConcurrentDebate
