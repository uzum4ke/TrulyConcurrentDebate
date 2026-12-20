module

public import TrulyConcurrentDebate.Folding
public import TrulyConcurrentDebate.ConstraintGraph

/-!
# Degree reduction

Dinur, Lemma 3.2: "Any constraint graph G = ⟨(V, E), Σ, C⟩ can be transformed into a
(d0 + 1)-regular constraint graph G' = ⟨(V', E'), Σ, C'⟩ such that |V'| = 2|E|" and
`UNSAT(G)/c ≤ UNSAT(G') ≤ UNSAT(G)`. "The idea is to split each vertex v into deg(v) new vertices
that are interconnected via a constant-degree expander, placing equality constraints on the new
edges."

The new vertices are the ends of the edges, `E × Bool`. The ends at a vertex `v` are numbered by
`Fin (deg v)` and joined by the folded Margulis–Gabber–Galil graph on `deg v` vertices, whose
32 ports carry equality constraints. The 33rd port of an end is the edge itself, with its old
constraint. An assignment of the new graph decodes to the plurality value on each cloud, as in
Dinur's proof.

For proximity, every copy of an input bit must sit at a leaf, a vertex at one end of one edge. Its
cloud is then the single end, so the copy keeps its value under decoding. Cloning puts the copies at
leaves.
-/

@[expose] public section

namespace TrulyConcurrentDebate.PCPP

open Finset Expander Margulis

/-- **Edge expansion bounds the violated edges between value classes.** If every value other than
`a₀` is taken on at most half the vertices, a fraction `c` of the vertices off `a₀` is matched by
directed edges between different values. -/
theorem _root_.TrulyConcurrentDebate.Expander.RGraph.classes_cut {W P B : Type*} [Fintype W]
    [DecidableEq W] [Fintype P] [DecidableEq B] [Finite B] (G : RGraph W P) {c : ℝ}
    (hexp : ∀ S : Finset W, 2 * #S ≤ Fintype.card W →
      c * #S ≤ #{e : W × P | e.1 ∈ S ∧ G.head e ∉ S})
    (τ : W → B) (a₀ : B) (hτ : ∀ a, a ≠ a₀ → 2 * #{x | τ x = a} ≤ Fintype.card W) :
    c * #{x | τ x ≠ a₀} ≤ #{e : W × P | τ e.1 ≠ τ (G.head e)} := by
  have := Fintype.ofFinite B
  have h₁ : #{x | τ x ≠ a₀} = ∑ a ∈ univ.erase a₀, #{x | τ x = a} := by
    rw [card_eq_sum_card_fiberwise (s := {x | τ x ≠ a₀}) (f := τ) (t := univ.erase a₀)
      fun x hx => mem_erase.mpr ⟨by simpa using hx, mem_univ _⟩]
    refine sum_congr rfl fun a ha => ?_
    rw [filter_filter]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨h ▸ (mem_erase.mp ha).1, h⟩
  have h₂ : #{e : W × P | τ e.1 ≠ a₀ ∧ τ e.1 ≠ τ (G.head e)} =
      ∑ a ∈ univ.erase a₀, #{e : W × P | e.1 ∈ ({x | τ x = a} : Finset W) ∧
        G.head e ∉ ({x | τ x = a} : Finset W)} := by
    rw [card_eq_sum_card_fiberwise (s := {e : W × P | τ e.1 ≠ a₀ ∧ τ e.1 ≠ τ (G.head e)})
      (f := fun e : W × P => τ e.1) (t := univ.erase a₀) fun e he =>
        mem_erase.mpr ⟨(by simpa using he : τ e.1 ≠ a₀ ∧ _).1, mem_univ _⟩]
    refine sum_congr rfl fun a ha => ?_
    rw [filter_filter]
    congr 1
    ext e
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨-, h⟩, rfl⟩
      exact ⟨rfl, fun h' => h h'.symm⟩
    · rintro ⟨rfl, h⟩
      exact ⟨⟨(mem_erase.mp ha).1, fun h' => h h'.symm⟩, rfl⟩
  have h₃ : #{e : W × P | τ e.1 ≠ a₀ ∧ τ e.1 ≠ τ (G.head e)} ≤
      #{e : W × P | τ e.1 ≠ τ (G.head e)} :=
    card_le_card fun e he => by
      simp only [mem_filter, mem_univ, true_and] at he ⊢
      exact he.2
  calc c * #{x | τ x ≠ a₀} = ∑ a ∈ univ.erase a₀, c * #{x | τ x = a} := by
        rw [h₁, Nat.cast_sum, mul_sum]
    _ ≤ ∑ a ∈ univ.erase a₀, (#{e : W × P | e.1 ∈ ({x | τ x = a} : Finset W) ∧
          G.head e ∉ ({x | τ x = a} : Finset W)} : ℝ) :=
        sum_le_sum fun a ha => hexp _ (hτ a (mem_erase.mp ha).1)
    _ ≤ #{e : W × P | τ e.1 ≠ τ (G.head e)} := by
        rw [← Nat.cast_sum, ← h₂]
        exact_mod_cast h₃

namespace CGraph

variable {V E A R : Type*} {m : ℕ} (G : CGraph V E A R m)

section Reduce

variable [Fintype E] [DecidableEq V]

/-- The degree of a vertex: the number of ends of edges at it. -/
def deg (v : V) : ℕ := #{h : E × Bool | G.endpt h = v}

theorem card_cloud (v : V) : Fintype.card {h : E × Bool // G.endpt h = v} = G.deg v := by
  rw [Fintype.card_subtype]
  rfl

/-- A numbering of the ends at each vertex. -/
abbrev Numbering := ∀ v, Fin (G.deg v) ≃ {h : E × Bool // G.endpt h = v}

/-- A numbering of the ends at each vertex. -/
noncomputable def someNumbering : G.Numbering := fun v =>
  (Fintype.equivFinOfCardEq (G.card_cloud v)).symm

/-- The ports of an end into its cloud. -/
abbrev Port := Fin 4 × Fin 8

variable {G} (ι : G.Numbering)

/-- The rotation map of the cloud of `v`: the folded expander on `deg v` vertices. -/
def cloudRot (v : V) (y : {h : E × Bool // G.endpt h = v}) (p : Port) :
    {h : E × Bool // G.endpt h = v} × Port :=
  ((ι v) (foldRot (G.deg v) ((ι v).symm y, p)).1, (foldRot (G.deg v) ((ι v).symm y, p)).2)

theorem cloudRot_cloudRot (v : V) (y : {h : E × Bool // G.endpt h = v}) (p : Port) :
    cloudRot ι v (cloudRot ι v y p).1 (cloudRot ι v y p).2 = (y, p) := by
  simp only [cloudRot, Equiv.symm_apply_apply, Prod.mk.eta, foldRot_foldRot,
    Equiv.apply_symm_apply]

theorem cloudRot_val (v : V) (y : {h : E × Bool // G.endpt h = v}) (p : Port) :
    ((cloudRot ι (G.endpt y.val) ⟨y.val, rfl⟩ p).1.val,
        (cloudRot ι (G.endpt y.val) ⟨y.val, rfl⟩ p).2) =
      ((cloudRot ι v y p).1.val, (cloudRot ι v y p).2) := by
  obtain ⟨h, rfl⟩ := y
  rfl

/-- **The rotation map of the reduced graph.** Port `none` of an end is its edge; port `some p`
is port `p` of its cloud. -/
def drRot : (E × Bool) × Option Port → (E × Bool) × Option Port
  | (h, none) => ((h.1, !h.2), none)
  | (h, some p) =>
    ((cloudRot ι (G.endpt h) ⟨h, rfl⟩ p).1.val, some (cloudRot ι (G.endpt h) ⟨h, rfl⟩ p).2)

theorem drRot_drRot (d : (E × Bool) × Option Port) : drRot ι (drRot ι d) = d := by
  obtain ⟨h, _ | p⟩ := d
  · simp [drRot]
  · simp only [drRot]
    have := cloudRot_val ι (G.endpt h) (cloudRot ι (G.endpt h) ⟨h, rfl⟩ p).1
      (cloudRot ι (G.endpt h) ⟨h, rfl⟩ p).2
    simp only [Prod.mk.injEq] at this
    rw [this.1, this.2, cloudRot_cloudRot]

variable (G) in
/-- The constraints of the reduced graph: the old constraint on the edge of an end, read from that
end, and equality in the clouds. -/
def drCon [DecidableEq A] : (E × Bool) × Option Port → A → A → Bool
  | (h, none), a, b => bif h.2 then G.con h.1 b a else G.con h.1 a b
  | (_, some _), a, b => a == b

/-- **Degree reduction** (Dinur, Lemma 3.2), with the copies moved to the ends `s j` at their
vertices. -/
def reduce [DecidableEq A] (s : Fin m × R → E × Bool) : RCGraph (E × Bool) (Option Port) A R m where
  rot := drRot ι
  rot_rot := drRot_drRot ι
  con := G.drCon
  con_rot := by
    rintro ⟨⟨e, c⟩, _ | p⟩ a b
    · cases c <;> simp [drRot, drCon]
    · simp [drRot, drCon, eq_comm]
  slot := s
  ext := G.ext

variable [DecidableEq A] (s : Fin m × R → E × Bool)

theorem holds_reduce_none (σ' : E × Bool → A) (e : E) :
    (G.reduce ι s).toC.holds σ' ((e, false), none) = G.con e (σ' (e, false)) (σ' (e, true)) :=
  rfl

theorem holds_reduce_some (σ' : E × Bool → A) (v : V) (x : Fin (G.deg v)) (p : Port) :
    (G.reduce ι s).toC.holds σ' (((ι v) x).val, some p) =
      (σ' ((ι v) x).val == σ' ((ι v) (foldRot (G.deg v) (x, p)).1).val) := by
  have := cloudRot_val ι v ((ι v) x) p
  simp only [Prod.mk.injEq] at this
  simp only [CGraph.holds, RCGraph.toC, RGraph.head, reduce, drRot, drCon, this.1]
  simp [cloudRot]

/-! ### Decoding by plurality -/

variable (G) in
/-- The plurality value of an assignment of the ends on the cloud of `v`. -/
noncomputable def plurality [Fintype A] [Nonempty A] (σ' : E × Bool → A) (v : V) : A :=
  (univ.exists_max_image (fun a => #{h : E × Bool | G.endpt h = v ∧ σ' h = a})
    univ_nonempty).choose

theorem plurality_spec [Fintype A] [Nonempty A] (σ' : E × Bool → A) (v : V) (a : A) :
    #{h : E × Bool | G.endpt h = v ∧ σ' h = a} ≤
      #{h : E × Bool | G.endpt h = v ∧ σ' h = G.plurality σ' v} :=
  (univ.exists_max_image (fun a => #{h : E × Bool | G.endpt h = v ∧ σ' h = a})
    univ_nonempty).choose_spec.2 a (mem_univ a)

/-- On a leaf the plurality value is the value of its one end. -/
theorem plurality_leaf [Fintype A] [Nonempty A] (σ' : E × Bool → A) {h : E × Bool}
    (hleaf : G.deg (G.endpt h) = 1) : G.plurality σ' (G.endpt h) = σ' h := by
  have hle := plurality_spec (G := G) σ' (G.endpt h) (σ' h)
  have h₁ : 1 ≤ #{h' : E × Bool | G.endpt h' = G.endpt h ∧ σ' h' = σ' h} :=
    card_pos.mpr ⟨h, by simp⟩
  obtain ⟨h', hh'⟩ := card_pos.mp (h₁.trans_lt' (by omega) |>.trans_le hle)
  simp only [mem_filter, mem_univ, true_and] at hh'
  have hsub : ({h' | G.endpt h' = G.endpt h} : Finset (E × Bool)).card = 1 := hleaf
  obtain ⟨x, hx⟩ := card_eq_one.mp hsub
  have e₁ : h ∈ ({h' | G.endpt h' = G.endpt h} : Finset (E × Bool)) := by simp
  have e₂ : h' ∈ ({h' | G.endpt h' = G.endpt h} : Finset (E × Bool)) := by simp [hh'.1]
  rw [hx, mem_singleton] at e₁ e₂
  rw [← hh'.2, e₂, e₁]

/-- A value off the plurality is taken on at most half of a cloud. -/
theorem two_mul_card_le [Fintype A] [Nonempty A] (σ' : E × Bool → A) (v : V) {a : A}
    (ha : a ≠ G.plurality σ' v) :
    2 * #{x : Fin (G.deg v) | σ' ((ι v) x).val = a} ≤ G.deg v := by
  have hcount (b : A) : #{x : Fin (G.deg v) | σ' ((ι v) x).val = b} =
      #{h : E × Bool | G.endpt h = v ∧ σ' h = b} := by
    refine card_bij (fun x _ => ((ι v) x).val) (fun x hx => ?_) (fun x _ y _ hxy => ?_)
      (fun h hh => ?_)
    · simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact ⟨((ι v) x).property, hx⟩
    · exact (ι v).injective (Subtype.ext hxy)
    · simp only [mem_filter, mem_univ, true_and] at hh ⊢
      refine ⟨(ι v).symm ⟨h, hh.1⟩, hh.2 ▸ by simp, by simp⟩
  have hdisj : #{x : Fin (G.deg v) | σ' ((ι v) x).val = a} +
      #{x : Fin (G.deg v) | σ' ((ι v) x).val = G.plurality σ' v} ≤ G.deg v := by
    rw [← card_union_of_disjoint]
    · exact (card_le_univ _).trans (by simp)
    · rw [disjoint_filter]
      intro x _ h₁ h₂
      exact ha (h₁.symm.trans h₂)
  have := plurality_spec (G := G) σ' v a
  rw [← hcount, ← hcount] at this
  omega

/-! ### Soundness -/

/-- Each cloud has at least `7/80` of its ends off the plurality in violated directed edges. -/
theorem cloud_cut [Fintype A] [Nonempty A] (σ' : E × Bool → A) (v : V) :
    (7 / 80 : ℝ) * #{h : E × Bool | G.endpt h = v ∧ σ' h ≠ G.plurality σ' v} ≤
      #{d : (E × Bool) × Port | G.endpt d.1 = v ∧
        (G.reduce ι s).toC.holds σ' (d.1, some d.2) = false} := by
  set τ : Fin (G.deg v) → A := fun x => σ' ((ι v) x).val
  have hcut := (foldGraph (G.deg v)).classes_cut (fun S hS => fold_cut S (by simpa using hS)) τ
    (G.plurality σ' v) fun a ha => by simpa using two_mul_card_le ι σ' v ha
  have h₁ : #{x : Fin (G.deg v) | τ x ≠ G.plurality σ' v} =
      #{h : E × Bool | G.endpt h = v ∧ σ' h ≠ G.plurality σ' v} := by
    refine card_bij (fun x _ => ((ι v) x).val) (fun x hx => ?_) (fun x _ y _ hxy => ?_)
      (fun h hh => ?_)
    · simp only [mem_filter, mem_univ, true_and, τ] at hx ⊢
      exact ⟨((ι v) x).property, hx⟩
    · exact (ι v).injective (Subtype.ext hxy)
    · simp only [mem_filter, mem_univ, true_and] at hh ⊢
      exact ⟨(ι v).symm ⟨h, hh.1⟩, by simpa [τ] using hh.2, by simp⟩
  have h₂ : #{e : Fin (G.deg v) × Port | τ e.1 ≠ τ ((foldGraph (G.deg v)).head e)} =
      #{d : (E × Bool) × Port | G.endpt d.1 = v ∧
        (G.reduce ι s).toC.holds σ' (d.1, some d.2) = false} := by
    refine card_bij (fun e _ => (((ι v) e.1).val, e.2)) (fun e he => ?_) (fun e _ e' _ hee => ?_)
      (fun d hd => ?_)
    · simp only [mem_filter, mem_univ, true_and] at he ⊢
      refine ⟨((ι v) e.1).property, ?_⟩
      rw [holds_reduce_some]
      simpa [τ, RGraph.head, foldGraph] using he
    · simp only [Prod.mk.injEq] at hee
      exact Prod.ext ((ι v).injective (Subtype.ext hee.1)) hee.2
    · simp only [mem_filter, mem_univ, true_and] at hd ⊢
      refine ⟨((ι v).symm ⟨d.1, hd.1⟩, d.2), ?_, by simp⟩
      have := hd.2
      have hd₁ : d.1 = ((ι v) ((ι v).symm ⟨d.1, hd.1⟩)).val := by simp
      rw [hd₁, holds_reduce_some] at this
      simpa [τ, RGraph.head, foldGraph] using this
  rw [← h₁, ← h₂]
  exact hcut

theorem card_cloudViol [Finite V] [Fintype A] [Nonempty A] (σ' : E × Bool → A) :
    (7 / 80 : ℝ) * #{h : E × Bool | σ' h ≠ G.plurality σ' (G.endpt h)} ≤
      #{d : (E × Bool) × Port | (G.reduce ι s).toC.holds σ' (d.1, some d.2) = false} := by
  have := Fintype.ofFinite V
  rw [card_eq_sum_card_fiberwise (s := {h : E × Bool | σ' h ≠ G.plurality σ' (G.endpt h)})
      (f := G.endpt) (t := univ) fun _ _ => mem_univ _,
    card_eq_sum_card_fiberwise
      (s := {d : (E × Bool) × Port | (G.reduce ι s).toC.holds σ' (d.1, some d.2) = false})
      (f := fun d : (E × Bool) × Port => G.endpt d.1) (t := univ) fun _ _ => mem_univ _]
  push_cast
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  have h₁ : #(filter (fun h => G.endpt h = v)
      (filter (fun h : E × Bool => σ' h ≠ G.plurality σ' (G.endpt h)) univ)) =
      #{h : E × Bool | G.endpt h = v ∧ σ' h ≠ G.plurality σ' v} := by
    rw [filter_filter]
    congr 1
    refine filter_congr fun h _ => ?_
    constructor
    · rintro ⟨h₁, rfl⟩
      exact ⟨rfl, h₁⟩
    · rintro ⟨rfl, h₁⟩
      exact ⟨h₁, rfl⟩
  have h₂ : #(filter (fun d : (E × Bool) × Port => G.endpt d.1 = v)
      (filter (fun d : (E × Bool) × Port =>
        (G.reduce ι s).toC.holds σ' (d.1, some d.2) = false) univ)) =
      #{d : (E × Bool) × Port | G.endpt d.1 = v ∧
        (G.reduce ι s).toC.holds σ' (d.1, some d.2) = false} := by
    rw [filter_filter]
    congr 1
    exact filter_congr fun d _ => and_comm
  rw [h₁, h₂]
  exact cloud_cut ι s σ' v

/-- The edges violated by the plurality decoding: at an end off the plurality, or violated in the
new graph from their first end. -/
theorem card_viol_le [Fintype A] [Nonempty A] (σ' : E × Bool → A) :
    #{e : E | G.holds (G.plurality σ') e = false} ≤
      #{e : E | (G.reduce ι s).toC.holds σ' ((e, false), none) = false} +
        #{h : E × Bool | σ' h ≠ G.plurality σ' (G.endpt h)} := by
  classical
  refine (card_le_card ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    (card_image_le (s := ({h : E × Bool | σ' h ≠ G.plurality σ' (G.endpt h)} : Finset _))
      (f := Prod.fst)) _))
  intro e he
  simp only [mem_filter, mem_univ, true_and, mem_union, mem_image] at he ⊢
  by_contra hc
  push Not at hc
  have h₀ : σ' (e, false) = G.plurality σ' (G.src e) := by
    by_contra h
    exact hc.2 (e, false) h rfl
  have h₁ : σ' (e, true) = G.plurality σ' (G.tgt e) := by
    by_contra h
    exact hc.2 (e, true) h rfl
  rw [holds_reduce_none, h₀, h₁] at hc
  exact absurd he (by simpa [holds] using hc.1)

/-- The violated edges from first ends and the violated cloud edges are distinct. -/
theorem card_ext_add_cloud_le (σ' : E × Bool → A) :
    #{e : E | (G.reduce ι s).toC.holds σ' ((e, false), none) = false} +
      #{d : (E × Bool) × Port | (G.reduce ι s).toC.holds σ' (d.1, some d.2) = false} ≤
      #{d : (E × Bool) × Option Port | (G.reduce ι s).toC.holds σ' d = false} := by
  classical
  rw [← card_image_of_injective _ (f := fun e : E => ((e, false), (none : Option Port)))
      fun e e' h => by simpa using h,
    ← card_image_of_injective _ (f := fun d : (E × Bool) × Port => (d.1, some d.2))
      fun d d' h => by simpa [Prod.ext_iff] using h,
    ← card_union_of_disjoint]
  · refine card_le_card fun d hd => ?_
    simp only [mem_union, mem_image, mem_filter, mem_univ, true_and] at hd ⊢
    rcases hd with ⟨e, he, rfl⟩ | ⟨d, hd, rfl⟩
    · exact he
    · exact hd
  · rw [disjoint_left]
    rintro d hd₁ hd₂
    simp only [mem_image, mem_filter, mem_univ, true_and] at hd₁ hd₂
    obtain ⟨e, -, rfl⟩ := hd₁
    obtain ⟨d', -, hd'⟩ := hd₂
    simp at hd'

theorem card_reduce_edges :
    Fintype.card ((E × Bool) × Option Port) = 66 * Fintype.card E := by
  simp [Fintype.card_prod, Fintype.card_option]
  ring

/-- **Soundness of degree reduction** (Dinur, Lemma 3.2): the reduced graph violates at least
`7/5280` of the violations of the plurality decoding, and on leaves the copies do not move. -/
theorem reduce_step [Finite V] [Fintype A] [Nonempty A] [Fintype R] (σ' : E × Bool → A)
    (hs : ∀ j, G.endpt (s j) = G.slot j) (hleaf : ∀ j, G.deg (G.slot j) = 1) :
    7 / 5280 * min (G.unsat (G.plurality σ')) 1 ≤ (G.reduce ι s).toC.unsat σ' ∧
      ∀ w, (G.reduce ι s).toC.dist σ' w ≤ G.dist (G.plurality σ') w +
        0 * (G.reduce ι s).toC.unsat σ' := by
  have := Fintype.ofFinite V
  refine ⟨?_, fun w => ?_⟩
  · rcases Nat.eq_zero_or_pos (Fintype.card E) with hE | hE
    · have : IsEmpty E := Fintype.card_eq_zero_iff.mp hE
      have : G.unsat (G.plurality σ') = 0 := by
        unfold unsat prob
        simp
      rw [this, min_eq_left zero_le_one, mul_zero]
      exact CGraph.unsat_nonneg _ _
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans ?_
    set F := #{e : E | G.holds (G.plurality σ') e = false}
    set B := #{h : E × Bool | σ' h ≠ G.plurality σ' (G.endpt h)}
    set X := #{e : E | (G.reduce ι s).toC.holds σ' ((e, false), none) = false}
    set C := #{d : (E × Bool) × Port | (G.reduce ι s).toC.holds σ' (d.1, some d.2) = false}
    have hF : F ≤ X + B := card_viol_le ι s σ'
    have hC : (7 / 80 : ℝ) * B ≤ C := card_cloudViol ι s σ'
    -- the violated directed edges of the new graph include both kinds
    have hV : X + C ≤ #{d : (E × Bool) × Option Port | !(G.reduce ι s).toC.holds σ' d} := by
      simpa using card_ext_add_cloud_le ι s σ'
    unfold unsat prob
    rw [card_reduce_edges]
    have hE' : (0 : ℝ) < Fintype.card E := by exact_mod_cast hE
    have hF' : (F : ℝ) ≤ X + B := by exact_mod_cast hF
    have hV' : (X : ℝ) + C ≤ #{d : (E × Bool) × Option Port | !(G.reduce ι s).toC.holds σ' d} := by
      exact_mod_cast hV
    have hgoal : (7 / 80 : ℝ) * F ≤
        #{d : (E × Bool) × Option Port | !(G.reduce ι s).toC.holds σ' d} := by
      have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg _
      have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg _
      rcases le_total (B : ℝ) F with h | h <;> nlinarith
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hgoal ⊢
    push_cast
    rw [← mul_div_assoc, div_le_div_iff₀ hE' (by positivity)]
    nlinarith
  · rw [zero_mul, add_zero]
    refine le_of_eq (prob_congr fun j => ?_)
    change (G.ext j (σ' (s j)) != w j.1) = (G.ext j (G.plurality σ' (G.slot j)) != w j.1)
    rw [← hs j, plurality_leaf (G := G) σ' (by rw [hs j]; exact hleaf j)]

/-- **Degree reduction keeps soundness** on graphs whose copies sit at leaves. -/
theorem Sound.reduce [Finite V] [Finite A] [Nonempty A] [Fintype R]
    {S : (Fin m → Bool) → Prop} {ε α e : ℝ} (h : G.Sound S ε α) (hε : 0 ≤ ε) (he : ε ≤ e)
    (hα : α ≤ 1) (hs : ∀ j, G.endpt (s j) = G.slot j) (hleaf : ∀ j, G.deg (G.slot j) = 1) :
    (G.reduce ι s).toC.Sound S (7 / 5280 * ε / (1 + 7 / 5280 * e * 0)) (7 / 5280 * α) := by
  have := Fintype.ofFinite A
  exact h.of_step hε he (by norm_num) le_rfl hα fun σ' =>
    ⟨G.plurality σ', reduce_step ι s σ' hs hleaf⟩

/-- **Degree reduction keeps completeness.** -/
theorem Complete.reduce [Fintype R] {S : (Fin m → Bool) → Prop} (h : G.Complete S)
    (hs : ∀ j, G.endpt (s j) = G.slot j) : (G.reduce ι s).toC.Complete S := by
  refine h.of_step fun σ w h₁ h₂ => ⟨fun h => σ (G.endpt h), ?_, ?_⟩
  · rw [unsat_eq_zero_iff] at h₁ ⊢
    rintro ⟨⟨e, b⟩, _ | p⟩
    · cases b
      · exact h₁ e
      · change G.con e (σ (G.src e)) (σ (G.tgt e)) = true
        exact h₁ e
    · change (σ (G.endpt (e, b)) ==
        σ (G.endpt (cloudRot ι (G.endpt (e, b)) ⟨(e, b), rfl⟩ p).1.val)) = true
      rw [(cloudRot ι (G.endpt (e, b)) ⟨(e, b), rfl⟩ p).1.property]
      exact beq_self_eq_true _
  · rw [dist_eq_zero_iff] at h₂ ⊢
    intro j
    change G.ext j (σ (G.endpt (s j))) = w j.1
    rw [hs j]
    exact h₂ j

end Reduce

end CGraph

end TrulyConcurrentDebate.PCPP
