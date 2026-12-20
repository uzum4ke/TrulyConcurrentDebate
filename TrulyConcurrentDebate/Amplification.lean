module

public import TrulyConcurrentDebate.Round

/-!
# Gap amplification

Dinur, *The PCP theorem by gap amplification*, proof of Corollary 4.2: "The basic idea is to
repeatedly apply the main theorem until after log n iterations the gap is a constant fraction."
"Observe that the size of Gi for i ≤ k = O(log n) is bounded by C^i · size(G0) = poly(n)."

The graphs of the iteration have numbered vertices, edges and copies (`NGraph`), so that a round
is a function `NGraph.next` from such graphs to such graphs. `NGraph.Good` records what a round
needs: the copies read the first of the six bits, and there are at least as many edges as copies,
and at least one copy of each input bit. `sound_iterate` is the soundness of the iteration: the
fraction `ε` doubles in each round until it reaches `ampε`, while the cap stays at `roundβ`. The
sizes grow by at most the factor `roundF + 1` in each round.
-/

@[expose] public section

namespace TrulyConcurrentDebate.PCPP

open Finset Expander LongCode

/- The vertex types of the composed graphs need large instances. -/
set_option synthInstance.maxSize 4096

/-- **A constraint graph over six bits** whose vertices, edges and copies are numbered. -/
structure NGraph (m : ℕ) where
  /-- The number of vertices. -/
  nV : ℕ
  /-- The number of edges. -/
  nE : ℕ
  /-- The number of copies of each input bit. -/
  nR : ℕ
  /-- The graph. -/
  graph : CGraph (Fin nV) (Fin nE) Bits (Fin nR) m

/-- A one-hot code of the elements of a finite type. -/
noncomputable def oneHot {X : Type*} [Fintype X] (x : X) : Fin (Fintype.card X) → ZMod 2 :=
  Pi.single (Fintype.equivFin X x) 1

theorem oneHot_injective {X : Type*} [Fintype X] : Function.Injective (oneHot (X := X)) := by
  intro x y h
  have := congrFun h (Fintype.equivFin X x)
  simp only [oneHot, Pi.single_eq_same] at this
  by_contra hxy
  rw [Pi.single_eq_of_ne fun h' => hxy ((Fintype.equivFin X).injective h')] at this
  exact one_ne_zero this

namespace CGraph

variable {V E A R V' E' R' V₁ E₁ A₁ R₁ : Type*} {m : ℕ} [Fintype E] [Fintype R] [Fintype E₁]
  [Fintype R₁] [Fintype E'] [Fintype R']

/-- Renaming the vertices, edges and copies of the new graph keeps a step. -/
theorem Step.relabel {G : CGraph V E A R m} {G₁ : CGraph V₁ E₁ A R₁ m} {c β b : ℝ}
    (h : Step G G₁ c β b) (eV : V₁ ≃ V') (eE : E₁ ≃ E') (eR : R₁ ≃ R') :
    Step G (G₁.relabel eV eE eR) c β b := by
  intro σ'
  obtain ⟨σ, h₁, h₂⟩ := h (σ' ∘ eV)
  refine ⟨σ, ?_, fun w => ?_⟩
  · rw [unsat_relabel]
    exact h₁
  · rw [dist_relabel, unsat_relabel]
    exact h₂ w

section Rank

variable {V E A R : Type*} {m : ℕ} (G : CGraph V E A R m) [Fintype E] [DecidableEq V] {N : ℕ}
  (eW : E × Bool ≃ Fin N)

/-- The place of an end among the ends at its vertex, in the order given by `eW`. -/
def rank (h : E × Bool) : ℕ := #{h' : E × Bool | G.endpt h' = G.endpt h ∧ eW h' < eW h}

theorem rank_lt (h : E × Bool) : G.rank eW h < G.deg (G.endpt h) := by
  unfold rank deg
  refine card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact hx.1
  · have : h ∈ (univ.filter fun h' => G.endpt h' = G.endpt h ∧ eW h' < eW h) := hsub (by simp)
    simp at this

theorem rank_lt_rank {h h' : E × Bool} (he : G.endpt h = G.endpt h') (hlt : eW h < eW h') :
    G.rank eW h < G.rank eW h' := by
  unfold rank
  refine card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact ⟨hx.1.trans he, hx.2.trans hlt⟩
  · have : h ∈ (univ.filter fun x => G.endpt x = G.endpt h ∧ eW x < eW h) :=
      hsub (by simp [he, hlt])
    simp at this

theorem rank_inj {h h' : E × Bool} (he : G.endpt h = G.endpt h')
    (hr : G.rank eW h = G.rank eW h') : h = h' := by
  rcases lt_trichotomy (eW h) (eW h') with hlt | heq | hgt
  · exact absurd hr (G.rank_lt_rank eW he hlt).ne
  · exact eW.injective heq
  · exact absurd hr (G.rank_lt_rank eW he.symm hgt).ne'

/-- The map from the ends at a vertex to their places. -/
def rankMap (v : V) (y : {h : E × Bool // G.endpt h = v}) : Fin (G.deg v) :=
  ⟨G.rank eW y.val, by
    have := G.rank_lt eW y.val
    rwa [y.property] at this⟩

theorem rankMap_bijective (v : V) : Function.Bijective (G.rankMap eW v) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun y y' h => Subtype.ext (G.rank_inj eW (y.property.trans y'.property.symm)
    (Fin.mk.inj_iff.mp h)), ?_⟩
  rw [card_cloud, Fintype.card_fin]

/-- **The numbering of the ends at each vertex** in the order of `eW`. -/
noncomputable def rankNumbering : G.Numbering := fun v =>
  (Equiv.ofBijective _ (G.rankMap_bijective eW v)).symm

theorem rankNumbering_symm (v : V) (y : {h : E × Bool // G.endpt h = v}) :
    ((G.rankNumbering eW v).symm y).val = G.rank eW y.val := rfl

theorem rank_rankNumbering (v : V) (k : Fin (G.deg v)) :
    G.rank eW (G.rankNumbering eW v k).val = k := by
  have := Equiv.ofBijective_apply_symm_apply _ (G.rankMap_bijective eW v) k
  exact congrArg Fin.val this

end Rank

end CGraph

/-! ### The constants of the sizes -/

/-- `Fintype.card` is `Nat.card`, for any instance. -/
theorem fcard_eq {X : Type*} (i : Fintype X) : @Fintype.card X i = Nat.card X :=
  (@Nat.card_eq_fintype_card X i).symm

/-- A number that the kernel does not evaluate: the chosen witness of `∃ k, k = n`. The sizes
of the graphs of a round are astronomically large numbers, and they are kept behind `hide` so that
no definitional unfolding ever tries to compute them. -/
noncomputable def hide (n : ℕ) : ℕ := Classical.choose (⟨n, rfl⟩ : ∃ k, k = n)

theorem hide_eq (n : ℕ) : hide n = n := (Classical.choose_spec (⟨n, rfl⟩ : ∃ k, k = n))

/-- The length of the codes of the values of the powered graphs. -/
noncomputable def roundb : ℕ :=
  hide (Fintype.card (Short (Option CGraph.Port ⊕ Fin 8) (gapT + gapΔ) → Bits))

theorem roundb_eq :
    roundb = Fintype.card (Short (Option CGraph.Port ⊕ Fin 8) (gapT + gapΔ) → Bits) :=
  hide_eq _

/-- The number of edges at each vertex of the powered graphs. -/
noncomputable def roundD : ℕ :=
  hide (Nat.card (Bool × (Fin (2 * gapT + 1) → Bool × (Option CGraph.Port ⊕ Fin 8))))

theorem roundD_eq :
    roundD = Nat.card (Bool × (Fin (2 * gapT + 1) → Bool × (Option CGraph.Port ⊕ Fin 8))) :=
  hide_eq _

/-- The number of tests of the tester. -/
noncomputable def roundT : ℕ := hide (Nat.card (Test (tlen roundb)))

theorem roundT_eq' : roundT = Nat.card (Test (tlen roundb)) := hide_eq _

/-- The number of entries of a table of the tester. -/
noncomputable def roundFn : ℕ := hide (Nat.card (Fn (tlen roundb)))

theorem roundFn_eq : roundFn = Nat.card (Fn (tlen roundb)) := hide_eq _

/-- The factor by which the sizes grow in a round. -/
noncomputable def roundF : ℕ := hide (144 * roundD * (roundT + roundFn) + 24 * blen roundb)

theorem roundF_eq : roundF = 144 * roundD * (roundT + roundFn) + 24 * blen roundb := hide_eq _

/-! ### Explicit numberings -/

/-- The edges of the cloned graph, numbered: the old edges, then the clones. -/
def cloneEdgeEquiv (nE m nR K : ℕ) :
    Fin nE ⊕ Fin m × Fin nR × Fin K ≃ Fin (nE + m * (nR * K)) :=
  (Equiv.sumCongr (Equiv.refl _)
    ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)).trans finSumFinEquiv

/-- The ends of the edges of the cloned graph, numbered. -/
def endEquiv (nE m nR K : ℕ) :
    (Fin nE ⊕ Fin m × Fin nR × Fin K) × Bool ≃ Fin ((nE + m * (nR * K)) * 2) :=
  (Equiv.prodCongr (cloneEdgeEquiv nE m nR K) finTwoEquiv.symm).trans finProdFinEquiv

/-- The code of the values of the powered graphs: the one-hot code, on `roundb` coordinates. -/
noncomputable def roundCode (a : Short (Option CGraph.Port ⊕ Fin 8) (gapT + gapΔ) → Bits) :
    Fin roundb → ZMod 2 := fun i => oneHot a (Fin.cast roundb_eq i)

theorem cast_comp_injective {X : Type*} {n k : ℕ} (h : k = n) (f : X → Fin n → ZMod 2)
    (hf : Function.Injective f) : Function.Injective fun a (i : Fin k) => f a (Fin.cast h i) := by
  subst h
  exact hf

theorem roundCode_injective : Function.Injective roundCode :=
  cast_comp_injective roundb_eq oneHot oneHot_injective

/-- The labels of the edges of the powered graphs at a vertex. -/
abbrev Steps := Bool × (Fin (2 * gapT + 1) → Bool × (Option CGraph.Port ⊕ Fin 8))

/-- A numbering of the labels of the powered graphs. -/
noncomputable def stepsEquiv : Steps ≃ Fin roundD :=
  (Fintype.equivFin _).trans (finCongr (by rw [roundD_eq, Nat.card_eq_fintype_card]))

/-- A numbering of the entries of a table of the tester. -/
noncomputable def fnEquiv : Fn (tlen roundb) ≃ Fin roundFn :=
  (Fintype.equivFin _).trans (finCongr (by rw [roundFn_eq, Nat.card_eq_fintype_card]))

/-- A numbering of the tests of the tester. -/
noncomputable def testEquiv : Test (tlen roundb) ≃ Fin roundT :=
  (Fintype.equivFin _).trans (finCongr (by rw [roundT_eq', Nat.card_eq_fintype_card]))

/-- The edges of the powered graph, numbered. -/
noncomputable def powEdgeEquiv (n : ℕ) : Margulis.Pt (Margulis.side n) × Steps ≃
    Fin (Margulis.side n * Margulis.side n * roundD) :=
  (Equiv.prodCongr (Margulis.code n) stepsEquiv).trans finProdFinEquiv

/-- The vertices of the composed graph, numbered: the bits of the blocks, the entries of the
tables and the tests. -/
noncomputable def vertEquiv (n : ℕ) :
    CGraph.CVert (Margulis.Pt (Margulis.side n)) (Margulis.Pt (Margulis.side n) × Steps) roundb ≃
      Fin (Margulis.side n * Margulis.side n * blen roundb +
        (Margulis.side n * Margulis.side n * roundD * roundFn +
          Margulis.side n * Margulis.side n * roundD * roundT)) :=
  (Equiv.sumCongr ((Equiv.prodCongr (Margulis.code n) (Equiv.refl _)).trans finProdFinEquiv)
    ((Equiv.sumCongr ((Equiv.prodCongr (powEdgeEquiv n) fnEquiv).trans finProdFinEquiv)
      ((Equiv.prodCongr (powEdgeEquiv n) testEquiv).trans finProdFinEquiv)).trans
        finSumFinEquiv)).trans finSumFinEquiv

/-- The edges of the composed graph, numbered. -/
noncomputable def edgeEquiv (n : ℕ) :
    ((Margulis.Pt (Margulis.side n) × Steps) × Test (tlen roundb)) × Fin 6 ≃
      Fin (Margulis.side n * Margulis.side n * roundD * roundT * 6) :=
  (Equiv.prodCongr ((Equiv.prodCongr (powEdgeEquiv n) testEquiv).trans finProdFinEquiv)
    (Equiv.refl _)).trans finProdFinEquiv

/-- The copies of the composed graph, numbered. -/
noncomputable def copyEquiv (nR K : ℕ) :
    (Fin nR × Fin K) × Fin (2 ^ roundb) ≃ Fin (nR * K * 2 ^ roundb) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

namespace NGraph

variable {m : ℕ}

/-- The number of clones in a round. -/
def clones (H : NGraph m) : ℕ := cloneCount H.nE (m * H.nR)

/-- The number of vertices of the expanderized graph of a round. -/
def side (H : NGraph m) : ℕ := Margulis.side ((H.nE + m * (H.nR * H.clones)) * 2)

/-- **The next graph**: a round with explicit numberings, numbered again. -/
noncomputable def next (H : NGraph m) : NGraph m where
  nV := H.side * H.side * blen roundb +
    (H.side * H.side * roundD * roundFn + H.side * H.side * roundD * roundT)
  nE := H.side * H.side * roundD * roundT * 6
  nR := H.nR * H.clones * 2 ^ roundb
  graph := (H.graph.round H.clones ((H.graph.clone H.clones).rankNumbering
    (endEquiv H.nE m H.nR H.clones)) (endEquiv H.nE m H.nR H.clones) roundCode).relabel
    (vertEquiv _) (edgeEquiv _) (copyEquiv _ _)

/-- What a round needs of a graph: the copies read the first bit, there are at least as many
edges as copies, and each input bit has a copy. -/
structure Good (H : NGraph m) : Prop where
  ext : ∀ j a, H.graph.ext j a = a 0
  copies : m * H.nR ≤ H.nE
  copies_pos : 0 < H.nR

variable {H : NGraph m}

theorem clones_spec (H : NGraph m) :
    m * Fintype.card (Fin H.nR) * H.clones = 0 ∨
      Fintype.card (Fin H.nE) ≤ m * Fintype.card (Fin H.nR) * H.clones := by
  simp only [Fintype.card_fin]
  exact cloneCount_spec _ _

theorem clones_le (h : H.Good) : m * Fintype.card (Fin H.nR) * H.clones ≤
    2 * Fintype.card (Fin H.nE) := by
  simp only [Fintype.card_fin]
  exact cloneCount_le h.copies

/-- **A round is a step.** -/
theorem step_next (h : H.Good) : CGraph.Step H.graph H.next.graph roundC roundβ roundB :=
  (CGraph.step_round H.graph h.ext H.clones H.clones_spec (clones_le h) _ _
    roundCode_injective).relabel _ _ _

/-- **A round keeps completeness.** -/
theorem complete_next (h : H.Good) {S : (Fin m → Bool) → Prop} (hc : H.graph.Complete S) :
    H.next.graph.Complete S :=
  (CGraph.Complete.round H.graph h.ext H.clones _ _ roundCode hc).relabel _ _ _

/-! ### Sizes -/

theorem natCard_bool : Nat.card Bool = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_bool]

theorem nE_next (H : NGraph m) : H.next.nE = H.side * H.side * roundD * roundT * 6 := rfl

theorem nV_next (H : NGraph m) : H.next.nV =
    H.side * H.side * blen roundb + (H.side * H.side * roundD * roundFn +
      H.side * H.side * roundD * roundT) := rfl

theorem nR_next (H : NGraph m) : H.next.nR = H.nR * H.clones * 2 ^ roundb := rfl

theorem side_sq_le (h : H.Good) : H.side * H.side ≤ 24 * H.nE + 1 := by
  have hc : m * (H.nR * H.clones) ≤ 2 * H.nE := by
    rw [← mul_assoc]
    exact cloneCount_le h.copies
  unfold side
  rcases Nat.eq_zero_or_pos ((H.nE + m * (H.nR * H.clones)) * 2) with h0 | h0
  · rw [h0]
    simp [Margulis.side]
  · have := Margulis.side_mul_le h0
    generalize Margulis.side ((H.nE + m * (H.nR * H.clones)) * 2) = s at this ⊢
    generalize m * (H.nR * H.clones) = c at hc this
    generalize s * s = q at this ⊢
    omega

theorem le_side_sq (H : NGraph m) : (H.nE + m * (H.nR * H.clones)) * 2 ≤ H.side * H.side :=
  Margulis.le_side_mul _

theorem roundD_pos : 0 < roundD := by
  rw [roundD_eq]
  have : Nonempty (Bool × (Fin (2 * gapT + 1) → Bool × (Option CGraph.Port ⊕ Fin 8))) :=
    ⟨(false, fun _ => (false, .inl none))⟩
  exact Nat.card_pos

theorem roundFn_pos : 0 < roundFn := by
  rw [roundFn_eq]
  have : Nonempty (Fn (tlen roundb)) := ⟨fun _ => 0⟩
  exact Nat.card_pos

theorem card_test (b : ℕ) :
    Nat.card (Test (tlen b)) = 5 * (tlen b * Nat.card (Fn (tlen b)) ^ 5) := by
  simp only [Test, Coins, Nat.card_prod, Nat.card_fin]
  ring

theorem two_pow_le_card_test (b : ℕ) : 2 ^ b ≤ Nat.card (Test (tlen b)) := by
  have hf : 0 < Nat.card (Fn (tlen b)) := by
    have : Nonempty (Fn (tlen b)) := ⟨fun _ => 0⟩
    exact Nat.card_pos
  rw [card_test]
  have : 1 ≤ Nat.card (Fn (tlen b)) ^ 5 := Nat.one_le_pow _ _ hf
  have h₂ : 2 ^ b ≤ tlen b := by
    unfold tlen blen
    generalize 2 ^ b = x
    omega
  calc 2 ^ b ≤ tlen b := h₂
    _ ≤ tlen b * Nat.card (Fn (tlen b)) ^ 5 := Nat.le_mul_of_pos_right _ this
    _ ≤ 5 * (tlen b * Nat.card (Fn (tlen b)) ^ 5) := Nat.le_mul_of_pos_left _ (by norm_num)

theorem two_pow_le_roundT : 2 ^ roundb ≤ roundT := by
  rw [roundT_eq']
  exact two_pow_le_card_test roundb

/-- **A round keeps the graph good.** -/
theorem Good.next (h : H.Good) : H.next.Good where
  ext _ _ := rfl
  copies := by
    rw [nR_next, nE_next]
    have h₁ := le_side_sq H
    have h₂ := roundD_pos
    have h₃ := two_pow_le_roundT
    have h₄ : m * (H.nR * H.clones) ≤ H.side * H.side := by omega
    generalize H.side * H.side = q at h₄ ⊢
    generalize roundD = D at h₂ ⊢
    generalize roundT = T at h₃ ⊢
    generalize 2 ^ roundb = x at h₃ ⊢
    calc m * (H.nR * H.clones * x) = m * (H.nR * H.clones) * x := by ring
      _ ≤ q * T := Nat.mul_le_mul h₄ h₃
      _ ≤ q * T * D := Nat.le_mul_of_pos_right _ h₂
      _ ≤ q * T * D * 6 := Nat.le_mul_of_pos_right _ (by norm_num)
      _ = q * D * T * 6 := by ring
  copies_pos := by
    rw [nR_next]
    exact Nat.mul_pos (Nat.mul_pos h.copies_pos (one_le_cloneCount h.copies))
      (Nat.two_pow_pos roundb)

theorem nE_next_le (h : H.Good) : H.next.nE ≤ roundF * (H.nE + 1) := by
  rw [nE_next, roundF_eq]
  have h₁ : H.side * H.side ≤ 24 * (H.nE + 1) := by
    have := side_sq_le h
    omega
  generalize H.side * H.side = q at h₁ ⊢
  generalize roundD = D
  generalize roundT = T
  generalize roundFn = F
  generalize blen roundb = l
  calc q * D * T * 6 ≤ 24 * (H.nE + 1) * D * T * 6 := by gcongr
    _ ≤ (144 * D * (T + F) + 24 * l) * (H.nE + 1) := by
      nlinarith [Nat.zero_le (D * F * (H.nE + 1)), Nat.zero_le (l * (H.nE + 1))]

theorem nV_next_le (h : H.Good) : H.next.nV ≤ roundF * (H.nE + 1) := by
  rw [nV_next, roundF_eq]
  have h₁ : H.side * H.side ≤ 24 * (H.nE + 1) := by
    have := side_sq_le h
    omega
  generalize H.side * H.side = q at h₁ ⊢
  generalize roundD = D
  generalize roundT = T
  generalize roundFn = F
  generalize blen roundb = l
  calc q * l + (q * D * F + q * D * T) ≤ 24 * (H.nE + 1) * l + (24 * (H.nE + 1) * D * F +
        24 * (H.nE + 1) * D * T) := by gcongr
    _ ≤ (144 * D * (T + F) + 24 * l) * (H.nE + 1) := by
      nlinarith [Nat.zero_le (D * F * (H.nE + 1)), Nat.zero_le (D * T * (H.nE + 1))]

/-! ### The iteration -/

/-- The fraction of violations that the iteration reaches. -/
noncomputable def ampε : ℝ := 1 / (roundC * roundB)

theorem ampε_pos : 0 < ampε := by
  unfold ampε
  have := roundB_pos
  have : 0 < roundC := by linarith [roundC_ge]
  positivity

theorem good_iterate (h : H.Good) (k : ℕ) : (next^[k] H).Good := by
  induction k generalizing H with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih h.next

theorem complete_iterate (h : H.Good) {S : (Fin m → Bool) → Prop} (hc : H.graph.Complete S)
    (k : ℕ) : (next^[k] H).graph.Complete S := by
  induction k generalizing H with
  | zero => exact hc
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih h.next (complete_next h hc)

/-- **One round doubles the fraction**, up to `ampε`. -/
theorem sound_next (h : H.Good) {S : (Fin m → Bool) → Prop} {ε : ℝ} (hε : 0 ≤ ε)
    (hs : H.graph.Sound S ε roundβ) : H.next.graph.Sound S (min (2 * ε) ampε) roundβ := by
  have hC := roundC_ge
  have hB := roundB_pos
  set ε₀ := min ε ampε with hε₀
  have h₀ : 0 ≤ ε₀ := le_min hε ampε_pos.le
  have hs₀ : H.graph.Sound S ε₀ roundβ := hs.mono (min_le_left _ _) le_rfl h₀
  have h₁ := (step_next h).sound hs₀ h₀ le_rfl (by linarith) hB.le le_rfl
  refine h₁.mono ?_ ?_ (le_min (by linarith) ampε_pos.le)
  · have hx : roundC * ε₀ * roundB ≤ 1 := by
      have : ε₀ ≤ ampε := min_le_right _ _
      unfold ampε at this
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    rw [le_div_iff₀ (by positivity)]
    have h2 : min (2 * ε) ampε ≤ 2 * ε₀ := by
      rw [hε₀]
      rcases le_total ε ampε with hle | hle
      · rw [min_eq_left hle]
        exact min_le_left _ _
      · rw [min_eq_right hle]
        have := ampε_pos
        exact (min_le_right _ _).trans (by linarith)
    have hm : 0 ≤ min (2 * ε) ampε := le_min (by linarith) ampε_pos.le
    nlinarith
  · have := roundβ_pos
    nlinarith

/-- **Soundness of the iteration** (Dinur, proof of Corollary 4.2): after `k` rounds, the fraction
has doubled `k` times, up to `ampε`. -/
theorem sound_iterate (h : H.Good) {S : (Fin m → Bool) → Prop} {ε : ℝ} (hε : 0 ≤ ε)
    (hs : H.graph.Sound S ε roundβ) (k : ℕ) :
    (next^[k] H).graph.Sound S (min (2 ^ k * ε) ampε) roundβ := by
  induction k generalizing H ε with
  | zero =>
    simp only [pow_zero, one_mul, Function.iterate_zero, id_eq]
    exact hs.mono (min_le_left _ _) le_rfl (le_min hε ampε_pos.le)
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have h₁ := ih h.next (le_min (by linarith) ampε_pos.le) (sound_next h hε hs)
    refine h₁.mono (le_min ?_ (min_le_right _ _)) le_rfl (le_min (by positivity) ampε_pos.le)
    have hk : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    rw [mul_min_of_nonneg _ _ (by positivity)]
    refine le_min ?_ ?_
    · exact (min_le_left _ _).trans (le_of_eq (by ring))
    · exact (min_le_right _ _).trans (by nlinarith [ampε_pos])

theorem iterate_bound {x y n F k : ℕ} (h₁ : x + 1 ≤ (F + 1) ^ k * (y + 1))
    (h₂ : y ≤ F * (n + 1)) : x + 1 ≤ (F + 1) ^ (k + 1) * (n + 1) :=
  calc x + 1 ≤ (F + 1) ^ k * (y + 1) := h₁
    _ ≤ (F + 1) ^ k * ((F + 1) * (n + 1)) := by gcongr; nlinarith
    _ = (F + 1) ^ (k + 1) * (n + 1) := by ring

theorem nE_iterate_le (h : H.Good) (k : ℕ) :
    (next^[k] H).nE + 1 ≤ (roundF + 1) ^ k * (H.nE + 1) := by
  induction k generalizing H with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact iterate_bound (ih h.next) (nE_next_le h)

end NGraph

end TrulyConcurrentDebate.PCPP
