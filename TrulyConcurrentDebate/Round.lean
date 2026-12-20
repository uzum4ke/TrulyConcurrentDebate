module

public import TrulyConcurrentDebate.Cloning
public import TrulyConcurrentDebate.DegreeReduction
public import TrulyConcurrentDebate.Expanderize
public import TrulyConcurrentDebate.Powering
public import TrulyConcurrentDebate.Composition

/-!
# One round of gap amplification

Dinur, *The PCP theorem by gap amplification*, Theorem 4.1 (Main): a constraint graph `G` becomes
`G′ = (prep(G))^t ∘ P` with "(Completeness:) If SAT(G) = 1 then SAT(G′) = 1" and
"(Soundness:) SAT(G′) ≥ min(2 · SAT(G), α)". Here a round has five steps: cloning the copies,
degree reduction (her Lemma 3.2), expanderizing (her Lemma 3.3; the two make up `prep`), powering
(her Lemma 3.4) and composition (her Lemma 3.5). Every graph of a round carries copies of an input,
so that soundness holds with proximity.

`Step G G′ c β b` records what each operation gives: every assignment of `G′` decodes to an
assignment of `G` whose violations, capped at `β`, are at most `1/c` times those of `G′`, and whose
copies are at most `b` times the new violations nearer to every input. `Step.trans` chains two
steps, so that a whole round is one step, and `Step.sound` passes soundness along a step.
-/

@[expose] public section

namespace TrulyConcurrentDebate.PCPP

open Finset Expander

namespace CGraph

section Steps

variable {V E A R V₁ E₁ A₁ R₁ V₂ E₂ A₂ R₂ : Type*} {m : ℕ}
  [Fintype E] [Fintype R] [Fintype E₁] [Fintype R₁] [Fintype E₂] [Fintype R₂]

/-- **One step between constraint graphs**: every assignment of `G′` decodes to an assignment of
`G` whose violations, capped at `β`, are at most `1/c` times those of `G′`, and whose copies are
at most `b` times the violations of `G′` nearer to every input. -/
def Step (G : CGraph V E A R m) (G' : CGraph V₁ E₁ A₁ R₁ m) (c β b : ℝ) : Prop :=
  ∀ σ' : V₁ → A₁, ∃ σ : V → A, c * min (G.unsat σ) β ≤ G'.unsat σ' ∧
    ∀ w, G'.dist σ' w ≤ G.dist σ w + b * G'.unsat σ'

variable {G : CGraph V E A R m} {G₁ : CGraph V₁ E₁ A₁ R₁ m} {G₂ : CGraph V₂ E₂ A₂ R₂ m}
  {c β b c₁ β₁ b₁ c₂ β₂ b₂ : ℝ}

/-- Soundness passes along a step. -/
theorem Step.sound {S : (Fin m → Bool) → Prop} {ε α e : ℝ} (h : Step G G₁ c β b)
    (hG : G.Sound S ε α) (hε : 0 ≤ ε) (he : ε ≤ e) (hc : 0 < c) (hb : 0 ≤ b) (hαβ : α ≤ β) :
    G₁.Sound S (c * ε / (1 + c * e * b)) (c * α) :=
  hG.of_step hε he hc hb hαβ h

theorem Step.mono (h : Step G G₁ c β b) {c' β' b' : ℝ} (hc : c' ≤ c) (hc' : 0 ≤ c')
    (hβ : β' ≤ β) (hβ' : 0 ≤ β') (hb : b ≤ b') : Step G G₁ c' β' b' := by
  intro σ'
  obtain ⟨σ, h₁, h₂⟩ := h σ'
  refine ⟨σ, ?_, fun w => (h₂ w).trans ?_⟩
  · have hm : 0 ≤ min (G.unsat σ) β' := le_min (G.unsat_nonneg σ) hβ'
    calc c' * min (G.unsat σ) β' ≤ c * min (G.unsat σ) β' := mul_le_mul_of_nonneg_right hc hm
      _ ≤ c * min (G.unsat σ) β :=
          mul_le_mul_of_nonneg_left (min_le_min le_rfl hβ) (hc'.trans hc)
      _ ≤ _ := h₁
  · have := G₁.unsat_nonneg σ'
    nlinarith

/-- **Two steps make one step.** -/
theorem Step.trans (h₁ : Step G G₁ c₁ β₁ b₁) (h₂ : Step G₁ G₂ c₂ β₂ b₂) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hβ₂ : 0 < β₂) (hb₁ : 0 ≤ b₁) :
    Step G G₂ (c₁ * c₂) (min β₁ (β₂ / c₁)) (b₂ + b₁ / (c₂ * min β₂ 1)) := by
  intro σ₂
  obtain ⟨σ₁, hu₂, hd₂⟩ := h₂ σ₂
  obtain ⟨σ₀, hu₁, hd₁⟩ := h₁ σ₁
  have hu1 := G₁.unsat_nonneg σ₁
  have hu1' := G₁.unsat_le_one σ₁
  have hu2 := G₂.unsat_nonneg σ₂
  refine ⟨σ₀, ?_, fun w => ?_⟩
  · have hA : c₁ * min (G.unsat σ₀) (min β₁ (β₂ / c₁)) ≤ min (G₁.unsat σ₁) β₂ := by
      refine le_min ?_ ?_
      · refine le_trans (mul_le_mul_of_nonneg_left ?_ hc₁.le) hu₁
        exact min_le_min le_rfl (min_le_left _ _)
      · calc c₁ * min (G.unsat σ₀) (min β₁ (β₂ / c₁)) ≤ c₁ * (β₂ / c₁) :=
            mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hc₁.le
          _ = β₂ := mul_div_cancel₀ _ hc₁.ne'
    calc c₁ * c₂ * min (G.unsat σ₀) (min β₁ (β₂ / c₁)) =
          c₂ * (c₁ * min (G.unsat σ₀) (min β₁ (β₂ / c₁))) := by ring
      _ ≤ c₂ * min (G₁.unsat σ₁) β₂ := mul_le_mul_of_nonneg_left hA hc₂.le
      _ ≤ _ := hu₂
  · have hk : 0 < c₂ * min β₂ 1 := mul_pos hc₂ (lt_min hβ₂ one_pos)
    have hkey : c₂ * min β₂ 1 * G₁.unsat σ₁ ≤ G₂.unsat σ₂ := by
      rcases le_total (G₁.unsat σ₁) β₂ with hle | hle
      · rw [min_eq_left hle] at hu₂
        have : min β₂ 1 ≤ 1 := min_le_right _ _
        nlinarith [mul_nonneg (mul_nonneg hc₂.le hu1) (sub_nonneg.mpr this)]
      · rw [min_eq_right hle] at hu₂
        have : min β₂ 1 ≤ β₂ := min_le_left _ _
        nlinarith [mul_nonneg (mul_nonneg hc₂.le hu1) (sub_nonneg.mpr this),
          mul_nonneg (mul_nonneg hc₂.le hβ₂.le) (sub_nonneg.mpr hu1')]
    have hb : b₁ * G₁.unsat σ₁ ≤ b₁ / (c₂ * min β₂ 1) * G₂.unsat σ₂ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hk]
      nlinarith [mul_le_mul_of_nonneg_left hkey hb₁]
    linarith [hd₂ w, hd₁ w]

end Steps

/-! ### The steps of a round -/

section Operations

variable {V E A R : Type*} {m : ℕ} [Fintype E] [Fintype R]

/-- Cloning is a step. -/
theorem step_clone (G : CGraph V E A R m) (K : ℕ)
    (hK : m * Fintype.card R * K = 0 ∨ Fintype.card E ≤ m * Fintype.card R * K)
    (hK' : m * Fintype.card R * K ≤ 2 * Fintype.card E) :
    Step G (G.clone K) (1 / 3) 1 2 :=
  fun σ' => ⟨σ' ∘ .inl, G.clone_step K hK hK' σ'⟩

/-- Degree reduction is a step, on graphs whose copies sit at leaves. -/
theorem step_reduce [Finite V] [DecidableEq V] [Finite A] [Nonempty A] [DecidableEq A]
    (G : CGraph V E A R m) (ι : G.Numbering) (s : Fin m × R → E × Bool)
    (hs : ∀ j, G.endpt (s j) = G.slot j) (hleaf : ∀ j, G.deg (G.slot j) = 1) :
    Step G (G.reduce ι s).toC (7 / 5280) 1 0 := by
  have := Fintype.ofFinite A
  exact fun σ' => ⟨G.plurality σ', reduce_step ι s σ' hs hleaf⟩

/-- Composition is a step. -/
theorem step_compose [Fintype A] [Nonempty A] [DecidableEq V] {b : ℕ} (P : CGraph V E A R m)
    {code : A → Fin b → ZMod 2} {lab : V → A → Bool} (hcode : Function.Injective code)
    (hlab : ∀ j a, P.ext j a = lab (P.slot j) a) {D N : ℕ} (hD0 : 0 < D)
    (hD : ∀ j, D ≤ #{e | P.src e = P.slot j}) (hN : ∀ v, #{j | P.slot j = v} ≤ N) :
    Step P (P.compose code lab) (1 / 15360) 1
      (3840 * N * Fintype.card E / (D * (m * Fintype.card R))) :=
  fun σ' => ⟨_, compose_step hcode hlab hD0 hD hN σ'⟩

end Operations

end CGraph

namespace RCGraph

variable {V L M A R : Type*} {m : ℕ}

/-- Expanderizing is a step to the graph before its void loops are added. Void loops halve the
violations, so leaving them out doubles the constant of `expanderize_step`. -/
theorem step_expanderize [Fintype V] [Fintype L] [Fintype R] (G : RCGraph V L A R m)
    (e : V ≃ Fin (Fintype.card V)) :
    CGraph.Step G.toC ((G.pad (expPad e)).addVoid (Margulis.graph _)).toC
      (2 * (Fintype.card L / (8 * (Fintype.card L + 8)))) 1 0 := by
  intro σ'
  obtain ⟨h₁, h₂⟩ := G.expanderize_step e σ'
  refine ⟨σ' ∘ (expPad e).emb, ?_, fun w => ?_⟩
  swap
  · have := h₂ w
    rw [zero_mul, add_zero] at this ⊢
    exact this
  have hl := ((G.pad (expPad e)).addVoid (Margulis.graph _)).unsat_lazy σ'
  have : (G.expanderize e).toC.unsat σ' =
      ((G.pad (expPad e)).addVoid (Margulis.graph _)).lazy.toC.unsat σ' := rfl
  rw [mul_assoc]
  linarith

/-- Powering is a step. -/
theorem step_power [DecidableEq A] [Fintype V] [Fintype M] [Nonempty M] [Fintype A] [Nonempty A]
    [Nonempty V] [Fintype R] (H : RCGraph V M A R m) {T Δ : ℕ} {lam : ℝ} (hΔ : 1 ≤ Δ)
    (hT : 4 * Fintype.card A ^ 2 * Δ ^ 2 + Δ ≤ T) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hG : H.toRGraph.lazy.SpectralBound lam) (hslot : Function.Injective H.slot) :
    CGraph.Step H.toC (H.power T Δ)
      ((2 * Δ + 1 : ℝ) / (128 * Fintype.card A ^ 4 * (2 + 1 / (1 - lam)))) (1 / (2 * Δ + 1))
      (4 * Fintype.card V / (m * Fintype.card R)) :=
  fun σ' => H.power_step hΔ hT hlam0 hlam1 hG hslot σ'

/-- **Expanderizing keeps completeness**: the new vertices take any value. -/
theorem Complete.expanderize [Fintype V] [Fintype L] [Fintype R] [Nonempty A]
    (G : RCGraph V L A R m) (e : V ≃ Fin (Fintype.card V)) {S : (Fin m → Bool) → Prop}
    (h : G.toC.Complete S) :
    ((G.pad (expPad e)).addVoid (Margulis.graph _)).toC.Complete S := by
  refine h.of_step fun σ w h₁ h₂ => ⟨fun z => ((expPad e).inv z).elim
    (Classical.arbitrary A) σ, ?_, ?_⟩
  · have hσ : (fun z => ((expPad e).inv z).elim (Classical.arbitrary A) σ) ∘ (expPad e).emb =
        σ := by
      funext v
      simp [(expPad e).inv_emb]
    have hp := G.unsat_pad (expPad e) fun z => ((expPad e).inv z).elim (Classical.arbitrary A) σ
    have hv := (G.pad (expPad e)).unsat_addVoid (Margulis.graph _)
      fun z => ((expPad e).inv z).elim (Classical.arbitrary A) σ
    rw [hσ, h₁, mul_zero] at hp
    have hW : (0 : ℝ) < Fintype.card (Margulis.Pt (Margulis.side (Fintype.card V))) := by
      exact_mod_cast Fintype.card_pos
    have hp0 : (G.pad (expPad e)).toC.unsat
        (fun z => ((expPad e).inv z).elim (Classical.arbitrary A) σ) = 0 := by
      rcases mul_eq_zero.mp hp with h | h
      · exact absurd h hW.ne'
      · exact h
    rw [hp0, mul_zero] at hv
    have h8 : (0 : ℝ) < Fintype.card L + Fintype.card (Fin 8) := by
      simp only [Fintype.card_fin]
      positivity
    rcases mul_eq_zero.mp hv with h | h
    · exact absurd h h8.ne'
    · exact h
  · rw [RCGraph.dist_addVoid, RCGraph.dist_pad]
    have hσ : (fun z => ((expPad e).inv z).elim (Classical.arbitrary A) σ) ∘ (expPad e).emb =
        σ := by
      funext v
      simp [(expPad e).inv_emb]
    rw [hσ, h₂]

/-- **Powering keeps completeness.** -/
theorem Complete.power [DecidableEq A] [Fintype V] [Fintype M] [Fintype R]
    (H : RCGraph V M A R m) {T Δ : ℕ} (hΔ : Δ ≤ T) {S : (Fin m → Bool) → Prop}
    (h : H.toC.Complete S) : (H.power T Δ).Complete S := by
  refine h.of_step fun σ w h₁ h₂ => ⟨H.opinions σ, (H.power_complete hΔ σ h₁ w).1, ?_⟩
  rw [(H.power_complete hΔ σ h₁ w).2, h₂]

end RCGraph

/-! ### The constants of a round -/

/-- The alphabet of the rounds: six bits. -/
abbrev Bits := Fin 6 → Bool

theorem card_bits : Fintype.card Bits = 64 := by
  simp

theorem card_port : Fintype.card (Option CGraph.Port) = 33 := by
  simp [Fintype.card_option]

/-- The half-width `Δ` of the window of powering. -/
def gapΔ : ℕ := 10 ^ 21

/-- The half-length `T` of the walks of powering, as large as `power_step` asks. -/
def gapT : ℕ := 4 * 64 ^ 2 * gapΔ ^ 2 + gapΔ

/-- The number of clones of each copy, with `e` edges and `q` copies: about as many copies as
edges. -/
def cloneCount (e q : ℕ) : ℕ := if q = 0 then 1 else (e + q - 1) / q

theorem cloneCount_spec (e q : ℕ) : q * cloneCount e q = 0 ∨ e ≤ q * cloneCount e q := by
  unfold cloneCount
  split_ifs with h
  · left
    simp [h]
  · right
    have h1 := Nat.div_add_mod (e + q - 1) q
    have h2 := Nat.mod_lt (e + q - 1) (Nat.pos_of_ne_zero h)
    generalize q * ((e + q - 1) / q) = X at h1 ⊢
    omega

theorem cloneCount_le {e q : ℕ} (h : q ≤ e) : q * cloneCount e q ≤ 2 * e := by
  unfold cloneCount
  split_ifs with h0
  · simp [h0]
  · have h1 := Nat.div_add_mod (e + q - 1) q
    generalize q * ((e + q - 1) / q) = X at h1 ⊢
    omega

theorem one_le_cloneCount {e q : ℕ} (h : q ≤ e) : 1 ≤ cloneCount e q := by
  unfold cloneCount
  split_ifs with h0
  · exact le_rfl
  · exact (Nat.one_le_div_iff (Nat.pos_of_ne_zero h0)).mpr (by omega)

/-- The coefficient of powering with the window `gapΔ`. -/
noncomputable def powC : ℝ := 7 * (2 * gapΔ + 1) / (2 ^ 31 * 834)

/-- The constant of a round: the factor by which the violations grow. -/
noncomputable def roundC : ℝ := 49 * (2 * gapΔ + 1) / (78720 * 834 * 2 ^ 31 * 15360)

/-- The cap of a round. -/
noncomputable def roundβ : ℝ := 78720 / (7 * (2 * gapΔ + 1))

/-- The movement of the copies in a round. -/
noncomputable def roundB : ℝ := 61440 + (64 + 52480 * 2 ^ 31 * 834 / 49) * 15360

theorem roundC_ge : 4 ≤ roundC := by
  unfold roundC gapΔ
  norm_num

theorem roundβ_pos : 0 < roundβ := by
  unfold roundβ
  positivity

theorem roundB_pos : 0 < roundB := by
  unfold roundB
  norm_num

namespace CGraph

section Chain

variable {V E A R V₁ E₁ A₁ R₁ V₂ E₂ A₂ R₂ : Type*} {m : ℕ}
  [Fintype E] [Fintype R] [Fintype E₁] [Fintype R₁] [Fintype E₂] [Fintype R₂]
  {G : CGraph V E A R m} {G₁ : CGraph V₁ E₁ A₁ R₁ m} {G₂ : CGraph V₂ E₂ A₂ R₂ m}
  {c₁ β₁ b₁ c₂ β₂ b₂ : ℝ}

/-- Two steps make one step, with any weaker constants. -/
theorem Step.trans' (h₁ : Step G G₁ c₁ β₁ b₁) (h₂ : Step G₁ G₂ c₂ β₂ b₂) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hβ₂ : 0 < β₂) (hb₁ : 0 ≤ b₁) {c β b : ℝ} (hc : c ≤ c₁ * c₂) (hc0 : 0 ≤ c)
    (hβ : β ≤ β₁) (hβ' : β * c₁ ≤ β₂) (hβ0 : 0 ≤ β) (hb : b₂ + b₁ / (c₂ * min β₂ 1) ≤ b) :
    Step G G₂ c β b :=
  (h₁.trans h₂ hc₁ hc₂ hβ₂ hb₁).mono hc hc0
    (le_min hβ ((le_div_iff₀ hc₁).mpr hβ')) hβ0 hb

end Chain

/-! ### The round -/

section Round

variable {V E R : Type*} {m : ℕ} [Fintype E] [Fintype R] [DecidableEq V] [DecidableEq R]

/-- The ends at which the copies of the clones sit: the clones themselves. -/
def cloneEnd (E : Type*) (K : ℕ) (j : Fin m × R × Fin K) : (E ⊕ Fin m × R × Fin K) × Bool :=
  (.inr j, false)

/-- The first two steps of a round: clones, then degree reduction (Dinur's `prep` without the
expander). -/
def prep (G : CGraph V E Bits R m) (K : ℕ) (ι : (G.clone K).Numbering) :
    RCGraph ((E ⊕ Fin m × R × Fin K) × Bool) (Option Port) Bits (R × Fin K) m :=
  (G.clone K).reduce ι (cloneEnd E K)

/-- The third step: the graph with the expander added, before its void loops. -/
def expand {W L A R : Type*} {n : ℕ} (H : RCGraph W L A R m) (e : W ≃ Fin n) :
    RCGraph (Margulis.Pt (Margulis.side n)) (L ⊕ Fin 8) A R m :=
  (H.pad (RCGraph.expPad e)).addVoid (Margulis.graph _)

/-- The label of a value of the powered graph: the first bit of its opinion about its vertex. -/
def selfBit {W M : Type*} {n : ℕ} (_ : W) (a : Short M n → Bits) : Bool := a (.of []) 0

/-- **A round** (Dinur, Theorem 4.1): clone, reduce the degree, expanderize, power and compose. -/
def round (G : CGraph V E Bits R m) (K : ℕ) (ι : (G.clone K).Numbering) {n : ℕ}
    (e : (E ⊕ Fin m × R × Fin K) × Bool ≃ Fin n) {b : ℕ}
    (code : (Short (Option Port ⊕ Fin 8) (gapT + gapΔ) → Bits) → Fin b → ZMod 2) :=
  ((expand (prep G K ι) e).power gapT gapΔ).compose code selfBit

theorem card_filter_fst {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] (a : α) :
    #{p : α × β | p.1 = a} = Fintype.card β := by
  rw [show (univ.filter fun p : α × β => p.1 = a) = {a} ×ˢ (univ : Finset β) by
    ext ⟨x, y⟩
    simp [eq_comm]]
  simp

/-- The vertices of the expanderized graph are at most sixteen times the copies, if there are
copies. -/
theorem side_le_copies {e q n : ℕ} (hn : n = (e + q) * 2) (hq : q = 0 ∨ e ≤ q) :
    q = 0 ∨ Margulis.side n * Margulis.side n ≤ 16 * q := by
  rcases Nat.eq_zero_or_pos q with h0 | h0
  · exact Or.inl h0
  right
  have he : e ≤ q := hq.resolve_left h0.ne'
  have := Margulis.side_mul_le (k := n) (by omega)
  omega

theorem div_copies_le {x q : ℕ} {c : ℝ} (hc : 0 ≤ c) (h : q = 0 ∨ x ≤ 16 * q) :
    c * x / q ≤ 16 * c := by
  rcases h with h | h
  · rw [h, Nat.cast_zero, div_zero]
    positivity
  · rcases Nat.eq_zero_or_pos q with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero]
      positivity
    have hq : (0 : ℝ) < q := by exact_mod_cast h0
    rw [div_le_iff₀ hq]
    have : (x : ℝ) ≤ 16 * q := by exact_mod_cast h
    nlinarith

/-- **A round is a step** with the constants `roundC`, `roundβ` and `roundB`. -/
theorem step_round [Finite V] (G : CGraph V E Bits R m) (hext : ∀ j a, G.ext j a = a 0) (K : ℕ)
    (hK : m * Fintype.card R * K = 0 ∨ Fintype.card E ≤ m * Fintype.card R * K)
    (hK' : m * Fintype.card R * K ≤ 2 * Fintype.card E) (ι : (G.clone K).Numbering) {n : ℕ}
    (e : (E ⊕ Fin m × R × Fin K) × Bool ≃ Fin n)
    {b : ℕ} {code : (Short (Option Port ⊕ Fin 8) (gapT + gapΔ) → Bits) → Fin b → ZMod 2}
    (hcode : Function.Injective code) :
    Step G (G.round K ι e code) roundC roundβ roundB := by
  have hn : Fintype.card ((E ⊕ Fin m × R × Fin K) × Bool) = n := by
    simpa using Fintype.card_congr e
  subst hn
  -- cloning and degree reduction
  have S₁ := step_clone G K hK hK'
  have S₂ := step_reduce (G.clone K) ι (cloneEnd E K) (fun j => rfl) (G.clone_leaves K)
  have S₁₂ : Step G (prep G K ι).toC (7 / 15840) 1 (10560 / 7) :=
    S₁.trans' S₂ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) le_rfl (by norm_num) (by norm_num) (by simp; norm_num)
  -- the expander
  have S₃ := RCGraph.step_expanderize (prep G K ι) e
  rw [card_port] at S₃
  have S₁₂₃ : Step G (expand (prep G K ι) e).toC (7 / 78720) 1 (52480 / 7) :=
    S₁₂.trans' S₃ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) le_rfl (by norm_num) (by norm_num) (by simp; norm_num)
  -- the copies of the expanderized graph
  set X := expand (prep G K ι) e with hX
  have hcard : Fintype.card ((E ⊕ Fin m × R × Fin K) × Bool) =
      (Fintype.card E + m * Fintype.card R * K) * 2 := by
    simp [Fintype.card_prod, Fintype.card_sum, mul_assoc]
  have hV : Fintype.card (Margulis.Pt (Margulis.side
      (Fintype.card ((E ⊕ Fin m × R × Fin K) × Bool)))) =
      Margulis.side (Fintype.card ((E ⊕ Fin m × R × Fin K) × Bool)) *
        Margulis.side (Fintype.card ((E ⊕ Fin m × R × Fin K) × Bool)) := by
    simp [Margulis.Pt, Fintype.card_prod, ZMod.card]
  have hcop := side_le_copies hcard hK
  have hR : (m : ℝ) * (Fintype.card (R × Fin K) : ℝ) = ((m * Fintype.card R * K : ℕ) : ℝ) := by
    simp [Fintype.card_prod, mul_assoc]
  have hslot : Function.Injective X.slot := by
    intro j j' h
    change (RCGraph.expPad e).emb (cloneEnd E K j) = (RCGraph.expPad e).emb (cloneEnd E K j') at h
    have := congrArg (RCGraph.expPad e).inv h
    simp only [(RCGraph.expPad e).inv_emb, Option.some.injEq, cloneEnd, Prod.mk.injEq,
      Sum.inr.injEq, and_true] at this
    exact this
  -- powering
  have S₄ := RCGraph.step_power X (T := gapT) (Δ := gapΔ)
    (lam := 1 - 7 / (20 * ((Fintype.card (Option Port) : ℝ) + 8)))
    (by unfold gapΔ; norm_num) (by rw [card_bits]; exact le_rfl)
    (by rw [card_port]; norm_num) (by rw [card_port]; norm_num)
    (RCGraph.spectralBound_expanderize (prep G K ι) e) hslot
  have S₄' : Step X.toC (X.power gapT gapΔ) powC (1 / (2 * gapΔ + 1)) 64 := by
    refine S₄.mono ?_ (by unfold powC; positivity) le_rfl (by positivity) ?_
    · rw [card_bits, card_port]
      unfold powC
      norm_num
      exact le_of_eq (by ring)
    · rw [hV, hR]
      have := div_copies_le (c := 4) (by norm_num) hcop
      push_cast at this ⊢
      linarith
  have S₁₂₃₄ : Step G (X.power gapT gapΔ) (49 * (2 * gapΔ + 1) / (78720 * 834 * 2 ^ 31)) roundβ
      (64 + 52480 * 2 ^ 31 * 834 / 49) := by
    refine S₁₂₃.trans' S₄' (by norm_num) (by unfold powC; positivity) (by positivity)
      (by norm_num) ?_ (by positivity) ?_ ?_ roundβ_pos.le ?_
    · unfold powC
      rw [div_mul_div_comm]
      refine le_of_eq ?_
      congr 1 <;> ring
    · unfold roundβ gapΔ
      norm_num
    · unfold roundβ
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      exact le_of_eq (by ring)
    · have h1 : min (1 / (2 * (gapΔ : ℝ) + 1)) 1 = 1 / (2 * gapΔ + 1) :=
        min_eq_left (by
          rw [div_le_one (by positivity)]
          linarith [(Nat.cast_nonneg gapΔ : (0 : ℝ) ≤ gapΔ)])
      rw [h1]
      unfold powC
      have hpos : (0 : ℝ) < 2 * gapΔ + 1 := by positivity
      field_simp
      ring_nf
      exact le_rfl
  -- composition
  have hD : ∀ j, Fintype.card (Bool × (Fin (2 * gapT + 1) → Bool × (Option Port ⊕ Fin 8))) ≤
      #{x | (X.power gapT gapΔ).src x = (X.power gapT gapΔ).slot j} :=
    fun j => (card_filter_fst _).ge
  have hN : ∀ v, #{j | (X.power gapT gapΔ).slot j = v} ≤ 1 := fun v =>
    card_le_one.mpr fun j hj j' hj' => hslot (by
      simp only [mem_filter, mem_univ, true_and] at hj hj'
      exact hj.trans hj'.symm)
  have S₅ := step_compose (X.power gapT gapΔ) hcode (lab := selfBit)
    (fun j a => hext (j.1, j.2.1) (a (.of []))) Fintype.card_pos hD hN
  have S₅' : Step (X.power gapT gapΔ) ((X.power gapT gapΔ).compose code selfBit)
      (1 / 15360) 1 61440 := by
    refine S₅.mono le_rfl (by norm_num) le_rfl zero_le_one ?_
    have hE4 : Fintype.card (Margulis.Pt (Margulis.side
        (Fintype.card ((E ⊕ Fin m × R × Fin K) × Bool))) ×
          Bool × (Fin (2 * gapT + 1) → Bool × (Option Port ⊕ Fin 8))) =
        Fintype.card (Margulis.Pt (Margulis.side
          (Fintype.card ((E ⊕ Fin m × R × Fin K) × Bool)))) *
          Fintype.card (Bool × (Fin (2 * gapT + 1) → Bool × (Option Port ⊕ Fin 8))) :=
      Fintype.card_prod _ _
    have hDpos : (0 : ℝ) < Fintype.card (Bool × (Fin (2 * gapT + 1) →
        Bool × (Option Port ⊕ Fin 8))) := by exact_mod_cast Fintype.card_pos
    rw [hE4, hR, hV, Nat.cast_one, mul_one]
    generalize Fintype.card (Bool × (Fin (2 * gapT + 1) → Bool × (Option Port ⊕ Fin 8))) = D
      at hDpos ⊢
    generalize Margulis.side (Fintype.card ((E ⊕ Fin m × R × Fin K) × Bool)) = sd at hcop ⊢
    generalize m * Fintype.card R * K = q at hcop ⊢
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · rw [h0, Nat.cast_zero, mul_zero, div_zero]
      norm_num
    · have hle := hcop.resolve_left h0.ne'
      have hq' : (0 : ℝ) < q := by exact_mod_cast h0
      rw [div_le_iff₀ (by positivity)]
      have : ((sd * sd : ℕ) : ℝ) ≤ 16 * (q : ℝ) := by exact_mod_cast hle
      push_cast at this ⊢
      have h2 := mul_le_mul_of_nonneg_right this hDpos.le
      linarith only [h2]
  have hfin : Step G ((X.power gapT gapΔ).compose code selfBit) roundC roundβ roundB := by
    refine S₁₂₃₄.trans' S₅' ?_ ?_ ?_ ?_ ?_ ?_ le_rfl ?_ roundβ_pos.le ?_
    · have : (0 : ℝ) < 2 * gapΔ + 1 := by positivity
      positivity
    · norm_num
    · norm_num
    · norm_num
    · unfold roundC
      rw [div_mul_div_comm, mul_one]
    · linarith [roundC_ge]
    · unfold roundβ gapΔ
      norm_num
    · unfold roundB
      norm_num
  exact hfin

/-- **A round keeps completeness.** -/
theorem Complete.round (G : CGraph V E Bits R m) (hext : ∀ j a, G.ext j a = a 0) (K : ℕ)
    (ι : (G.clone K).Numbering) {n : ℕ} (e : (E ⊕ Fin m × R × Fin K) × Bool ≃ Fin n)
    {b : ℕ} (code : (Short (Option Port ⊕ Fin 8) (gapT + gapΔ) → Bits) → Fin b → ZMod 2)
    {S : (Fin m → Bool) → Prop} (h : G.Complete S) : (G.round K ι e code).Complete S := by
  have hn : Fintype.card ((E ⊕ Fin m × R × Fin K) × Bool) = n := by
    simpa using Fintype.card_congr e
  subst hn
  have h₁ : (G.clone K).Complete S := Complete.clone G K h
  have h₂ : (prep G K ι).toC.Complete S := Complete.reduce ι (cloneEnd E K) h₁ fun _ => rfl
  have h₃ := RCGraph.Complete.expanderize (prep G K ι) e h₂
  have h₄ := RCGraph.Complete.power (expand (prep G K ι) e) (T := gapT) (Δ := gapΔ)
    (by unfold gapT; omega) h₃
  exact Complete.compose (code := code) (lab := selfBit) h₄ fun j a =>
    hext (j.1, j.2.1) (a (.of []))

end Round

end CGraph

end TrulyConcurrentDebate.PCPP
