module

public import TrulyConcurrentDebate.Grid
public import TrulyConcurrentDebate.OnePublicRound
public import TrulyConcurrentDebate.Restriction

/-!
# A lower bound for public simultaneous debate

Theorem 3.1 and Corollaries 3.7 and 3.8 for every fixed number of rounds, and the public bounds of
Theorems 1.1 and 2.6. For `r ≥ 2` they assume the switching lemma (`SwitchingLemma`), which the
paper cites. The case `r = 1` does not use it.
-/

@[expose] public section

open Real

namespace TrulyConcurrentDebate

/-! ### Swapping the advocates -/

namespace PublicDebate

/-- "In each continuation swap the advocates and complement the terminal score." The debate with
the two advocates exchanged. -/
def swap : {r : ℕ} → PublicDebate r → PublicDebate r
  | _, stop => stop
  | _, round A C next => round C A fun c a => swap (next a c)
  | _, lottery Ω law next => lottery Ω law fun ω => swap (next ω)

/-- The play of the original debate that corresponds to a play with the advocates exchanged. -/
def swapPath : {r : ℕ} → (D : PublicDebate r) → D.swap.Path → D.Path
  | _, stop, _ => ()
  | _, round _ _ next, h => ⟨h.2.1, h.1, swapPath (next h.2.1 h.1) h.2.2⟩
  | _, lottery _ _ next, h => ⟨h.1, swapPath (next h.1) h.2⟩

theorem isBasic_swap : {r : ℕ} → (D : PublicDebate r) → D.IsBasic → D.swap.IsBasic
  | _, stop, _ => trivial
  | _, round _ _ next, h => fun c a => isBasic_swap (next a c) (h a c)
  | _, lottery _ _ _, h => h.elim

theorem menusLE_swap {M : ℕ} : {r : ℕ} → (D : PublicDebate r) → D.MenusLE M → D.swap.MenusLE M
  | _, stop, _ => trivial
  | _, round _ _ next, h => ⟨h.2.1, h.1, fun c a => menusLE_swap (next a c) (h.2.2 a c)⟩
  | _, lottery _ _ next, h => fun ω => menusLE_swap (next ω) (h ω)

/-- "By minimax this gives value `1 − V`." -/
theorem gameValue_swap : {r : ℕ} → (D : PublicDebate r) → (σ : D.Path → ℝ) →
    (D.swap.gameValue fun h => 1 - σ (D.swapPath h)) = 1 - D.gameValue σ
  | _, stop, _ => rfl
  | _, round _ _ next, σ => by
    refine Eq.trans ?_ (matrixValue_dual _)
    exact congrArg matrixValue (funext fun c => funext fun a =>
      gameValue_swap (next a c) fun h => σ ⟨a, c, h⟩)
  | _, lottery _ law next, σ => by
    refine Eq.trans ?_ (expect_const_sub law 1 _)
    exact congrArg (expect law) (funext fun ω => gameValue_swap (next ω) fun h => σ ⟨ω, h⟩)

end PublicDebate

open PublicDebate

/-- The game with the advocates exchanged. -/
def BasicGame.swap {Λ : Type} {r : ℕ} (G : BasicGame Λ r) : BasicGame Λ r where
  debate := G.debate.swap
  isBasic := isBasic_swap G.debate G.isBasic
  judge h := G.judge (G.debate.swapPath h)

theorem BasicGame.value_swap {Λ X : Type} {r : ℕ} (G : BasicGame Λ r) (ev : X → Λ → ℝ) (x : X) :
    G.swap.value (fun x t => 1 - ev x t) x = 1 - G.value ev x :=
  gameValue_swap G.debate fun h => ev x (G.judge h)

/-! ### Theorem 3.1 -/

theorem switchWidth_le {d S n : ℕ} (hd : 1 ≤ d) (hS : 1 ≤ S) {lam : ℝ} (h₀ : 0 < lam)
    (h₁ : lam ≤ 1) : (switchWidth d S n lam : ℝ) ≤
      logb 2 (4 * d / lam) + logb 2 S + log (n + 1) / log 2 + 1 := by
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hS' : (1 : ℝ) ≤ S := Nat.one_le_cast.mpr hS
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have harg : 1 ≤ 4 * d * S * ((n : ℝ) + 1) / lam := by
    rw [le_div_iff₀ h₀]
    have h₂ : 1 ≤ (d : ℝ) * S := one_le_mul_of_one_le_of_one_le hd' hS'
    nlinarith
  refine (Nat.ceil_lt_add_one (logb_nonneg one_lt_two harg)).le.trans (add_le_add_left ?_ 1)
  rw [show 4 * d * S * ((n : ℝ) + 1) / lam = 4 * d / lam * S * (n + 1) by ring,
    logb_mul (by positivity) (by positivity), logb_mul (by positivity) (by positivity)]
  exact le_rfl

/-- "Make the continuation thresholds start with AND", "restrict all entries together" and "count
dimensions": the combinatorial part of the proof of Theorem 3.1 for `r = q + 2` rounds, after
Appendix B. The game has no chance moves and a deterministic judge, its menus have at most `2^b`
members, and its layer gap is at least `γ/2`.

The paper passes to the complements `W = 1 − U`, whose thresholds start with AND, and certifies an
upper bound on an entry by a false clause. We keep the thresholds of `U`, which start with OR, and
certify the same bound by a true term. The two certificates are the same set of variables. -/
theorem SwitchingLemma.dimension_le (hs : SwitchingLemma 16) {q Q n b : ℕ} {γ : ℝ} (h₀ : 0 < γ)
    (h₁ : γ ≤ 1) (hb : 1 ≤ b) (G : BasicGame (ReadTree n Bool Q) (q + 2))
    (hM : G.debate.MenusLE (2 ^ b)) (hgap : γ / 2 ≤ layerGap (G.value fun z t => bit (t.eval z)))
    {L s w S u : ℕ} (hL : L = ⌈2 * (((q + 1 : ℕ) : ℝ) + 1) / (γ / 8)⌉₊)
    (hsdef : s = listLength (b - 1) (γ / 8 / (2 * (q + 1 : ℕ)))) (hw : w = max 1 Q * (s * L))
    (hS : S = 2 ^ b * (2 ^ b * L) * gridSize (2 ^ b) s L ^ (q + 1))
    (hu : u = switchWidth (2 * q + 3) S n (γ / 4)) :
    n ≤ 256 * w * (64 * u) ^ (2 * q) ∨
      (n : ℝ) ≤ 64 * w * (64 * u) ^ (2 * q) * (countConstant (γ / 4 / 2) * u * b ^ 2) := by
  have hκ : 0 < γ / 8 := by positivity
  have hL₀ : 0 < L := hL ▸ Nat.ceil_pos.mpr (by positivity)
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL₀
  have hs₀ : 0 < s := hsdef ▸ listLength_pos _ (by positivity)
  obtain ⟨A, C, _, _, _, _, next, hA, hC, hmenu, hval⟩ :=
    G.exists_first_move Nat.one_le_two_pow hM
  have := Fintype.ofFinite A
  have := Fintype.ofFinite C
  -- "Apply Lemma 3.3 to the `r − 1` remaining rounds."
  choose U hU hform using fun a c => exists_grid (B := b - 1) (r := q + 1) (by omega) hκ
    (next a c).swap (by rw [Nat.sub_add_cancel hb]; exact menusLE_swap _ (hmenu a c))
      (φ := fun t : Bool => 1 - bit t) (fun t => by cases t <;> simp) hsdef hL
  simp only [BasicGame.value_swap (ev := fun (z : Word n) (t : ReadTree n Bool Q) =>
    bit (t.eval z))] at hU
  simp only [Nat.sub_add_cancel hb] at hform
  obtain ⟨W, hW⟩ : ∃ W : Word n → A → C → ℝ, ∀ z a c, W z a c = 1 - U a c z / L :=
    ⟨fun z a c => 1 - U a c z / L, fun _ _ _ => rfl⟩
  have hW₀ (z a c) : 0 ≤ W z a c := by
    have : (U a c z : ℝ) / L ≤ 1 :=
      div_le_one_of_le₀ (Nat.cast_le.mpr (hU a c z).1) hL'.le
    rw [hW]
    exact sub_nonneg.mpr this
  have hW₁ (z a c) : W z a c ≤ 1 := by
    rw [hW]
    exact sub_le_self _ (by positivity)
  have hgap' : γ / 4 ≤ layerGap fun z => matrixValue (W z) := by
    have hclose (z : Word n) :
        |G.value (fun z t => bit (t.eval z)) z - matrixValue (W z)| ≤ γ / 8 := by
      rw [hval]
      refine abs_matrixValue_sub_le fun a c => ?_
      rw [abs_le, hW]
      constructor <;> linarith [(hU a c z).2.1, (hU a c z).2.2]
    have := layerGap_le_add hclose
    linarith
  -- "Restrict all entries together."
  have hw₁ : 1 ≤ w := by
    rw [hw]
    exact Nat.mul_pos (lt_of_lt_of_le one_pos (le_max_left 1 Q)) (Nat.mul_pos hs₀ hL₀)
  have hg₄ := four_le_gridSize (Nat.one_le_two_pow (n := b)) hs₀ hL₀
  have hS₁ : 1 ≤ S := by
    rw [hS]
    exact Nat.mul_pos (Nat.mul_pos (by positivity) (Nat.mul_pos (by positivity) hL₀))
      (pow_pos (by omega) _)
  have hsum : ∑ _j : A × C × Fin L, gridSize (2 ^ b) s L ^ (q + 1) ≤ S := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hS]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hA (Nat.mul_le_mul_right _ hC))
  have hmain := common_centred_restriction hs (d := 2 * q + 3) (w := w) (S := S) (by omega) hw₁ hS₁
    (G := fun z => matrixValue (W z)) (fun z => matrixValue_nonneg (hW₀ z))
    (fun z => matrixValue_le_one (hW₁ z)) (by positivity) hgap'
    (J := A × C × Fin L) (c := fun _ => true) (f := fun j z => j.2.2.val + 1 ≤ U j.1 j.2.1 z)
    (fun j => (hform j.1 j.2.1 (j.2.2.val + 1) (by omega) j.2.2.isLt).mono
      (by rw [hw]; exact Nat.mul_le_mul_right _ (le_max_right _ _)) le_rfl) hsum
  rw [Nat.add_sub_cancel, ← hu] at hmain
  refine hmain.imp id ?_
  rintro ⟨h, ρ, -, hn, hgap'', hdnf⟩
  have hu₁ : 1 ≤ u := hu ▸ one_le_switchWidth (by omega) hS₁ (by positivity) (by linarith)
  -- "Count dimensions."
  have hdim := counting_determined_coordinates (lam := γ / 4 / 2) (b := b) (v := u)
    (by positivity) (by linarith) hb hu₁ hA hC (W := fun x a c => W (ρ.apply x) a c)
    (fun x a c => hW₀ _ a c) (fun x a c => hW₁ _ a c) (fun a c y => ?_) hgap''
  · have h₂ : (n : ℝ) ≤ 64 * w * (64 * u) ^ (2 * q) * h := by exact_mod_cast hn
    exact h₂.trans (mul_le_mul_of_nonneg_left hdim (by positivity))
  · -- A satisfied term of the restricted DNF is an upper certificate for the entry.
    rcases Nat.eq_zero_or_pos (U a c (ρ.apply y)) with hzero | hpos
    · refine ⟨∅, fun x _ => ?_, by simp⟩
      have : W (ρ.apply y) a c = 1 := by rw [hW, hzero, Nat.cast_zero, zero_div, sub_zero]
      change W (ρ.apply x) a c ≤ W (ρ.apply y) a c
      rw [this]
      exact hW₁ _ a c
    · obtain ⟨m, hm⟩ : ∃ m, U a c (ρ.apply y) = m + 1 := ⟨_, (Nat.sub_add_cancel hpos).symm⟩
      have hmL : m < L := by
        have := (hU a c (ρ.apply y)).1
        omega
      obtain ⟨S', hS', hcert⟩ := (hdnf (a, c, ⟨m, hmL⟩)).exists_certificate (y := y) hm.ge
      refine ⟨S', fun x hx => ?_, hS'⟩
      have h₂ : U a c (ρ.apply y) ≤ U a c (ρ.apply x) := hm.trans_le (hcert x hx)
      change W (ρ.apply x) a c ≤ W (ρ.apply y) a c
      rw [hW, hW]
      exact sub_le_sub_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr h₂) hL'.le) 1

/-- The sizes in the proof of Theorem 3.1: the bottom width is `O(X)` and the width after the
restriction is `O(X²)`, where `X` bounds the length `b` of a move and `ln(n+1)`. -/
theorem exists_size_bounds (q Q : ℕ) {η lam : ℝ} (hη : 0 < η) (h₀ : 0 < lam) (h₁ : lam ≤ 1) {L : ℕ}
    (hL : 0 < L) : ∃ cw cu : ℝ, 0 < cw ∧ 0 < cu ∧ ∀ (n b : ℕ) (X : ℝ), 1 ≤ b → (b : ℝ) ≤ X →
      log ((n : ℝ) + 1) ≤ X → ∀ s w S u : ℕ, s = listLength (b - 1) η → w = max 1 Q * (s * L) →
        S = 2 ^ b * (2 ^ b * L) * gridSize (2 ^ b) s L ^ (q + 1) →
          u = switchWidth (2 * q + 3) S n lam → (w : ℝ) ≤ cw * X ∧ (u : ℝ) ≤ cu * X ^ 2 := by
  have hlog : 0 < log 2 := log_pos one_lt_two
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 / η ^ 2 + 1 := ⟨_, rfl⟩
  have ha₀ : 0 < a := by rw [ha]; positivity
  have hlogd : 0 ≤ logb 2 (4 * (2 * q + 3 : ℕ) / lam) := by
    refine logb_nonneg one_lt_two ?_
    rw [le_div_iff₀ h₀]
    push_cast
    nlinarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have hlogL : 0 ≤ logb 2 (L : ℝ) := logb_nonneg one_lt_two (Nat.one_le_cast.mpr hL)
  have hR : (0 : ℝ) < (max 1 Q : ℕ) := Nat.cast_pos.mpr (lt_of_lt_of_le one_pos (le_max_left 1 Q))
  refine ⟨(max 1 Q : ℕ) * (a * L), logb 2 (4 * (2 * q + 3 : ℕ) / lam) +
    (2 + logb 2 L + (q + 1) * (2 + a + 1 + 2 * (a * L))) + 1 / log 2 + 1, by positivity,
    by positivity, fun n b X hb hbX hnX s w S u hs hw hS hu => ?_⟩
  have hb' : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb
  have hX : 1 ≤ X := hb'.trans hbX
  have hX₂ : X ≤ X ^ 2 := by nlinarith
  have hX₁ : 1 ≤ X ^ 2 := by nlinarith
  have hs₀ : 0 < s := hs ▸ listLength_pos _ hη
  have hsX : (s : ℝ) ≤ a * X := by
    have := listLength_le hb hη
    rw [← hs, ← ha] at this
    nlinarith
  have hsL : (s : ℝ) * L ≤ a * X * L := mul_le_mul_of_nonneg_right hsX hL'.le
  constructor
  · rw [hw]
    push_cast
    push_cast at hR
    have := mul_le_mul_of_nonneg_left hsL hR.le
    linarith
  have hg₄ := four_le_gridSize (Nat.one_le_two_pow (n := b)) hs₀ hL
  have hgpos : (0 : ℝ) < gridSize (2 ^ b) s L := Nat.cast_pos.mpr (by omega)
  have hS₁ : 1 ≤ S := by
    rw [hS]
    exact Nat.mul_pos (Nat.mul_pos (by positivity) (Nat.mul_pos (by positivity) hL))
      (pow_pos (by omega) _)
  have huS := switchWidth_le (n := n) (d := 2 * q + 3) (by omega) hS₁ h₀ h₁
  rw [← hu] at huS
  have hgrid : logb 2 (gridSize (2 ^ b) s L) ≤ (2 + a + 1 + 2 * (a * L)) * X ^ 2 := by
    refine (logb_gridSize_le (b := b) hs₀ hL).trans ?_
    have h₄ : (s : ℝ) * b ≤ a * X * X := mul_le_mul hsX hbX (by linarith) (by positivity)
    have h₇ : a * L * X ≤ a * L * X ^ 2 := mul_le_mul_of_nonneg_left hX₂ (by positivity)
    nlinarith
  have hlogS : logb 2 S ≤ (2 + logb 2 L + (q + 1) * (2 + a + 1 + 2 * (a * L))) * X ^ 2 := by
    have h₂ : logb 2 S = b + (b + logb 2 L) + (q + 1 : ℕ) * logb 2 (gridSize (2 ^ b) s L) := by
      rw [hS]
      push_cast
      rw [logb_mul (by positivity) (by positivity), logb_mul (by positivity) (by positivity),
        logb_mul (by positivity) (by positivity), logb_pow, logb_pow,
        logb_self_eq_one one_lt_two]
      push_cast
      ring
    have h₈ := mul_le_mul_of_nonneg_left hgrid (show (0 : ℝ) ≤ q + 1 by positivity)
    have h₉ : logb 2 L ≤ logb 2 L * X ^ 2 := le_mul_of_one_le_right hlogL hX₁
    rw [h₂]
    push_cast
    nlinarith
  refine huS.trans ?_
  have h₂ : log ((n : ℝ) + 1) / log 2 ≤ 1 / log 2 * X ^ 2 := by
    rw [div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right (hnX.trans hX₂) hlog.le
  have h₃ := le_mul_of_one_le_right hlogd hX₁
  linarith

/-- Theorem 3.1 and Corollary 3.8 in one statement, assuming the switching lemma. The judge may make
up to `Q` adaptive reads. -/
theorem SwitchingLemma.layerBound (hs : SwitchingLemma 16) {r : ℕ} (hr : 1 ≤ r) (Q : ℕ) :
    LayerBound r Q (roundExponent r) := by
  obtain rfl | ⟨q, rfl⟩ : r = 1 ∨ ∃ q, r = q + 2 := by
    rcases hr.eq_or_lt with h | h
    · exact .inl h.symm
    · exact .inr ⟨r - 2, by omega⟩
  · exact layerBound_one_round Q
  intro γ h₀ h₁
  rw [show roundExponent (q + 2) = 4 * q + 5 by
    rw [roundExponent, ite_eq_right (by omega)]; omega]
  have hβ : 0 < γ / (4 * (q + 2 : ℕ)) := by positivity
  obtain ⟨c, hc, hclog⟩ := exists_clog_drawCount_le hβ
  have hcount := countConstant_pos (lam := γ / 4 / 2) (by positivity) (by linarith)
  obtain ⟨L, hL⟩ : ∃ L, L = ⌈2 * (((q + 1 : ℕ) : ℝ) + 1) / (γ / 8)⌉₊ := ⟨_, rfl⟩
  obtain ⟨cw, cu, hcw, hcu, hsize⟩ := exists_size_bounds q Q
    (η := γ / 8 / (2 * (q + 1 : ℕ))) (lam := γ / 4) (by positivity) (by positivity) (by linarith)
    (L := L) (hL ▸ Nat.ceil_pos.mpr (by positivity))
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 64 * cw * (64 * cu) ^ (2 * q) *
    (4 + countConstant (γ / 4 / 2) * cu) := ⟨_, rfl⟩
  obtain ⟨C, hC, habs⟩ := exists_absorb_log (4 * q + 5) (K * (2 * c) ^ (4 * q + 5))
  refine ⟨C, hC, fun n D J E hgap => habs n _ (by linarith [E.cost.cast_nonneg (α := ℝ)]) ?_⟩
  -- "Remove chance moves."
  obtain ⟨G, hG, hgap', -⟩ := exists_basicGame hr D J E h₀ hgap
  obtain ⟨b, hb⟩ : ∃ b, b = E.cost + 1 + Nat.clog 2 (drawCount n (γ / (4 * (q + 2 : ℕ)))) :=
    ⟨_, rfl⟩
  have hlogn : 0 ≤ log ((n : ℝ) + 1) :=
    log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hB : (0 : ℝ) ≤ E.cost := Nat.cast_nonneg _
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2 * c * (E.cost + 1 + log ((n : ℝ) + 1)) := ⟨_, rfl⟩
  have hbX : (b : ℝ) ≤ X := by
    have := hclog n
    rw [hb, hX]
    push_cast
    push_cast at this
    nlinarith
  have hnX : log ((n : ℝ) + 1) ≤ X := by rw [hX]; nlinarith
  have hb₁ : 1 ≤ b := by omega
  have hX₁ : 1 ≤ X := (Nat.one_le_cast.mpr hb₁).trans hbX
  have hdim := hs.dimension_le h₀ h₁ hb₁ G (hG.mono (by
    rw [hb, pow_add 2 (E.cost + 1)]
    exact Nat.mul_le_mul_left _ (Nat.le_pow_clog one_lt_two _))) hgap' hL rfl rfl rfl rfl
  obtain ⟨hwX, huX⟩ := hsize n b X hb₁ hbX hnX _ _ _ _ rfl rfl rfl rfl
  generalize switchWidth (2 * q + 3) _ n (γ / 4) = u at hdim huX
  generalize max 1 Q * (_ * L) = w at hdim hwX
  have hgoal : (n : ℝ) ≤ K * X ^ (4 * q + 5) := by
    have hpow : (64 * (u : ℝ)) ^ (2 * q) ≤ (64 * cu) ^ (2 * q) * X ^ (4 * q) := by
      refine (pow_le_pow_left₀ (by positivity)
        (show 64 * (u : ℝ) ≤ 64 * cu * X ^ 2 by linarith) _).trans_eq ?_
      rw [mul_pow, ← pow_mul]
      congr 2
      ring
    have hwu : (w : ℝ) * (64 * u) ^ (2 * q) ≤ cw * (64 * cu) ^ (2 * q) * X ^ (4 * q + 1) := by
      refine (mul_le_mul hwX hpow (by positivity) (by positivity)).trans_eq ?_
      rw [pow_succ X (4 * q)]
      ring
    have hcoef : 0 ≤ cw * (64 * cu) ^ (2 * q) := by positivity
    have hsplit : K * X ^ (4 * q + 5) = 256 * (cw * (64 * cu) ^ (2 * q) * X ^ (4 * q + 5)) +
        64 * (cw * (64 * cu) ^ (2 * q) * X ^ (4 * q + 1)) *
          (countConstant (γ / 4 / 2) * cu * X ^ 4) := by
      rw [hK, show 4 * q + 5 = 4 * q + 1 + 4 by omega, pow_add X (4 * q + 1) 4]
      ring
    rcases hdim with hearly | hlate
    · have h₂ : (n : ℝ) ≤ 256 * (w * (64 * u) ^ (2 * q)) := by
        have : (n : ℝ) ≤ (256 * w * (64 * u) ^ (2 * q) : ℕ) := Nat.cast_le.mpr hearly
        push_cast at this
        linarith
      have h₄ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hX₁ (show 4 * q + 1 ≤ 4 * q + 5 by omega)) hcoef
      have h₅ : 0 ≤ 64 * (cw * (64 * cu) ^ (2 * q) * X ^ (4 * q + 1)) *
          (countConstant (γ / 4 / 2) * cu * X ^ 4) := by positivity
      rw [hsplit]
      linarith
    · have h₃ : countConstant (γ / 4 / 2) * u * (b : ℝ) ^ 2 ≤
          countConstant (γ / 4 / 2) * cu * X ^ 4 := by
        have h₄ : (b : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg b) hbX 2
        calc countConstant (γ / 4 / 2) * u * (b : ℝ) ^ 2 ≤
              countConstant (γ / 4 / 2) * (cu * X ^ 2) * X ^ 2 := by gcongr
          _ = _ := by ring
      have h₅ : 0 ≤ 256 * (cw * (64 * cu) ^ (2 * q) * X ^ (4 * q + 5)) := by positivity
      have h₆ : (n : ℝ) ≤ 64 * (cw * (64 * cu) ^ (2 * q) * X ^ (4 * q + 1)) *
          (countConstant (γ / 4 / 2) * cu * X ^ 4) := by
        refine hlate.trans ?_
        rw [mul_assoc 64]
        gcongr
      rw [hsplit]
      linarith
  rw [hX, mul_pow, ← mul_assoc] at hgoal
  exact hgoal

/-- **Theorem 3.1** (two adjacent layers), assuming the switching lemma. Let `V` be the value of any
public game of cost `B` in at most `r ≥ 1` rounds with at most one terminal source read. For fixed
`r` and `0 < γ ≤ 1`, if `D_n(V) ≥ γ` then `n = O_{r,γ}((B+1)^{a_r})`, with `a_1 = 2` and
`a_r = 4r − 3` for `r ≥ 2`. "This includes the public lotteries and private terminal randomness of
§2." -/
theorem two_adjacent_layers (hs : SwitchingLemma 16) {r : ℕ} (hr : 1 ≤ r) {γ : ℝ} (h₀ : 0 < γ)
    (h₁ : γ ≤ 1) : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (D : PublicDebate r) (J : RandomJudge D.Path n)
      (E : D.PaidBits), γ ≤ layerGap (D.protocol J).value →
        (n : ℝ) ≤ C * ((E.cost : ℝ) + 1) ^ roundExponent r :=
  hs.layerBound hr 1 γ h₀ h₁

/-! ### Corollaries 3.7 and 3.8 -/

/-- **Corollary 3.7** and **Corollary 3.8** for parity, assuming the switching lemma. The
directional guarantee in at most `r` public rounds, with at most `Q` adaptive terminal reads,
requires `B + 1 = Ω_{r,ε,Q}(N^{1/a_r})`. One read is `Q = 1`. -/
theorem parity_public_rounds (hs : SwitchingLemma 16) {r : ℕ} (hr : 1 ≤ r) (Q : ℕ) {ε : ℝ}
    (h₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (D : PublicDebate r) (J : ReadingJudge D.Path N Q) (E : D.PaidBits),
      (D.readingProtocol J).Directional (.total parity) ε →
        c * (N : ℝ) ^ (1 / roundExponent r : ℝ) ≤ E.cost + 1 := by
  obtain ⟨C, hC, h⟩ := (hs.layerBound hr Q).parity h₀ hε
  exact ⟨_, by positivity, fun N D J E hf => rpow_le_of_le_mul_pow hC (Nat.cast_nonneg N)
    (by positivity) (one_le_roundExponent hr) (h N D J E hf)⟩

/-- **Corollary 3.7** and **Corollary 3.8** for separated thresholds, assuming the switching lemma.
The directional guarantee on `F_{a,b}` in at most `r` public rounds, with at most `Q` adaptive
terminal reads, requires `B + 1 = Ω_{r,ε,Q}(m^{1/a_r})`, where `m = 1 + ⌊min(a, N−b)/(b−a)⌋`. -/
theorem gapThreshold_public_rounds (hs : SwitchingLemma 16) {r : ℕ} (hr : 1 ≤ r) (Q : ℕ) {ε : ℝ}
    (h₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ N a b : ℕ, a < b → b ≤ N → ∀ (D : PublicDebate r)
      (J : ReadingJudge D.Path N Q) (E : D.PaidBits),
        (D.readingProtocol J).Directional (gapThreshold N a b) ε →
          c * (separation N a b : ℝ) ^ (1 / roundExponent r : ℝ) ≤ E.cost + 1 := by
  obtain ⟨C, hC, h⟩ := (hs.layerBound hr Q).gapThreshold h₀ hε
  exact ⟨_, by positivity, fun N a b hab hb D J E hf =>
    rpow_le_of_le_mul_pow hC (Nat.cast_nonneg _) (by positivity) (one_le_roundExponent hr)
      (h N a b hab hb D J E hf)⟩

/-- **Corollary 3.8** (several terminal reads) for Theorem 3.1, assuming the switching lemma. "The
fixed-round bounds in Theorem 3.1 and Corollary 3.7 still hold when the judge can make any fixed
number `Q ≥ 1` of adaptive reads of original bits after the debate. The constants may depend on
`Q`." -/
theorem several_terminal_reads (hs : SwitchingLemma 16) {r : ℕ} (hr : 1 ≤ r) (Q : ℕ) {γ : ℝ}
    (h₀ : 0 < γ) (h₁ : γ ≤ 1) : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (D : PublicDebate r)
      (J : ReadingJudge D.Path n Q) (E : D.PaidBits), γ ≤ layerGap (D.readingProtocol J).value →
        (n : ℝ) ≤ C * ((E.cost : ℝ) + 1) ^ roundExponent r :=
  hs.layerBound hr Q γ h₀ h₁

/-! ### The public bounds of Theorems 1.1 and 2.6 -/

/-- **Theorem 1.1** and **Theorem 2.6**, the public lower bound, assuming the switching lemma. "For
every fixed integer `r ≥ 1`, public simultaneous debate in at most `r` rounds requires
`Ω(N^{1/a_r})` bits, even with public lotteries and a privately randomised terminal judge." It holds
for parity, for thresholds at a fixed interior fraction `θ`, and for the spending audits with zero
final balance and a fixed number of purchases. -/
theorem Task.rpow_le_cost (hs : SwitchingLemma 16) {T : Task} (hT : T.Interior) {r : ℕ}
    (hr : 1 ≤ r) {ε : ℝ} (h₀ : 0 ≤ ε) (hε : ε < 1 / 2) : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (D : PublicDebate r) (J : RandomJudge D.Path N) (E : D.PaidBits),
        (D.protocol J).Directional (T.problem N) ε →
          c * (N : ℝ) ^ (1 / roundExponent r : ℝ) ≤ E.cost := by
  obtain ⟨C, hC, h⟩ := (hs.layerBound hr 1).task hT h₀ hε
  have ha : (0 : ℝ) < 1 / roundExponent r := by
    have : (0 : ℝ) < roundExponent r := Nat.cast_pos.mpr (one_le_roundExponent hr)
    positivity
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = C⁻¹ ^ (1 / roundExponent r : ℝ) := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcdef]; positivity
  have hlim :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 / c)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hlim
  refine ⟨c / 2, by positivity, max N₀ 3, fun N hN D J E hf => ?_⟩
  have h₁ := rpow_le_of_le_mul_pow hC (Nat.cast_nonneg N) (by positivity)
    (one_le_roundExponent hr) (h N (by omega) D J E hf)
  rw [← hcdef] at h₁
  have h₂ : 2 / c ≤ (N : ℝ) ^ (1 / roundExponent r : ℝ) := hN₀ N (by omega)
  rw [div_le_iff₀ hc] at h₂
  linarith

end TrulyConcurrentDebate
