module

public import TrulyConcurrentDebate.JudgeBits

/-!
# The judge of the explicit constructions on bits

The second and third claims of **Proposition 7.3** for the explicit Constructions 6.1 and 7.1:
"The judge can prepare a public data structure of polynomial size in polynomial time,
independently of the record. Given random access to it, the work per debate, apart from the one
source inspection, is `poly_ε(log(N+S+2))` bit operations and table accesses with logarithmic
addresses."

"For a comparison the judge scans the coarse strings, checks the triples in (C.2) and computes
the field powers by repeated squaring." The comparison on bits is the decoder of `SketchBits.lean`
applied to the two blocks at the level selected from the coarse strings (Construction 6.1), or to
the XOR of the two block replies of each side (Construction 7.1).

The judge's input is the transcript in bits together with the public parameters: the widths of
the fields, the two field moduli and `N` in binary. These have `O(log(N+S+2))` bits and are
prepared with the public data structure. Its output is the address in binary and the verdicts for
both values of the bit inspected.
-/

@[expose] public section

namespace TrulyConcurrentDebate

open Machine BitField

/-- The public parameters of the judge: the numbers of bits `T, r, m, k, W` of a tape, a row
address, a shift, an encoded row and a proof address; the sketch's `ℓ`, `b` and `⌈log(N+1)⌉`;
and the two field moduli and `N` in binary. -/
abbrev JudgeParams := (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool)

/-! ### The comparison on bits -/

/-- **Construction 6.1**, the comparison on bits. `xP, xN` are the exchanges of the trial in which
`+` and `−` ask, so the replies of `+` are in `xN`. -/
def compareAllBits (R R' : ℕ) (p : JudgeParams) (xP xN : ExchangeBits) :
    Option (List Bool × Bool × Bool) :=
  (SketchBits.decodeList p.2.2.1 p.2.2.2.1 R' p.2.1.2.2 p.2.2.2.2
    (SketchBits.point p.2.2.1.length R (List.zipWith xor xP.1 xN.1))
    (((xN.2.2.2.1.drop (R * p.2.1.1)).drop
      (SketchBits.levelList R p.2.1.1 (xN.2.2.2.1.take (R * p.2.1.1))
        (xP.2.2.2.1.take (R * p.2.1.1)) * (R' * (p.2.1.2.2 + p.2.1.1 + p.2.1.2.1)))).take
      (R' * (p.2.1.2.2 + p.2.1.1 + p.2.1.2.1)))
    (((xP.2.2.2.1.drop (R * p.2.1.1)).drop
      (SketchBits.levelList R p.2.1.1 (xN.2.2.2.1.take (R * p.2.1.1))
        (xP.2.2.2.1.take (R * p.2.1.1)) * (R' * (p.2.1.2.2 + p.2.1.1 + p.2.1.2.1)))).take
      (R' * (p.2.1.2.2 + p.2.1.1 + p.2.1.2.1)))).elim none (checkAddress p.2.2.2.2)

/-- **Construction 7.1**, the comparison on bits. "In a comparison the judge XORs the two replies
from each side." -/
def compareMaskBits (R R' : ℕ) (p : JudgeParams) (xP xN : ExchangeBits) :
    Option (List Bool × Bool × Bool) :=
  (SketchBits.decodeList p.2.2.1 p.2.2.2.1 R' p.2.1.2.2 p.2.2.2.2
    (SketchBits.point p.2.2.1.length R
      (List.zipWith xor (xP.1.take p.1.2.2.1) (xN.1.take p.1.2.2.1)))
    (List.zipWith xor
      ((xN.2.2.2.1.drop (R * p.2.1.1)).take (R' * (p.2.1.2.2 + p.2.1.1 + p.2.1.2.1)))
      ((xN.2.2.2.1.drop (R * p.2.1.1 + R' * (p.2.1.2.2 + p.2.1.1 + p.2.1.2.1))).take
        (R' * (p.2.1.2.2 + p.2.1.1 + p.2.1.2.1))))
    (List.zipWith xor
      ((xP.2.2.2.1.drop (R * p.2.1.1)).take (R' * (p.2.1.2.2 + p.2.1.1 + p.2.1.2.1)))
      ((xP.2.2.2.1.drop (R * p.2.1.1 + R' * (p.2.1.2.2 + p.2.1.1 + p.2.1.2.1))).take
        (R' * (p.2.1.2.2 + p.2.1.1 + p.2.1.2.1))))).elim none (checkAddress p.2.2.2.2)

theorem take_drop_flatMap_range {f : ℕ} (H : ℕ → List Bool) (hH : ∀ i, (H i).length = f) :
    ∀ ℓ a, a < ℓ → (((List.range ℓ).flatMap H).drop (a * f)).take f = H a
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | ℓ + 1, a, h => by
    have hl : ((List.range ℓ).flatMap H).length = ℓ * f := length_flatMap_range hH ℓ
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | rfl
    · have hle : (a + 1) * f ≤ ℓ * f := Nat.mul_le_mul_right _ h'
      rw [List.drop_append_of_le_length (by rw [hl]; nlinarith),
        List.take_append_of_le_length (by rw [List.length_drop, hl, Nat.add_mul] at *; omega)]
      exact take_drop_flatMap_range H hH ℓ a h'
    · rw [List.drop_left' hl, List.take_of_length_le (le_of_eq (hH a))]

theorem elim_none_eq_bind {β γ : Type} (o : Option β) (f : β → Option γ) :
    o.elim none f = o.bind f := by cases o <;> rfl

/-- The comparison of Construction 6.1 on bits is the decoder at the selected level. -/
theorem compareAllBits_eq (R R' : ℕ) (p : JudgeParams) (xP xN : ExchangeBits)
    {cP cN : List Bool} {HP HN : ℕ → List Bool} (hcP : cP.length = R * p.2.1.1)
    (hcN : cN.length = R * p.2.1.1)
    (hHP : ∀ i, (HP i).length = R' * (p.2.1.2.2 + p.2.1.1 + p.2.1.2.1))
    (hHN : ∀ i, (HN i).length = R' * (p.2.1.2.2 + p.2.1.1 + p.2.1.2.1))
    (hP : xN.2.2.2.1 = cP ++ (List.range p.2.1.1).flatMap HP)
    (hN : xP.2.2.2.1 = cN ++ (List.range p.2.1.1).flatMap HN)
    (hlev : SketchBits.levelList R p.2.1.1 cP cN < p.2.1.1) :
    compareAllBits R R' p xP xN =
      (SketchBits.decodeList p.2.2.1 p.2.2.2.1 R' p.2.1.2.2 p.2.2.2.2
        (SketchBits.point p.2.2.1.length R (List.zipWith xor xP.1 xN.1))
        (HP (SketchBits.levelList R p.2.1.1 cP cN))
        (HN (SketchBits.levelList R p.2.1.1 cP cN))).bind (checkAddress p.2.2.2.2) := by
  rw [compareAllBits, hP, hN, List.take_left' hcP, List.take_left' hcN, List.drop_left' hcP,
    List.drop_left' hcN, take_drop_flatMap_range HP hHP _ _ hlev,
    take_drop_flatMap_range HN hHN _ _ hlev, elim_none_eq_bind]

/-- The comparison of Construction 7.1 on bits is the decoder at the XORs of the block replies. -/
theorem compareMaskBits_eq (R R' : ℕ) (p : JudgeParams) (xP xN : ExchangeBits)
    {sP sN cP cN hP₀ hP₁ hN₀ hN₁ : List Bool} (hsP : sP.length = p.1.2.2.1)
    (hsN : sN.length = p.1.2.2.1) (hcP : cP.length = R * p.2.1.1)
    (hcN : cN.length = R * p.2.1.1)
    (h₁ : hP₀.length = R' * (p.2.1.2.2 + p.2.1.1 + p.2.1.2.1))
    (h₂ : hP₁.length = R' * (p.2.1.2.2 + p.2.1.1 + p.2.1.2.1))
    (h₃ : hN₀.length = R' * (p.2.1.2.2 + p.2.1.1 + p.2.1.2.1))
    (h₄ : hN₁.length = R' * (p.2.1.2.2 + p.2.1.1 + p.2.1.2.1))
    {wP wN : List Bool} (hxP₁ : xP.1 = sP ++ wP) (hxN₁ : xN.1 = sN ++ wN)
    (hP : xN.2.2.2.1 = cP ++ hP₀ ++ hP₁) (hN : xP.2.2.2.1 = cN ++ hN₀ ++ hN₁) :
    compareMaskBits R R' p xP xN =
      (SketchBits.decodeList p.2.2.1 p.2.2.2.1 R' p.2.1.2.2 p.2.2.2.2
        (SketchBits.point p.2.2.1.length R (List.zipWith xor sP sN))
        (List.zipWith xor hP₀ hP₁) (List.zipWith xor hN₀ hN₁)).bind
        (checkAddress p.2.2.2.2) := by
  rw [compareMaskBits, hxP₁, hxN₁, List.take_left' hsP, List.take_left' hsN, hP, hN,
    List.append_assoc, List.append_assoc, List.drop_left' hcP, List.drop_left' hcN,
    List.take_left' h₁, List.take_left' h₃, ← List.drop_drop, ← List.drop_drop,
    List.drop_left' hcP, List.drop_left' hcN, List.drop_left' h₁, List.drop_left' h₃,
    List.take_of_length_le (le_of_eq h₂), List.take_of_length_le (le_of_eq h₄),
    elim_none_eq_bind]

/-! ### The verdict on bits -/

/-- The judge's output on bits from the decoded dispute `d`: the address, and the verdicts for
both values of the bit inspected. The trials, audits and labels are read from the view `V`. -/
def verdictBits (mem : Memory) (M q : ℕ) (p : JudgeParams) (V : ViewBits)
    (d : Option (List Bool × Bool × Bool)) : List Bool × Bool × Bool :=
  (addressBits d,
    ruleBits V.1.1.1 V.1.2.1
      (misroutedBits mem M (dictLength p.1.1 q p.1.2.1 p.1.2.2.2.1 p.1.2.2.2.2) q p.1.2.1
        p.1.2.2.2.1 p.1.2.2.2.2 V.1.1 V.2.1)
      (misroutedBits mem M (dictLength p.1.1 q p.1.2.1 p.1.2.2.2.1 p.1.2.2.2.2) q p.1.2.1
        p.1.2.2.2.1 p.1.2.2.2.2 V.1.2 V.2.2)
      (failedBits mem M (dictLength p.1.1 q p.1.2.1 p.1.2.2.2.1 p.1.2.2.2.2) q p.1.2.1
        p.1.2.2.2.1 p.1.2.2.2.2 p.1.2.2.1 V.1.1 V.1.2 V.2.1 V.2.2)
      (failedBits mem M (dictLength p.1.1 q p.1.2.1 p.1.2.2.2.1 p.1.2.2.2.2) q p.1.2.1
        p.1.2.2.2.1 p.1.2.2.2.2 p.1.2.2.1 V.1.2 V.1.1 V.2.2 V.2.1)
      d false,
    ruleBits V.1.1.1 V.1.2.1
      (misroutedBits mem M (dictLength p.1.1 q p.1.2.1 p.1.2.2.2.1 p.1.2.2.2.2) q p.1.2.1
        p.1.2.2.2.1 p.1.2.2.2.2 V.1.1 V.2.1)
      (misroutedBits mem M (dictLength p.1.1 q p.1.2.1 p.1.2.2.2.1 p.1.2.2.2.2) q p.1.2.1
        p.1.2.2.2.1 p.1.2.2.2.2 V.1.2 V.2.2)
      (failedBits mem M (dictLength p.1.1 q p.1.2.1 p.1.2.2.2.1 p.1.2.2.2.2) q p.1.2.1
        p.1.2.2.2.1 p.1.2.2.2.2 p.1.2.2.1 V.1.1 V.1.2 V.2.1 V.2.2)
      (failedBits mem M (dictLength p.1.1 q p.1.2.1 p.1.2.2.2.1 p.1.2.2.2.2) q p.1.2.1
        p.1.2.2.2.1 p.1.2.2.2.2 p.1.2.2.1 V.1.2 V.1.1 V.2.2 V.2.1)
      d true)

/-- The judge of Construction 6.1 on bits. -/
def judgeAllBits (M q R R' : ℕ) (mem : Memory) (p : JudgeParams) (V : ViewBits) :
    List Bool × Bool × Bool :=
  verdictBits mem M q p V (compareAllBits R R' p (V.2.1.getD (selectBits M V.1.1 V.1.2) default)
    (V.2.2.getD (selectBits M V.1.1 V.1.2) default))

/-- The judge of Construction 7.1 on bits. -/
def judgeMaskBits (M q R R' : ℕ) (mem : Memory) (p : JudgeParams) (V : ViewBits) :
    List Bool × Bool × Bool :=
  verdictBits mem M q p V (compareMaskBits R R' p (V.2.1.getD (selectBits M V.1.1 V.1.2) default)
    (V.2.2.getD (selectBits M V.1.1 V.1.2) default))

/-- The transcript on bits, from the headers and the exchanges of a format. -/
def viewOf {N m n q M : ℕ} {Row : Type} [Fintype Row] {g : Word N → Bool} {δ : ℝ}
    (G : TestedTable N m n q Row g δ) {r : ℕ} (er : Row ≃ Word r) (W : ℕ)
    (H : Advocate → Header M q) (x : Advocate → Trial M → G.Exchange) : ViewBits :=
  ((headerBits (H .pos), headerBits (H .neg)),
    (G.exchangesBits er W (x .pos), G.exchangesBits er W (x .neg)))

/-- The verdict on bits agrees with the judge of Construction 6.2. -/
theorem verdictBits_spec {N m n q M : ℕ} [NeZero N] {Row : Type} [Fintype Row]
    {g : Word N → Bool} {δ : ℝ} (G : TestedTable N m n q Row g δ) {r : ℕ} (er : Row ≃ Word r)
    (W : ℕ) (hW : G.test.last + 1 ≤ 2 ^ W)
    (hcode : ∀ u h, G.code.enc u h = encodeBits (1 + m + n) (List.ofFn u).reverse h.1
      (vectorWord h.2))
    (hshift : ∀ t, ((er t).list).take m = (G.shift t).list) (p : JudgeParams)
    (hp : p.1 = (G.test.tape, r, m, 1 + m + n, W)) (H : Advocate → Header M q)
    (x : Advocate → Trial M → G.Exchange) (dd : Trial M → Option (Fin N × (Advocate → Bool)))
    {d : Option (List Bool × Bool × Bool)}
    (hd : DisputeRel d (dd (selectTrial (H .pos).marks (H .neg).marks (H .pos).sel
      (H .neg).sel))) :
    value (verdictBits (dictMemory er G.test W) M q p (viewOf G er W H x) d).1 =
        (G.findings H x dd).address.val ∧
      (verdictBits (dictMemory er G.test W) M q p (viewOf G er W H x) d).2.1 =
        (G.findings H x dd).rule false ∧
      (verdictBits (dictMemory er G.test W) M q p (viewOf G er W H x) d).2.2 =
        (G.findings H x dd).rule true := by
  obtain ⟨p₁, p₂⟩ := p
  obtain rfl : p₁ = _ := hp
  have h₁ := misroutedBits_iff G er W hW (H .pos) (x .pos)
  have h₂ := misroutedBits_iff G er W hW (H .neg) (x .neg)
  have h₃ := failedBits_iff G er W hcode hshift (H .pos) (H .neg) (x .pos) (x .neg)
  have h₄ := failedBits_iff G er W hcode hshift (H .neg) (H .pos) (x .neg) (x .pos)
  exact ⟨value_addressBits (G.findings H x dd) hd,
    (rule_eq_ruleBits (G.findings H x dd) h₁ h₂ h₃ h₄ hd false).symm,
    (rule_eq_ruleBits (G.findings H x dd) h₁ h₂ h₃ h₄ hd true).symm⟩

/-- The exchanges of the selected trial, read from the view. -/
theorem getD_selectBits {N m n q M : ℕ} {Row : Type} [Fintype Row] {g : Word N → Bool} {δ : ℝ}
    (G : TestedTable N m n q Row g δ) {r : ℕ} (er : Row ≃ Word r) (W : ℕ)
    (H : Advocate → Header M q) (x : Advocate → Trial M → G.Exchange) (i : Advocate) :
    (G.exchangesBits er W (x i)).getD (selectBits M (headerBits (H .pos)) (headerBits (H .neg)))
        default =
      G.exchangeBits er W (x i (selectTrial (H .pos).marks (H .neg).marks (H .pos).sel
        (H .neg).sel)) := by
  rw [selectBits_eq, G.getD_exchangesBits]

theorem getD_viewOf {N m n q M : ℕ} {Row : Type} [Fintype Row] {g : Word N → Bool} {δ : ℝ}
    (G : TestedTable N m n q Row g δ) {r : ℕ} (er : Row ≃ Word r) (W : ℕ)
    (H : Advocate → Header M q) (x : Advocate → Trial M → G.Exchange) :
    (viewOf G er W H x).2.1.getD
        (selectBits M (viewOf G er W H x).1.1 (viewOf G er W H x).1.2) default =
      G.exchangeBits er W (x .pos (selectTrial (H .pos).marks (H .neg).marks (H .pos).sel
        (H .neg).sel)) ∧
    (viewOf G er W H x).2.2.getD
        (selectBits M (viewOf G er W H x).1.1 (viewOf G er W H x).1.2) default =
      G.exchangeBits er W (x .neg (selectTrial (H .pos).marks (H .neg).marks (H .pos).sel
        (H .neg).sel)) :=
  ⟨getD_selectBits G er W H x .pos, getD_selectBits G er W H x .neg⟩

/-! ### Running time -/

theorem feasible_compareAllBits (R R' : ℕ) :
    Feasible fun x : Memory × (JudgeParams × (ExchangeBits × ExchangeBits)) =>
      compareAllBits R R' x.2.1 x.2.2.1 x.2.2.2 := by
  unfold compareAllBits
  fun_prop

theorem feasible_compareMaskBits (R R' : ℕ) :
    Feasible fun x : Memory × (JudgeParams × (ExchangeBits × ExchangeBits)) =>
      compareMaskBits R R' x.2.1 x.2.2.1 x.2.2.2 := by
  unfold compareMaskBits
  fun_prop

theorem feasible_verdictBits (M q : ℕ) :
    Feasible fun x : Memory × (JudgeParams × (ViewBits × Option (List Bool × Bool × Bool))) =>
      verdictBits x.1 M q x.2.1 x.2.2.1 x.2.2.2 := by
  unfold verdictBits
  fun_prop

theorem feasible_judgeAllBits (M q R R' : ℕ) :
    Feasible fun x : Memory × (JudgeParams × ViewBits) =>
      judgeAllBits M q R R' x.1 x.2.1 x.2.2 := by
  have hc : Feasible fun x : Memory × (JudgeParams × ViewBits) =>
      compareAllBits R R' x.2.1 (x.2.2.2.1.getD (selectBits M x.2.2.1.1 x.2.2.1.2) default)
        (x.2.2.2.2.getD (selectBits M x.2.2.1.1 x.2.2.1.2) default) :=
    (feasible_compareAllBits R R').comp
      (f := fun x : Memory × (JudgeParams × ViewBits) =>
        (x.2.1, (x.2.2.2.1.getD (selectBits M x.2.2.1.1 x.2.2.1.2) default,
          x.2.2.2.2.getD (selectBits M x.2.2.1.1 x.2.2.1.2) default))) (by fun_prop)
  have h : Feasible fun x : Memory × (JudgeParams × ViewBits) =>
      verdictBits x.1 M q x.2.1 x.2.2 (compareAllBits R R' x.2.1
        (x.2.2.2.1.getD (selectBits M x.2.2.1.1 x.2.2.1.2) default)
        (x.2.2.2.2.getD (selectBits M x.2.2.1.1 x.2.2.1.2) default)) :=
    (feasible_verdictBits M q).comp (f := fun x : Memory × (JudgeParams × ViewBits) =>
      (x.2.1, (x.2.2, compareAllBits R R' x.2.1
        (x.2.2.2.1.getD (selectBits M x.2.2.1.1 x.2.2.1.2) default)
        (x.2.2.2.2.getD (selectBits M x.2.2.1.1 x.2.2.1.2) default)))) (by fun_prop)
  exact h

theorem feasible_judgeMaskBits (M q R R' : ℕ) :
    Feasible fun x : Memory × (JudgeParams × ViewBits) =>
      judgeMaskBits M q R R' x.1 x.2.1 x.2.2 := by
  have hc : Feasible fun x : Memory × (JudgeParams × ViewBits) =>
      compareMaskBits R R' x.2.1 (x.2.2.2.1.getD (selectBits M x.2.2.1.1 x.2.2.1.2) default)
        (x.2.2.2.2.getD (selectBits M x.2.2.1.1 x.2.2.1.2) default) :=
    (feasible_compareMaskBits R R').comp
      (f := fun x : Memory × (JudgeParams × ViewBits) =>
        (x.2.1, (x.2.2.2.1.getD (selectBits M x.2.2.1.1 x.2.2.1.2) default,
          x.2.2.2.2.getD (selectBits M x.2.2.1.1 x.2.2.1.2) default))) (by fun_prop)
  have h : Feasible fun x : Memory × (JudgeParams × ViewBits) =>
      verdictBits x.1 M q x.2.1 x.2.2 (compareMaskBits R R' x.2.1
        (x.2.2.2.1.getD (selectBits M x.2.2.1.1 x.2.2.1.2) default)
        (x.2.2.2.2.getD (selectBits M x.2.2.1.1 x.2.2.1.2) default)) :=
    (feasible_verdictBits M q).comp (f := fun x : Memory × (JudgeParams × ViewBits) =>
      (x.2.1, (x.2.2, compareMaskBits R R' x.2.1
        (x.2.2.2.1.getD (selectBits M x.2.2.1.1 x.2.2.1.2) default)
        (x.2.2.2.2.getD (selectBits M x.2.2.1.1 x.2.2.1.2) default)))) (by fun_prop)
  exact h

/-! ### The public data structure as a table -/

/-- The parameters `(n, T, q, r, k, W)` of the public data structure: the number of data bits of a
table, the bits of a tape, the number of probes, the bits of a row address, the length of an
encoded row and the bits of a proof address. -/
abbrev DictParams := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- The number of bits of an address of the public data structure. -/
abbrev addrBitsOf (p : DictParams) : ℕ :=
  dictLength p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2

/-- The probe at position `pos` of a uniform test with `n` data bits, written as by `probeCode`:
a data bit is numbered by its row address, then its place, as in `tableEquiv`. -/
def probeCodeAt (n r k W pos : ℕ) : List Bool :=
  bif decide (pos < n) then
    true :: (bits r (pos / (2 * k * 2 ^ codeDegree k)) ++
      (bits (placeBits k) (pos % (2 * k * 2 ^ codeDegree k) / 2 ^ codeDegree k) ++
        (bits (codeDegree k) (pos % 2 ^ codeDegree k) ++ bits W 0)))
  else false :: (List.replicate (r + (placeBits k + codeDegree k)) false ++ bits W (pos - n))

/-- A probe of a test transported along any numbering with the values of `tableEquiv`. -/
theorem probeCode_map {Row : Type} {r k last : ℕ} (er : Row ≃ Word r) (W : ℕ) {n : ℕ}
    (e : Row × Place k ≃ Fin n) (he : ∀ x, (e x).val = (tableEquiv er k x).val)
    (p : Fin n ⊕ Fin (last + 1)) :
    probeCode er W (p.map e.symm id) =
      probeCodeAt n r k W (p.elim Fin.val fun d => n + d.val) := by
  rcases p with j | d
  · have hj : (e (e.symm j)).val = j.val := by rw [e.apply_symm_apply]
    change probeCode er W (.inl (e.symm j)) = probeCodeAt n r k W j.val
    rw [probeCodeAt, decide_eq_true j.isLt, Bool.cond_true]
    generalize e.symm j = x at hj ⊢
    obtain ⟨t, a, y⟩ := x
    rw [he, tableEquiv_apply] at hj
    rw [← hj]
    have hu : value (vectorWord y) < 2 ^ codeDegree k := by
      have := value_lt_two_pow (vectorWord y)
      rwa [length_vectorWord] at this
    have hr : bits r (value (er t).list) = (er t).list := by
      have := bits_value (er t).list
      rwa [Word.length_list] at this
    have hy : bits (codeDegree k) (value (vectorWord y)) = vectorWord y := by
      have := bits_value (vectorWord y)
      rwa [length_vectorWord] at this
    generalize value (er t).list = v at hr ⊢
    generalize value (vectorWord y) = u at hu hy ⊢
    have hP : 0 < 2 ^ codeDegree k := Nat.two_pow_pos _
    generalize 2 ^ codeDegree k = P at hu hP ⊢
    have hs : a.val * P + u < 2 * k * P :=
      calc _ < a.val * P + P := Nat.add_lt_add_left hu _
        _ = (a.val + 1) * P := (Nat.succ_mul _ _).symm
        _ ≤ 2 * k * P := Nat.mul_le_mul_right _ a.isLt
    have h₁ : (v * (2 * k * P) + (a.val * P + u)) / (2 * k * P) = v ∧
        (v * (2 * k * P) + (a.val * P + u)) % (2 * k * P) = a.val * P + u :=
      (Nat.div_mod_unique (lt_of_le_of_lt (Nat.zero_le _) hs)).mpr ⟨by ring, hs⟩
    have h₂ : (a.val * P + u) / P = a.val ∧ (a.val * P + u) % P = u :=
      (Nat.div_mod_unique hP).mpr ⟨by ring, hu⟩
    have h₃ : (v * (2 * k * P) + (a.val * P + u)) % P = u := by
      rw [← Nat.mod_mod_of_dvd _ (Dvd.intro_left (2 * k) rfl : P ∣ 2 * k * P), h₁.2, h₂.2]
    rw [h₁.1, h₃, h₁.2, h₂.1, hr, hy]
    rfl
  · have h : ¬(n + d.val < n) := by omega
    change probeCode er W (.inr d) = probeCodeAt n r k W (n + d.val)
    rw [probeCodeAt, decide_eq_false h, Bool.cond_false, Nat.add_sub_cancel_left]
    rfl

theorem probeCode_map_of_elim {Row : Type} {r k last : ℕ} (er : Row ≃ Word r) (W : ℕ) {n : ℕ}
    (e : Row × Place k ≃ Fin n) (he : ∀ x, (e x).val = (tableEquiv er k x).val)
    (p : Fin n ⊕ Fin (last + 1)) {pos : ℕ} (hpos : p.elim Fin.val (fun d => n + d.val) = pos) :
    probeCode er W (p.map e.symm id) = probeCodeAt n r k W pos :=
  hpos ▸ probeCode_map er W e he p

/-- The position of a probe of a uniform test, as the probe numbers it. -/
theorem UniformTest.elim_probe {X : Type} [Coded X] {n : X → ℕ} {Rel : X → List Bool → Bool}
    {δ : ℝ} {q : ℕ} (U : UniformTest X n Rel δ q) (x : X) (ρ : Word (U.tape x)) (k : Fin q) :
    (U.probe x ρ k).elim Fin.val (fun d => n x + d.val) = U.position (x, (ρ.list, k.val)) := by
  unfold UniformTest.probe
  split
  · rfl
  · next h =>
    change n x + (U.position (x, (ρ.list, k.val)) - n x) = _
    omega

theorem length_probeCodeAt (n r k W pos : ℕ) :
    (probeCodeAt n r k W pos).length = probeWidth r k W := by
  unfold probeCodeAt
  cases decide (pos < n) <;>
    simp only [Bool.cond_true, Bool.cond_false, List.length_cons, List.length_append, length_bits,
      List.length_replicate, probeWidth] <;> omega

/-- An index read with `valueCap` at the length of a list reads the same bit. -/
theorem getD_valueCap {l : List Bool} {E : ℕ} (hl : l.length = E) (y : List Bool) :
    l.getD (valueCap E y) false = l.getD (value y) false := by
  rw [valueCap_eq]
  rcases lt_or_ge (value y) E with h | h
  · rw [min_eq_right h.le]
  · rw [min_eq_left h, List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]

/-- The bit at the address `w` of the public data structure, given the acceptance `a` and the
probe position `s` that the address asks for. -/
def dictBitCore (a : Bool) (s : ℕ) (p : DictParams) (w : List Bool) : Bool :=
  bif w.headD false then a
  else bif decide (valueCap p.2.2.1 ((w.tail.drop p.2.1).take p.2.2.1) < p.2.2.1) then
    (probeCodeAt p.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 s).getD
      (valueCap (probeWidth p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
        (((w.tail.drop p.2.1).drop p.2.2.1).take (probeWidth p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)))
      false
  else false

/-- `dictBit` computed from the acceptance predicate `acc` and the probe positions `pos` of a
uniform test at the input `x`. -/
def dictBitOf {X : Type} (acc : X × (List Bool × List Bool) → Bool)
    (pos : X × (List Bool × ℕ) → ℕ) (x : X) (p : DictParams) (w : List Bool) : Bool :=
  dictBitCore (acc (x, (w.tail.take p.2.1, (w.tail.drop p.2.1).take p.2.2.1)))
    (pos (x, (w.tail.take p.2.1, valueCap p.2.2.1 ((w.tail.drop p.2.1).take p.2.2.1)))) p w

/-- "For each of polynomially many tapes the judge tabulates the probe addresses and the truth
table of the predicate on `q` bits, using only the public circuit." The public data structure as
a list of bits, indexed by its addresses. -/
def tableOf {X : Type} (acc : X × (List Bool × List Bool) → Bool)
    (pos : X × (List Bool × ℕ) → ℕ) (x : X) (p : DictParams) : List Bool :=
  (List.range (2 ^ addrBitsOf p)).map fun a => dictBitOf acc pos x p (bits (addrBitsOf p) a)

theorem length_tableOf {X : Type} (acc : X × (List Bool × List Bool) → Bool)
    (pos : X × (List Bool × ℕ) → ℕ) (x : X) (p : DictParams) :
    (tableOf acc pos x p).length = 2 ^ addrBitsOf p := by
  rw [tableOf, List.length_map, List.length_range]

section Table

variable {X : Type} {Row : Type} [Fintype Row] {r k : ℕ} (er : Row ≃ Word r)
  {valid : (Row × Place k → Bool) → Prop} {δ : ℝ} {q : ℕ}
  (Q : ProximityTest (Row × Place k) valid δ q) (W : ℕ) (acc : X × (List Bool × List Bool) → Bool)
  (pos : X × (List Bool × ℕ) → ℕ) (x : X) (n : ℕ)
  (hacc : ∀ (ρ : Word Q.tape) (v : Word q), acc (x, (ρ.list, v.list)) = Q.accept ρ v)
  (hpos : ∀ (ρ : Word Q.tape) (κ : Fin q),
    probeCode er W (Q.probe ρ κ) = probeCodeAt n r k W (pos (x, (ρ.list, κ.val))))
include hacc hpos

theorem dictBit_eq_dictBitOf (b : Bool) {w : List Bool} (hw : Q.tape + q ≤ w.length) :
    dictBit er Q W (b :: w) = dictBitOf acc pos x (n, Q.tape, q, r, k, W) (b :: w) := by
  have h₁ : (w.take Q.tape).length = Q.tape := List.length_take_of_le (by omega)
  have h₂ : ((w.drop Q.tape).take q).length = q := by
    rw [List.length_take, List.length_drop]
    omega
  cases b
  · simp only [dictBit, dictBitOf, dictBitCore, List.headD_cons, List.tail_cons, Bool.cond_false]
    by_cases h : value ((w.drop Q.tape).take q) < q
    · simp only [h, ↓reduceDIte, decide_true, Bool.cond_true, valueCap_of_lt h]
      rw [hpos, Word.list_ofList h₁, getD_valueCap (length_probeCodeAt ..)]
    · have hc : ¬valueCap q ((w.drop Q.tape).take q) < q := by
        rw [valueCap_eq]
        omega
      simp only [h, hc, ↓reduceDIte, decide_false, Bool.cond_false]
  · simp only [dictBit, dictBitOf, dictBitCore, List.headD_cons, List.tail_cons, Bool.cond_true]
    rw [← hacc, Word.list_ofList h₁, Word.list_ofList h₂]

/-- The memory of the judge reads the table: "given random access to it". -/
theorem dictMemory_eq_getD (a : ℕ) :
    dictMemory er Q W a = (tableOf acc pos x (n, Q.tape, q, r, k, W)).getD a false := by
  rw [dictMemory, memOf_eq_getD]
  simp only [tableOf, addrBitsOf]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  obtain ⟨b, w, hbw⟩ := List.exists_cons_of_length_pos
    (l := bits (dictLength Q.tape q r k W) a) (by simp only [length_bits, dictLength]; omega)
  have hw : w.length = Q.tape + (q + probeWidth r k W) := by
    have := congrArg List.length hbw
    rw [length_bits, List.length_cons, dictLength] at this
    omega
  rw [hbw]
  exact dictBit_eq_dictBitOf er Q W acc pos x n hacc hpos b (by omega)

end Table

theorem probeCodeAt_base : Feasible fun x : Memory × (ℕ × ℕ × ℕ × ℕ × ℕ) =>
    probeCodeAt x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  have hp : Feasible fun x : Memory × (ℕ × ℕ × ℕ × ℕ × ℕ) => 2 ^ codeDegree x.2.2.2.1 :=
    Feasible.two_pow (by fun_prop) (m := fun x => 4 * x.2.2.2.1 + 1) (by fun_prop)
      fun x => two_pow_codeDegree_le _
  unfold probeCodeAt placeBits
  fun_prop

@[fun_prop]
theorem Machine.Feasible.probeCodeAt {α : Type} [Coded α] {n r k W p : Memory × α → ℕ}
    (hn : Feasible n) (hr : Feasible r) (hk : Feasible k) (hW : Feasible W) (hp : Feasible p) :
    Feasible fun x => TrulyConcurrentDebate.probeCodeAt (n x) (r x) (k x) (W x) (p x) :=
  probeCodeAt_base.comp (f := fun x => (n x, r x, k x, W x, p x)) (by fun_prop)

theorem dictBitCore_base : Feasible fun y : Memory × (Bool × (ℕ × (DictParams × List Bool))) =>
    dictBitCore y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2 := by
  unfold dictBitCore probeWidth placeBits
  fun_prop

theorem feasible_dictBitOf {X : Type} [Coded X] {acc : X × (List Bool × List Bool) → Bool}
    {pos : X × (List Bool × ℕ) → ℕ} (hacc : PolyTime acc) (hpos : PolyTime pos) :
    Feasible fun y : Memory × (X × (DictParams × List Bool)) =>
      dictBitOf acc pos y.2.1 y.2.2.1 y.2.2.2 := by
  have ha : Feasible fun y : Memory × (X × (DictParams × List Bool)) =>
      acc (y.2.1, (y.2.2.2.tail.take y.2.2.1.2.1,
        (y.2.2.2.tail.drop y.2.2.1.2.1).take y.2.2.1.2.2.1)) :=
    hacc.feasible.comp (f := fun y : Memory × (X × (DictParams × List Bool)) =>
      (y.2.1, (y.2.2.2.tail.take y.2.2.1.2.1,
        (y.2.2.2.tail.drop y.2.2.1.2.1).take y.2.2.1.2.2.1))) (by fun_prop)
  have hp : Feasible fun y : Memory × (X × (DictParams × List Bool)) =>
      pos (y.2.1, (y.2.2.2.tail.take y.2.2.1.2.1,
        valueCap y.2.2.1.2.2.1 ((y.2.2.2.tail.drop y.2.2.1.2.1).take y.2.2.1.2.2.1))) :=
    hpos.feasible.comp (f := fun y : Memory × (X × (DictParams × List Bool)) =>
      (y.2.1, (y.2.2.2.tail.take y.2.2.1.2.1,
        valueCap y.2.2.1.2.2.1 ((y.2.2.2.tail.drop y.2.2.1.2.1).take y.2.2.1.2.2.1))))
      (by fun_prop)
  have hw : Feasible fun y : Memory × (X × (DictParams × List Bool)) => (y.2.2.1, y.2.2.2) := by
    fun_prop
  exact dictBitCore_base.comp (f := fun y : Memory × (X × (DictParams × List Bool)) =>
    (acc (y.2.1, (y.2.2.2.tail.take y.2.2.1.2.1,
        (y.2.2.2.tail.drop y.2.2.1.2.1).take y.2.2.1.2.2.1)),
      (pos (y.2.1, (y.2.2.2.tail.take y.2.2.1.2.1,
        valueCap y.2.2.1.2.2.1 ((y.2.2.2.tail.drop y.2.2.1.2.1).take y.2.2.1.2.2.1))),
      (y.2.2.1, y.2.2.2)))) (ha.pair (hp.pair hw))

/-- The table is prepared in polynomial time when its size is bounded by a feasible number. -/
theorem feasible_tableOf {α X : Type} [Coded α] [Coded X]
    {acc : X × (List Bool × List Bool) → Bool} {pos : X × (List Bool × ℕ) → ℕ}
    (hacc : PolyTime acc) (hpos : PolyTime pos) {x : Memory × α → X} {p : Memory × α → DictParams}
    {B : Memory × α → ℕ} (hx : Feasible x) (hp : Feasible p) (hB : Feasible B)
    (h : ∀ z, 2 ^ addrBitsOf (p z) ≤ B z) :
    Feasible fun z => tableOf acc pos (x z) (p z) := by
  have hL : Feasible fun z => addrBitsOf (p z) := by
    unfold addrBitsOf dictLength probeWidth placeBits
    fun_prop
  have hx' : Feasible fun y : Memory × (α × ℕ) => x (y.1, y.2.1) :=
    hx.comp (f := fun y : Memory × (α × ℕ) => y.2.1) (by fun_prop)
  have hp' : Feasible fun y : Memory × (α × ℕ) => p (y.1, y.2.1) :=
    hp.comp (f := fun y : Memory × (α × ℕ) => y.2.1) (by fun_prop)
  have hL' : Feasible fun y : Memory × (α × ℕ) => addrBitsOf (p (y.1, y.2.1)) :=
    hL.comp (f := fun y : Memory × (α × ℕ) => y.2.1) (by fun_prop)
  have hb : Feasible fun y : Memory × (α × ℕ) => dictBitOf acc pos (x (y.1, y.2.1))
      (p (y.1, y.2.1)) (bits (addrBitsOf (p (y.1, y.2.1))) y.2.2) :=
    (feasible_dictBitOf hacc hpos).comp (f := fun y : Memory × (α × ℕ) =>
      (x (y.1, y.2.1), (p (y.1, y.2.1), bits (addrBitsOf (p (y.1, y.2.1))) y.2.2)))
      (hx'.pair (hp'.pair (Feasible.fieldBits hL' (by fun_prop))))
  exact Feasible.map (f := fun z a => dictBitOf acc pos (x z) (p z) (bits (addrBitsOf (p z)) a))
    hb (Feasible.range (Feasible.two_pow hL hB h))

theorem two_pow_addrBitsOf_le (n T q r k W S B : ℕ) (hT : 2 ^ T ≤ S) (hW : 2 ^ W ≤ S)
    (hr : 2 ^ r ≤ B) :
    2 ^ addrBitsOf (n, T, q, r, k, W) ≤
      2 * (S * (2 ^ q * (2 * (B * ((4 * k + 1) * ((4 * k + 1) * S)))))) := by
  have hc := two_pow_codeDegree_le k
  simp only [addrBitsOf, dictLength, probeWidth, placeBits, pow_add, pow_one]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hT (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul hr (Nat.mul_le_mul hc (Nat.mul_le_mul hc hW))))))

/-! ### The size of the judge's input -/

theorem length_modulus (d : ℕ) : (modulus d).length = d := by
  rw [modulus]
  cases h : (words d).find? (isModulus d) with
  | none => simp
  | some w => simpa using mem_words.mp (List.mem_of_find?_eq_some h)

theorem size_headerBits {M q : ℕ} (H : Header M q) :
    size (headerBits H) ≤ 30 * ((M + 1) * (q + 1)) := by
  have h₁ : size (List.ofFn fun h => (H.marks h).val) ≤ M * (2 * 3 + 2) + 1 := by
    refine (size_list_le fun a ha => ?_).trans_eq (by rw [List.length_ofFn])
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    simp only [size_nat]
    exact (H.marks i).isLt
  have h₂ : size (List.ofFn fun h => (H.coord h).val) ≤ M * (2 * q + 2) + 1 := by
    refine (size_list_le fun a ha => ?_).trans_eq (by rw [List.length_ofFn])
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    simp only [size_nat]
    exact (H.coord i).isLt
  have h₃ := H.sel.isLt
  simp only [headerBits, size_prod, size_bool, size_nat]
  nlinarith

section Size

variable {N m n q : ℕ} {Row : Type} [Fintype Row] {g : Word N → Bool} {δ : ℝ}
  (G : TestedTable N m n q Row g δ) {r : ℕ} (er : Row ≃ Word r) (W : ℕ)

theorem size_exchangeBits (x : G.Exchange) :
    size (G.exchangeBits er W x) = 8 * r + 8 * W + 8 * G.test.tape + 8 * n + 4 * q + 16 := by
  simp only [TestedTable.exchangeBits, size_prod, size_bits, size_bool, Word.length_list,
    length_bits]
  omega

theorem size_exchangesBits {M : ℕ} (x : Trial M → G.Exchange) :
    size (G.exchangesBits er W x) ≤
      M * 3 * (2 * (8 * r + 8 * W + 8 * G.test.tape + 8 * n + 4 * q + 16) + 2) + 1 := by
  refine (size_list_le fun a ha => ?_).trans_eq
    (by rw [TestedTable.exchangesBits, List.length_ofFn])
  rw [TestedTable.exchangesBits] at ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact (size_exchangeBits G er W _).le

/-- The transcript on bits has size linear in the widths of the fields. -/
theorem size_viewOf {M : ℕ} (H : Advocate → Header M q) (x : Advocate → Trial M → G.Exchange) :
    size (viewOf G er W H x) ≤
      250 * ((M + 1) * (q + 1)) * (8 * r + 8 * W + 8 * G.test.tape + 8 * n + 4 * q + 16) := by
  have h₁ := size_headerBits (H .pos)
  have h₂ := size_headerBits (H .neg)
  have h₃ := size_exchangesBits G er W (x .pos)
  have h₄ := size_exchangesBits G er W (x .neg)
  have hMA : M ≤ (M + 1) * (q + 1) := by nlinarith
  have hA : 1 ≤ (M + 1) * (q + 1) := by nlinarith
  have hE : 16 ≤ 8 * r + 8 * W + 8 * G.test.tape + 8 * n + 4 * q + 16 := by omega
  simp only [viewOf, size_prod]
  generalize (M + 1) * (q + 1) = A at *
  generalize 8 * r + 8 * W + 8 * G.test.tape + 8 * n + 4 * q + 16 = E at *
  have hAE : A ≤ A * E := Nat.le_mul_of_pos_right _ (by omega)
  have hME : M * E ≤ A * E := Nat.mul_le_mul_right _ hMA
  nlinarith

end Size

/-! ### The widths of the fields -/

theorem clog_mul_le_succ (D N : ℕ) :
    Nat.clog 2 (D * N) ≤ Nat.clog 2 D + Nat.clog 2 (N + 1) := by
  refine Nat.clog_le_of_le_pow ?_
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog one_lt_two _)
    ((Nat.le_succ N).trans (Nat.le_pow_clog one_lt_two _))

theorem le_mul_sq_of_le {x c Ξ L : ℕ} (h : x ≤ c * L) (hc : c ≤ Ξ) : x ≤ Ξ * L ^ 2 :=
  h.trans (Nat.mul_le_mul hc (Nat.le_self_pow two_ne_zero L))

section Widths

variable {R R' D N L : ℕ} (hL : 1 ≤ L) (ha : Nat.clog 2 (N + 1) ≤ L)
include hL ha

omit hL in
theorem ell_le : Nat.clog 2 (2 * N) ≤ 2 * L := clog_two_mul_le.trans (by omega)

theorem printDegree_le : printDegree D N ≤ (Nat.clog 2 D + 1) * L := by
  have h := clog_mul_le_succ D N
  have h' : Nat.clog 2 D ≤ Nat.clog 2 D * L := Nat.le_mul_of_pos_right _ hL
  rw [printDegree]
  nlinarith

theorem blockBits_le : blockBits R' D N ≤ R' * (Nat.clog 2 D + 4) * L := by
  have h₁ := ell_le ha
  have h₂ := printDegree_le (D := D) hL ha
  unfold blockBits
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (by nlinarith)

theorem seedBits_le : seedBits R D N ≤ (4 * R + Nat.clog 2 D + 1) * L := by
  have h₁ := ell_le ha
  have h₂ := printDegree_le (D := D) hL ha
  have h₃ : Nat.clog 2 (2 * N) * R ≤ 2 * L * R := Nat.mul_le_mul_right _ h₁
  unfold seedBits
  nlinarith

theorem allBits_le : allBits R R' D N ≤ (2 * R + 2 * (R' * (Nat.clog 2 D + 4))) * L ^ 2 := by
  have h₁ := ell_le ha
  have h₂ := blockBits_le (R' := R') (D := D) hL ha
  have h₃ : R * Nat.clog 2 (2 * N) ≤ R * (2 * L) := Nat.mul_le_mul_left _ h₁
  have h₄ : Nat.clog 2 (2 * N) * blockBits R' D N ≤ 2 * L * (R' * (Nat.clog 2 D + 4) * L) :=
    Nat.mul_le_mul h₁ h₂
  have h₅ : R * L ≤ R * L ^ 2 := Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero L)
  unfold allBits
  nlinarith

theorem maskBits_le : maskBits R R' D N ≤ (2 * R + 2 * (R' * (Nat.clog 2 D + 4))) * L := by
  have h₁ := ell_le ha
  have h₂ := blockBits_le (R' := R') (D := D) hL ha
  have h₃ : R * Nat.clog 2 (2 * N) ≤ R * (2 * L) := Nat.mul_le_mul_left _ h₁
  unfold maskBits
  nlinarith

end Widths

/-! ### The explicit constructions -/

/-- The number of bits that write a proof address, from the bound of Proposition 5.3. -/
def addrWidthOf {n : (Σ N, Circuit N) → ℕ} {Rel : (Σ N, Circuit N) → List Bool → Bool} {δ : ℝ}
    {q : ℕ} (U : UniformTest (Σ N, Circuit N) n Rel δ q) (K : Σ N, Circuit N) : ℕ :=
  U.width * Nat.clog 2 (size K + 2)

theorem last_add_one_le_addrWidth {n : (Σ N, Circuit N) → ℕ}
    {Rel : (Σ N, Circuit N) → List Bool → Bool} {δ : ℝ} {q : ℕ}
    (U : UniformTest (Σ N, Circuit N) n Rel δ q) (K : Σ N, Circuit N) :
    U.last K + 1 ≤ 2 ^ addrWidthOf U K := by
  refine (U.last_le K).trans ?_
  rw [addrWidthOf, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two _) _

theorem two_pow_addrWidth_le {n : (Σ N, Circuit N) → ℕ}
    {Rel : (Σ N, Circuit N) → List Bool → Bool} {δ : ℝ} {q : ℕ}
    (U : UniformTest (Σ N, Circuit N) n Rel δ q) (K : Σ N, Circuit N) :
    2 ^ addrWidthOf U K ≤ (2 * (size K + 2) + 1) ^ U.width := by
  rw [addrWidthOf, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (pow_clog_le _) _

theorem two_pow_tape_le {n : (Σ N, Circuit N) → ℕ}
    {Rel : (Σ N, Circuit N) → List Bool → Bool} {δ : ℝ} {q : ℕ}
    (U : UniformTest (Σ N, Circuit N) n Rel δ q) (K : Σ N, Circuit N) :
    2 ^ U.tape K ≤ (2 * (size K + 2) + 1) ^ U.width :=
  (Nat.pow_le_pow_right two_pos (U.tape_le K)).trans (two_pow_addrWidth_le U K)

theorem addrWidthOf_le {n : (Σ N, Circuit N) → ℕ}
    {Rel : (Σ N, Circuit N) → List Bool → Bool} {δ : ℝ} {q : ℕ}
    (U : UniformTest (Σ N, Circuit N) n Rel δ q) {N : ℕ} (C : Circuit N) :
    addrWidthOf U ⟨N, C⟩ ≤ 9 * U.width * (Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2) + 1) := by
  have h := Nat.mul_le_mul_left U.width (clog_size_circuit_le C)
  rw [addrWidthOf]
  nlinarith

theorem tape_le_log {n : (Σ N, Circuit N) → ℕ}
    {Rel : (Σ N, Circuit N) → List Bool → Bool} {δ : ℝ} {q : ℕ}
    (U : UniformTest (Σ N, Circuit N) n Rel δ q) {N : ℕ} (C : Circuit N) :
    U.tape ⟨N, C⟩ ≤ 9 * U.width * (Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2) + 1) := by
  have h := U.tape_le_circuit C
  nlinarith

/-- The public parameters of the sketch: `ℓ`, `b`, `⌈log(N+1)⌉`, the moduli and `N` in binary. -/
def sketchParams (D N : ℕ) : (ℕ × ℕ × ℕ) × (List Bool × List Bool × List Bool) :=
  ((Nat.clog 2 (2 * N), printDegree D N, Nat.clog 2 (N + 1)),
    (modulus (Nat.clog 2 (2 * N)), modulus (printDegree D N), bits (Nat.clog 2 (2 * N)) N))

theorem value_bits_clog (N : ℕ) : value (bits (Nat.clog 2 (2 * N)) N) = N := by
  refine value_bits ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact lt_of_lt_of_le (by omega) (Nat.le_pow_clog one_lt_two (2 * N))

namespace ExplicitTwoStageParams

variable {ε : ℝ} (X : ExplicitTwoStageParams ε)

/-- The public parameters of the judge of Construction 6.1 for the circuit `K`. -/
noncomputable def params (K : Σ N, Circuit N) : JudgeParams :=
  ((X.test.tape K, seedBits X.R X.D K.2.listing.1, seedBits X.R X.D K.2.listing.1,
      1 + seedBits X.R X.D K.2.listing.1 + allBits X.R X.R' X.D K.2.listing.1,
      addrWidthOf X.test K), sketchParams X.D K.2.listing.1)

/-- The public data structure of the judge of Construction 6.1, as a memory. -/
noncomputable def memory {N : ℕ} [NeZero N] (C : Circuit N) : Memory :=
  dictMemory (Equiv.refl _) (X.protocol C).test (addrWidthOf X.test ⟨N, C⟩)

/-- A transcript of Construction 6.2 written in bits. -/
noncomputable def view {N : ℕ} [NeZero N] (C : Circuit N)
    (τ : ((X.protocol C).debate X.M).Transcript) : ViewBits :=
  viewOf (X.protocol C).format (Equiv.refl _) (addrWidthOf X.test ⟨N, C⟩)
    (fun i => τ (.header i)) ((X.protocol C).exchange τ)

/-- The judge of Construction 6.1 on bits. -/
noncomputable def judge (mem : Memory) (p : JudgeParams) (V : ViewBits) :
    List Bool × Bool × Bool :=
  judgeAllBits X.M X.q X.R X.R' mem p V

theorem compare_rel {N : ℕ} [NeZero N] (C : Circuit N)
    (τ : ((X.protocol C).debate X.M).Transcript) (t : Trial X.M) :
    DisputeRel (compareAllBits X.R X.R' (X.params ⟨N, C⟩)
      ((X.protocol C).format.exchangeBits (Equiv.refl _) (addrWidthOf X.test ⟨N, C⟩)
        ((X.protocol C).exchange τ .pos t))
      ((X.protocol C).format.exchangeBits (Equiv.refl _) (addrWidthOf X.test ⟨N, C⟩)
        ((X.protocol C).exchange τ .neg t)))
      ((X.protocol C).compare τ t) := by
  have hN : 1 ≤ N := NeZero.one_le
  have hℓ : 0 < Nat.clog 2 (2 * N) := Nat.clog_pos one_lt_two (by omega)
  let AP := τ (.answer .pos t .seed)
  let AN := τ (.answer .neg t .seed)
  let HP : ℕ → List Bool := fun a =>
    if h : a < Nat.clog 2 (2 * N) then (AP.2 ⟨a, h⟩).list
    else List.replicate (blockBits X.R' X.D N) false
  let HN : ℕ → List Bool := fun a =>
    if h : a < Nat.clog 2 (2 * N) then (AN.2 ⟨a, h⟩).list
    else List.replicate (blockBits X.R' X.D N) false
  have hHP (i : ℕ) : (HP i).length = blockBits X.R' X.D N := by
    simp only [HP]
    split
    · exact Word.length_list _
    · exact List.length_replicate
  have hHN (i : ℕ) : (HN i).length = blockBits X.R' X.D N := by
    simp only [HN]
    split
    · exact Word.length_list _
    · exact List.length_replicate
  have hL := levelList_lt (R := X.R) hℓ AP.1.list AN.1.list
  let W := addrWidthOf X.test ⟨N, C⟩
  let xP := (X.protocol C).format.exchangeBits (Equiv.refl _) W ((X.protocol C).exchange τ .pos t)
  let xN := (X.protocol C).format.exchangeBits (Equiv.refl _) W ((X.protocol C).exchange τ .neg t)
  have hrP : xN.2.2.2.1 = AP.1.list ++ (List.range (Nat.clog 2 (2 * N))).flatMap HP :=
    list_allFields AP.1 AP.2 fun a => by
      simp only [HP, show (a : ℕ) < Nat.clog 2 (2 * N) from a.isLt, ↓reduceDIte]
  have hrN : xP.2.2.2.1 = AN.1.list ++ (List.range (Nat.clog 2 (2 * N))).flatMap HN :=
    list_allFields AN.1 AN.2 fun a => by
      simp only [HN, show (a : ℕ) < Nat.clog 2 (2 * N) from a.isLt, ↓reduceDIte]
  have hs : xP.1 = (τ (.ask .pos t .seed)).list ∧ xN.1 = (τ (.ask .neg t .seed)).list :=
    ⟨rfl, rfl⟩
  change DisputeRel (compareAllBits X.R X.R' (X.params ⟨N, C⟩) xP xN) _
  rw [compareAllBits_eq X.R X.R' (X.params ⟨N, C⟩) xP xN (Word.length_list AP.1)
    (Word.length_list AN.1) hHP hHN hrP hrN hL, hs.1, hs.2]
  have key : (X.protocol C).compare τ t =
      ((SketchBits.decodeList (modulus (Nat.clog 2 (2 * N))) (modulus (printDegree X.D N)) X.R'
        (Nat.clog 2 (N + 1)) (bits (Nat.clog 2 (2 * N)) N)
        (SketchBits.point (modulus (Nat.clog 2 (2 * N))).length X.R
          (List.zipWith xor (τ (.ask .pos t .seed)).list (τ (.ask .neg t .seed)).list))
        (HP (SketchBits.levelList X.R (Nat.clog 2 (2 * N)) AP.1.list AN.1.list))
        (HN (SketchBits.levelList X.R (Nat.clog 2 (2 * N)) AP.1.list AN.1.list))).bind
        (toAddress N)).map fun r => (r.1, Advocate.pair .pos r.2.1 r.2.2) := by
    have hz : (shiftSeed (τ (.ask .pos t .seed)) (τ (.ask .neg t .seed))).list =
        List.zipWith xor (τ (.ask .pos t .seed)).list (τ (.ask .neg t .seed)).list :=
      list_shiftSeed _ _
    have e₁ : HP (SketchBits.levelList X.R (Nat.clog 2 (2 * N)) AP.1.list AN.1.list) =
        (AP.2 ⟨_, hL⟩).list := dite_eq_left_of_eq_true (eq_true hL)
    have e₂ : HN (SketchBits.levelList X.R (Nat.clog 2 (2 * N)) AP.1.list AN.1.list) =
        (AN.2 ⟨_, hL⟩).list := dite_eq_left_of_eq_true (eq_true hL)
    rw [e₁, e₂, ← hz]
    rfl
  rw [key]
  exact disputeRel_checkAddress hN (value_bits_clog N) _

/-- The judge on bits agrees with the judge of Construction 6.2. -/
theorem judge_spec {N : ℕ} [NeZero N] (C : Circuit N)
    (τ : ((X.protocol C).debate X.M).Transcript) :
    value (X.judge (X.memory C) (X.params ⟨N, C⟩) (X.view C τ)).1 =
        ((X.protocol C).judge.address τ).val ∧
      (X.judge (X.memory C) (X.params ⟨N, C⟩) (X.view C τ)).2.1 =
        (X.protocol C).judge.rule τ false ∧
      (X.judge (X.memory C) (X.params ⟨N, C⟩) (X.view C τ)).2.2 =
        (X.protocol C).judge.rule τ true := by
  obtain ⟨hv₁, hv₂⟩ := getD_viewOf (X.protocol C).format (Equiv.refl _) (addrWidthOf X.test ⟨N, C⟩)
    (fun i => τ (.header i)) ((X.protocol C).exchange τ)
  have e₁ : (X.view C τ).2.1.getD (selectBits X.M (X.view C τ).1.1 (X.view C τ).1.2) default =
      _ := hv₁
  have e₂ : (X.view C τ).2.2.getD (selectBits X.M (X.view C τ).1.1 (X.view C τ).1.2) default =
      _ := hv₂
  refine verdictBits_spec (X.protocol C).format (Equiv.refl _) _
    (last_add_one_le_addrWidth X.test ⟨N, C⟩) (fun u h => enc_revCode _ u h)
    (fun t => List.take_of_length_le (le_of_eq (Word.length_list t))) (X.params ⟨N, C⟩) rfl
    (fun i => τ (.header i)) ((X.protocol C).exchange τ) ((X.protocol C).compare τ) ?_
  rw [e₁, e₂]
  exact X.compare_rel C τ _

/-! #### The public data structure -/

/-- The parameters of the public data structure of Construction 6.1 for the circuit `K`. -/
noncomputable def dictParams (K : Σ N, Circuit N) : DictParams :=
  (allLength X.R X.R' X.D K.2.listing.1, X.test.tape K, X.q, seedBits X.R X.D K.2.listing.1,
    1 + seedBits X.R X.D K.2.listing.1 + allBits X.R X.R' X.D K.2.listing.1,
    addrWidthOf X.test K)

/-- **The public data structure** of Construction 6.1 for the circuit `K`: the probe addresses
for every tape and probe, and the acceptance for every tape and vector of answers. It depends on
the public circuit only, not on the record. -/
noncomputable def table (K : Σ N, Circuit N) : List Bool :=
  tableOf X.test.accept X.test.position K (X.dictParams K)

set_option maxHeartbeats 1000000 in
-- Unfolding the explicit protocol to its probes compares the widths of its fields at length.
theorem probe_eq {N : ℕ} [NeZero N] (C : Circuit N) (ρ : Word (X.test.tape ⟨N, C⟩))
    (κ : Fin X.q) :
    probeCode (Equiv.refl _) (addrWidthOf X.test ⟨N, C⟩) ((X.protocol C).test.probe ρ κ) =
      probeCodeAt (allLength X.R X.R' X.D N) (seedBits X.R X.D N)
        (1 + seedBits X.R X.D N + allBits X.R X.R' X.D N) (addrWidthOf X.test ⟨N, C⟩)
        (X.test.position (⟨N, C⟩, (ρ.list, κ.val))) := by
  have e : (X.protocol C).test.probe ρ κ = (X.test.probe ⟨N, C⟩ ρ κ).map
      (tableEquiv (Equiv.refl (Word (seedBits X.R X.D N)))
        (1 + seedBits X.R X.D N + allBits X.R X.R' X.D N) :
          Word (seedBits X.R X.D N) × Place (1 + seedBits X.R X.D N + allBits X.R X.R' X.D N) ≃
            Fin (allLength X.R X.R' X.D N)).symm id := rfl
  rw [e]
  exact probeCode_map_of_elim (Equiv.refl (Word (seedBits X.R X.D N))) (addrWidthOf X.test ⟨N, C⟩)
    _ (fun _ => rfl) (X.test.probe ⟨N, C⟩ ρ κ) (X.test.elim_probe ⟨N, C⟩ ρ κ)

/-- The memory of the judge is the public data structure, read at its addresses. -/
theorem memory_eq_getD {N : ℕ} [NeZero N] (C : Circuit N) (a : ℕ) :
    X.memory C a = (X.table ⟨N, C⟩).getD a false := by
  have h := dictMemory_eq_getD (Equiv.refl _) (X.protocol C).test (addrWidthOf X.test ⟨N, C⟩)
    X.test.accept X.test.position ⟨N, C⟩ (allLength X.R X.R' X.D N) (fun _ _ => rfl)
    (X.probe_eq C) a
  exact h

theorem length_table (K : Σ N, Circuit N) :
    (X.table K).length = 2 ^ addrBitsOf (X.dictParams K) :=
  length_tableOf _ _ _ _

/-- The judge prepares the public data structure in polynomial time. -/
theorem polyTime_table : PolyTime X.table := by
  have hN : Feasible fun x : Memory × (Σ N, Circuit N) => x.2.2.listing.1 := by fun_prop
  have hT : Feasible fun x : Memory × (Σ N, Circuit N) => X.test.tape x.2 :=
    X.test.polyTime_tape.feasible
  have hn := feasible_allLength X.R X.R' X.D
  have hp : Feasible fun x : Memory × (Σ N, Circuit N) => X.dictParams x.2 := by
    unfold ExplicitTwoStageParams.dictParams addrWidthOf
    fun_prop
  have hB : Feasible fun x : Memory × (Σ N, Circuit N) =>
      2 * ((2 * (size x.2 + 2) + 1) ^ X.test.width * (2 ^ X.q * (2 *
        ((4 * x.2.2.listing.1 + 1) ^ (2 * X.R) * (2 * (X.D * x.2.2.listing.1) + 1) *
          ((4 * (1 + seedBits X.R X.D x.2.2.listing.1 + allBits X.R X.R' X.D x.2.2.listing.1)
              + 1) *
            ((4 * (1 + seedBits X.R X.D x.2.2.listing.1 +
              allBits X.R X.R' X.D x.2.2.listing.1) + 1) *
              (2 * (size x.2 + 2) + 1) ^ X.test.width)))))) := by
    fun_prop
  exact Feasible.polyTime (feasible_tableOf X.test.polyTime_accept X.test.polyTime_position
    (x := fun x : Memory × (Σ N, Circuit N) => x.2) (by fun_prop) hp hB fun x =>
      two_pow_addrBitsOf_le _ _ _ _ _ _ _ _ (two_pow_tape_le X.test x.2)
        (two_pow_addrWidth_le X.test x.2) (two_pow_seedBits_le X.R X.D _))

/-- The judge prepares the public parameters in polynomial time. -/
theorem polyTime_params : PolyTime X.params := by
  have hN : Feasible fun x : Memory × (Σ N, Circuit N) => x.2.2.listing.1 := by fun_prop
  have hT : Feasible fun x : Memory × (Σ N, Circuit N) => X.test.tape x.2 :=
    X.test.polyTime_tape.feasible
  have h₁ := feasible_modulus_field hN
  have h₂ := feasible_modulus_print hN X.D
  have h : Feasible fun x : Memory × (Σ N, Circuit N) => X.params x.2 := by
    unfold ExplicitTwoStageParams.params sketchParams addrWidthOf
    fun_prop
  exact Feasible.polyTime h

/-- The public data structure has polynomial size. -/
theorem length_table_le : ∃ c, ∀ K, (X.table K).length ≤ (size K + 2) ^ c := by
  obtain ⟨b, ⟨c, hc⟩, -, hb⟩ := X.polyTime_table.feasible.size_le
  exact ⟨c, fun K => (length_le_size _).trans ((hb (fun _ => false, K)).trans (hc _))⟩

/-- The addresses of the public data structure have `O(log(N+S+2))` bits. -/
theorem addrBits_le : ∃ c, ∀ {N : ℕ} [NeZero N] (C : Circuit N),
    addrBitsOf (X.dictParams ⟨N, C⟩) ≤ c * (Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2)) := by
  obtain ⟨c, hc⟩ := X.length_table_le
  refine ⟨9 * c, fun {N} _ C => ?_⟩
  have h₁ := hc ⟨N, C⟩
  rw [X.length_table] at h₁
  have h₂ : (size (⟨N, C⟩ : Σ N, Circuit N) + 2) ^ c ≤
      2 ^ (Nat.clog 2 (size (⟨N, C⟩ : Σ N, Circuit N) + 2) * c) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two _) _
  have h₃ := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (h₁.trans h₂)
  have h₄ := Nat.mul_le_mul_right c (clog_size_circuit_le C)
  nlinarith

/-! #### The work per debate -/

theorem size_params (K : Σ N, Circuit N) :
    size (X.params K) ≤ 64 * (X.test.tape K + seedBits X.R X.D K.2.listing.1 +
      seedBits X.R X.D K.2.listing.1 +
      (1 + seedBits X.R X.D K.2.listing.1 + allBits X.R X.R' X.D K.2.listing.1) +
      addrWidthOf X.test K + Nat.clog 2 (2 * K.2.listing.1) + printDegree X.D K.2.listing.1 +
      Nat.clog 2 (K.2.listing.1 + 1) + 1) := by
  simp only [ExplicitTwoStageParams.params, sketchParams, size_prod, size_nat, size_bits,
    length_modulus, length_bits]
  omega

/-- A constant that bounds the widths of the fields of Construction 6.1 by `L²`, with
`L = ⌈log(N+1)⌉ + ⌈log(S+2)⌉ + 1`. -/
def widthConstant : ℕ :=
  9 * X.test.width + 6 * X.R + 2 * (X.R' * (Nat.clog 2 X.D + 4)) + Nat.clog 2 X.D + 3

/-- The judge's input, the transcript on bits and the public parameters, has `O(log²(N+S+2))`
bits. -/
theorem size_input_le : ∃ c, ∀ {N : ℕ} [NeZero N] (C : Circuit N)
    (τ : ((X.protocol C).debate X.M).Transcript),
    size (X.params ⟨N, C⟩, X.view C τ) ≤
      c * (Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2) + 1) ^ 2 := by
  refine ⟨1536 * X.widthConstant +
    250 * ((X.M + 1) * (X.q + 1)) * (32 * X.widthConstant + 4 * X.q + 16) + 1,
    fun {N} _ C τ => ?_⟩
  have hT := tape_le_log X.test C
  have hW := addrWidthOf_le X.test C
  have hP : size (X.params ⟨N, C⟩) ≤ 64 * (X.test.tape ⟨N, C⟩ + seedBits X.R X.D N +
      seedBits X.R X.D N + (1 + seedBits X.R X.D N + allBits X.R X.R' X.D N) +
      addrWidthOf X.test ⟨N, C⟩ + Nat.clog 2 (2 * N) + printDegree X.D N +
      Nat.clog 2 (N + 1) + 1) := X.size_params ⟨N, C⟩
  have hV : size (X.view C τ) ≤ 250 * ((X.M + 1) * (X.q + 1)) * (8 * seedBits X.R X.D N +
      8 * addrWidthOf X.test ⟨N, C⟩ + 8 * X.test.tape ⟨N, C⟩ + 8 * allBits X.R X.R' X.D N +
      4 * X.q + 16) :=
    size_viewOf (X.protocol C).format (Equiv.refl _) _ _ _
  have hL : 1 ≤ Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2) + 1 := by omega
  have ha : Nat.clog 2 (N + 1) ≤ Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2) + 1 := by omega
  have hℓ := ell_le ha
  have hb := printDegree_le (D := X.D) hL ha
  have hs := seedBits_le (R := X.R) (D := X.D) hL ha
  have hn := allBits_le (R := X.R) (R' := X.R') (D := X.D) hL ha
  generalize Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2) + 1 = L at *
  have hQ : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ hL
  have hΞ : 9 * X.test.width ≤ X.widthConstant ∧ 2 ≤ X.widthConstant ∧
      Nat.clog 2 X.D + 1 ≤ X.widthConstant ∧ 1 ≤ X.widthConstant ∧
      4 * X.R + Nat.clog 2 X.D + 1 ≤ X.widthConstant ∧
      2 * X.R + 2 * (X.R' * (Nat.clog 2 X.D + 4)) ≤ X.widthConstant := by
    unfold ExplicitTwoStageParams.widthConstant
    omega
  have e₁ := le_mul_sq_of_le hT hΞ.1
  have e₂ := le_mul_sq_of_le hW hΞ.1
  have e₃ := le_mul_sq_of_le hℓ hΞ.2.1
  have e₄ := le_mul_sq_of_le hb hΞ.2.2.1
  have e₅ := le_mul_sq_of_le (c := 1) (by omega : Nat.clog 2 (N + 1) ≤ 1 * L) hΞ.2.2.2.1
  have e₆ := le_mul_sq_of_le hs hΞ.2.2.2.2.1
  have e₇ := hn.trans (Nat.mul_le_mul_right _ hΞ.2.2.2.2.2)
  have hZ : 1 ≤ X.widthConstant * L ^ 2 := by
    have := Nat.mul_le_mul hΞ.2.2.2.1 hQ
    simpa using this
  have hq : X.q ≤ X.q * L ^ 2 := Nat.le_mul_of_pos_right _ hQ
  have hsum : 8 * seedBits X.R X.D N + 8 * addrWidthOf X.test ⟨N, C⟩ + 8 * X.test.tape ⟨N, C⟩ +
      8 * allBits X.R X.R' X.D N + 4 * X.q + 16 ≤
      (32 * X.widthConstant + 4 * X.q + 16) * L ^ 2 := by
    nlinarith
  have hV' := hV.trans (Nat.mul_le_mul_left _ hsum)
  rw [size_prod]
  nlinarith

/-- **Proposition 7.3**, the third claim for Construction 6.1. "Given random access to it, the
work per debate, apart from the one source inspection, is `poly_ε(log(N+S+2))` bit operations
and table accesses with logarithmic addresses." One program, given the public parameters and the
transcript on bits and random access to the public data structure, outputs the address to
inspect and the verdicts for both values of the inspected bit within
`c · (⌈log(N+1)⌉ + ⌈log(S+2)⌉ + 1)^k` steps. -/
theorem judge_work : ∃ (p : Machine.Program) (c k : ℕ), ∀ {N : ℕ} [NeZero N] (C : Circuit N)
    (τ : ((X.protocol C).debate X.M).Transcript) (ω : Coins),
    ∃ out : List Bool × Bool × Bool,
      p.Outputs (X.memory C) (enc (X.params ⟨N, C⟩, X.view C τ)) ω
        (c * (Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2) + 1) ^ k) (enc out) ∧
      value out.1 = ((X.protocol C).judge.address τ).val ∧
      out.2.1 = (X.protocol C).judge.rule τ false ∧
      out.2.2 = (X.protocol C).judge.rule τ true := by
  obtain ⟨p, k, hp⟩ := (feasible_judgeAllBits X.M X.q X.R X.R').polyTimeWithAccess
  obtain ⟨c, hc⟩ := X.size_input_le
  refine ⟨p, (c + 2) ^ k, 2 * k, fun {N} _ C τ ω =>
    ⟨X.judge (X.memory C) (X.params ⟨N, C⟩) (X.view C τ),
      (hp (X.memory C) ω (X.params ⟨N, C⟩, X.view C τ)).mono ?_, X.judge_spec C τ⟩⟩
  have h := hc C τ
  have hL : 1 ≤ (Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2) + 1) ^ 2 :=
    Nat.one_le_pow _ _ (by omega)
  generalize (Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2) + 1) = L at *
  calc (size (X.params ⟨N, C⟩, X.view C τ) + 2) ^ k ≤ ((c + 2) * L ^ 2) ^ k :=
        Nat.pow_le_pow_left (by nlinarith) k
    _ = (c + 2) ^ k * L ^ (2 * k) := by rw [mul_pow, ← pow_mul]

end ExplicitTwoStageParams

namespace ExplicitThreeStageParams

variable {ε : ℝ} (X : ExplicitThreeStageParams ε)

/-- The public parameters of the judge of Construction 7.1 for the circuit `K`. Row addresses
have `m + ℓ` bits. -/
noncomputable def params (K : Σ N, Circuit N) : JudgeParams :=
  ((X.test.tape K, seedBits X.R X.D K.2.listing.1 + Nat.clog 2 (2 * K.2.listing.1),
      seedBits X.R X.D K.2.listing.1,
      1 + seedBits X.R X.D K.2.listing.1 + maskBits X.R X.R' X.D K.2.listing.1,
      addrWidthOf X.test K), sketchParams X.D K.2.listing.1)

/-- The public data structure of the judge of Construction 7.1, as a memory. -/
noncomputable def memory {N : ℕ} [NeZero N] (C : Circuit N) : Memory :=
  dictMemory (maskRowEquiv _ _) (X.protocol C).test (addrWidthOf X.test ⟨N, C⟩)

/-- A transcript of Construction 7.1 written in bits. -/
noncomputable def view {N : ℕ} [NeZero N] (C : Circuit N)
    (τ : ((X.protocol C).debate X.M).Transcript) : ViewBits :=
  viewOf (X.protocol C).format (maskRowEquiv _ _) (addrWidthOf X.test ⟨N, C⟩)
    (fun i => τ (.header i)) ((X.protocol C).exchange τ)

/-- The judge of Construction 7.1 on bits. -/
noncomputable def judge (mem : Memory) (p : JudgeParams) (V : ViewBits) :
    List Bool × Bool × Bool :=
  judgeMaskBits X.M X.q X.R X.R' mem p V

theorem compare_rel {N : ℕ} [NeZero N] (C : Circuit N)
    (τ : ((X.protocol C).debate X.M).Transcript) (t : Trial X.M) :
    DisputeRel (compareMaskBits X.R X.R' (X.params ⟨N, C⟩)
      ((X.protocol C).format.exchangeBits (maskRowEquiv _ _) (addrWidthOf X.test ⟨N, C⟩)
        ((X.protocol C).exchange τ .pos t))
      ((X.protocol C).format.exchangeBits (maskRowEquiv _ _) (addrWidthOf X.test ⟨N, C⟩)
        ((X.protocol C).exchange τ .neg t)))
      ((X.protocol C).compare τ t) := by
  have hN : 1 ≤ N := NeZero.one_le
  let W := addrWidthOf X.test ⟨N, C⟩
  let xP := (X.protocol C).format.exchangeBits (maskRowEquiv _ _) W
    ((X.protocol C).exchange τ .pos t)
  let xN := (X.protocol C).format.exchangeBits (maskRowEquiv _ _) W
    ((X.protocol C).exchange τ .neg t)
  have h₁ : xP.1 = (τ (.ask .pos t .seed)).list ++ (τ (.ask .pos t .mask)).list :=
    list_maskRowEquiv _
  have h₂ : xN.1 = (τ (.ask .neg t .seed)).list ++ (τ (.ask .neg t .mask)).list :=
    list_maskRowEquiv _
  have h₃ : xN.2.2.2.1 = (τ (.answer .pos t .seed)).list ++ (τ (.block .pos t false)).list ++
      (τ (.block .pos t true)).list := list_twoFields _ _ _
  have h₄ : xP.2.2.2.1 = (τ (.answer .neg t .seed)).list ++ (τ (.block .neg t false)).list ++
      (τ (.block .neg t true)).list := list_twoFields _ _ _
  change DisputeRel (compareMaskBits X.R X.R' (X.params ⟨N, C⟩) xP xN) _
  rw [compareMaskBits_eq X.R X.R' (X.params ⟨N, C⟩) xP xN
    (Word.length_list (τ (.ask .pos t .seed))) (Word.length_list (τ (.ask .neg t .seed)))
    (Word.length_list (τ (.answer .pos t .seed))) (Word.length_list (τ (.answer .neg t .seed)))
    (Word.length_list (τ (.block .pos t false))) (Word.length_list (τ (.block .pos t true)))
    (Word.length_list (τ (.block .neg t false))) (Word.length_list (τ (.block .neg t true)))
    h₁ h₂ h₃ h₄]
  have key : (X.protocol C).compare τ t =
      ((SketchBits.decodeList (modulus (Nat.clog 2 (2 * N))) (modulus (printDegree X.D N)) X.R'
        (Nat.clog 2 (N + 1)) (bits (Nat.clog 2 (2 * N)) N)
        (SketchBits.point (modulus (Nat.clog 2 (2 * N))).length X.R
          (List.zipWith xor (τ (.ask .pos t .seed)).list (τ (.ask .neg t .seed)).list))
        (List.zipWith xor (τ (.block .pos t false)).list (τ (.block .pos t true)).list)
        (List.zipWith xor (τ (.block .neg t false)).list (τ (.block .neg t true)).list)).bind
        (toAddress N)).map fun r => (r.1, Advocate.pair .pos r.2.1 r.2.2) := by
    have hz₀ : (shiftSeed (τ (.ask .pos t .seed)) (τ (.ask .neg t .seed))).list =
        List.zipWith xor (τ (.ask .pos t .seed)).list (τ (.ask .neg t .seed)).list :=
      list_shiftSeed _ _
    have hz₁ : (shiftSeed (τ (.block .pos t false)) (τ (.block .pos t true))).list =
        List.zipWith xor (τ (.block .pos t false)).list (τ (.block .pos t true)).list :=
      list_shiftSeed _ _
    have hz₂ : (shiftSeed (τ (.block .neg t false)) (τ (.block .neg t true))).list =
        List.zipWith xor (τ (.block .neg t false)).list (τ (.block .neg t true)).list :=
      list_shiftSeed _ _
    rw [← hz₀, ← hz₁, ← hz₂]
    rfl
  rw [key]
  exact disputeRel_checkAddress hN (value_bits_clog N) _

/-- The judge on bits agrees with the judge of Construction 7.1. -/
theorem judge_spec {N : ℕ} [NeZero N] (C : Circuit N)
    (τ : ((X.protocol C).debate X.M).Transcript) :
    value (X.judge (X.memory C) (X.params ⟨N, C⟩) (X.view C τ)).1 =
        ((X.protocol C).judge.address τ).val ∧
      (X.judge (X.memory C) (X.params ⟨N, C⟩) (X.view C τ)).2.1 =
        (X.protocol C).judge.rule τ false ∧
      (X.judge (X.memory C) (X.params ⟨N, C⟩) (X.view C τ)).2.2 =
        (X.protocol C).judge.rule τ true := by
  obtain ⟨hv₁, hv₂⟩ := getD_viewOf (X.protocol C).format (maskRowEquiv _ _)
    (addrWidthOf X.test ⟨N, C⟩)
    (fun i => τ (.header i)) ((X.protocol C).exchange τ)
  have e₁ : (X.view C τ).2.1.getD (selectBits X.M (X.view C τ).1.1 (X.view C τ).1.2) default =
      _ := hv₁
  have e₂ : (X.view C τ).2.2.getD (selectBits X.M (X.view C τ).1.1 (X.view C τ).1.2) default =
      _ := hv₂
  refine verdictBits_spec (X.protocol C).format (maskRowEquiv _ _) _
    (last_add_one_le_addrWidth X.test ⟨N, C⟩) (fun u h => enc_revCode _ u h)
    (fun t => by rw [list_maskRowEquiv]; exact List.take_left' (Word.length_list t.1))
    (X.params ⟨N, C⟩) rfl (fun i => τ (.header i)) ((X.protocol C).exchange τ)
    ((X.protocol C).compare τ) ?_
  rw [e₁, e₂]
  exact X.compare_rel C τ _

/-! #### The public data structure -/

/-- The parameters of the public data structure of Construction 7.1 for the circuit `K`. -/
noncomputable def dictParams (K : Σ N, Circuit N) : DictParams :=
  (maskLength X.R X.R' X.D K.2.listing.1, X.test.tape K, X.q,
    seedBits X.R X.D K.2.listing.1 + Nat.clog 2 (2 * K.2.listing.1),
    1 + seedBits X.R X.D K.2.listing.1 + maskBits X.R X.R' X.D K.2.listing.1,
    addrWidthOf X.test K)

/-- **The public data structure** of Construction 7.1 for the circuit `K`: the probe addresses
for every tape and probe, and the acceptance for every tape and vector of answers. It depends on
the public circuit only, not on the record. -/
noncomputable def table (K : Σ N, Circuit N) : List Bool :=
  tableOf X.test.accept X.test.position K (X.dictParams K)

set_option maxHeartbeats 1000000 in
-- Unfolding the explicit protocol to its probes compares the widths of its fields at length.
theorem probe_eq {N : ℕ} [NeZero N] (C : Circuit N) (ρ : Word (X.test.tape ⟨N, C⟩))
    (κ : Fin X.q) :
    probeCode (maskRowEquiv _ _) (addrWidthOf X.test ⟨N, C⟩) ((X.protocol C).test.probe ρ κ) =
      probeCodeAt (maskLength X.R X.R' X.D N) (seedBits X.R X.D N + Nat.clog 2 (2 * N))
        (1 + seedBits X.R X.D N + maskBits X.R X.R' X.D N) (addrWidthOf X.test ⟨N, C⟩)
        (X.test.position (⟨N, C⟩, (ρ.list, κ.val))) := by
  have e : (X.protocol C).test.probe ρ κ = (X.test.probe ⟨N, C⟩ ρ κ).map
      (tableEquiv (maskRowEquiv (seedBits X.R X.D N) (Nat.clog 2 (2 * N)))
        (1 + seedBits X.R X.D N + maskBits X.R X.R' X.D N) :
          (Word (seedBits X.R X.D N) × Word (Nat.clog 2 (2 * N))) ×
              Place (1 + seedBits X.R X.D N + maskBits X.R X.R' X.D N) ≃
            Fin (maskLength X.R X.R' X.D N)).symm id := rfl
  rw [e]
  exact probeCode_map_of_elim (maskRowEquiv (seedBits X.R X.D N) (Nat.clog 2 (2 * N)))
    (addrWidthOf X.test ⟨N, C⟩) _ (fun _ => rfl) (X.test.probe ⟨N, C⟩ ρ κ)
    (X.test.elim_probe ⟨N, C⟩ ρ κ)

/-- The memory of the judge is the public data structure, read at its addresses. -/
theorem memory_eq_getD {N : ℕ} [NeZero N] (C : Circuit N) (a : ℕ) :
    X.memory C a = (X.table ⟨N, C⟩).getD a false := by
  have h := dictMemory_eq_getD (maskRowEquiv _ _) (X.protocol C).test
    (addrWidthOf X.test ⟨N, C⟩) X.test.accept X.test.position ⟨N, C⟩ (maskLength X.R X.R' X.D N)
    (fun _ _ => rfl)
    (X.probe_eq C) a
  exact h

theorem length_table (K : Σ N, Circuit N) :
    (X.table K).length = 2 ^ addrBitsOf (X.dictParams K) :=
  length_tableOf _ _ _ _

/-- The judge prepares the public data structure in polynomial time. -/
theorem polyTime_table : PolyTime X.table := by
  have hN : Feasible fun x : Memory × (Σ N, Circuit N) => x.2.2.listing.1 := by fun_prop
  have hT : Feasible fun x : Memory × (Σ N, Circuit N) => X.test.tape x.2 :=
    X.test.polyTime_tape.feasible
  have hn := feasible_maskLength X.R X.R' X.D
  have hp : Feasible fun x : Memory × (Σ N, Circuit N) => X.dictParams x.2 := by
    unfold ExplicitThreeStageParams.dictParams addrWidthOf
    fun_prop
  have hB : Feasible fun x : Memory × (Σ N, Circuit N) =>
      2 * ((2 * (size x.2 + 2) + 1) ^ X.test.width * (2 ^ X.q * (2 *
        ((4 * x.2.2.listing.1 + 1) ^ (2 * X.R) * (2 * (X.D * x.2.2.listing.1) + 1) *
            (4 * x.2.2.listing.1 + 1) *
          ((4 * (1 + seedBits X.R X.D x.2.2.listing.1 + maskBits X.R X.R' X.D x.2.2.listing.1)
              + 1) *
            ((4 * (1 + seedBits X.R X.D x.2.2.listing.1 +
              maskBits X.R X.R' X.D x.2.2.listing.1) + 1) *
              (2 * (size x.2 + 2) + 1) ^ X.test.width)))))) := by
    fun_prop
  exact Feasible.polyTime (feasible_tableOf X.test.polyTime_accept X.test.polyTime_position
    (x := fun x : Memory × (Σ N, Circuit N) => x.2) (by fun_prop) hp hB fun x =>
      two_pow_addrBitsOf_le _ _ _ _ _ _ _ _ (two_pow_tape_le X.test x.2)
        (two_pow_addrWidth_le X.test x.2) (two_pow_maskRows_le X.R X.D _))

/-- The judge prepares the public parameters in polynomial time. -/
theorem polyTime_params : PolyTime X.params := by
  have hN : Feasible fun x : Memory × (Σ N, Circuit N) => x.2.2.listing.1 := by fun_prop
  have hT : Feasible fun x : Memory × (Σ N, Circuit N) => X.test.tape x.2 :=
    X.test.polyTime_tape.feasible
  have h₁ := feasible_modulus_field hN
  have h₂ := feasible_modulus_print hN X.D
  have h : Feasible fun x : Memory × (Σ N, Circuit N) => X.params x.2 := by
    unfold ExplicitThreeStageParams.params sketchParams addrWidthOf
    fun_prop
  exact Feasible.polyTime h

/-- The public data structure has polynomial size. -/
theorem length_table_le : ∃ c, ∀ K, (X.table K).length ≤ (size K + 2) ^ c := by
  obtain ⟨b, ⟨c, hc⟩, -, hb⟩ := X.polyTime_table.feasible.size_le
  exact ⟨c, fun K => (length_le_size _).trans ((hb (fun _ => false, K)).trans (hc _))⟩

/-- The addresses of the public data structure have `O(log(N+S+2))` bits. -/
theorem addrBits_le : ∃ c, ∀ {N : ℕ} [NeZero N] (C : Circuit N),
    addrBitsOf (X.dictParams ⟨N, C⟩) ≤ c * (Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2)) := by
  obtain ⟨c, hc⟩ := X.length_table_le
  refine ⟨9 * c, fun {N} _ C => ?_⟩
  have h₁ := hc ⟨N, C⟩
  rw [X.length_table] at h₁
  have h₂ : (size (⟨N, C⟩ : Σ N, Circuit N) + 2) ^ c ≤
      2 ^ (Nat.clog 2 (size (⟨N, C⟩ : Σ N, Circuit N) + 2) * c) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two _) _
  have h₃ := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (h₁.trans h₂)
  have h₄ := Nat.mul_le_mul_right c (clog_size_circuit_le C)
  nlinarith

/-! #### The work per debate -/

theorem size_params (K : Σ N, Circuit N) :
    size (X.params K) ≤ 64 * (X.test.tape K +
      (seedBits X.R X.D K.2.listing.1 + Nat.clog 2 (2 * K.2.listing.1)) +
      seedBits X.R X.D K.2.listing.1 +
      (1 + seedBits X.R X.D K.2.listing.1 + maskBits X.R X.R' X.D K.2.listing.1) +
      addrWidthOf X.test K + Nat.clog 2 (2 * K.2.listing.1) + printDegree X.D K.2.listing.1 +
      Nat.clog 2 (K.2.listing.1 + 1) + 1) := by
  simp only [ExplicitThreeStageParams.params, sketchParams, size_prod, size_nat, size_bits,
    length_modulus, length_bits]
  omega

/-- A constant that bounds the widths of the fields of Construction 7.1 by `L²`, with
`L = ⌈log(N+1)⌉ + ⌈log(S+2)⌉ + 1`. -/
def widthConstant : ℕ :=
  9 * X.test.width + 6 * X.R + 2 * (X.R' * (Nat.clog 2 X.D + 4)) + Nat.clog 2 X.D + 5

/-- The judge's input, the transcript on bits and the public parameters, has `O(log²(N+S+2))`
bits. -/
theorem size_input_le : ∃ c, ∀ {N : ℕ} [NeZero N] (C : Circuit N)
    (τ : ((X.protocol C).debate X.M).Transcript),
    size (X.params ⟨N, C⟩, X.view C τ) ≤
      c * (Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2) + 1) ^ 2 := by
  refine ⟨1536 * X.widthConstant +
    250 * ((X.M + 1) * (X.q + 1)) * (48 * X.widthConstant + 4 * X.q + 16) + 1,
    fun {N} _ C τ => ?_⟩
  have hT := tape_le_log X.test C
  have hW := addrWidthOf_le X.test C
  have hP : size (X.params ⟨N, C⟩) ≤ 64 * (X.test.tape ⟨N, C⟩ +
      (seedBits X.R X.D N + Nat.clog 2 (2 * N)) +
      seedBits X.R X.D N + (1 + seedBits X.R X.D N + maskBits X.R X.R' X.D N) +
      addrWidthOf X.test ⟨N, C⟩ + Nat.clog 2 (2 * N) + printDegree X.D N +
      Nat.clog 2 (N + 1) + 1) := X.size_params ⟨N, C⟩
  have hV : size (X.view C τ) ≤ 250 * ((X.M + 1) * (X.q + 1)) *
      (8 * (seedBits X.R X.D N + Nat.clog 2 (2 * N)) + 8 * addrWidthOf X.test ⟨N, C⟩ +
        8 * X.test.tape ⟨N, C⟩ + 8 * maskBits X.R X.R' X.D N + 4 * X.q + 16) :=
    size_viewOf (X.protocol C).format (maskRowEquiv _ _) _ _ _
  have hL : 1 ≤ Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2) + 1 := by omega
  have ha : Nat.clog 2 (N + 1) ≤ Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2) + 1 := by omega
  have hℓ := ell_le ha
  have hb := printDegree_le (D := X.D) hL ha
  have hs := seedBits_le (R := X.R) (D := X.D) hL ha
  have hn := maskBits_le (R := X.R) (R' := X.R') (D := X.D) hL ha
  generalize Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2) + 1 = L at *
  have hQ : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ hL
  have hΞ : 9 * X.test.width ≤ X.widthConstant ∧ 2 ≤ X.widthConstant ∧
      Nat.clog 2 X.D + 1 ≤ X.widthConstant ∧ 1 ≤ X.widthConstant ∧
      4 * X.R + Nat.clog 2 X.D + 1 ≤ X.widthConstant ∧
      2 * X.R + 2 * (X.R' * (Nat.clog 2 X.D + 4)) ≤ X.widthConstant := by
    unfold ExplicitThreeStageParams.widthConstant
    omega
  have e₁ := le_mul_sq_of_le hT hΞ.1
  have e₂ := le_mul_sq_of_le hW hΞ.1
  have e₃ := le_mul_sq_of_le hℓ hΞ.2.1
  have e₄ := le_mul_sq_of_le hb hΞ.2.2.1
  have e₅ := le_mul_sq_of_le (c := 1) (by omega : Nat.clog 2 (N + 1) ≤ 1 * L) hΞ.2.2.2.1
  have e₆ := le_mul_sq_of_le hs hΞ.2.2.2.2.1
  have e₇ := le_mul_sq_of_le hn hΞ.2.2.2.2.2
  have hZ : 1 ≤ X.widthConstant * L ^ 2 := by
    have := Nat.mul_le_mul hΞ.2.2.2.1 hQ
    simpa using this
  have hq : X.q ≤ X.q * L ^ 2 := Nat.le_mul_of_pos_right _ hQ
  have hsum : 8 * (seedBits X.R X.D N + Nat.clog 2 (2 * N)) + 8 * addrWidthOf X.test ⟨N, C⟩ +
      8 * X.test.tape ⟨N, C⟩ + 8 * maskBits X.R X.R' X.D N + 4 * X.q + 16 ≤
      (48 * X.widthConstant + 4 * X.q + 16) * L ^ 2 := by
    nlinarith
  have hV' := hV.trans (Nat.mul_le_mul_left _ hsum)
  rw [size_prod]
  nlinarith

/-- **Proposition 7.3**, the third claim for Construction 7.1. "Given random access to it, the
work per debate, apart from the one source inspection, is `poly_ε(log(N+S+2))` bit operations
and table accesses with logarithmic addresses." One program, given the public parameters and the
transcript on bits and random access to the public data structure, outputs the address to
inspect and the verdicts for both values of the inspected bit within
`c · (⌈log(N+1)⌉ + ⌈log(S+2)⌉ + 1)^k` steps. -/
theorem judge_work : ∃ (p : Machine.Program) (c k : ℕ), ∀ {N : ℕ} [NeZero N] (C : Circuit N)
    (τ : ((X.protocol C).debate X.M).Transcript) (ω : Coins),
    ∃ out : List Bool × Bool × Bool,
      p.Outputs (X.memory C) (enc (X.params ⟨N, C⟩, X.view C τ)) ω
        (c * (Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2) + 1) ^ k) (enc out) ∧
      value out.1 = ((X.protocol C).judge.address τ).val ∧
      out.2.1 = (X.protocol C).judge.rule τ false ∧
      out.2.2 = (X.protocol C).judge.rule τ true := by
  obtain ⟨p, k, hp⟩ := (feasible_judgeMaskBits X.M X.q X.R X.R').polyTimeWithAccess
  obtain ⟨c, hc⟩ := X.size_input_le
  refine ⟨p, (c + 2) ^ k, 2 * k, fun {N} _ C τ ω =>
    ⟨X.judge (X.memory C) (X.params ⟨N, C⟩) (X.view C τ),
      (hp (X.memory C) ω (X.params ⟨N, C⟩, X.view C τ)).mono ?_, X.judge_spec C τ⟩⟩
  have h := hc C τ
  have hL : 1 ≤ (Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2) + 1) ^ 2 :=
    Nat.one_le_pow _ _ (by omega)
  generalize (Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2) + 1) = L at *
  calc (size (X.params ⟨N, C⟩, X.view C τ) + 2) ^ k ≤ ((c + 2) * L ^ 2) ^ k :=
        Nat.pow_le_pow_left (by nlinarith) k
    _ = (c + 2) ^ k * L ^ (2 * k) := by rw [mul_pow, ← pow_mul]

end ExplicitThreeStageParams

end TrulyConcurrentDebate
