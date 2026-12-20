module

public import TrulyConcurrentDebate.Matched
public import TrulyConcurrentDebate.ZeroError

/-!
# Changing disclosure at zero error

The zero-error part of Theorem 8.2. "At zero error the optimal cost for parity is `Θ(√N)` under both
rules." The lower bound is the parity bound of Theorem 1.2 for two rounds, carried to any rule by
Proposition A.2. The upper bound runs the two rounds of `DisputedParities` in one exchange each way,
where a reply needs to see only the opening of the opponent.
-/

@[expose] public section

open Asymptotics Filter Real

namespace TrulyConcurrentDebate

variable {N : ℕ}

/-! ### Two rounds in one exchange each way -/

/-- One exchange in each direction inside an order with a disclosure rule. The reply of `i` sees the
opening of its opponent. -/
structure Exchange {O : LabelledOrder} (v : Disclosure O) where
  /-- The opening of each advocate. -/
  opening : Advocate → O
  /-- The reply of each advocate. -/
  reply : Advocate → O
  owner_opening : ∀ i, O.owner (opening i) = i
  owner_reply : ∀ i, O.owner (reply i) = i
  opening_ne_reply : ∀ i, opening i ≠ reply i
  opening_lt : ∀ i, opening i.opp < reply i
  visible : ∀ i, (⟨opening i.opp, opening_lt i⟩ : O.past (reply i)) ∈ v (reply i)

theorem Debate.reply_pair {O : LabelledOrder} {D : Debate O} {i : Advocate} {p : D.Plan i}
    {q : D.Plan i.opp} {e : O} (he : O.owner e = i) :
    Debate.reply (Advocate.pair i p q) e = p ⟨e, he⟩ := by
  subst he
  exact congrFun (Advocate.pair_self _ p q) _

namespace Exchange

open DisputedParities

variable {O : LabelledOrder} {v : Disclosure O} (X : Exchange v) {b : ℕ}

/-- The four events that carry a message. -/
def Active (e : O) : Prop := ∃ i, e = X.opening i ∨ e = X.reply i

/-- The alphabets. Each of the four events carries `b` bits, "with singleton menus elsewhere". -/
def Menu (b : ℕ) (e : O) : Type := {w : Word b // X.Active e ∨ w = fun _ => false}

instance (e : O) : Finite (X.Menu b e) := inferInstanceAs (Finite {_w : Word b // _})
instance (e : O) : Nonempty (X.Menu b e) := ⟨⟨fun _ => false, .inr rfl⟩⟩

open scoped Classical in
/-- The report of a word at an event. It is trivial at an event that carries no message. -/
noncomputable def put (e : O) (w : Word b) : X.Menu b e :=
  ⟨if X.Active e then w else fun _ => false, by
    by_cases h : X.Active e
    · exact .inl h
    · exact .inr (ite_eq_right h)⟩

theorem put_val {e : O} (h : X.Active e) (w : Word b) : (X.put e w).val = w := ite_eq_left h

theorem cost_le (b : ℕ) : (Encoding.fixedFields (X.Menu b)).cost ≤ 4 * b := by
  classical
  have := Fintype.ofFinite O
  let s : Finset O := Finset.univ.image X.opening ∪ Finset.univ.image X.reply
  have hs (e : O) : X.Active e → e ∈ s := by
    rintro ⟨i, rfl | rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hcard : s.card ≤ 4 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have hwidth (e : O) : fieldWidth (X.Menu b e) ≤ if e ∈ s then b else 0 := by
    by_cases he : X.Active e
    · rw [ite_eq_left (hs e he)]
      refine (Nat.clog_mono_right 2 ?_).trans_eq (fieldWidth_word b)
      exact Nat.card_le_card_of_injective _ Subtype.val_injective
    · have : Subsingleton (X.Menu b e) :=
        ⟨fun w w' => Subtype.ext ((w.property.resolve_left he).trans
          (w'.property.resolve_left he).symm)⟩
      refine le_of_eq_of_le ?_ (Nat.zero_le _)
      rw [fieldWidth, Nat.card_of_subsingleton (Classical.arbitrary _), Nat.clog_one_right]
  rw [Encoding.cost_fixedFields]
  refine (Finset.sum_le_sum fun e _ => hwidth e).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  refine Nat.mul_le_mul_right b (le_trans (Finset.card_le_card fun e he => ?_) hcard)
  exact (Finset.mem_filter.mp he).2

variable [NeZero b]

/-- The play of the two-round protocol that a transcript describes. -/
def path (τ : ∀ e, X.Menu b e) : (rounds b 2).Path :=
  (⟨(τ (X.opening .pos)).val, (τ (X.opening .neg)).val, (τ (X.reply .pos)).val,
    (τ (X.reply .neg)).val, ()⟩ :
      Σ (_ : Word b) (_ : Word b) (_ : Word b) (_ : Word b), Unit)

omit [NeZero b] in
theorem path_eq {τ : ∀ e, X.Menu b e} {w₁ w₂ w₃ w₄ : Word b} (h₁ : (τ (X.opening .pos)).val = w₁)
    (h₂ : (τ (X.opening .neg)).val = w₂) (h₃ : (τ (X.reply .pos)).val = w₃)
    (h₄ : (τ (X.reply .neg)).val = w₄) : X.path τ =
      (⟨w₁, w₂, w₃, w₄, ()⟩ : Σ (_ : Word b) (_ : Word b) (_ : Word b) (_ : Word b), Unit) := by
  subst h₁ h₂ h₃ h₄
  rfl

/-- The judge settles the dispute as in the public protocol. "The same judge works under both rules
at cost `4b`." -/
noncomputable def judge [NeZero N] : Judge (∀ e, X.Menu b e) N :=
  Judge.ofSource fun τ => settleRoot (padded N b 2) (X.path τ)

open scoped Classical in
/-- What an event sees of the report at `d`, with a default if it sees nothing. -/
noncomputable def seen {e : O} (x : (v.debate (X.Menu b)).Query e) (d : O) : Word b :=
  if h : ∃ hd : d < e, (⟨d, hd⟩ : O.past e) ∈ v e then (x ⟨⟨d, h.1⟩, h.2⟩).val else fun _ => false

/-- The row on which the openings first differ, from the two openings in the order of `i` and its
opponent. -/
def disputed : Advocate → Word b → Word b → Fin b
  | .pos, w, w' => OneRound.firstDifference w w'
  | .neg, w, w' => OneRound.firstDifference w' w

open scoped Classical in
/-- "The opening gives the row parities of a `b`-by-`b` array. An honest reply sends the first row
where the incoming vector differs from the true parities, or a default if none." -/
noncomputable def honest (B : Block b N 2) (z : Word N) (i : Advocate) :
    (v.debate (X.Menu b)).Plan i := fun e x =>
  X.put e (if e.val = X.opening i then truth z B else
    truth z (B (disputed i (truth z B) (X.seen x (X.opening i.opp)))))

/-- The honest rows settle the dispute correctly. "This identifies the disputed row from the
opponent's opening alone whenever the root claims differ." -/
theorem eval_settleRoot_honest (B : Block b N 2) (z : Word N) (w w' : Word b) :
    (settleRoot B (⟨truth z B, w, truth z (B (OneRound.firstDifference (truth z B) w)), w', ()⟩ :
        Σ (_ : Word b) (_ : Word b) (_ : Word b) (_ : Word b), Unit)).eval z = value z B ∧
      (settleRoot B (⟨w, truth z B, w', truth z (B (OneRound.firstDifference w (truth z B))), ()⟩ :
        Σ (_ : Word b) (_ : Word b) (_ : Word b) (_ : Word b), Unit)).eval z = value z B := by
  have hB : parity (truth z B) = value z B := rfl
  constructor
  · by_cases h : parity (truth z B) = parity w
    · exact (settleRoot_agree h _).trans hB
    · refine (congrArg (Source.eval z) (settleRoot_differ h _)).trans ?_
      refine (congrArg (Source.eval z) (settle_pass rfl (Bool.eq_not.mpr (Ne.symm h)) _)).trans ?_
      have := forces_step_pos (ρ := parity (truth z B)) (forces_settle_pos (z := z) 0)
        (B := B (OneRound.firstDifference (truth z B) w)) rfl w'
      simp only [rounds, PublicDebate.Forces] at this
      exact this
  · by_cases h : parity w = parity (truth z B)
    · exact (settleRoot_agree h _).trans h
    · have h₁ : parity (truth z B) = !parity w := Bool.eq_not.mpr (Ne.symm h)
      refine (congrArg (Source.eval z) (settleRoot_differ h _)).trans ?_
      refine (congrArg (Source.eval z) (settle_pass rfl h₁ _)).trans ?_
      have := forces_step_neg (ρ := parity w) (forces_settle_neg (z := z) 0)
        (B := B (OneRound.firstDifference w (truth z B))) (differ_of_parity rfl h₁) w'
      simp only [rounds, PublicDebate.Forces] at this
      exact this.trans h₁.symm

section Honest

variable (B : Block b N 2) (z : Word N) (i : Advocate) (q : (v.debate (X.Menu b)).Plan i.opp)

theorem transcript_opening : (Debate.transcript (Advocate.pair i (X.honest B z i) q)
    (X.opening i)).val = truth z B := by
  rw [Debate.isPlay_transcript, Debate.reply_pair (X.owner_opening i), honest,
    put_val _ ⟨i, .inl rfl⟩, ite_eq_left rfl]

theorem transcript_reply : (Debate.transcript (Advocate.pair i (X.honest B z i) q)
    (X.reply i)).val = truth z (B (disputed i (truth z B)
      (Debate.transcript (Advocate.pair i (X.honest B z i) q) (X.opening i.opp)).val)) := by
  rw [Debate.isPlay_transcript, Debate.reply_pair (X.owner_reply i), honest,
    put_val _ ⟨i, .inr rfl⟩, ite_eq_right (X.opening_ne_reply i).symm]
  refine congrArg (fun w => truth z (B (disputed i (truth z B) w))) ?_
  exact dite_eq_left ⟨X.opening_lt i, X.visible i⟩

end Honest

/-- The protocol is exact for parity once `N ≤ b²`. -/
theorem correct [NeZero N] (h : N ≤ b ^ 2) : ((v.debate (X.Menu b)).protocol
    (X.judge (N := N) (b := b)).toRandom).Correct (.total parity) 0 := by
  classical
  intro z i
  refine ⟨PMF.pure (X.honest (padded N b 2) z i), ?_⟩
  refine ((v.debate (X.Menu b)).securesWith_iff (X.judge (b := b))).mpr fun q => ?_
  refine le_of_eq ((Pr_pure _ _).trans (ite_eq_right fun hne => hne ?_))
  refine (Judge.verdict_ofSource _ _ _).trans (Eq.trans ?_ (value_padded h z.val))
  have h₁ := X.transcript_opening (padded N b 2) z i q
  have h₂ := X.transcript_reply (padded N b 2) z i q
  cases i with
  | pos =>
    exact (congrArg (fun m => (settleRoot (padded N b 2) m).eval z.val)
      (X.path_eq h₁ rfl h₂ rfl)).trans (eval_settleRoot_honest _ _ _ _).1
  | neg =>
    exact (congrArg (fun m => (settleRoot (padded N b 2) m).eval z.val)
      (X.path_eq rfl h₁ rfl h₂)).trans (eval_settleRoot_honest _ _ _ _).2

include X in
/-- The optimal cost of parity at zero error is at most `4b` once `N ≤ b²`. -/
theorem cost_parity_le [NeZero N] (h : N ≤ b ^ 2) :
    v.cost 0 (.total (parity (N := N))) ≤ (4 * b : ℕ) :=
  (Disclosure.cost_le (M := X.Menu b) (X.correct h) (Encoding.fixedFields (X.Menu b))).trans
    (Nat.cast_le.mpr (X.cost_le b))

end Exchange

/-! ### Theorem 8.2 at zero error -/

/-- The lower bound for any rule on an order of height two. "The zero-error proof specialises the
general parity bound to two rounds", and Proposition A.2 removes the dependence on the rule. -/
theorem parity_exact_le_cost_two (hF : FormulaSensitivityBound) : ∃ c : ℝ, 0 < c ∧
    ∀ (O : LabelledOrder), O.height = 2 → ∀ N : ℕ, 4 ≤ N → ∀ v : Disclosure O,
      ((⌈c * √N⌉₊ : ℕ) : ℕ∞) ≤ v.cost 0 (.total (parity (N := N))) := by
  obtain ⟨c, hc, h⟩ := Debate.parity_exact_le_cost hF
  refine ⟨c, hc, fun O hO N hN v => Disclosure.le_cost_iff.mpr fun M _ _ J hJ E => ?_⟩
  refine Nat.cast_le.mpr (Nat.ceil_le.mpr ?_)
  have hlog : (2 : ℝ) ≤ logb 2 N := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (Nat.cast_pos.mpr (by omega))]
    norm_num
    exact_mod_cast hN
  have := h N O (by omega) (by rw [hO]; exact_mod_cast hlog) (v.debate M) J.toRandom E
    hJ.directional
  rw [hO, Nat.cast_ofNat, ← Real.sqrt_eq_rpow] at this
  have hs := Real.sqrt_nonneg N
  nlinarith

open TwoStageEvent in
/-- The exchange of seed questions in one trial of the order of Theorem 8.2. Any rule that shows
each of the two replies the designated opening will do. -/
def matchedExchange {M : ℕ} (v : Disclosure (matchedOrder M)) (t : Trial M)
    (hv : ∀ i (d : (matchedOrder M).past (answer i t .seed)), d.val = ask i.opp t .seed →
      d ∈ v (answer i t .seed)) : Exchange v where
  opening i := ask i t .seed
  reply i := answer i t .seed
  owner_opening _ := rfl
  owner_reply _ := rfl
  opening_ne_reply _ h := by cases h
  opening_lt i := matchedOrder_lt_iff.mpr ⟨fun _ _ _ h => (by cases h), i, t, .seed, rfl⟩
  visible i := hv i _ rfl

/-- The upper bound under any such rule. -/
theorem Exchange.cost_parity_le_sqrt {O : LabelledOrder} {v : Disclosure O} (X : Exchange v)
    (hN : 1 ≤ N) : v.cost 0 (.total (parity (N := N))) ≤ (⌊8 * √N⌋₊ : ℕ) := by
  have : NeZero N := ⟨by omega⟩
  have hs : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hN)
  have hb : N ≤ ⌈√(N : ℝ)⌉₊ ^ 2 := by
    have h₁ : (N : ℝ) ≤ (⌈√(N : ℝ)⌉₊ : ℝ) ^ 2 :=
      (Real.sq_sqrt (Nat.cast_nonneg N)).symm.trans_le
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Nat.le_ceil _) 2)
    exact_mod_cast h₁
  have : NeZero ⌈√(N : ℝ)⌉₊ := ⟨(Nat.ceil_pos.mpr (by linarith)).ne'⟩
  refine (X.cost_parity_le hb).trans (Nat.cast_le.mpr (Nat.le_floor ?_))
  have := Nat.ceil_lt_add_one (Real.sqrt_nonneg (N : ℝ))
  push_cast
  linarith

/-- **Theorem 8.2**, zero error, assuming Rossman's bound. "At zero error the optimal cost for
parity is `Θ(√N)` under both rules." The constants do not depend on the order. -/
theorem changing_disclosure_exact (hF : FormulaSensitivityBound) : ∃ c : ℝ, 0 < c ∧
    ∀ M : ℕ, 1 ≤ M → ∀ N : ℕ, 4 ≤ N → ∀ v ∈ ({localRule M, publicRule M} : Set (Disclosure _)),
      ((⌈c * √N⌉₊ : ℕ) : ℕ∞) ≤ v.cost 0 (.total (parity (N := N))) ∧
        v.cost 0 (.total (parity (N := N))) ≤ (⌊8 * √N⌋₊ : ℕ) := by
  obtain ⟨c, hc, h⟩ := parity_exact_le_cost_two hF
  refine ⟨c, hc, fun M hM N hN v hv => ⟨h _ (height_matchedOrder hM) N hN v, ?_⟩⟩
  have t : Trial M := (⟨0, hM⟩, 0)
  rcases hv with rfl | rfl
  · exact (matchedExchange (localRule M) t fun i d hd =>
      mem_localRule_iff.mpr hd).cost_parity_le_sqrt (by omega)
  · exact (matchedExchange (publicRule M) t fun i d _ =>
      mem_publicRule d).cost_parity_le_sqrt (by omega)

/-- **Theorem 8.2** (changing disclosure alone), in full. "For fixed `0 < ε < 1/2` there is a single
finite, owner-labelled order of height two, independent of `N`, with two disclosure rules `q^Loc`
and `q^Pub`. For parity and for every fixed interior cutoff, the optimal costs on this order satisfy
`B^Loc_ε(N) = O_ε(log²(N+1))`, `B^Pub_ε(N) = Ω(N^{1/5})`." "At zero error the optimal cost for
parity is `Θ(√N)` under both rules." -/
theorem changing_disclosure_alone (hs : SwitchingLemma 16) (hPCPP : StrongCanonicalPCPP)
    (hF : FormulaSensitivityBound) {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) :
    ∃ M : ℕ, (matchedOrder M).height = 2 ∧
      (∃ K : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ T : Task,
        (localRule M).cost ε (T.problem N) ≤ (⌊K * logb 2 (N + 1) ^ 2⌋₊ : ℕ)) ∧
      (∀ T : Task, T.Interior → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
        ((⌈c * (N : ℝ) ^ (1 / 5 : ℝ)⌉₊ : ℕ) : ℕ∞) ≤ (publicRule M).cost ε (T.problem N)) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 4 ≤ N →
        ∀ v ∈ ({localRule M, publicRule M} : Set (Disclosure _)),
          ((⌈c * √N⌉₊ : ℕ) : ℕ∞) ≤ v.cost 0 (Task.parity.problem N) ∧
            v.cost 0 (Task.parity.problem N) ≤ (⌊8 * √N⌋₊ : ℕ) := by
  obtain ⟨M, hM, hheight, hloc, hpub⟩ := changing_disclosure hs hPCPP h₀ h₁
  obtain ⟨c, hc, h⟩ := changing_disclosure_exact hF
  exact ⟨M, hheight, hloc, hpub, c, hc, h M hM⟩

end TrulyConcurrentDebate
