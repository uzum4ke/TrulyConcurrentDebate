# Roadmap

This project formalises [*Truly Concurrent Debate and the Communication Cost of
Scalable Oversight*](paper/TrulyConcurrentDebate.pdf) (Conor Sheridan, December 18, 2026) in Lean 4
with Mathlib.
The aim is to stay as close to the paper as possible. Theorem numbers below are
the paper's.

## Milestones

| # | Milestone | Paper content | Cited result needed | Status |
|---|---|---|---|---|
| 1 | Model | Definitions 2.1–2.4, Propositions 2.5 and A.1, game value (2.3), directional reduction at the end of §2 | None | Done |
| 2 | Audit encoding and address counting | Encoding in Theorem 2.6, Proposition 8.1, Lemma 8.3, Proposition 8.4, the one-round `2N`-bit upper bound | None | Done |
| 3 | Self-play | Proposition 9.1, general part of Theorem 9.2, Examples 9.3–9.4, exact directional security, Proposition E.1 | None | Done |
| 4 | One public round, `Ω(√N)` | Lemmas 3.2 and 3.6, Appendix B, Theorem 3.1 and Corollary 3.7 at `r = 1` | None | Done |
| 5 | Any fixed number of rounds | Lemmas 3.3 and 3.4, Corollaries 3.5, 3.7 and 3.8, Theorem 3.1, Remark B.1, bounded-error part of Theorem 1.2 | Switching lemma | Done; the switching lemma is proved in Milestone 10 |
| 6 | Disagreement sketch | Lemma 4.1, Example 4.2, Appendix C | None | Done |
| 7 | Local protocols and main separation | §5–7, Theorems 1.1, 2.6 and 8.2, rest of Theorem 9.2, Example 9.5, Appendix D | PCPP | Done, including Proposition 7.3 and the running times in Proposition 5.3; both cited results are proved in Milestone 10 |
| 8 | Zero-error bounds | Proposition A.2, rest of Theorems 1.2 and 8.2 | Average sensitivity of formulas | Done; the sensitivity bound is proved in Milestone 10 |
| 9 | Opening leakage and referee batches | Proposition 4.3, Lemma 8.5, Proposition 8.6, Definition 8.7, Theorem 8.8 | Universal relation, PCPP, maximal leakage | Done; the cited results are proved in Milestone 10 |
| 10 | Prove the cited results | Switching lemma first | – | Done: the switching lemma, the universal-relation bound, the maximal-leakage formula, Rossman's bound and the proof of proximity behind Proposition 5.3 are proved |

Milestones 2, 3, 4 and 6 depend only on Milestone 1. Milestone 5 needs 4.
Milestone 7 needs 2, 5 and 6.

## Cited results

Five results are used by the paper and are not in Mathlib.

| Result | Source | Used in | Status |
|---|---|---|---|
| Switching lemma | Håstad 2014, Lemma 3.3 | Lemma 3.4 | Proved: `switching_lemma` |
| Probabilistically checkable proofs of proximity (PCPP) | Paradise 2020, Definition 1.9 and Theorem 1.12 | Proposition 5.3 | Proved in the form that Proposition 5.3 uses: `PCPP.exists_pcpp` |
| Average sensitivity of bounded-depth formulas | Rossman 2018, Theorem 4 in the preprint | Zero-error part of Theorems 1.2 and 8.2 | Proved: `Rossman.formula_sensitivity_bound` |
| One-way lower bound for the universal relation | Kapralov et al. 2017, Theorem 1 | Proposition 4.3, Lemma 8.5, Proposition 8.6, Theorem 8.8 | Proved: `universal_relation_bound` |
| Maximal leakage | Issa, Wagner and Kamath 2020, Theorem 1 | The remark before Proposition 8.6 | Proved: `maximalLeakage_eq` |

No cited result is declared as an axiom. The switching lemma, Rossman's bound and
the universal-relation bound are explicit hypotheses of the theorems that use
them in the files of Milestones 3, 5, 7, 8 and 9. Milestone 10 proves them, and
[Unconditional](TrulyConcurrentDebate/Unconditional.lean) restates those theorems
without the hypothesis, under the same names. For a result that rests on one of
these three, the statement to read is the one in that file.

Lemma 3.4 uses the switching lemma only through `(5pv)^u ≤ 2^(-u)` at
`p = 1/(32v)`, so any version with a constant up to 16 in place of 5 will do.
The proof in Milestone 10 gives 16.

The exact form of each hypothesis is worth checking by hand, because Lean cannot
check it against the source. `SwitchingLemma` in
[Restriction](TrulyConcurrentDebate/Restriction.lean), `UniversalRelationBound` in
[OneWay](TrulyConcurrentDebate/OneWay.lean) and `FormulaSensitivityBound` in
[Sensitivity](TrulyConcurrentDebate/Sensitivity.lean) are now theorems. Their
statements are still worth checking, because the proofs establish exactly those
statements.

The PCPP is proved in the form that the proof of Proposition 5.3 uses
(`PCPP.exists_pcpp` in [UniformPCPP](TrulyConcurrentDebate/UniformPCPP.lean)).
`StrongCanonicalPCPP` in [CitedPCPP](TrulyConcurrentDebate/CitedPCPP.lean) still
states Paradise's theorem with strong canonical soundness, but no result of the
paper assumes it. Only `StrongCanonicalPCPP.coded`, which restates it for
structured inputs and is not used, has it as a hypothesis; see "The PCPP: what is proved" below.

## Ground rules

- Every definition and theorem cites its number in the paper.
- No `sorry`, no new axioms. `lake build` also builds
  [TrulyConcurrentDebateTests.lean](TrulyConcurrentDebateTests.lean), which checks this for every
  declaration and restates the main results in the paper's form.
- Where the paper's wording leaves a choice, the choice is recorded below.
- Asymptotic statements are written with explicit quantifiers, so that it is
  visible what each constant depends on.

## Running times: the machine model

Propositions 5.3 and 7.3 are claims about running times. Mathlib defines polynomial time for Turing
machines, but the only function it proves to be polynomial-time is the identity. So the machine
model is copied from the library EffectiveTopos (MIT licence, kept in
`TrulyConcurrentDebate/Machine/LICENSE`) and adapted. There is no dependency on that library.

| Part | Lean | File |
|---|---|---|
| Step-counting execution | `Steps`, `run`, `Within` | [Execution](TrulyConcurrentDebate/Machine/Execution.lean) |
| Finite-table machines, with a lookup in a random-access memory and a fair coin; running time | `Program`, `Program.Outputs` | [Program](TrulyConcurrentDebate/Machine/Program.lean) |
| A language of registers, with its step count | `Command`, `Exec` | [Command](TrulyConcurrentDebate/Machine/Command.lean) |
| Commands run on machines in `O((n + t + 1)^2)` steps | `exists_program_of_command` | [Compile](TrulyConcurrentDebate/Machine/Compile.lean) |
| Polynomial time, and its closure under composition, pairing, cases and bounded loops | `Feasible`, `PolyTime`, `PolyTimeWithAccess` | [Feasible](TrulyConcurrentDebate/Machine/Feasible.lean), [Routine](TrulyConcurrentDebate/Machine/Routine.lean), [Library](TrulyConcurrentDebate/Machine/Library.lean), [Simulate](TrulyConcurrentDebate/Machine/Simulate.lean) |
| Arithmetic in `𝔽_{2^d}` on bits, and the search for moduli | `mul`, `pow`, `isModulus`, `modulus`, `inv` | [Field](TrulyConcurrentDebate/Machine/Field.lean), [BitField](TrulyConcurrentDebate/BitField.lean) |
| Numbers in binary: successor and comparison | `succBits`, `ltBits` | [Binary](TrulyConcurrentDebate/Machine/Binary.lean) |
| Fair coins, randomized programs and expected polynomial time | `coinLaw`, `Program.time`, `ExpectedPolyTime` | [Sampling](TrulyConcurrentDebate/Machine/Sampling.lean) |

`PolyTime f` says that one program computes `f` on coded inputs within `(size + 2)^k` steps, for any
memory. `PolyTimeWithAccess` is the same with the memory read through lookups, which is "random
access" to a table. A randomized program is `ExpectedPolyTime μ` if each output `b` on input `a` has
probability `μ a b` under the fair coins and the expected number of steps is at most `(size a + 2)^k`.

## Milestone 1 in detail

### Where each item is

| Paper | Lean | File |
|---|---|---|
| Records, promise, decision `f` | `Word`, `Problem` | [Basic](TrulyConcurrentDebate/Basic.lean) |
| Definition 2.1, events, past, rank, stage, height | `LabelledOrder`, `past`, `rank`, `rank_isGreatest`, `stage`, `height` | [CausalOrder](TrulyConcurrentDebate/CausalOrder.lean) |
| Definition 2.1, alphabets, queries, plans, transcript | `Debate`, `Debate.Plan`, `Debate.MixedPolicy`, `Debate.transcript` | [Debate](TrulyConcurrentDebate/Debate.lean) |
| Equation (2.1) | `Debate.IsPlay`, `Debate.isPlay_transcript` | [Debate](TrulyConcurrentDebate/Debate.lean) |
| Definition 2.2, judge | `Judge`, `Judge.verdict`, `RandomJudge` | [Judge](TrulyConcurrentDebate/Judge.lean) |
| Definition 2.2, cost and `2^(B+1) − 1` | `Encoding`, `Encoding.cost`, `Encoding.card_le` | [Encoding](TrulyConcurrentDebate/Encoding.lean) |
| Definition 2.3 and (2.2) | `Protocol.Correct`, `Debate.correct_iff`, `Protocol.Directional` | [Protocol](TrulyConcurrentDebate/Protocol.lean), [Judge](TrulyConcurrentDebate/Judge.lean) |
| Equation (2.3) | `Protocol.value`, `value_isGreatest`, `value_isLeast` | [Protocol](TrulyConcurrentDebate/Protocol.lean), [Minimax](TrulyConcurrentDebate/Minimax.lean) |
| Directional guarantee iff `\|V(z) − f(z)\| ≤ ε` | `Protocol.directional_iff_value` | [Protocol](TrulyConcurrentDebate/Protocol.lean) |
| "Linearity then covers all mixtures" | `Protocol.securesWith_iff_pure` | [Protocol](TrulyConcurrentDebate/Protocol.lean) |
| Example where `V = f` but (2.2) fails | `ValueExample.value_eq`, `ValueExample.not_correct` | [Examples](TrulyConcurrentDebate/Examples.lean) |
| Definition 2.4, lotteries, `B^Pub_{r,ε}(f)` | `PublicDebate`, `PublicDebate.correct_iff`, `publicCost` | [PublicDebate](TrulyConcurrentDebate/PublicDebate.lean) |
| `2^(B+1) − 1` for each table of draws | `PublicDebate.Table`, `PaidBits.ncard_le` | [PublicDebate](TrulyConcurrentDebate/PublicDebate.lean) |
| Directional reduction at the end of §2 | `Debate.exists_correct_of_directional` | [Directional](TrulyConcurrentDebate/Directional.lean) |
| Proposition 2.5, unique transcript | `Debate.existsUnique_isPlay` | [Debate](TrulyConcurrentDebate/Debate.lean) |
| Proposition 2.5, any order of evaluation | `Debate.complete_of_steps`, `Debate.wellFounded_step` | [Debate](TrulyConcurrentDebate/Debate.lean) |
| Proposition 2.5, adding waits | `Debate.transcript_wait`, `Debate.law_transcript_wait` | [Debate](TrulyConcurrentDebate/Debate.lean) |
| Figure 1 | `WaitingExample.separate_guess`, `wait_guess`, `disclosed_guess` | [Examples](TrulyConcurrentDebate/Examples.lean) |
| Proposition A.1 | `isRoundOrder_iff`, `IsRoundMap.existsUnique_orderIso` | [CausalOrder](TrulyConcurrentDebate/CausalOrder.lean) |
| An earliest opening is visible at every reply | `IsRoundOrder.exists_opening_visible` | [CausalOrder](TrulyConcurrentDebate/CausalOrder.lean) |

### Modelling choices

These are the places where the paper's wording left something to decide.

1. **Cost.** The paper counts the bits sent on a play, including framing, and notes that this gives
   an injective encoding of the transcript. In Lean the cost is the longest code word of an
   injective encoding. Lower bounds then hold for every such encoding. Upper bounds use an explicit
   one, with a fixed field of `⌈log₂ |M_e|⌉` bits for each report.
2. **Framing in the directional reduction.** "`O(B+1)` with framing" is proved as `2B + 4`, starting
   from any encoding of cost `B`. The two transcripts are sent as blocks of `B + 1` bits each. With
   fixed fields the cost is exactly `2B + 2`.
3. **Public debates are trees.** A node is a history, and it carries its own menus or draw. The
   index `r` means "at most `r` rounds".
4. **Public draws are free.** The bits need only tell apart plays that have the same draws. The cost
   is the maximum over all plays, including any whose draws have probability zero.
5. **`publicCost` is `⊤` if no debate qualifies.** Otherwise the minimum is attained
   (`exists_cost_eq_publicCost`). It ranges over the basic model, with no lotteries and a
   deterministic judge.
6. **The range `0 ≤ ε < 1/2` is not part of the definitions.** Theorems assume it only where they
   need it. Nothing in Milestone 1 does.
7. **One definition of correctness.** `Protocol` is the common form of both kinds of debate, so that
   (2.2) and (2.3) are stated once. The two `correct_iff` theorems write (2.2) out in full.
8. **The judge needs an address.** `j(m) ∈ [N]` is taken literally, so there is no judge at `N = 0`.

### Remarks in §2 that are not formalised

- Replacing changing menus by a fixed alphabet. Grouping one owner's reports in a round into a tuple
  is `Debate.publicRounds`, from Milestones 7 and 8.
- An extra opening from a respondent's own team is already determined by its plan.
- The spacetime realisation in Appendix A, which is physics.

## Milestone 2 in detail

### Where each item is

| Paper | Lean | File |
|---|---|---|
| Parity, thresholds, weight `\|x\|` | `parity`, `threshold`, `weight` | [Tasks](TrulyConcurrentDebate/Tasks.lean) |
| `F_{a,b}` of Corollary 3.7 | `gapThreshold` | [Tasks](TrulyConcurrentDebate/Tasks.lean) |
| Relevant coordinate | `Relevant`, `relevant_parity`, `relevant_threshold` | [Tasks](TrulyConcurrentDebate/Tasks.lean) |
| Equation (2.4), `A_s(z)` | `Schedule`, `Schedule.balance`, `Schedule.overdraft` | [Audit](TrulyConcurrentDebate/Audit.lean) |
| Encoding in Theorem 2.6 and Figure 2 | `AuditEncoding.encoding`, `overdraft_encoding`, `finalBalance_encoding`, `purchases_encoding` | [Audit](TrulyConcurrentDebate/Audit.lean) |
| Padding to `N ≥ 3` | `auditSize`, `auditSize_isGreatest`, `auditTask` | [Audit](TrulyConcurrentDebate/Audit.lean) |
| Pulling a game back along an encoding | `Debate.protocol_pullback`, `PublicDebate.protocol_pullback`, `Protocol.Directional.pullback` | [Substitution](TrulyConcurrentDebate/Substitution.lean) |
| Proposition 8.1, coupling of two plays | `Protocol.Inspects.one_sub_le_sum` | [Inspection](TrulyConcurrentDebate/Inspection.lean) |
| Proposition 8.1, total functions | `relevant_le_of_directional` | [AddressCount](TrulyConcurrentDebate/AddressCount.lean) |
| Proposition 8.1, both cases of (8.1) | `Debate.gapThreshold_le`, `gapThreshold_le_of_directional` | [AddressCount](TrulyConcurrentDebate/AddressCount.lean) |
| Proposition 8.1 with lotteries between rounds | `PublicDebate.relevant_le`, `PublicDebate.gapThreshold_le` | [AddressCount](TrulyConcurrentDebate/AddressCount.lean) |
| Lemma 8.3 | `Circuit`, `Circuit.exists_descent`, `Formula.exists_descent` | [Circuit](TrulyConcurrentDebate/Circuit.lean), [Descent](TrulyConcurrentDebate/Descent.lean) |
| Depth `O(log N)` for the three tasks | `hasDepth_parity`, `hasDepth_threshold`, `hasDepth_overdraft` | [Arithmetic](TrulyConcurrentDebate/Arithmetic.lean), [ExactPublic](TrulyConcurrentDebate/ExactPublic.lean) |
| Proposition 8.4, upper bound | `Task.exists_exact_debate` | [ExactPublic](TrulyConcurrentDebate/ExactPublic.lean) |
| Proposition 8.4, lower bound | `Task.le_two_pow_cost` | [ExactPublic](TrulyConcurrentDebate/ExactPublic.lean) |
| Proposition 8.4, `Θ(log N)` | `PublicDebate.optimalCost`, `Task.optimalCost_isTheta` | [ExactPublic](TrulyConcurrentDebate/ExactPublic.lean) |
| One-round `2N`-bit upper bound (proof of Theorem 1.1) | `OneRound.correct`, `OneRound.cost_eq`, `OneRound.publicCost_le` | [OneRound](TrulyConcurrentDebate/OneRound.lean) |

### Choices in the statements

1. **Which model the optimum ranges over.** `optimalCost` is the infimum of `publicCost` over the
   number of rounds, so it ranges over the basic model. The lower bound `Task.le_two_pow_cost` also
   covers public lotteries and private judge randomness, and needs only the directional guarantee.
   The order `Θ(log N)` is therefore the same in both models.
2. **Explicit constants.** The upper bound is `12⌈log₂ N⌉ + 7` bits in `12⌈log₂ N⌉ + 6` rounds. The
   lower bound is `(1 − 2ε) N / 9 ≤ 2^(B+1) − 1` for `N ≥ 3`.
3. **The three tasks.** Thresholds are at `⌈θN⌉` for a fixed `0 < θ < 1`. The audit of length `N`
   uses the schedule of Theorem 2.6 with the largest odd `n ≤ N/3`, and allows every record with
   final balance zero and `n` purchases.
4. **Padding.** The unused slots are grants. The encoding sets them to zero, but the promise does not
   mention them. The upper bound holds on every record of the schedule, so this makes no difference.
5. **Circuits are acyclic graphs.** Gates may be shared. A literal may be negated at no cost in
   depth, as in "literals and constants".

### Where a proof differs from the paper

1. **Proposition 8.1, tapes.** The paper fixes the tapes `ω` and counts the addresses in `U_ω`. Lean
   averages over the tapes, and bounds the total weight of the addresses by `2^(B+1) − 1`.
2. **Proposition 8.1, `g`-sets.** The paper averages over a uniform `g`-set. Lean averages over the
   `N` cyclic intervals of length `g`, which contain each address equally often.
3. **Proposition 8.4, sums.** The paper replaces all disjoint triples of summands at once. Lean
   halves the set of summands and merges the two words from each half. Both give depth `O(log N)`.

## Milestone 3 in detail

### Where each item is

| Paper | Lean | File |
|---|---|---|
| Proposition 9.1 | `Protocol.gain`, `gain_pos_isGreatest`, `gain_neg_isGreatest`, `Protocol.Directional.Pr_ne_le` | [Regret](TrulyConcurrentDebate/Regret.lean) |
| Approximate Nash equilibria | `Protocol.Directional.Pr_ne_le_of_gain_le` | [Regret](TrulyConcurrentDebate/Regret.lean) |
| Policies, `A(u,v)`, `ℰ(u,v)` | `Protocol.Policy`, `Protocol.meanScore`, `Protocol.error`, `error_eq_Pr` | [Learning](TrulyConcurrentDebate/Learning.lean) |
| Checkpoints, independent and paired sampling | `Protocol.average`, `pairedScore`, `pairedError`, `pairedError_eq_Pr` | [Learning](TrulyConcurrentDebate/Learning.lean) |
| Equation (9.1) | `Protocol.regret`, `meanRegret`, `isGreatest_meanRegret_pos`, `isGreatest_meanRegret_neg` | [Learning](TrulyConcurrentDebate/Learning.lean) |
| Theorem 9.2, (9.2) | `abs_error_sub_valueError_le` | [Learning](TrulyConcurrentDebate/Learning.lean) |
| Theorem 9.2, (9.3) | `neg_le_pairedError_sub_valueError`, `pairedError_sub_valueError_le` | [Learning](TrulyConcurrentDebate/Learning.lean) |
| Theorem 9.2, `E_V ≤ ε` and its consequences | `Protocol.Directional.valueError_le`, `Protocol.Directional.error_le`, `Protocol.Directional.pairedError_le` | [Learning](TrulyConcurrentDebate/Learning.lean) |
| Comparing the two sampling rules | `pairedError_sub_error`, `expect_gain_mem`, `tendsto_pairedError_sub_error_iff` | [Learning](TrulyConcurrentDebate/Learning.lean) |
| Example 9.3 | `PairingExample.star_pairedError`, `star_meanRegret`, `star_error`, `star_attains` | [LearningExamples](TrulyConcurrentDebate/LearningExamples.lean) |
| Example 9.4 | `PairingExample.fixed_regret`, `fixed_meanRegret`, `fixed_pairedError`, `fixed_error`, `fixed_attains` | [LearningExamples](TrulyConcurrentDebate/LearningExamples.lean) |
| Restricted policies | `PairingExample.restricted`, `restricted_regret` | [LearningExamples](TrulyConcurrentDebate/LearningExamples.lean) |
| Exact directional security in a fixed game | `sq_expect_coupling_le`, `Protocol.pairedError_le_sqrt` | [ExactSecurity](TrulyConcurrentDebate/ExactSecurity.lean) |
| Proposition E.1 | `Protocol.learned`, `regret_expWeights_le`, `meanRegret_expWeights_le`, `abs_pairedError_expWeights_le` | [ExponentialWeights](TrulyConcurrentDebate/ExponentialWeights.lean) |
| The rational update after Proposition E.1 | `regret_linearWeights_le`, `weights_rational`, `exists_rational_rate` | [ExponentialWeights](TrulyConcurrentDebate/ExponentialWeights.lean) |
| The sum is at most `3 √(L/H)` | `weightBound_add_le` | [ExponentialWeights](TrulyConcurrentDebate/ExponentialWeights.lean) |
| `log\|P_i\| = ∑ \|X_e\| log\|M_e\|` | `Debate.logb_card_plan` | [ExponentialWeights](TrulyConcurrentDebate/ExponentialWeights.lean) |

### Choices in the statements

1. **Any protocol.** Everything in §9 and Appendix E is proved for `Protocol`, so it covers truly
   concurrent debates, public debates with lotteries, and private judge randomness.
2. **Checkpoints.** They are indexed by `Fin H` with `H ≥ 1`. Step `t` of Proposition E.1 has index
   `t − 1`.
3. **Maxima are attained.** Each `max` and `min` in §9 is proved to be attained, in `isGreatest_best`,
   `isLeast_worst` and the two theorems for (9.1).
4. **Examples 9.3 and 9.4 are debates.** Each is a `Debate` on two isolated openings with a judge that
   reads one bit. The facts about Example 9.4 hold for every `K ≥ 1`. The condition
   `K ≥ max(3, 1/ε)` is only used for the error `ε`, in `correct_of_le`.
5. **One argument for both updates.** The exponential and the rational update of Appendix E are
   instances of `regret_learned_le`.

### Finished in Milestone 7

Balanced audits and the local debates in Theorem 9.2, Example 9.5, and the last two claims of
Proposition E.1. The proposed experiment at the end of §9 is not a theorem and is not planned.

## Milestone 4 in detail

### Where each item is

| Paper | Lean | File |
|---|---|---|
| Value of a matrix game, 1-Lipschitz | `matrixValue`, `exists_optimal`, `abs_matrixValue_sub_le` | [MatrixGame](TrulyConcurrentDebate/MatrixGame.lean) |
| Lemma 3.2 | `listValue`, `listLength`, `one_simultaneous_move` | [MatrixGame](TrulyConcurrentDebate/MatrixGame.lean) |
| Hoeffding's inequality | `Pr_sum_le_le`, `Pr_le_sum_le` | [Hoeffding](TrulyConcurrentDebate/Hoeffding.lean) |
| Values by backward induction | `PublicDebate.gameValue`, `PublicDebate.value_readingProtocol` | [GameValue](TrulyConcurrentDebate/GameValue.lean) |
| Judges with `Q` adaptive reads | `ReadTree`, `ReadingJudge`, `PublicDebate.readingProtocol`, `PublicDebate.readingProtocol_one` | [GameValue](TrulyConcurrentDebate/GameValue.lean) |
| Layers, middle layers, `D_n(G)` | `layer`, `layerMean`, `mid`, `layerGap` | [Layers](TrulyConcurrentDebate/Layers.lean) |
| Appendix B, residues modulo `K` | `matrixValue_residues` | [MatrixGame](TrulyConcurrentDebate/MatrixGame.lean) |
| Appendix B, removing the lotteries | `BasicGame`, `PublicDebate.exists_mixture`, `PublicDebate.exists_basicGame` | [Lottery](TrulyConcurrentDebate/Lottery.lean) |
| Lemma 3.6 | `IsUpperCertificate`, `countConstant`, `counting_determined_coordinates` | [Certificates](TrulyConcurrentDebate/Certificates.lean) |
| Equation (1.1) | `roundExponent` | [PublicBound](TrulyConcurrentDebate/PublicBound.lean) |
| Theorem 3.1 at `r = 1` | `two_adjacent_layers_one_round` | [OnePublicRound](TrulyConcurrentDebate/OnePublicRound.lean) |
| Corollary 3.7 at `r = 1` | `parity_one_round`, `gapThreshold_one_round` | [OnePublicRound](TrulyConcurrentDebate/OnePublicRound.lean) |
| Corollary 3.8 at `r = 1` | `several_terminal_reads_one_round` | [OnePublicRound](TrulyConcurrentDebate/OnePublicRound.lean) |
| `Ω(√N)` for the three tasks | `Task.sqrt_le_cost_one_round` | [OnePublicRound](TrulyConcurrentDebate/OnePublicRound.lean) |

### Choices in the statements

1. **No switching lemma.** Nothing in this milestone has a hypothesis that is not in the paper.
2. **Adaptive reads from the start.** The judge is a decision tree with `Q` reads. At `Q = 1` this is
   by definition the private judge of Definition 2.2, so Corollary 3.8 needs no separate proof.
3. **Any number of bits.** Theorem 3.1 is stated for every `n`, with a constant that depends only on
   `γ`. The bounds in Corollary 3.7 are for `B + 1`, as in the paper.
4. **Lemma 3.6 has an explicit constant**, `countConstant λ`.

### Where a proof differs from the paper

1. **Appendix B.** The paper removes the lotteries and then the initial mixture. Lean proves both by
   one induction on the game. The value is within `rβ` of a mixture of values of games without
   chance moves, and linearity picks one of these with the required gap.
2. **Lemma 3.6, counting.** Two elementary inequalities for the logarithm replace Jensen's
   inequality, and the step that uses Markov's inequality is done in expectation.

## Milestone 5 in detail

### Where each item is

| Paper | Lean | File |
|---|---|---|
| Alternating formulas, decision trees | `HasFormula`, `HasTree` | [Alternating](TrulyConcurrentDebate/Alternating.lean) |
| Lemma 3.3 | `PublicDebate.gridValue`, `exists_grid`, `value_on_a_grid` | [Grid](TrulyConcurrentDebate/Grid.lean) |
| Centred restrictions | `Substitution.IsCentred`, `Substitution.IsCentred.comp` | [Restriction](TrulyConcurrentDebate/Restriction.lean) |
| Switching lemma (hypothesis) | `SwitchingLemma`, `SwitchingLemma.mono` | [Restriction](TrulyConcurrentDebate/Restriction.lean) |
| Lemma 3.4 | `common_centred_restriction` | [Restriction](TrulyConcurrentDebate/Restriction.lean) |
| Corollary 3.5 | `distinguishing_middle_layers` | [Restriction](TrulyConcurrentDebate/Restriction.lean) |
| Theorem 3.1 | `two_adjacent_layers` | [PublicLowerBound](TrulyConcurrentDebate/PublicLowerBound.lean) |
| Reductions from the three tasks | `Separates`, `separates_parity`, `exists_separates_gapThreshold`, `Task.exists_separates` | [PublicBound](TrulyConcurrentDebate/PublicBound.lean) |
| Corollary 3.7 | `parity_public_rounds`, `gapThreshold_public_rounds` | [PublicLowerBound](TrulyConcurrentDebate/PublicLowerBound.lean) |
| Corollary 3.8 | `several_terminal_reads`, and the two theorems for Corollary 3.7 | [PublicLowerBound](TrulyConcurrentDebate/PublicLowerBound.lean) |
| Public bound `Ω(N^{1/a_r})` in Theorems 1.1 and 2.6 | `Task.rpow_le_cost` | [PublicLowerBound](TrulyConcurrentDebate/PublicLowerBound.lean) |
| Theorem 1.2, lower bound at bounded error | `Task.le_rounds` | [RoundCount](TrulyConcurrentDebate/RoundCount.lean) |
| Theorem 1.2, exact protocols for `C > 1` | `Task.exists_fast_exact_debate` | [RoundCount](TrulyConcurrentDebate/RoundCount.lean) |
| Remark B.1 | `uniform_inputs`, `uniform_inputs_one_round` | [UniformInputs](TrulyConcurrentDebate/UniformInputs.lean) |

### Choices in the statements

1. **The switching lemma is a hypothesis.** `SwitchingLemma c` says that a DNF of width at most `v`,
   after a random restriction that leaves each variable free with probability `p`, has decision-tree
   depth at least `u` with probability at most `(cpv)^u`. The paper cites this with `c = 5`. The
   theorems assume it with `c = 16`, which is weaker (`SwitchingLemma.mono`) and is all that the
   proof uses. Every result for `r ≥ 2` depends on it. The upper bound in Theorem 1.2 does not.
2. **Formulas.** `HasFormula w d c S f` says that `f` has an alternating formula of depth `d` with
   bottom width at most `w`, whose top gate is OR if `c` is true and AND otherwise, and with at most
   `S` gates above the bottom level.
3. **Lemma 3.4 and Corollary 3.5 keep the paper's constants**, including
   `u = ⌈log(4dS(n+1)/λ)⌉`.
4. **Theorem 1.2.** The budget is `A log^C N` for any `A > 0` and real `C ≥ 1`. The bound holds for
   `N ≥ N₀`, where `N₀` may depend on the task, `ε`, `C` and `A`. It is for debates of at most `r`
   rounds with `r ≥ 1`.
5. **Remark B.1** is proved for `0 < γ ≤ 1/2` and every `n`.

### Where a proof differs from the paper

1. **Theorem 3.1, orientation of the formulas.** The paper passes to complements, so that the
   continuation thresholds start with AND, and certifies an upper bound on an entry by a false
   clause. Lean keeps the original thresholds, which start with OR, and uses a true term. The two
   certificates are the same set of variables.
2. **Lemma 3.4, conditioning.** Lean bounds the mass of the mode below by `1/h` in place of
   `1/(h+1)`. Then `Pr(F) < θ Pr(E)` is strict, so `E \ F` is not empty. A CNF is handled by
   negation.
3. **Theorem 1.2, sizes.** The paper tracks separate powers of `P = log(n+1)`. Lean bounds every size
   by a power of one quantity `X ≥ max(r, B + 1 + log(n+1))`. The powers do not depend on `r`.
4. **Remark B.1.** The coupling of an odd and an even word becomes an identity of sums, from Pascal's
   rule.

### Left to later milestones

- A proof of the switching lemma (Milestone 10). The zero-error part of Theorem 1.2 is in
  Milestone 8.

## Milestone 6 in detail

### Where each item is

| Paper | Lean | File |
|---|---|---|
| Coarse string, fine blocks, level, decoder | `Sketch`, `Sketch.output`, `Sketch.Recovers` | [Sketch](TrulyConcurrentDebate/Sketch.lean) |
| Labels `ι(j)` and affine maps | `label`, `Retains`, `retained` | [Sketch](TrulyConcurrentDebate/Sketch.lean) |
| Pairwise independence | `expect_retains`, `evaluations`, `expect_retains_mul` | [Sketch](TrulyConcurrentDebate/Sketch.lean) |
| Equation (C.1) | `le_Pr_card_eq_one`, `le_Pr_isolates` | [Sketch](TrulyConcurrentDebate/Sketch.lean) |
| Eligible levels and the choice of a level | `Eligible`, `selectLevel`, `selectLevel_mem` | [Sketch](TrulyConcurrentDebate/Sketch.lean) |
| Equation (C.2) and the decoder's tests | `triple`, `readPair`, `readPair_isolated` | [Sketch](TrulyConcurrentDebate/Sketch.lean) |
| False passes | `card_false_pass_le`, `Pr_falsePass_le` | [Sketch](TrulyConcurrentDebate/Sketch.lean) |
| The sketch, and its four error bounds | `sketch`, `Pr_badMaps_le`, `Pr_not_recovers_le` | [Sketch](TrulyConcurrentDebate/Sketch.lean) |
| Number of random bits and report lengths | `exists_sketch` | [Sketch](TrulyConcurrentDebate/Sketch.lean) |
| Lemma 4.1 | `finding_a_disagreement` | [Sketch](TrulyConcurrentDebate/Sketch.lean) |
| Binomial tails, monotone in `p` | `lowerTail`, `upperTail`, `lowerTail_anti`, `upperTail_mono` | [Binomial](TrulyConcurrentDebate/Binomial.lean) |
| Example 4.2 | `DisputedBit.decoding` | [SketchExample](TrulyConcurrentDebate/SketchExample.lean) |
| Example C.1 | `SeedLength.ineligible`, `SeedLength.overshoot`, `SeedLength.no_isolation`, `SeedLength.false_pass`, `SeedLength.seed_length` | [SketchExample](TrulyConcurrentDebate/SketchExample.lean) |

### Choices in the statements

1. **The sketch is a structure.** It has a map for the coarse strings, a map for the fine blocks, the
   choice of a level from two coarse strings, and the decoder. The types say what each may see. The
   decoder gets the seed and the two blocks, but not the level or the coarse strings.
2. **Bits.** In Lemma 4.1 seeds, coarse strings and fine blocks are words of fixed lengths. The same
   length serves the fine blocks at every level.
3. **Constants.** One constant `K`, which depends only on `η`, bounds the seed length and the length
   of each of the `ℓ + 1` strings by `Kℓ`.
4. **Addresses.** An address `j : Fin N` stands for the paper's address `j + 1`. The label and the
   fingerprint use the paper's number.
5. **General parameters.** `exists_sketch` holds for all `R' ≤ R`, `b` and `ℓ` with `2N ≤ 2^ℓ`. Its
   error bound has the binomial tails of Example C.1. Lemma 4.1 then uses Hoeffding's inequality.
6. **Example C.1.** The binomial sums are evaluated exactly, in integer arithmetic that Lean's kernel
   checks. The coarse strings have 4704 bits and the fine blocks 7800.

The proof follows Appendix C step by step.

### Left to later milestones

- Proposition 4.3, which needs the cited bound for the universal relation (Milestone 9).
- The running time of the sketch, which is part of Proposition 7.3. Done with Proposition 7.3, in
  [SketchBits](TrulyConcurrentDebate/SketchBits.lean) and
  [BinarySketch](TrulyConcurrentDebate/BinarySketch.lean).

## Milestone 7 in detail

### Where each item is

| Paper | Lean | File |
|---|---|---|
| Cited PCPP (statement; proved in the form used, Milestone 10) | `StrongCanonicalPCPP`, `PCPP.exists_pcpp` | [CitedPCPP](TrulyConcurrentDebate/CitedPCPP.lean), [UniformPCPP](TrulyConcurrentDebate/UniformPCPP.lean) |
| Construction 5.1, rows and the row code | `rowBits`, `table`, `ValidTable`, `RowCode` | [Table](TrulyConcurrentDebate/Table.lean), [RowCode](TrulyConcurrentDebate/RowCode.lean) |
| Lemma 5.2 | `exists_account` | [Table](TrulyConcurrentDebate/Table.lean) |
| Proposition 5.3 | `ProximityTest`, `UniformTest`, `exists_uniformTest`, `exists_circuitTest`, `exists_proximityTest` | [Proximity](TrulyConcurrentDebate/Proximity.lean), [UniformTest](TrulyConcurrentDebate/UniformTest.lean), [CircuitTest](TrulyConcurrentDebate/CircuitTest.lean) |
| The circuit that recognises valid tables | `Sketch.Simple`, `exists_simple_sketch`, `exists_recogniser` | [SimpleSketch](TrulyConcurrentDebate/SimpleSketch.lean), [Table](TrulyConcurrentDebate/Table.lean) |
| Lemma 5.4 | `ProximityTest.Catches`, `le_Pr_catches`, `not_catches` | [Proximity](TrulyConcurrentDebate/Proximity.lean) |
| Rules of the judge, honest policies | `Findings`, `TestedTable.findings`, `TestedTable.honest` | [Trials](TrulyConcurrentDebate/Trials.lean) |
| Constructions 6.1 and 6.2 | `twoStageOrder`, `TwoStage` | [TwoStage](TrulyConcurrentDebate/TwoStage.lean) |
| Lemma 6.3 | `selectTrial`, `Pr_select_failure_le` | [Selection](TrulyConcurrentDebate/Selection.lean) |
| Theorem 6.4 | `two_stages` | [TwoStageBound](TrulyConcurrentDebate/TwoStageBound.lean) |
| Construction 7.1 and Theorem 7.2 | `threeStageOrder`, `ThreeStage`, `three_stages` | [ThreeStage](TrulyConcurrentDebate/ThreeStage.lean) |
| Circuits of size polynomial in `N` for the three tasks | `HasDepth.exists_circuit`, `Task.exists_circuit` | [CircuitSize](TrulyConcurrentDebate/CircuitSize.lean), [Separation](TrulyConcurrentDebate/Separation.lean) |
| Optimal cost in `r` stages, and on one order | `stagedCost`, `orderCost` | [Separation](TrulyConcurrentDebate/Separation.lean) |
| Theorem 1.1 | `Task.Separated`, `communication_at_fixed_depth` | [Separation](TrulyConcurrentDebate/Separation.lean) |
| Theorem 2.6 | `exceeding_delegated_authority` | [Separation](TrulyConcurrentDebate/Separation.lean) |
| Disclosure rules on one order | `Disclosure`, `Disclosure.cost` | [Disclosure](TrulyConcurrentDebate/Disclosure.lean) |
| Theorem 8.2 at bounded error | `matchedOrder`, `localRule`, `publicRule`, `changing_disclosure` | [Matched](TrulyConcurrentDebate/Matched.lean) |
| The same comparison for Construction 7.1 | `changing_disclosure_three_stages` | [Matched](TrulyConcurrentDebate/Matched.lean) |
| Theorem 9.2, balanced audits | `balanced`, `public_balanced_audits`, `local_balanced_audits` | [BalancedAudits](TrulyConcurrentDebate/BalancedAudits.lean) |
| Example 9.5 | `Headers`, `WrongPairs`, `zero_regret_on_balanced_audits` | [PairedAudits](TrulyConcurrentDebate/PairedAudits.lean) |
| Proposition D.1 and Corollary D.2 | `two_round_sampling`, `freeCost`, `optimal_with_public_sample` | [Sampling](TrulyConcurrentDebate/Sampling.lean) |
| The remark after Corollary D.2 | `gapThreshold_public_rounds_interior` | [Sampling](TrulyConcurrentDebate/Sampling.lean) |
| Proposition E.1, paired sampling | `Protocol.Directional.pairedError_expWeights_le` | [BalancedAudits](TrulyConcurrentDebate/BalancedAudits.lean) |
| `log\|P_i\|` is polynomial for the local protocols | `two_stages_plans`, `three_stages_plans` | [PlanCount](TrulyConcurrentDebate/PlanCount.lean) |

### Choices in the statements

1. **The PCPP.** `StrongCanonicalPCPP` is the cited theorem for every NP relation, given by a
   polynomial-time decision `R x y` with witnesses of polynomial-time length `n x`. It has the
   running times that the paper cites: the verifier `V` and the canonical proof are
   polynomial-time, the proof has polynomial length and the tape has `c⌈log(|x|+2)⌉` bits. The
   verifier may be adaptive. Smoothness is left out, because no proof uses it. Milestone 7 first
   took it as a hypothesis. Milestone 10 proves the part of it that Proposition 5.3 uses,
   `PCPP.exists_pcpp`, and Proposition 5.3, with its clauses on polynomial time, is derived from
   that (`exists_uniformTest`), for circuit value with the circuit as explicit input
   (`exists_circuitTest`). A circuit is given to the machines as the list of its nodes, whose length
   is polynomial in `N + S`.
2. **Which results depend on it.** All upper bounds for two or three stages do. The public lower
   bounds depend only on the switching lemma. Proposition D.1 depends on neither. Since Milestone 10
   no statement takes the PCPP as a hypothesis.
3. **The orders depend on `ε` alone.** `twoStageOrder M` and `threeStageOrder M` have `3M` trials. `M`
   is chosen before `N`, the circuit and the task.
4. **Optima are infima in `ℕ∞`.** They are `⊤` if no debate works. The theorems with `Θ` show that
   they are finite. `stagedCost` allows a free initial draw and private terminal randomness, and
   `orderCost` allows neither.
5. **Size of a circuit.** It is the number of nodes, and nodes may be shared.
6. **Proposition D.1** is proved for all `0 < ε < 1`.
7. **Theorem 8.2** has one order for all tasks. Its bound for audits, which the paper gives after the
   theorem, is part of the statement.
8. **Theorem 9.2 for public debates** is stated for a family of debates along any filter. The term
   `o(1)` depends on the family, and not on the policies or on the number of checkpoints.

### Where a proof differs from the paper

1. **Two constructions, one argument.** The audit of a trial, the rules of the judge and the error
   bound are proved once, in `TestedTable`. Theorems 6.4 and 7.2 supply their own row addresses and
   comparisons.
2. **Example 9.5** is proved for any debate in which each advocate announces its label in a header.
   Both local debates are instances.

### Proposition 7.3 and the running times in Proposition 5.3

| Paper | Lean | File |
|---|---|---|
| Proposition 5.3, "computable in polynomial time" | `UniformTest`, `exists_uniformTest` | [UniformTest](TrulyConcurrentDebate/UniformTest.lean) |
| The encoding of §5 in binary, with an explicit field | `binaryCode`, `revCode` | [BinaryCode](TrulyConcurrentDebate/BinaryCode.lean) |
| The sketch of Lemma 4.1 and its decoder on bits | `coarseList`, `triple`, `fineList`, `levelList`, `decodeList`, `binarySketch` | [SketchBits](TrulyConcurrentDebate/SketchBits.lean), [BinarySketch](TrulyConcurrentDebate/BinarySketch.lean) |
| Construction 5.1 on bits, and a polynomial-time decision of validity | `tableList`, `allValid`, `maskValid`, `feasible_allValid`, `feasible_maskValid` | [TableBits](TrulyConcurrentDebate/TableBits.lean) |
| Constructions 6.1 and 7.1 built from algorithms, with Theorems 6.4 and 7.2 | `ExplicitTwoStageParams`, `ExplicitThreeStageParams`, `guarantees` | [ExplicitDebate](TrulyConcurrentDebate/ExplicitDebate.lean) |
| The judge on bits: dictionary, audits, verdicts | `dictMemory`, `verdictBits`, `judgeAllBits`, `judgeMaskBits` | [JudgeBits](TrulyConcurrentDebate/JudgeBits.lean), [ExplicitJudge](TrulyConcurrentDebate/ExplicitJudge.lean) |
| Proposition 7.3, second claim: the public data structure | `table`, `polyTime_table`, `polyTime_params`, `length_table_le`, `memory_eq_getD` | [ExplicitJudge](TrulyConcurrentDebate/ExplicitJudge.lean) |
| Proposition 7.3, third claim: the work per debate | `addrBits_le`, `judge_work` | [ExplicitJudge](TrulyConcurrentDebate/ExplicitJudge.lean) |
| "Fewer than two attempts in expectation" | `lintegral_attempts_lt_two`, `expectedPolyTime_draw` | [Sampling](TrulyConcurrentDebate/Machine/Sampling.lean) |
| "Each advocate builds its tables, canonical proofs and answer vectors" | `encodeMoves`, `plan`, `polyTime_plan`, `law_plan` | [HonestBits](TrulyConcurrentDebate/HonestBits.lean) |
| Proposition 7.3, first claim, and the whole proposition | `honest_plans`, `policy_eq_map`, `proposition_7_3` | [Preparation](TrulyConcurrentDebate/Preparation.lean) |

**Choices in the statements.**

1. **The constructions.** Proposition 7.3 is about Constructions 6.1 and 7.1 with every part given by
   an algorithm (`ExplicitTwoStageParams`, `ExplicitThreeStageParams`). Their parameters depend on
   `ε` only, and Theorems 6.4 and 7.2 hold for them. They test valid tables with the decision of
   `TableBits.lean` and the cited theorem, rather than through the circuit of Lemma 5.2.
2. **Sizes.** `N + S` is `N + C.size`, where `S` is the number of nodes. Polynomial means at most
   `(N + S + 2)^k`, and `poly(log(N+S+2))` means at most `c·L^k` with
   `L = ⌈log(N+1)⌉ + ⌈log(S+2)⌉ + 1`.
3. **First claim.** One randomized program, given the circuit and the record, outputs the honest
   plan written in bits (`encodeMoves`, which is injective), with exactly the law of the honest mixed
   policy, in expected time `(N+S+2)^k`. The honest mixed policy of Theorems 6.4 and 7.2 is this law
   read back (`policy_eq_map`). In Construction 7.1 the tables have a row `s ++ w` for every seed
   `s` and mask `w`, so the prepared bits hold the reply to every supplied mask, and the honest plan
   is a function of the honest moves.
4. **Second claim.** The public data structure is a list of bits computed in polynomial time from
   the circuit alone (`table`), and the judge's memory is lookup in it (`memory_eq_getD`). It holds
   the probe addresses and the acceptance predicate for every tape. The judge also gets short
   public parameters: the field widths, the two moduli and `N` in binary. They have
   `O(log(N+S+2))` bits and are prepared in polynomial time (`polyTime_params`).
5. **Third claim.** One program, with lookups in the table, reads the transcript and the public
   parameters, and outputs the address to inspect and the verdicts for both values of the inspected
   bit. It takes at most `c·L^k` steps. "Logarithmic addresses" means that the table's addresses have
   at most `c·(⌈log(N+1)⌉ + ⌈log(S+2)⌉)` bits (`addrBits_le`). The source inspection itself is not
   part of the program.
6. **The default row.** In the honest policies of `Trials.lean`, an audit whose probe is a proof bit
   is routed with the fixed row `default`, "using fixed defaults for the other fields". Earlier this
   was an arbitrary row chosen by `Classical.arbitrary`, which no program can compute. For the
   explicit constructions `default` is the row of zeros. No theorem about the honest policies
   changed.

**Where a proof differs from the paper.**

1. **Field moduli.** The paper tests "factors up to half the degree". `BitField.lean` accepts a
   candidate if every nonzero residue has an inverse, which is equivalent
   (`AdjoinRoot.isField_iff_irreducible`).
2. **Fingerprints.** The fingerprint field has degree `b = ⌈log(DN)⌉` with `D = ⌈4R'/η⌉`, in place of
   `⌈log(4NR'/η)⌉`. The label and the fingerprint exponent of the address `j` are the bits of the
   paper's address `j + 1`, and the decoder outputs `j + 1` in binary.
3. **Row code.** The encoding of §5 uses an explicit field, points and basis. Its decoder is the one
   given by `RowCode` and is chosen non-constructively, because only the encoder has to be computed.
   The rows are encoded with `revCode`, which reverses the order of the coefficients, so that the
   constant coefficient is the last raw bit.
4. **Valid tables.** Lemma 5.2 decodes `b` and `σ` from the first row. `TableBits.lean` tries every
   pair in turn, which is polynomial since the shift has `O(log N)` bits. It reads `x_j` as the last
   raw bit of a row whose maps all have `A = 1` and `B = ι(j)`.
5. **Theorems 6.4 and 7.2** are proved once more for the explicit constructions, by
   `TwoStage.guarantees` and `ThreeStage.guarantees`, which collect the proofs of the two theorems
   for any parameters.
6. **The public data structure** is a dictionary whose addresses are padded to one fixed length.
   Each probe is written with a tag, then a row, a place and a vector for a data bit, or a proof
   address. The proof addresses have `W = width·⌈log(size+2)⌉` bits, where `width` is the constant
   of the tape length. The cited theorem gives no running time for the number of proof positions,
   so this is a bound rather than `⌈log(last+1)⌉`. The table is computed from the test's
   `accept` and `position`, and `probeCodeAt` recomputes the order of the probes arithmetically.
7. **The judge's arithmetic.** The address is output in binary by a predecessor. Whether a disputed
   address is below `N` is decided by comparing binary words (`ltBits`).
8. **Sampling.** All menus whose sizes are not powers of two are drawn together, as one menu of
   constant size, by rejection from the next power of two. The other draws are words of coins.
   Coins are an infinite product of fair bits, `coinLaw`, and `Program.time` is the number of steps,
   in `ℕ∞`. That non-termination has probability zero follows from a bound of 6 on the second moment
   of the number of attempts. "Fewer than two attempts" is proved separately.
9. **Honest plans on bits.** The menu is numbered by `Fintype.equivFin`. A proof address in a plan
   has `⌈log(last+1)⌉` bits. The coins first give the tapes and then the rows, and trial `(h, c)` is
   number `3h + c`.

## Milestone 8 in detail

### Where each item is

| Paper | Lean | File |
|---|---|---|
| Proposition A.2 | `Debate.publicRounds`, `directional_publicRounds_of_exact`, `Debate.exists_public_of_exact` | [Replay](TrulyConcurrentDebate/Replay.lean), [Disclosure](TrulyConcurrentDebate/Disclosure.lean) |
| Proposition A.2, number of bits | `cost_publicBits_le`, `cost_fixedFields_publicRounds_le` | [Replay](TrulyConcurrentDebate/Replay.lean) |
| Formulas with unbounded fan-in, `as(F)` | `WideFormula`, `averageSensitivity` | [Sensitivity](TrulyConcurrentDebate/Sensitivity.lean) |
| Rossman's formula bound (proved in Milestone 10) | `FormulaSensitivityBound` | [Sensitivity](TrulyConcurrentDebate/Sensitivity.lean) |
| Sensitivity of parity and majority | `averageSensitivity_parity`, `averageSensitivity_majority` | [Sensitivity](TrulyConcurrentDebate/Sensitivity.lean) |
| "Replay `r` rounds in `r+1` speeches" | `PublicDebate.InTurn`, `PublicDebate.exists_formula` | [ExactFormula](TrulyConcurrentDebate/ExactFormula.lean) |
| "Descend through disputed parities" | `DisputedParities.correct`, `publicCost_parity_le` | [DisputedParities](TrulyConcurrentDebate/DisputedParities.lean) |
| Theorem 1.2, rounds at zero error | `Task.exact_le_rounds`, `publicRoundCount`, `Task.publicRoundCount_isTheta` | [ZeroError](TrulyConcurrentDebate/ZeroError.lean) |
| Theorem 1.2, cost of parity | `parity_exact_le_cost`, `publicCost_parity` | [ZeroError](TrulyConcurrentDebate/ZeroError.lean) |
| Theorem 1.2 in full | `public_rounds_at_polylogarithmic_budget` | [ZeroError](TrulyConcurrentDebate/ZeroError.lean) |
| "Any basic debate of height `r`" | `Debate.parity_exact_le_cost`, `Task.exact_le_height` | [ZeroError](TrulyConcurrentDebate/ZeroError.lean) |
| Theorem 8.2 at zero error | `Exchange`, `changing_disclosure_exact` | [ExactExchange](TrulyConcurrentDebate/ExactExchange.lean) |
| Theorem 8.2 in full | `changing_disclosure_alone` | [ExactExchange](TrulyConcurrentDebate/ExactExchange.lean) |

### Choices in the statements

1. **Rossman's bound, in the form the paper uses.** His preprint says that depth `d + 1` formulas of
   size `s` have average sensitivity `O((1/d) log s)^d`. Read literally this fails when `log s` is
   much smaller than `d`. The paper applies it as `r as(F)^(1/r) = O(r + log(s+1))`, and that is
   what `FormulaSensitivityBound` says. Size is the number of gates, and depth is the largest number
   of gates on a path. Milestone 8 took it as a hypothesis. Milestone 10 proves it
   (`Rossman.formula_sensitivity_bound`).
2. **Which results depend on it.** The lower bounds at zero error do. Proposition A.2 and both
   protocols for parity depend on no cited result.
3. **Explicit constants.** For `1 ≤ r ≤ log₂ N` parity costs at most `4 r N^(1/r)`. In Theorem 8.2 it
   costs at most `8 √N`, and the bounds hold for every `N ≥ 4`.
4. **Round count.** `publicRoundCount B ε f` is the least number of rounds of a basic public debate
   with at most `B` bits. At zero error it is `Θ(log N)` for the budget `A log₂ N` with any fixed
   `A ≥ 31`. The lower bound holds for every `A > 0`.
5. **Lotteries.** The bounds on `publicCost` are for the basic model. `Task.exact_le_rounds` and
   `parity_exact_le_cost` also allow public lotteries and private terminal randomness, and need only
   the directional guarantee.

### Where a proof differs from the paper

1. **Debates of height `r`.** The paper counts the gates again for such a debate. Lean first makes it
   public by Proposition A.2, which has the same cost, and then uses the bound for public debates.
2. **`n < 2^(B+1)`.** The paper counts the leaves of the formula. Lean uses Proposition 8.1 at zero
   error.
3. **Play after a stop.** In the protocol for parity the advocates always play all `r` rounds, and the
   judge ignores the messages after a stop. The paper mentions this padding.

## Milestone 9 in detail

### Where each item is

| Paper | Lean | File |
|---|---|---|
| Universal relation (cited hypothesis) | `URProtocol`, `UniversalRelationBound` | [OneWay](TrulyConcurrentDebate/OneWay.lean) |
| One-way protocols with any finite randomness | `OneWay`, `OneWay.bits`, `ur_lower_bound` | [OneWay](TrulyConcurrentDebate/OneWay.lean) |
| "Finite distributions can also be approximated by dyadic laws" | `exists_dyadic` | [OneWay](TrulyConcurrentDebate/OneWay.lean) |
| Proposition 4.3 | `summary_length` | [OneWay](TrulyConcurrentDebate/OneWay.lean) |
| Lemma 8.5 | `Layer`, `layer_lower_bound` | [LayerRelation](TrulyConcurrentDebate/LayerRelation.lean) |
| Tuple alphabets `A_i`, `C_i` | `Debate.FirstTuple`, `Debate.SecondTuple`, `Debate.card_mul_card_le` | [OpeningLeakage](TrulyConcurrentDebate/OpeningLeakage.lean) |
| Opening law `p_{i,z}` and `L_i` | `Debate.opening`, `Debate.openingLaw`, `Debate.maxOpening`, `Debate.leakage` | [OpeningLeakage](TrulyConcurrentDebate/OpeningLeakage.lean) |
| "`L_i ≥ 1`, with equality exactly for a constant opening law" | `Debate.one_le_leakage`, `Debate.leakage_eq_one_iff` | [OpeningLeakage](TrulyConcurrentDebate/OpeningLeakage.lean) |
| "`log L_i` is the maximal leakage" | `maximalLeakage`, `maximalLeakage_eq`, `Debate.maximalLeakage_openingLaw` | [MaximalLeakage](TrulyConcurrentDebate/MaximalLeakage.lean) |
| "every rank-two query is determined by the openings" | `Debate.transcript_pair` | [OpeningLeakage](TrulyConcurrentDebate/OpeningLeakage.lean) |
| Rejection sampling in step 1 | `Rejection.iid`, `Rejection.select`, `Rejection.rejection`, `Rejection.one_sub_exp_le` | [Rejection](TrulyConcurrentDebate/Rejection.lean) |
| The one-way protocol of the proof | `Debate.toOneWay`, `Debate.bits_toOneWay`, `Debate.toOneWay_success` | [OpeningLeakage](TrulyConcurrentDebate/OpeningLeakage.lean) |
| Records `𝒵_±` | `layerRecords`, `Task.records`, `Task.records_spec`, `Task.exists_layer_params` | [OpeningLeakage](TrulyConcurrentDebate/OpeningLeakage.lean) |
| Proposition 8.6 | `opening_tradeoff_layers`, `Task.opening_tradeoff`, `Task.opening_tradeoff_directional` | [OpeningLeakage](TrulyConcurrentDebate/OpeningLeakage.lean) |
| "only the label depends on the record at stage one. Hence `L_+=L_-=1`" | `TwoStage.openingLaw_policy`, `TwoStage.leakage_policy` | [OpeningRemarks](TrulyConcurrentDebate/OpeningRemarks.lean) |
| "optimal among basic height-two protocols admitting directional witnesses with even one `L_i` bounded" | `Task.cost_of_bounded_leakage` | [OpeningRemarks](TrulyConcurrentDebate/OpeningRemarks.lean) |
| "A logarithmic protocol would require `min(L_+,L_-)=Ω(log N)`", maximal leakage `log log N − O(1)` | `Task.leakage_of_logarithmic_cost`, `Task.maximalLeakage_of_logarithmic_cost` | [OpeningRemarks](TrulyConcurrentDebate/OpeningRemarks.lean) |
| Definition 8.7 | `Batches`, `Batches.run`, `Batches.protocol`, `Batches.fixedFields` | [Batches](TrulyConcurrentDebate/Batches.lean) |
| Theorem 8.8, step 2 (one batch) | `OneBatch`, `OneBatch.securesWith_honest`, `Pr_referee_failure_le` | [OneBatch](TrulyConcurrentDebate/OneBatch.lean), [RefereeAudits](TrulyConcurrentDebate/RefereeAudits.lean) |
| Theorem 8.8, step 3 (two batches) | `TwoBatches`, `TwoBatches.securesWith_honest` | [TwoBatches](TrulyConcurrentDebate/TwoBatches.lean) |
| Theorem 8.8, step 4 (upper bounds) | `one_batch`, `two_batches` | [BatchBounds](TrulyConcurrentDebate/BatchBounds.lean) |
| Theorem 8.8, step 1, one batch | `Batches.toOneWay`, `Batches.toOneWay_success`, `Task.one_batch_lower` | [BatchLower](TrulyConcurrentDebate/BatchLower.lean) |
| Theorem 8.8, step 1, any number of batches | `Batches.inspects`, `Batches.sum_addressWeight_le`, `Task.le_sum_of_inspects`, `Task.batches_lower` | [Batches](TrulyConcurrentDebate/Batches.lean), [BatchLower](TrulyConcurrentDebate/BatchLower.lean) |
| Theorem 8.8 | `batchCost`, `Task.batch_optimum` | [BatchLower](TrulyConcurrentDebate/BatchLower.lean) |

### Choices in the statements

1. **The universal relation.** `UniversalRelationBound` is Theorem 1 of Kapralov et al. at `k = 1`,
   for every fixed failure probability `δ < 1`, on the subset promise, with the receiver told the
   sender's weight. Protocols use fair public coins, messages are lists of bits, and the cost is the
   longest message. The statements in this milestone take it as a hypothesis `hUR`. Milestone 10
   proves it, and [Unconditional](TrulyConcurrentDebate/Unconditional.lean) restates them without
   it.
2. **One-way protocols in the reductions.** `OneWay` allows any finite public randomness and costs
   `⌈log₂ (number of messages)⌉` bits. `ur_lower_bound` carries the cited bound over to it.
3. **Proposition 4.3.** The seed has any finite law, the summaries are lists of bits, and the error
   is any `δ < 1/2`. Both summaries are bounded.
4. **Lemma 8.5.** `c` is the success probability, and the constants depend on `θ` and `c`. Both
   directions are stated.
5. **Proposition 8.6, the witnesses.** "Choose any witnessing directional policies on these
   records": the bounds hold for every choice `w`. The directional guarantee provides one
   (`Task.exists_witnesses`), and `Task.opening_tradeoff_directional` states both facts. The bound
   also holds for `ε < 0`, where there are no witnesses.
6. **Proposition 8.6, the records.** For parity the upper layer is `t = 2⌊N/4⌋ + 1`, which is odd
   and within one of `N/2`. For a threshold it is `⌈θN⌉`. For the audits the two middle layers are
   placed by the encoding of Theorem 2.6. All three come from one statement about two layers placed
   by a substitution (`opening_tradeoff_layers`).
7. **Proposition 8.6, the cost.** `B` is the cost of any encoding of the transcripts. The constants
   depend on `ε` and the cutoff.
8. **Maximal leakage.** `maximalLeakage` is Definition 1 of Issa et al.: the supremum of
   `log (Pr[U = Û] / max_u P_U(u))` over all finite `U − X − Y − Û`. `maximalLeakage_eq` is their
   Theorem 1 on finite alphabets, proved here. The remark holds for every law with support `𝒵_i`
   (`Debate.maximalLeakage_openingLaw`).
9. **Definition 8.7.** The set of copies is fixed, with one question for each copy. An answer type
   may depend on its question, so the referee can send a copy it does not need a question with one
   possible answer. Questions of a batch see the questions and answers of earlier batches only.
   The tape has any finite law. The referee always reads one bit, and its rule may ignore it.
10. **The optimum.** `batchCost k ε f` is the least cost of an encoding of the interactions of a
    protocol with `k` batches that attains (2.2). It ranges over all such protocols and encodings.
    The Θ bounds are stated against `log(N+1)`, which avoids `log 0`. The upper bounds use one
    fixed-width field for each copy (`Batches.fixedFields`).
11. **The lower bounds need only the directional guarantee**, and hold for any encoding.
12. **The remark after Proposition 8.6.** "Bounded independently of `N`" is a bound `L_i ≤ Λ`, which
    gives `(B + 1) Λ = Ω(log² N)`. A "logarithmic protocol" is one with `B ≤ A log₂ N` for a fixed
    `A`, and then both `L_i` are at least `c log₂ N`, with `c` depending on `A`. The honest policy
    of Construction 6.2 is `TwoStage.policy`. Its openings have the same law on any two records
    with the same answer.
13. **Theorem 8.8, the upper bounds.** They hold for any problem with a circuit, at
    `O_ε(log²(N+1) + log(S+2))` and `O_ε(log(N+S+2))` bits. "The number of copies depends only on
    `ε`" is `Nat.card P.Copy = n`. "Each question costs `O_ε(log N)` bits" is not stated on its own.
    It follows from the per-field bounds `OneBatch.fieldWidth_le` and `TwoBatches.fieldWidth_le`.

### Where a proof differs from the paper

1. **Lemma 8.5.** The paper averages over the `d + 1` discrepancies of the planted type. One other
   discrepancy suffices here: a transposition with it shows that the planted one is returned with
   at most half the probability of a discrepancy.
2. **Public coins.** "All sampling can use separate parts of a public random string." Private draws
   are made public by drawing one in advance for every input, and finite laws are approximated by
   dyadic ones (`exists_dyadic`).
3. **Rejection sampling.** The receiver's `K = ⌈L_ī⌉` proposals are a recursive selection over
   `Fin K` (`Rejection.select`), and the conditional law is `PMF.filter`. The success probability is
   exactly `1 − (1 − 1/L)^K ≥ 1 − e^{-1}` (`Rejection.rejection`). On failure the receiver outputs
   coordinate 0.
4. **The bits of Proposition 8.6.** The message is a first tuple and `K` second tuples, so it costs
   `⌈log₂(|A_i| |C_i|^K)⌉ ≤ 1 + log|A_i| + K log|C_i|` bits. The constant is `K₈/12`, where `K₈` is
   the constant of Lemma 8.5.
5. **One batch.** "The sender can index its answer tuple in `B + 1` bits." Here the sender sends the
   whole interaction against a fixed opponent, which takes `B + 1` bits directly. Since the menus
   factor, the receiver replaces the opponent's answers with its own (`Batches.merge_run`).
6. **Any number of batches.** The counting is done on the records `𝒵_±` for every task. For each
   coordinate of the cube, two records whose preimages differ there alone are read at that
   coordinate with probability at least `1 − 2ε`. This gives `(1 − 2ε) N/9 ≤ 2^{B+1} − 1` for
   `N ≥ 3`.
7. **Upper bounds.** Trials are `Fin T`, and `J` is uniform on them. Tables with zero shift are
   `TestedTable` formats with a shift of zero bits. The referee routes every probe. The
   parameters are `η = ε/4`, `δ = ε/32`, `α = 1/(2q)` and `T ≥ 2/(αε)`, and the honest plan is pure.
   With two batches the second batch has two block copies for each team and trial, and the referee
   takes the XOR of each team's two blocks by (7.2).

## Milestone 10 in detail

### Where each item is

| Result | Lean | File |
|---|---|---|
| Switching lemma | `switching_lemma : SwitchingLemma 16` | [SwitchingProof](TrulyConcurrentDebate/SwitchingProof.lean) |
| Results of Milestones 5, 7 and 3 without the switching hypothesis | `Unconditional.communication_at_fixed_depth` (Theorem 1.1), `Unconditional.exceeding_delegated_authority` (Theorem 2.6), `Unconditional.uniform_inputs` (Remark B.1), `Unconditional.two_adjacent_layers`, `Unconditional.Task.rpow_le_cost`, `Unconditional.Task.le_rounds`, `Unconditional.changing_disclosure_alone`, `Unconditional.public_balanced_audits` and the rest of the file | [Unconditional](TrulyConcurrentDebate/Unconditional.lean) |
| Universal relation | `universal_relation_bound : UniversalRelationBound` | [URProof](TrulyConcurrentDebate/URProof.lean) |
| Results of Milestone 9 without the universal-relation hypothesis | `Unconditional.summary_length`, `Unconditional.layer_lower_bound`, `Unconditional.Task.opening_tradeoff`, `Unconditional.opening_tradeoff_layers`, `Unconditional.Task.one_batch_lower`, `Unconditional.one_batch_lower_layers`, `Unconditional.Task.batch_optimum` and the rest of the file | [Unconditional](TrulyConcurrentDebate/Unconditional.lean) |
| Maximal leakage | `maximalLeakage_eq` | [MaximalLeakage](TrulyConcurrentDebate/MaximalLeakage.lean) |
| Rossman's random process, restrictions at time `t`, stopping times | `law`, `restr`, `Stopping`, `markov` | [RossmanProcess](TrulyConcurrentDebate/RossmanProcess.lean) |
| Rossman's Lemma 6 and facts (1) and (2) | `switching_gate`, `averageSensitivity_le_of_hasTree`, `sum_W_averageSensitivity` | [RossmanFacts](TrulyConcurrentDebate/RossmanFacts.lean) |
| Rossman's Definition 8 and Lemma 9 | `stop`, `pStop`, `kOf`, `lemma9`, `lemma9_stop`, `lemma9_window` | [Rossman](TrulyConcurrentDebate/Rossman.lean) |
| Rossman's Theorem 10 | `tailConst`, `TailBound`, `tailBound` | [RossmanTail](TrulyConcurrentDebate/RossmanTail.lean) |
| Second moment of the decision-tree depth | `live`, `Killed`, `sum_W_treeDepth_sq` | [RossmanLive](TrulyConcurrentDebate/RossmanLive.lean) |
| Rossman's Theorem 4 | `Rossman.formula_sensitivity_bound : FormulaSensitivityBound` | [RossmanBound](TrulyConcurrentDebate/RossmanBound.lean) |
| Results of Milestone 8 without Rossman's hypothesis | `Unconditional.parity_exact_le_cost`, `Unconditional.Task.exact_le_rounds`, `Unconditional.Task.publicRoundCount_isTheta`, `Unconditional.publicCost_parity`, `Unconditional.public_rounds_at_polylogarithmic_budget`, `Unconditional.changing_disclosure_exact` and the rest of the file | [Unconditional](TrulyConcurrentDebate/Unconditional.lean) |
| Cook–Levin: a circuit for `R x` with the witness as input | `CookLevin.exists_circuit` | [Tableau](TrulyConcurrentDebate/Tableau.lean), [CircuitBuild](TrulyConcurrentDebate/CircuitBuild.lean), [CookLevin](TrulyConcurrentDebate/CookLevin.lean) |
| The honest assignments of the rounds | `NGraph.honestNext`, `NGraph.honest_iterate` | [HonestChain](TrulyConcurrentDebate/HonestChain.lean) |
| The rounds and the honest assignments on tables | `Tab.nextTab`, `nextTab_tab`, `hStepD`, `NGraph.hStepD_iterate`, `Tab0.initTab_eq`, `Tab0.honest0D_eq` | [TabReduce](TrulyConcurrentDebate/TabReduce.lean), [TabPower](TrulyConcurrentDebate/TabPower.lean), [TabNext](TrulyConcurrentDebate/TabNext.lean), [TabHonest](TrulyConcurrentDebate/TabHonest.lean), [TabInitial](TrulyConcurrentDebate/TabInitial.lean) |
| Polynomial time of the tables | `feasible_nextTab`, `feasible_hStepD`, `CookLevin.feasible_entry`, `Tab0.feasible_initTab`, `Tab0.feasible_honest0D`, `NGraph.msize_rounds_le`, `NGraph.size_tab_le` | [TabNext](TrulyConcurrentDebate/TabNext.lean), [TabHonest](TrulyConcurrentDebate/TabHonest.lean), [CircuitFeasible](TrulyConcurrentDebate/CircuitFeasible.lean), [TabInitial](TrulyConcurrentDebate/TabInitial.lean), [TabBounds](TrulyConcurrentDebate/TabBounds.lean) |
| The verifier on tables, sampling by residues | `queryD`, `acceptD`, `NGraph.acceptD_tab`, `half_prob_le_Pr_residue`, `verdict_fixed` | [FinalQuery](TrulyConcurrentDebate/FinalQuery.lean) |
| The proof of proximity behind Proposition 5.3 | `PCPP.exists_pcpp` | [UniformPCPP](TrulyConcurrentDebate/UniformPCPP.lean) |
| Proposition 5.3 without the PCPP hypothesis, and everything that used it | `exists_uniformTest`, `exists_circuitTest`, `exists_proximityTest`, `two_stages`, `three_stages`, `Task.separated`, `changing_disclosure`, `Task.batch_optimum` and the rest | [UniformTest](TrulyConcurrentDebate/UniformTest.lean), [CircuitTest](TrulyConcurrentDebate/CircuitTest.lean), [Separation](TrulyConcurrentDebate/Separation.lean) |

### The switching lemma: where the proof differs from Håstad's

1. **The constant.** The proof shows `(8pv/(1−p))^u ≤ (16pv)^u` for `p ≤ 1/2`, by Razborov's
   counting argument rather than Håstad's conditional-probability proof with constant 5. When
   `16pv ≥ 1` the bound is trivial. Lemma 3.4 needs a constant of at most 16.
2. **Restrictions.** A restriction becomes a partial assignment. Its law is the product of `p` for
   each free variable and `(1 − p)/2` for each fixed one (`Switching.expect_restriction`).
3. **The DNF.** Terms are partial assignments. Terms that no word satisfies are dropped and
   repeated literals are merged, so the width only goes down.
4. **The canonical tree.** It is not built as an object. `Valid` says that a long path exists, and
   `tree_of_not_valid` builds a decision tree when none does.
5. **The encoding.** Each queried variable is recorded by its rank in its term, a bit that marks the
   end of its block, and its value on the path. That makes at most `(4v)^u` records.
6. **Injectivity.** There is no explicit decoder. Injectivity is proved by induction on `u`.

### The universal relation: where the proof differs from Kapralov et al.

1. **Scope.** Only the case the paper uses is proved: `k = 1`, a fixed `δ < 1`, the subset promise,
   and a receiver who knows the sender's weight. This is the lower bound `Ω(log² n)`. The general
   bound `Θ(min{n, t log²(n/t)})` with `t = max{k, log(1/δ)}`, and the upper bound, are not
   formalised, and the paper does not use them.
2. **Route.** Augmented indexing on `m = L` symbols over an alphabet of size `2^L` reduces to the
   relation, with `4^L ≤ n` and `L = ⌊log₂ n⌋/2`. The bound for augmented indexing is proved by
   counting rather than with information theory:
   - for each message, guessing one coordinate after another gives `∑ₓ t^hits = (t + N − 1)^m`;
   - summing over the messages that occur gives `∑ₓ N^hits ≤ #messages · (2N)^m`;
   - Jensen's inequality for `exp` then gives `average hits · log₂ N ≤ log₂ #messages + m`;
   - there are at most `2^(cost+1) − 1` messages.
3. **Block weights.** Block `i` holds the copies `c ∈ [2^(L−1−i), 2^(L−i))`. At stage `i` the
   receiver keeps the copies `c ≥ 2^(L−i)`. Block `i` then holds `2^(L−1−i)` of the `2^(L−i) − 1`
   differing coordinates. Unused coordinates are zero in both words.
4. **Hiding.** A common uniform permutation of the coordinates is extra shared randomness, used only
   in the analysis. A transposition of two differing coordinates shows that the pulled-back output
   is equally likely to be each of them. So the output reveals `x_i` with probability at least
   `(1 − δ)/2`. Averaging then fixes one permutation and one coin string.
5. **Constants.** The constant is `(1 − δ)/64`, for `⌊log₂ n⌋/2 ≥ 8/(1 − δ)`. The source gives only
   `Ω`.

### Maximal leakage

Theorem 1 of Issa et al. is proved for finite alphabets. Their achievability argument takes a limit
of constructions. Here one construction attains the supremum: `U` has `M` values of mass `1/M`
each, with `M · P_X(x) ≥ 1` on the support. Each record owns one of these values, and `Û` names the
value of a record that maximises `P(y | x)`.

### Rossman's bound: where the proof differs from Rossman's

The proof follows Rossman's preprint (§§2–4 and 6): Definition 8 (the stopping time `q(Φ)`),
Lemma 9, Theorem 10 by induction on the depth with his events `A`, `B_i` and `C_{i,j}`, and
Theorem 4. The differences:

1. **The constant 44.** Rossman's stopping time divides by `14·k(Φ)` because his switching lemma has
   the constant 5 and `5/14 < 1/e`. The switching lemma proved here has the constant 16, so `stop`
   divides by `44·k(Φ)`, and `16/44 < 1/e`. The constants of Theorem 10 change accordingly
   (`44^{d+1}` in place of `14^{d+1}`). Rossman's `C` (`tailConst`) is unchanged.
2. **The random process.** `σ ∈ {0,1}^n` and `τ ∈ [0,1]^n` are uniform and independent (`law`, a
   product measure), and the restriction at time `t` frees the variables with `τ_i ≤ t` (`restr`).
   Rossman's remark that "conditioned on `R_{q}` …, the further restriction `R_{αq}` is distributed as
   `R_α`" is `markov`, proved for any event decided at time `t` (`Determined`) from the product
   structure. A stopping time is a function of `(σ, τ)` that is decided by what is visible at that
   time (`Stopping`).
3. **Lemma 9 value by value.** `lemma9` proves the bound for each value `v` of `q(Φ)` and each time
   `t ≤ v`. Summing over the finitely many values gives the two forms that Theorem 10 uses
   (`lemma9_stop` at `α = 1`, and `lemma9_window` for `a < q(Φ) ≤ b` at a time `t ≤ a`).
4. **Theorem 10 in the form `ℓ = L^d`.** `TailBound` writes `ℓ = L^d`, so that no real powers
   appear. It is stated for formulas whose top is a gate, because a literal has `|Φ| = 0` gates. A
   formula of depth at most `d + 1` may have smaller depth, its gates may have no inputs, and inputs
   that are literals may appear at any level. Such inputs never enter the events `A`, `B_i` and
   `C_{i,j}`. As `k_i` need not be a whole number, "`D ≥ k_i`" is written `D ≥ ⌊k_i⌋ + 1`, which is
   what the claim gives.
5. **No reduction to small bottom fan-in.** Rossman's proof of Theorem 4 says: "We further assume
   that `Φ` has bottom fan-in `≤ s`; otherwise it is easily shown that `as(Φ) = O(as(Φ′))` …" and
   uses `D(Φ↾R_p) ≤ s^2`. The formalisation does not make this reduction. In its place
   `RossmanLive` bounds the second moment: `E[D(Φ↾R_p)^2] ≤ 32 s^3` for `p ≤ 1/2`.
   - `Φ↾ρ` depends only on its live variables (`live`).
   - Their number is at most the sum, over the gates `G` that `ρ` does not fix, of the number `Y_G`
     of free variables among the literal inputs of `G`.
   - A gate whose literal inputs have `m` variables is not fixed with probability at most
     `(3/4)^m`, so `E[Y_G^2] ≤ m^2 (3/4)^m ≤ 32`.

   The proof of Theorem 4 then uses `D ≤ K + D^2/K` (`mul_le_split`). This gives
   `P[q(Φ) ≤ p] ≥ 1/(800 s^3)` where Rossman has `Ω(1/s^2)`, which changes only the constant of
   Theorem 4.
6. **The form of Theorem 4.** It is proved as `FormulaSensitivityBound`, the form the paper uses,
   with the constant `44^2 e^2 (ln 800 + 4 + ln C) + 2`. The cases `as(F) ≤ 2` and `Φ` a literal are
   direct. Rossman sets them aside as trivial.

### The PCPP: plan

The paper proves Proposition 5.3 from Paradise's strong canonical PCPP. That theorem gives more than
Proposition 5.3 uses. The formalisation proves Proposition 5.3 directly, from a PCPP for circuits with
logarithmic randomness and a constant number of queries, followed by repetition as in the paper's
proof. With an input that the circuit ignores, such a PCPP is the PCP theorem, so this is a proof of
the PCP theorem with proximity. The route is Dinur's gap amplification (*The PCP theorem by gap
amplification*, ECCC TR05-046), in these steps:

| Step | Content | Status |
|---|---|---|
| P1 | Fourier analysis on `GF(2)^ι`, the linearity test of Blum, Luby and Rubinfeld, self-correction | Done: `Linearity.lean` |
| P2 | An assignment tester for any predicate on `s` bits: a long-code table checked by linearity, multiplicativity, the predicate and the input | Done: `LongCode.lean` |
| P3 | Regular graphs as rotation maps, the second eigenvalue as an operator norm, Dinur's Proposition 2.4 | Done: `RotationGraph.lean` |
| P4 | The Margulis–Gabber–Galil expanders on `Z_m × Z_m` with `λ ≤ 7.3`, the bound that Hoory, Linial and Wigderson prove in full (Gabber and Galil have `5√2`) | Done: `Margulis.lean`, `Folding.lean` |
| P5 | Constraint graphs with input copies, preprocessing (Dinur's Lemmas 3.2 and 3.3) | Done: `ConstraintGraph.lean`, `Cloning.lean`, `DegreeReduction.lean`, `Expanderize.lean` |
| P6 | Powering and the amplification lemma (Dinur's Lemma 3.4 and §5) | Done: `Walks.lean`, `CentralBinomial.lean`, `Powering.lean` |
| P7 | Composition with the assignment tester (Dinur's Lemma 3.5) | Done: `Composition.lean`; the whole round (Theorem 4.1) in `Round.lean` |
| P8 | The iteration from a circuit, and the PCPP with proximity | Done: the iteration (`Amplification.lean`), the first graph of a circuit and Corollary 4.2 (`InitialGraph.lean`), the final test (`FinalTest.lean`), Cook–Levin for the machine model (`Tableau.lean`, `CircuitBuild.lean`, `CookLevin.lean`) and the honest assignments of the rounds (`HonestChain.lean`) |
| P9 | Polynomial time in the machine model, `UniformTest`, and Proposition 5.3 without the hypothesis | Done: the rounds on tables (`MargulisData.lean`, `TabReduce.lean`, `TabPower.lean`, `TabNext.lean`, `TabHonest.lean`, `TabInitial.lean`, `CircuitFeasible.lean`, `Machine/Lookup.lean`), their sizes (`TabBounds.lean`), the verifier (`FinalQuery.lean`) and `PCPP.exists_pcpp` (`UniformPCPP.lean`); `exists_uniformTest` no longer has the hypothesis |

Dinur proves the PCP theorem without proximity. For proximity she writes only that "our proofs always
follows through a 'local-decoding' argument … and so the 'proximity' is easy to maintain. We postpone
details to the full version". Here proximity is kept through *input copies*. Some vertices of each
constraint graph carry copies of the input bits. The invariant is that the fraction of rejected
constraints is at least `ε` times the average distance of the copies from a satisfying input. Each
step decodes an assignment locally, as Dinur says. Powering adds constraints that compare a copy's
own value with the opinions of its neighbours. A cloning step keeps the copies' share of the
constraints constant. Only the final test reads the input itself: it compares a random input bit
with a random copy.

The inner assignment tester (step P2) is not Dinur's §6 tester, which uses the quadratic functions
code. It is a long-code tester built on the linearity test. The table `A` gives a bit for each
function from `s` bits to `GF(2)`. Five tests are made with equal probability: linearity, a
multiplicativity test on self-corrected values, `A(1) = 1`, the predicate test `A(f) = A(f·1_ψ)`,
and a comparison of an input bit with the self-corrected value of a coordinate function. The
analysis is our own. Write `η` for the distance of `A` from the nearest linear function, which is
`f ↦ Σ_{b∈S} f(b)` for a set `S`. Linearity rejects with probability at least `η`. If `S` is empty
the third test rejects. If `S` has two or more points the second test rejects with probability at
least `1/4 − 6η`. If `S = {b}`, the fourth test rejects when `ψ(b)` is false and the fifth test rejects
in proportion to the distance of the input from `b`. Together `reject_ge` gives rejection at least
`μ/160`, where `μ` is the distance of the input from every satisfying assignment.
`reject_code` shows that the long code of a satisfying assignment is never rejected. The averages
used in the analysis are in `Fraction.lean`.

### The PCPP: what is proved

`PCPP.exists_pcpp` gives, for every relation `R x y` decided in polynomial time whose witnesses
have length `n x` computed in polynomial time, the objects of `StrongCanonicalPCPP.coded` with
the same clauses: a verifier `V` and a canonical proof computed in polynomial time, a proof of
length at most `(|x|+2)^c`, a tape of `c⌈log(|x|+2)⌉` bits, `Q` queries, each a position of the
word or of the proof, and completeness on every tape. Soundness is the part that Proposition 5.3
uses: if `y` is at relative distance at least `μ ≤ 1` from every witness, then `y` with any proof
is rejected with probability at least `α μ`. The paper applies Paradise's theorem only in the proof
of Proposition 5.3, and that proof uses only this soundness, so every result that needed the PCPP
is now proved. Paradise's strong canonical soundness (a proof far from the canonical proof of the
nearest witness is rejected even when `y` is a witness) and smoothness are not proved, and no
statement uses them.

### The PCPP: where the proof differs from the paper

1. **Dinur's route in place of Paradise's.** The paper cites Paradise. The formalisation follows
   Dinur's gap amplification instead: Cook–Levin to a circuit, the first constraint graph of the
   circuit, `⌈log |E(G0)|⌉` rounds, and one test of the final graph. The steps P1–P9 above give the
   details, and the inner tester is our own (see step P2).
2. **Proximity through input copies.** Dinur postpones proximity "to the full version". Here it is
   kept by copies of the input bits, as described above. The final test picks an edge and, with
   probability one half, also a copy, and compares the copy with the input bit.
3. **Cook–Levin through a tableau.** The circuit for `R x` comes from the computation table of a
   program of the machine model on the input `x` with the places of the witness bits left free
   (`Tableau.lean`, `CookLevin.lean`).
4. **Explicit numberings.** Every graph of the iteration is numbered: vertices, edges and copies are
   `Fin` types, with explicit bijections for each step. Finite alphabets and constraints are passed
   to the machines as indices (`FCode`), and functions of them are computed by bounded lookup
   (`Machine/Lookup.lean`).
5. **The rounds on tables.** A round is computed on the table of a graph (`nextTab`), and the honest
   assignment of the next graph is computed from the table and the assignment (`honestNextD`). The
   number of vertices, edges and copies grows by a constant factor per round, so after
   `⌈log |E(G0)|⌉` rounds the tables have polynomial size (`TabBounds.lean`). The vertices that the
   expander adds take the fixed value `fun _ => false`.
6. **The tape.** The verifier reads its tape as a number in binary and takes it modulo the number
   `N` of tests. With `2^r ≥ N` each test has probability at least `1/(2N)`, so the soundness
   constant is half that of the final test (`half_prob_le_Pr_residue`). The proof is the
   assignment of the amplified graph, six bits a vertex, and the verifier makes the same 14 queries
   whatever the answers.

