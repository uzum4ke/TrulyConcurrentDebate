# Truly Concurrent Debate: the paper and its Lean 4 formalisation

This repository holds the paper

> Conor Sheridan, *Truly Concurrent Debate and the Communication Cost of Scalable Oversight*,
> December 18, 2026.
> [PDF](paper/TrulyConcurrentDebate.pdf) · [LaTeX source](paper/TrulyConcurrentDebate.tex)

and a formalisation of it in [Lean 4](https://lean-lang.org) with
[Mathlib](https://github.com/leanprover-community/mathlib4).

The goal is a machine-checked proof of every result in the paper. That includes the theorems the
paper cites from other papers: they are proved here too, not assumed.

## What the paper says

Debate is a proposal for overseeing AI systems. Two AI advocates argue in front of a judge who
cannot check the answer alone. In the usual model the advocates speak in public rounds, and each
sees everything said before.

A question can come before a reply in time and still be unable to influence it, for example when
two copies of a model are questioned at distant sites. The paper builds debates on this causal
order. A debate is a finite partially ordered set of report events, and the copy that speaks at an
event sees only a prescribed function of the reports in its causal past. A judge can then ask one
copy for a list and another for a random entry, knowing that the first copy could not have heard
the second question.

**The setting.** Two advocates know an $N$-bit record. The judge sees all their reports and may
then authenticate one bit of the record. On every record, each advocate must be able to secure the
correct verdict against any opponent, with error at most a fixed $\varepsilon < 1/2$. The cost is
the total number of bits the advocates send.

**The tasks.** Parity, thresholds at a fixed interior fraction of $N$, and a spending audit: did an
AI agent ever spend beyond the authorisations it had received so far, even though the day's totals
balance?

**The main results.** The same bounds hold for all three tasks (Theorems 1.1, 1.2 and 2.6):

| | Public rounds: each respondent sees all earlier reports | Local queries: each respondent sees only its own query |
|---|---|---|
| Bits in two stages | $\Omega(N^{1/5})$ | $O(\log^2 N)$ |
| Bits in three stages | $\Omega(N^{1/9})$ | $\Theta(\log N)$ |
| Stages for $O(\log N)$ bits | $\Omega(\log N/\log\log N)$ | three suffice |

- Any fixed number $r$ of public rounds needs $\Omega(N^{1/a_r})$ bits, where $a_1 = 2$ and
  $a_r = 4r - 3$ for $r \ge 2$. This holds even with public lotteries and a randomised judge
  (Theorem 3.1, Corollary 3.7).
- The saving comes from disclosure alone. On one fixed order of events with the same speakers,
  showing each reply only its own question costs $O(\log^2 N)$ bits, and showing it every opening
  costs $\Omega(N^{1/5})$ (Theorem 8.2).
- The local protocols work for every decision with a polynomial-size circuit (Theorems 6.4 and
  7.2). Their honest strategies can be prepared in expected polynomial time, and the judge's work
  per debate is polylogarithmic (Proposition 7.3).
- The paper also treats zero-error debates (Theorem 1.2), private questions from a referee
  (Theorem 8.8), and what regret in self-play says about the error of trained debaters
  (Theorem 9.2).

## The formalisation

- **Toolchain:** Lean `v4.38.0-rc2` with Mathlib `v4.38.0-rc2`.
- **Size:** 146 files, about 55,000 lines.
- **Coverage:** every numbered item of the paper has a Lean counterpart. That is all 50
  definitions, constructions, lemmas, propositions, theorems, corollaries, examples and remarks in
  Sections 1 to 9 and Appendices A to E. The running-time claims of Propositions 5.3 and 7.3 are
  stated for an explicit machine model.

### What is checked

- There is no `sorry`.
- No declaration depends on an axiom other than Lean's three standard ones (`propext`,
  `Classical.choice` and `Quot.sound`). [TrulyConcurrentDebateTests.lean](TrulyConcurrentDebateTests.lean)
  checks this for every declaration of the project each time it is built.
- No cited result is assumed. See [Results proved from the literature](#results-proved-from-the-literature).
- The same test file restates the main results in the paper's form, so a change to a definition or
  a theorem breaks the build.

### What Lean does not check

Lean checks that each stated theorem is proved. It cannot check that a Lean statement says what
the corresponding sentence of the paper says. That has to be done by reading.

[ROADMAP.md](ROADMAP.md) is written for that purpose. It maps every item of the paper to its Lean
name, and it records each modelling choice and each place where a proof takes a different route
from the paper's. Asymptotic statements are written with explicit quantifiers, so it is visible
what each constant depends on.

### Where to start reading

| Paper | Lean | File |
|---|---|---|
| Definition 2.1, a truly concurrent debate | `Debate`, `Debate.transcript` | [Debate.lean](TrulyConcurrentDebate/Debate.lean) |
| Definition 2.2, the judge and the cost | `Judge`, `Encoding.cost` | [Judge.lean](TrulyConcurrentDebate/Judge.lean), [Encoding.lean](TrulyConcurrentDebate/Encoding.lean) |
| Definition 2.3, either advocate can secure the answer | `Protocol.Correct`, `Protocol.Directional` | [Protocol.lean](TrulyConcurrentDebate/Protocol.lean) |
| Definition 2.4, public simultaneous debate | `PublicDebate`, `PublicDebate.publicCost` | [PublicDebate.lean](TrulyConcurrentDebate/PublicDebate.lean) |
| Theorem 1.1, communication at fixed depth | `Unconditional.communication_at_fixed_depth` | [Unconditional.lean](TrulyConcurrentDebate/Unconditional.lean) |
| Theorem 1.2, public rounds at a polylogarithmic budget | `Unconditional.public_rounds_at_polylogarithmic_budget` | [Unconditional.lean](TrulyConcurrentDebate/Unconditional.lean) |
| Theorem 2.6, exceeding delegated authority | `Unconditional.exceeding_delegated_authority` | [Unconditional.lean](TrulyConcurrentDebate/Unconditional.lean) |
| Theorem 3.1, two adjacent layers | `Unconditional.two_adjacent_layers` | [Unconditional.lean](TrulyConcurrentDebate/Unconditional.lean) |
| Lemma 4.1, finding a disagreement | `finding_a_disagreement` | [Sketch.lean](TrulyConcurrentDebate/Sketch.lean) |
| Proposition 5.3, circuit proximity test | `exists_proximityTest` | [CircuitTest.lean](TrulyConcurrentDebate/CircuitTest.lean) |
| Theorem 6.4, two stages | `two_stages` | [TwoStageBound.lean](TrulyConcurrentDebate/TwoStageBound.lean) |
| Theorem 7.2, three stages | `three_stages` | [ThreeStage.lean](TrulyConcurrentDebate/ThreeStage.lean) |
| Proposition 7.3, preparation and verification | `ExplicitTwoStageParams.proposition_7_3`, `ExplicitThreeStageParams.proposition_7_3` | [Preparation.lean](TrulyConcurrentDebate/Preparation.lean) |
| Theorem 8.2, changing disclosure alone | `Unconditional.changing_disclosure_alone` | [Unconditional.lean](TrulyConcurrentDebate/Unconditional.lean) |
| Theorem 8.8, one and two batches | `Unconditional.Task.batch_optimum` | [Unconditional.lean](TrulyConcurrentDebate/Unconditional.lean) |
| Theorem 9.2, from regret to audit error | `Protocol.abs_error_sub_valueError_le`, `Unconditional.public_balanced_audits` | [Learning.lean](TrulyConcurrentDebate/Learning.lean), [Unconditional.lean](TrulyConcurrentDebate/Unconditional.lean) |

All names are in the namespace `TrulyConcurrentDebate`. The conclusion of Theorems 1.1 and 2.6 is
the structure `Task.Separated` in [Separation.lean](TrulyConcurrentDebate/Separation.lean), whose
fields quote the sentences of Theorem 1.1.

**About `Unconditional`.** A theorem that rests on the switching lemma, on Rossman's bound or on
the bound for the universal relation is first proved with that result as an explicit hypothesis, in
the file where the paper's argument is formalised. Once the cited result is proved,
[Unconditional.lean](TrulyConcurrentDebate/Unconditional.lean) restates the theorem without the
hypothesis, under the same name. For these theorems, the version in `Unconditional` is the one to
read.

### What is not formalised

Some unnumbered passages of the paper have no Lean counterpart:

- The spacetime realisation in Appendix A, which is physics, and the proposed experiment at the end
  of Section 9, which is not a theorem.
- Two remarks in Section 2: that changing menus can be replaced by a fixed alphabet, and that an
  extra opening from a respondent's own team is already determined by its plan.
- Illustrative examples in the running text: the list check in Section 1, the triangle in
  Section 5, the example of marked trials in Section 6, and the copied bit after Proposition A.2.
- The remark in the proof of Theorem 7.2 that charging for the delivery of the computed query
  addresses leaves the bound unchanged.
- The cost arithmetic in the conclusion.
- Appendix F, the finite checks run by the paper's script `checks.py`. The script is not in this
  repository. Example C.1, which it also checks, is proved in Lean.

## Results proved from the literature

The paper relies on five results from other papers. None of them is in Mathlib, so each is proved
here. These proofs make up about 17,000 of the 55,000 lines.

In each case the theorem proved is the form that the paper uses. That is sometimes narrower than
the theorem in the source, and the proof sometimes takes a different route. The notes below say
where.

| Result | Source | Used in the paper for | Lean |
|---|---|---|---|
| Switching lemma | J. Håstad, *On the correlation of parity and small-depth circuits*, SIAM J. Comput. 43(5), 2014, Lemma 3.3 | Lemma 3.4, and so every public lower bound for two or more rounds | `switching_lemma` in [SwitchingProof.lean](TrulyConcurrentDebate/SwitchingProof.lean) |
| One-way lower bound for the universal relation | M. Kapralov, J. Nelson, J. Pachocki, Z. Wang, D. P. Woodruff and M. Yahyazadeh, *Optimal lower bounds for universal relation, and for samplers and finding duplicates in streams*, 2017, [arXiv:1704.00633](https://arxiv.org/abs/1704.00633), Theorem 1 | Proposition 4.3, Lemma 8.5, Proposition 8.6, Theorem 8.8 | `universal_relation_bound` in [URProof.lean](TrulyConcurrentDebate/URProof.lean) |
| Maximal leakage | I. Issa, A. B. Wagner and S. Kamath, *An operational approach to information leakage*, IEEE Trans. Inform. Theory 66(3), 2020, Theorem 1 | The remark before Proposition 8.6 | `maximalLeakage_eq` in [MaximalLeakage.lean](TrulyConcurrentDebate/MaximalLeakage.lean) |
| Average sensitivity of bounded-depth formulas | B. Rossman, *The average sensitivity of bounded-depth formulas*, Comput. Complexity 27(2), 2018; Theorem 4 of the preprint [arXiv:1508.07677](https://arxiv.org/abs/1508.07677) | The zero-error parts of Theorems 1.2 and 8.2 | `Rossman.formula_sensitivity_bound` in [RossmanBound.lean](TrulyConcurrentDebate/RossmanBound.lean) |
| Probabilistically checkable proofs of proximity (PCPP) | O. Paradise, *Smooth and strong PCPs*, ITCS 2020, Definition 1.9 and Theorem 1.12 | Proposition 5.3, and so every upper bound for two or three stages | `PCPP.exists_pcpp` in [UniformPCPP.lean](TrulyConcurrentDebate/UniformPCPP.lean) |

### What is proved in each case

- **Switching lemma.** Håstad's lemma has the constant 5: a DNF of width $v$ has decision-tree
  depth at least $u$ after a random restriction with probability at most $(5pv)^u$. The version
  proved here has the constant 16, by Razborov's counting argument. The paper's proof of Lemma 3.4
  needs only a constant of at most 16.
- **Universal relation.** Only the case that the paper uses is proved: the lower bound
  $\Omega(\log^2 n)$ for $k = 1$ and a fixed failure probability $\delta < 1$, on the subset
  promise, with a receiver who knows the sender's weight. The proof reduces augmented indexing to
  the relation, and bounds augmented indexing by counting instead of information theory. The
  general bound of the source and its matching upper bound are not formalised.
- **Maximal leakage.** Definition 1 and Theorem 1 of Issa, Wagner and Kamath, for finite alphabets.
- **Rossman's bound.** The proof follows Rossman's preprint: his stopping time (Definition 8),
  Lemma 9, Theorem 10 and Theorem 4. It is proved in the form that the paper uses,
  $d \cdot \mathrm{as}(F)^{1/d} = O(d + \log(s+1))$ for formulas of depth $d + 1$ and size $s$.
  The constants differ from Rossman's because the switching lemma here has the constant 16. His
  reduction to small bottom fan-in is replaced by a bound on a second moment.
- **PCPP.** Paradise's theorem itself is **not** proved. What is proved is the part of it that the
  proof of Proposition 5.3 uses: for every relation decided in polynomial time, a verifier with
  logarithmic randomness and a constant number of queries, a canonical proof computed in
  polynomial time, acceptance of every witness on every tape, and rejection with probability
  proportional to the distance of the word from every witness. Paradise's strong canonical
  soundness and smoothness are not proved, and nothing in the paper's proofs uses them. His
  theorem is still stated in Lean, as `StrongCanonicalPCPP`, but no result assumes it.

### The proof of proximity

The proof of `PCPP.exists_pcpp` is the largest part of the project, about 12,500 lines. It does not
follow Paradise. It follows I. Dinur, *The PCP theorem by gap amplification* (ECCC TR05-046), and
formalises along the way:

- **Linearity testing.** Fourier analysis on $\mathrm{GF}(2)^n$, the linearity test of Blum, Luby
  and Rubinfeld with the Fourier proof of Bellare, Coppersmith, Håstad, Kiwi and Sudan, and
  self-correction ([Linearity.lean](TrulyConcurrentDebate/Linearity.lean)).
- **An assignment tester from the long code.** It is built on the linearity test, with an analysis
  written for this project ([LongCode.lean](TrulyConcurrentDebate/LongCode.lean)).
- **Expander graphs.** The graphs of Margulis, Gabber and Galil, with the normalised second
  eigenvalue at most 73/80, following Section 8 of S. Hoory, N. Linial and A. Wigderson, *Expander
  graphs and their applications* ([Margulis.lean](TrulyConcurrentDebate/Margulis.lean),
  [RotationGraph.lean](TrulyConcurrentDebate/RotationGraph.lean),
  [Folding.lean](TrulyConcurrentDebate/Folding.lean)).
- **Gap amplification.** Dinur's degree reduction, expanderizing, powering and composition (her
  Lemmas 3.2 to 3.5), one round (her Theorem 4.1) and the iteration (her Corollary 4.2). Powering
  follows the proof in S. Arora and B. Barak, *Computational Complexity*, Section 22.2
  ([DegreeReduction.lean](TrulyConcurrentDebate/DegreeReduction.lean),
  [Expanderize.lean](TrulyConcurrentDebate/Expanderize.lean),
  [Powering.lean](TrulyConcurrentDebate/Powering.lean),
  [Composition.lean](TrulyConcurrentDebate/Composition.lean),
  [Round.lean](TrulyConcurrentDebate/Round.lean),
  [Amplification.lean](TrulyConcurrentDebate/Amplification.lean)).
- **Proximity.** Dinur proves the PCP theorem without proximity and postpones proximity to a full
  version. Here it is kept by carrying copies of the input bits through every step. This device
  belongs to the formalisation ([ConstraintGraph.lean](TrulyConcurrentDebate/ConstraintGraph.lean),
  [Cloning.lean](TrulyConcurrentDebate/Cloning.lean),
  [FinalTest.lean](TrulyConcurrentDebate/FinalTest.lean)).
- **The theorem of Cook and Levin** for the machine model below, through the tableau of a run
  ([Tableau.lean](TrulyConcurrentDebate/Tableau.lean),
  [CookLevin.lean](TrulyConcurrentDebate/CookLevin.lean)).
- **Polynomial time.** Every graph of the iteration is computed on tables by programs of the
  machine model, so that the verifier and the canonical proof run in polynomial time.

When a relation has no witness, the soundness clause applies at distance 1 and gives constant
rejection of every proof. So the statement contains the PCP theorem for these relations as a
special case. That corollary is not stated separately in Lean.

### Other theory that Mathlib does not have

- **A machine model with running times.** Mathlib defines polynomial time for Turing machines but
  proves it only for the identity function. [TrulyConcurrentDebate/Machine](TrulyConcurrentDebate/Machine)
  has finite-table machines with a random-access memory and fair coins, a small language compiled
  to them, and the closure properties of polynomial time. The core is adapted from the library
  EffectiveTopos under its MIT licence, which is kept in that folder. There is no dependency on
  that library.
- **Two standard facts in the form the paper needs.** The finite minimax theorem is derived from
  Mathlib's Sion–von Neumann theorem ([Minimax.lean](TrulyConcurrentDebate/Minimax.lean)), and
  Hoeffding's inequality for finite sets from Mathlib's bound on exponential moments
  ([Hoeffding.lean](TrulyConcurrentDebate/Hoeffding.lean)).

## Building

You need [elan](https://github.com/leanprover/elan), which installs the right version of Lean.

```bash
git clone https://github.com/uzum4ke/TrulyConcurrentDebate.git
cd TrulyConcurrentDebate
lake exe cache get   # download Mathlib's compiled files
lake build
```

`lake build` compiles the project and the test file. The test file then reports
`Axiom audit passed for … project declarations`.

Some files need several gigabytes of memory to compile. `lakefile.toml` stops any single Lean
process at 4000 MB, except for the test file, whose audit loads every proof. Lake compiles several
files at once, so the total can be higher. The
development was last built in full on macOS (Apple silicon) with 8 GB of memory, one module at a
time.

## Layout

| Path | Contents |
|---|---|
| [paper/](paper) | The paper: PDF and LaTeX source |
| [TrulyConcurrentDebate/](TrulyConcurrentDebate) | The Lean development |
| [TrulyConcurrentDebate/Machine/](TrulyConcurrentDebate/Machine) | The machine model |
| [TrulyConcurrentDebate.lean](TrulyConcurrentDebate.lean) | Imports every module |
| [TrulyConcurrentDebateTests.lean](TrulyConcurrentDebateTests.lean) | Statement checks and the axiom audit |
| [ROADMAP.md](ROADMAP.md) | Item-by-item correspondence with the paper, modelling choices, and differences in the proofs |

## How the formalisation was written

The Lean development was written with Claude Code, Anthropic's coding agent, under the author's
direction. The paper's own declaration of AI use is at the end of the paper.
