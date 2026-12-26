# A shorter proof of the Ramsey threshold for pairs of fans

**Jieming Xing** · School of Computer Engineering and Science, Shanghai University · 26 December 2026

[English and Chinese manuscripts](../paper/short/README.md) · [Original preprint](../paper/fan-ramsey-en.pdf) · [Citations](../CITATION.bib)

[Statement](lean/ShortMain.lean) · [Specification](lean/StandardFan.lean) · [Proof audit](lean/SplitAudit.lean) · [Kernel replay](verification/replay.txt) · [Source hashes](verification/lean.SHA256)

This is a self-contained Lean project for the shorter argument and the companion graph theorem. Its project imports are all under `lean/`. The earlier development is not a dependency.

## What the main statement says

For integers $4\le m\le n$, the least order $N$ for which every graph on $N$ vertices contains $F_m$ or its complement contains $F_n$ is $4n+1$ if and only if $n\ge\binom{m}{2}$. The graph is the red graph, and its complement is blue.

| Entry | Scope |
| --- | --- |
| [`FanShort.main`](lean/ShortMain.lean) | The equivalence with `IsLeast` over arbitrary finite vertex types and `SimpleGraph.IsContained` |
| [`FanShort.least_threshold`](lean/ShortMain.lean) | The least starting index of the entire tail of equalities, using `WindmillAudit.GoodTail` |
| [`FanShort.four_six_all`](lean/ShortMain.lean) | The least order is exactly 25 when $m=4$ and $n=6$ |
| [`FanShort.short_upper`](lean/ShortMain.lean) | The unconditional upper bound on $4n+1$ vertices for $m\ge4$, $2n\ge m(m-1)$ |
| [`FanShort.four_exact`](lean/ShortLower.lean) | The four-blade statement for every $n\ge6$ |

[StandardFan](lean/StandardFan.lean) imports only mathlib. Its vertex type is `Option (Fin k × Bool)`. The centre is `none` and each index contributes two adjacent leaves. There are no other edges except the spokes. `SimpleGraph.IsContained` requires an injective edge-preserving map. Extra edges are allowed. [SemanticBridge](lean/SemanticBridge.lean) proves the equivalence with finding a matching in a neighbourhood. [ShortLower](lean/ShortLower.lean) provides witnesses for every smaller order up through $4n$. [StarBarrier](lean/StarBarrier.lean) rules out equality below the threshold by the star-forest construction of [Zhang, Broersma and Chen](https://doi.org/10.1017/S0004972715000398). [ShortMain](lean/ShortMain.lean) proves relabelling invariance, the fixed-order equivalence, and the least-tail result.

## Proof map

The numbering follows the ten lemmas in the short proof. The [paper](../paper/short/fan-ramsey-short-en.pdf) uses the Tutte–Berge formula and classical matching theorems. The formalization obtains the needed local conclusions by explicit matching exchanges and finite counting. Entries in the middle of the proof have named hypotheses. These are discharged in `Four.close`, `four_upper` and `high_end` on the path to `FanShort.main`. In particular, the three inputs of `two_centres` do not occur as assumptions of the final theorem.

| Paper | Lean files and proof steps |
| --- | --- |
| Matching counts | [ShortMatch](lean/ShortMatch.lean) gives the rectangle bound. [ShortFrame](lean/ShortFrame.lean) completes matchings. [ShortPlenty](lean/ShortPlenty.lean), [FanWeights](lean/FanWeights.lean), [ShortCost](lean/ShortCost.lean) and [ShortPay](lean/ShortPay.lean) give the counting and weight estimates. |
| 1. Forbidden cut | [ShortCut](lean/ShortCut.lean) proves `Large.cut` and its five-blade variant. [FourCut](lean/FourCut.lean) supplies `Data.no_cut`. |
| 2. Small red degree | [ShortGiant](lean/ShortGiant.lean) and [ShortBarrier](lean/ShortBarrier.lean) prove `Frame.barrier` for $j\ge2$. The four-blade case $j=1$ is developed in [SwitchRegions](lean/SwitchRegions.lean) and [SwitchTable](lean/SwitchTable.lean). |
| 3. Raising the minimum degree | [ShortWide](lean/ShortWide.lean), [ShortFew](lean/ShortFew.lean) and [ShortRaise](lean/ShortRaise.lean) prove `Large.strong_floor` for every $m\ge5$. |
| 4. Large sparse sets | [ShortMarks](lean/ShortMarks.lean) and [ShortShared](lean/ShortShared.lean) prove `Frame.no_large_sparse`. |
| 5. Isolates | [ShortLeaf](lean/ShortLeaf.lean), [ShortForced](lean/ShortForced.lean), [ShortPairs](lean/ShortPairs.lean), [ShortPool](lean/ShortPool.lean) and [ShortIsolates](lean/ShortIsolates.lean) give `Four.no_loose`. |
| 6. Large blue cliques | [ShortNear](lean/ShortNear.lean), [ShortOppose](lean/ShortOppose.lean), [ShortHeavy](lean/ShortHeavy.lean) and [ShortFirst](lean/ShortFirst.lean) give the first pass. [ShortPivot](lean/ShortPivot.lean) proves `Four.pivot`, used for both sizes of the light set in [ShortLastFour](lean/ShortLastFour.lean), [ShortThree](lean/ShortThree.lean) and [ShortThreeEnd](lean/ShortThreeEnd.lean). |
| 7. Reversing two centres | [SwitchCore](lean/SwitchCore.lean), [SwitchBase](lean/SwitchBase.lean), [SwitchRegions](lean/SwitchRegions.lean) and [SwitchTable](lean/SwitchTable.lean) force the three rows. [SwitchTrim](lean/SwitchTrim.lean) and [SwitchRow](lean/SwitchRow.lean) control the extra neighbours. [SwitchCount](lean/SwitchCount.lean) and [SwitchReverse](lean/SwitchReverse.lean) identify the small components after reversal and prove `FanShort.Switch.two_centres`. |
| 8. Seven vertices | [FourSeven](lean/FourSeven.lean) and [FourPair](lean/FourPair.lean) give the local density estimate and the matching consequence. |
| 9. Separation | [FourSeparate](lean/FourSeparate.lean) handles the smaller local bound for $m=4$. [SharpSplit](lean/SharpSplit.lean), [Joint](lean/Joint.lean) and [FanMutual](lean/FanMutual.lean) supply the common neighbourhood bound `FanShort.joint` and the exclusion of heavy arcs. |
| 10. Overlap and partition | [FanSparseOverlap](lean/FanSparseOverlap.lean) provides `sparse_partition`. [FourEnd](lean/FourEnd.lean) and [FiniteFan](lean/FiniteFan.lean) use it in the two ranges. [ShortThreeEnd](lean/ShortThreeEnd.lean) proves `FanShort.Switch.four_upper` for every $n\ge6$. [ShortMain](lean/ShortMain.lean) closes the general case. |

## A graph theorem independent of the blue graph

Let $m\ge4$, $k=m-1$ and $N\ge 2m+1$. Assume an $F_m$-free graph has minimum degree at least $D$, with $3D-N\ge4k$ and $5D-2N>3k$.

- [DegreeGap](lean/DegreeGap.lean) derives $D>3k$ using only the first inequality, the order hypothesis and the hypotheses on the graph.
- [FiniteFan](lean/FiniteFan.lean) proves `FanShort.two_step_fan` and its specialization `ramsey_split`. The two parts are nonempty and have internal maximum degree at most $k$. They are unique up to exchange. The specialization is used with the degree bound proved in Lemma 3.
- [TwoStep](lean/TwoStep.lean) gives `Related` and `TwoStepPartition`. Two vertices are on the same side exactly when some vertex, possibly an endpoint, has at least $2k+1$ common neighbours with each of them.
- [OrderExample](lean/OrderExample.lean) proves `FanShort.order_sharp`. On $K_{2m}$ both degree inequalities hold and the relation is equality, so the conclusion fails.
- [BoundaryModel](lean/BoundaryModel.lean) and [OppositeModel](lean/OppositeModel.lean) prove `FanShort.Boundary.counts_insufficient` for every $m\ge5$. The same order, minimum degree, endpoint degrees, nonadjacency and common-neighbour count allow opposite answers.

## Reproduce the checks

Run the following commands from `short-proof/`. Use Python 3.10 or later, Git, elan and Lake. Lean is pinned to 4.37.0 and mathlib to `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. Downloading dependencies requires network access on a new machine.

```sh
python -X utf8 scripts/verify.py --integrity
lake exe cache get Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Algebra.BigOperators.Group.Finset.Lemmas Mathlib.Algebra.BigOperators.Group.Finset.Sigma Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.Order.Field.Rat Mathlib.Combinatorics.Hall.Finite Mathlib.Combinatorics.SimpleGraph.Copy Mathlib.Data.Finset.Card Mathlib.Data.Finset.Max Mathlib.Data.Fintype.Basic Mathlib.Data.Fintype.Card Mathlib.Data.Fintype.Sigma Mathlib.Data.Nat.Choose.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
lake env python -X utf8 scripts/verify.py
```

Use `python3` if appropriate. To list the cache targets, run `python -X utf8 scripts/verify.py --imports`. Set `FAN_JOBS=1` to use less memory. The first command checks the source hashes, imports and reachability from the audit entry. The last command rebuilds every project module from source into a fresh temporary directory and runs `leanchecker --fresh --verbose SplitAudit`. The recorded verification used an existing local mathlib checkout and cache at the pinned commit.

The audit reports 35 declarations, each depending only on `propext`, `Classical.choice` and `Quot.sound`. The full replay covers all 71 project modules. Fourteen source files are byte-for-byte identical to the corresponding files in the original public release. Six more were carried over from an intermediate working version. The remaining 51 files include adaptations of `FanLower` in `ShortLower`, of `UniversalAudit` in `ShortMain` and of `DeepPentPath` in `SwitchCore`. The original public project is available at [v1.1.0](https://github.com/JusticerR/fan-ramsey-threshold/tree/319be682c416293618a8ea199de11f646c4933de).

OpenAI Codex assisted with mathematical arguments, formalization, checking and writing. See the [attribution notice](../NOTICE.md) and [research disclosure](../docs/ai-use.md).
