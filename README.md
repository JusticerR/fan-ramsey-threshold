# The sharp Ramsey goodness threshold for pairs of fans

**Jieming Xing (邢杰铭)**  
School of Computer Engineering and Science, Shanghai University

[English preprint](paper/revised/fan-ramsey-en.pdf) · [中文论文](paper/revised/fan-ramsey-zh.pdf) · [LaTeX and reading guide](paper/revised/README.md) · [Lean proof](short-proof/README.md) · [BibTeX](CITATION.bib) · [中文说明](README.zh-CN.md)

Let $F_k=K_1+kK_2$ be the fan formed by $k$ triangles meeting in a single vertex and otherwise vertex-disjoint. Containment means ordinary subgraph containment.

**Theorem.** For all integers $4\le m\le n$,

$$
R(F_m,F_n)=4n+1\quad\Longleftrightarrow\quad n\ge\binom{m}{2}.
$$

In particular, $R(F_4,F_6)=25$. For every $m\ge4$, the smallest nonnegative integer $b$ such that the equality holds for every $n\ge b$ is $\binom{m}{2}$.

## Revised preprint · 26 December 2026

The [paper](paper/revised/fan-ramsey-en.pdf) combines the threshold proof and the partition theorem. Theorem 1.1 states the sharp threshold. The proof in Sections 2–7 uses weighted matching estimates and, for $m=4$, compares two possible fan centres. Theorem 8.1 shows how to recover the unique partition of a dense fan-free graph under explicit degree conditions.

The [reading guide](paper/revised/README.md) gives page numbers for both languages and links each result to its Lean declaration. The [earlier versions](paper/README.md) remain available.

## Background

[Zhang, Broersma and Chen (2015), Remark 1.6](https://doi.org/10.1017/S0004972715000398) asked whether the triangular threshold suffices. They proved the obstruction below it and a sufficient condition for larger $n$. This work proves sufficiency at the exact threshold for every $m\ge4$. The case $m=n=3$ is exceptional. The construction from [Zhao and Wei, Proposition 3.3](https://arxiv.org/abs/2211.02338) is verified in [OddException.lean](lean/OddException.lean).

## Shorter proof and companion note · 26 December 2026

The [shorter proof](paper/short/fan-ramsey-short-en.pdf) treats $R(F_4,F_6)=25$ together with all $R(F_4,F_n)$ for $n\ge6$. Lemma 7 uses two choices of centre to rule out a low red degree. Lemmas 9 and 10 recover a partition from overlapping neighbourhoods.

The [companion note](paper/short/two-step-en.pdf) proves a recognition theorem for fan-free graphs. Under its minimum-degree conditions, joining pairs with at least $2m-1$ common neighbours gives exactly two components, each of diameter at most two. Two families show why the count for a single pair can be inconclusive.

[PDFs and LaTeX sources](paper/short/README.md) · [Main theorem](short-proof/lean/ShortMain.lean) · [Proof map and verification](short-proof/README.md) · [Kernel replay](short-proof/verification/replay.txt)

## Original preprint · v1.1.0

The [English paper](paper/fan-ramsey-en.pdf) and [Chinese edition](paper/fan-ramsey-zh.pdf) give a combinatorial proof requiring no computer search. Both editions have the same theorem and equation numbering.

| Question | Where to look |
| --- | --- |
| What is the precise statement? | Theorem 1.1 and the constructions in Section 1.2 |
| How is imbalance between two parts controlled? | Lemma 2.4, including the weighted count in (2.5) |
| What rules out a five-cycle in the auxiliary graph? | Lemma 3.7 |
| How does the proof reach 25 vertices? | Lemma 2.1 and Sections 4.1, 4.2, 4.4 and 4.5 |
| Which earlier results are used? | [Sources and theorem locations](docs/sources.md) |

The [first public record](https://github.com/JusticerR/fan-ramsey-threshold/commit/cb19c2a0f6930390b0669286e4f8dde3f8344def) includes the author, statement, proof inventory hash and Git tree identifier. The [complete proof release](https://github.com/JusticerR/fan-ramsey-threshold/releases/tag/v1.0.0) matches that tree.

## Check the result

For the revised paper, follow the [verification instructions in `short-proof/`](short-proof/README.md). The proof map there uses the numbering of the earlier short note. The commands below check the original formalization.

The original Lean development contains a separate proof of the same theorem and a [specification in terms of finite simple graphs](lean/StandardFan.lean). The main statement quantifies over all finite vertex types and uses the least order forcing one of the two copies.

With [elan](https://github.com/leanprover/elan), Git and Python 3.10 or later, run these commands in the repository root.

```sh
lake exe cache get Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Algebra.BigOperators.Group.Finset.Lemmas Mathlib.Algebra.BigOperators.Group.Finset.Sigma Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Combinatorics.SimpleGraph.Copy Mathlib.Data.Finset.Card Mathlib.Data.Fintype.Basic Mathlib.Data.Fintype.Card Mathlib.Data.Nat.Choose.Basic
lake env python -X utf8 scripts/verify.py
```

The script rebuilds all 181 project modules in an empty directory, checks the axiom reports, then runs `leanchecker --fresh`. A successful run ends with `PASS`. See [the verification guide](docs/verification.md) for the theorem map and details of the checks.

## Cite this work

Jieming Xing. *The sharp Ramsey goodness threshold for pairs of fans*. Shanghai University, 2026. [Revised preprint, 26 December](https://github.com/JusticerR/fan-ramsey-threshold/blob/1e7cd609c2ac242ea20160a18ed0600e35cf603a/paper/revised/fan-ramsey-en.pdf).

Use `Xing2026FanThresholdRevised` for the combined paper. The BibTeX file also retains separate entries for the [original preprint](paper/fan-ramsey-en.pdf), the two earlier notes and the original Lean formalization.

[BibTeX](CITATION.bib) · [Citation File Format](CITATION.cff) · [Attribution and use](NOTICE.md)

## Research record

The [research note](docs/result.md) records the statement, proof structure and provenance. See [AI assistance](docs/ai-use.md) for the role of OpenAI Codex in the research and formalization.
