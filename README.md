# The sharp Ramsey goodness threshold for pairs of fans

**Jieming Xing (邢杰铭)**  
School of Computer Engineering and Science, Shanghai University

[中文说明](README.zh-CN.md) · [Theorem in Lean](lean/UniversalAudit.lean) · [Graph definitions](lean/StandardFan.lean) · [Verification](docs/verification.md) · [Citation](CITATION.cff)

Let $F_k=K_1+kK_2$ be the fan formed by $k$ triangles meeting in a single vertex and otherwise vertex-disjoint. Containment means ordinary subgraph containment.

**Theorem.** For all integers $4\le m\le n$,

$$
R(F_n,F_m)=4n+1\quad\Longleftrightarrow\quad n\ge\binom{m}{2}.
$$

In particular, $R(F_4,F_6)=25$. For every $m\ge4$, the smallest nonnegative integer $b$ such that the equality holds for every $n\ge b$ is $\binom{m}{2}$.

## Background

[Zhang, Broersma and Chen (2015), Remark 1.6](https://doi.org/10.1017/S0004972715000398) asked whether the triangular threshold suffices. They proved the obstruction below it and a sufficient condition for larger $n$. This work proves sufficiency at the exact threshold for every $m\ge4$. The case $m=n=3$ is exceptional. The construction from [Zhao and Wei, Proposition 3.3](https://arxiv.org/abs/2211.02338) is verified in [OddException.lean](lean/OddException.lean).

## Check the result

The first release contains the complete Lean proof and a separately written specification in terms of finite simple graphs. The main statement quantifies over all finite vertex types and uses the least order forcing one of the two copies.

With [elan](https://github.com/leanprover/elan), Git and Python 3.10 or later, run these commands in the repository root.

```sh
lake exe cache get Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Algebra.BigOperators.Group.Finset.Lemmas Mathlib.Algebra.BigOperators.Group.Finset.Sigma Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Combinatorics.SimpleGraph.Copy Mathlib.Data.Finset.Card Mathlib.Data.Fintype.Basic Mathlib.Data.Fintype.Card Mathlib.Data.Nat.Choose.Basic
lake env python -X utf8 scripts/verify.py
```

The script rebuilds all 181 project modules in an empty directory, checks the axiom reports, then runs `leanchecker --fresh`. A successful run ends with `PASS`. See [the verification guide](docs/verification.md) for the theorem map and details of the checks.

## Attribution

The project is by Jieming Xing, Shanghai University. Please cite the author, title, repository and the version or commit used. The [research note](docs/result.md) records the statement, proof structure and provenance. See [AI assistance](docs/ai-use.md) for the role of OpenAI Codex in the research and formalization. This is an author release, with no claim of journal acceptance.
