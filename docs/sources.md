# Sources and theorem locations

The references below identify the results used in the manuscript. Numbers in brackets match the bibliography of both editions. Page numbers for preprints count the first page as 1. The list records the cited results and the versions checked on 20 December 2026 UTC.

## The threshold problem

| Source | Location and role |
| --- | --- |
| [1] [Burr (1981)](https://doi.org/10.1112/jlms/s2-24.3.405) | The chromatic lower bound and the terminology of Ramsey goodness. |
| [2] [Lin and Li (2009)](https://doi.org/10.1016/j.dam.2008.05.004) | The smaller fan with two blades. See also [4], Theorem 1.3. |
| [3] [Lin, Li and Dong (2010)](https://doi.org/10.1016/j.ejc.2009.10.011) | Eventual equality for each fixed smaller fan. See also [4], Theorem 1.4. |
| [4] [Zhang, Broersma and Chen (2015)](https://doi.org/10.1017/S0004972715000398) | [Journal page 20, PDF page 2](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/A27E2F84BB01A645B5C117288A52D6A3/S0004972715000398a.pdf/div-class-title-a-note-on-ramsey-numbers-for-fans-div.pdf#page=2). The star-forest construction precedes Theorem 1.5. Remark 1.6 asks for the sharp threshold. |

In [4], the sufficient condition in Theorem 1.5 is $n\ge\max\{m^2-m/2,11m/2-4\}$. Only the linear term $m$ is halved in its first expression. The proposed threshold in Remark 1.6 is $m(m-1)/2$. Theorem 1.1 of this preprint proves the latter threshold for every $m\ge4$.

## Small fans and diagonal asymptotics

| Source | Exact locator |
| --- | --- |
| [5] [Zhao and Wei, arXiv:2211.02338v2](https://arxiv.org/abs/2211.02338v2) | [Theorem 1.3, p. 2](https://arxiv.org/pdf/2211.02338v2#page=2) proves $R(F_3,F_3)=14$. [Proposition 3.3, p. 6](https://arxiv.org/pdf/2211.02338v2#page=6) supplies the 13-vertex construction checked in [OddException](../lean/OddException.lean). |
| [6] [Jiang and Shao, arXiv:2610.26109v1](https://arxiv.org/abs/2610.26109v1) | [Theorem 6.1, p. 18](https://arxiv.org/pdf/2610.26109v1#page=18) gives $R(F_3,F_4)=17$. |
| [7] [Mi and Wang, arXiv:2612.12879v1](https://arxiv.org/abs/2612.12879v1) | [Theorem 1.5, p. 2](https://arxiv.org/pdf/2612.12879v1#page=2) gives the diagonal asymptotic $(3+\sqrt3+o(1))n$. |

## Matching tools and the formal proof

The graph-theoretic tools in Section 2 use the standard forms of Hall's theorem, König's theorem, Dirac's theorem and the Tutte–Berge formula. Reference [8] is [Diestel, *Graph Theory*, fifth edition](https://doi.org/10.1007/978-3-662-53622-3). Reference [9] is C. Berge, *Sur le couplage maximum d'un graphe*, C. R. Acad. Sci. Paris 247 (1958), 258–259. The precise form of the matching formula used in this paper is equation (2.2).

Reference [10] is [the formal proof at v1.0.0](https://github.com/JusticerR/fan-ramsey-threshold/tree/07500999d3fa012d1bcde5c107cfd62b81fdd0a2). The standard graph statement is [WindmillAudit.main](../lean/UniversalAudit.lean). The source of Table 1 is [FiniteFrontier](../lean/FiniteFrontier.lean).

## Records of the four PDFs used for the page checks

These SHA-256 digests identify the files read for the locators above. Publishers may subsequently regenerate PDF metadata. The bibliographic identifiers, version numbers and theorem numbers provide the primary way to locate each result.

```text
38f949733ff7524146faf8a012a2236f882b4092373d4184b5259f6f2449c5d8  [4] Cambridge, journal pages 19–23
ac186a0476f5635e2d9ccc0342749466ea7a174c92427481eab7bc812b6e9388  [5] arXiv:2211.02338v2
96904cdc8b3e294ad535dd3e395ba55d818fbba698c545dc5edfa4fe1ca1832a  [6] arXiv:2610.26109v1
4760a6822a06a8286f09b748fe8d0364805f4769d58b64edd990ac8cb8df597b  [7] arXiv:2612.12879v1
```
