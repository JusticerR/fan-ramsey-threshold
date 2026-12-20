# The sharp Ramsey goodness threshold for pairs of fans

**Jieming Xing (邢杰铭)**  
School of Computer Engineering and Science, Shanghai University  
First formal proof release, 21 December 2026 (Shanghai)

Let $F_t=K_1+tK_2$. In the two-colour Ramsey number $R(F_n,F_m)$ the two copies are ordinary subgraphs. For $4\le m\le n$, we prove

$$R(F_n,F_m)=4n+1\quad\Longleftrightarrow\quad 2n\ge m(m-1).$$

The upper bound is the substantive direction. The disjoint union of two cliques of order $2n$ gives the lower bound $4n+1$. The star-forest construction of Zhang, Broersma and Chen gives the stronger lower bound $4n+2$ below the threshold. Their Remark 1.6 asks for the matching sufficient condition. For $m=3$, the equality at $n=3$ fails by a construction of Zhao and Wei.

## Proof structure in this release

In the formalization red avoids the smaller fan and blue avoids the larger fan. A vertex is the centre of a monochromatic fan precisely when its neighbourhood of that colour contains a matching of the requisite size. The proof exploits the structure of neighbourhoods with a matching deficit. In the general range a dense cut is obtained, and bounds on matchings and on the incidences between the two sides rule out a counterexample.

[FiniteFrontier](../lean/FiniteFrontier.lean) reduces the equality criterion to twelve remaining pairs. The following table gives the individual values established in this part of the proof.

| $m$ | $n$ in increasing order | $R(F_m,F_n)$ in the same order |
|---|---|---|
|4|6, 7, 8, 9|25, 29, 33, 37|
|5|10, 11, 12, 13|41, 45, 49, 53|
|6|15, 16, 17|61, 65, 69|
|7|21|85|

For the last pair $(4,6)$ in the proof order, a hypothetical 25-vertex colouring yields a blue clique $X$ of order eight. Every outside vertex has at most three or at least five red neighbours in $X$. Write $H$ for the latter set. The [forced configuration](../lean/EightObstruction.lean) includes a vertex of $H$ with five red neighbours in $X$, six red neighbours outside $X$, and at least four red neighbours in $H$. The [local bound](../lean/TinyEightFive.lean) gives at most three in $H$. [RoundFive](../lean/RoundFive.lean) completes the contradiction.

This note is a map of the formal proof. The full proofs are in the linked files and their imports. The final [standard graph formulation](../lean/UniversalAudit.lean) and [independent definition](../lean/StandardFan.lean) can be read before examining the internal lemmas.

## References

1. Y. Zhang, H. Broersma, Y. Chen, [A note on Ramsey numbers for fans](https://doi.org/10.1017/S0004972715000398), Bull. Aust. Math. Soc. 92 (2015), 19–23. See p. 20, Remark 1.6.
2. Q. Zhao, B. Wei, [Some exact values on Ramsey numbers related to fans](https://arxiv.org/abs/2211.02338), arXiv:2211.02338, Proposition 3.3 and Theorem 1.3.
