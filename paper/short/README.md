# A shorter proof of the Ramsey threshold for pairs of fans

**Jieming Xing (邢杰铭)**

School of Computer Engineering and Science, Shanghai University · 26 December 2026

| Manuscript | English | 中文 | LaTeX |
| --- | --- | --- | --- |
| A shorter proof of the Ramsey threshold for pairs of fans | [10 pages](fan-ramsey-short-en.pdf) | [扇图 Ramsey 数临界点的一个短证明，9 页](fan-ramsey-short-zh.pdf) | [EN](fan-ramsey-short-en.tex) · [中文](fan-ramsey-short-zh.tex) |
| Recognizing sparse partitions in fan-free graphs | [3 pages](two-step-en.pdf) | [无扇图的稀疏划分与两步判据，3 页](two-step-zh.pdf) | [EN](two-step-en.tex) · [中文](two-step-zh.tex) |

The mathematical proofs in both notes can be read independently of Lean. Each has an English and a Chinese edition. The [Lean project](../../short-proof/README.md) includes a proof map, build instructions and a [kernel replay log](../../short-proof/verification/replay.txt). The [original preprint](../README.md) remains available.

## The Ramsey threshold

For $4\le m\le n$, the equality $R(F_m,F_n)=4n+1$ holds exactly when $n\ge\binom{m}{2}$. The starting point is the star-forest construction of [Zhang, Broersma and Chen (2015), Remark 1.6 and the preceding construction on p. 20](https://doi.org/10.1017/S0004972715000398). The new proof uses a single four-blade argument for all $n\ge6$ and the same final overlap argument for all $m\ge4$.

- [ShortMain.lean](../../short-proof/lean/ShortMain.lean) proves the equivalence, the least starting index and the exact value $R(F_4,F_6)=25$.
- [SwitchReverse.lean](../../short-proof/lean/SwitchReverse.lean) proves the two-centre step of Lemma 7.
- [Joint.lean](../../short-proof/lean/Joint.lean) gives the shared neighbourhood bound used in Lemma 9.

## The two-step test

Let $F_m$ consist of $m$ triangles that meet at one vertex and are otherwise disjoint. Put $k=m-1\ge3$. Suppose an $F_m$-free graph of order $N\ge 2m+1$ has minimum degree at least $D$ and

$$
3D-N\ge4k,\qquad 5D-2N>3k.
$$

There is a unique unordered partition into two nonempty parts, each of internal maximum degree at most $k$. In an auxiliary graph, join two distinct vertices when they have at least $2k+1$ common neighbours in the original graph. Its components are the two parts, each of diameter at most two.

The [partition theorem](../../short-proof/lean/FiniteFan.lean) and the [two families of examples](../../short-proof/lean/OppositeModel.lean) are formalized for their full parameter ranges. Run `python -X utf8 examples.py` in this directory to reproduce the two 35-vertex examples in the diagram on page 3 and check every pair.

**中文导读。** 主文引理 7 通过互换中心处理四片扇，包含 25 点的边界情形。引理 9、10 证明所需的稀疏划分必然出现。补充札记进一步证明，在其中给出的无扇图条件下，这个划分唯一，并且可以从公共邻点数恢复。若 $3D-N>4k$，一次计数就能判定同侧。取等时存在两族反例，此时两步判据仍然有效。

## Related work

- [Erdős, Füredi, Gould and Gunderson (1995), Lemma 5.1 and Claim 3, pp. 93–95](https://www.renyi.hu/~furedi/PUBS3/furedi_140_edros_gould_gunderson_intersecting_triangles.pdf#page=5) give a partition with additional matching restrictions under different size and degree assumptions. In their range, Claim 3 together with (5) already gives a one-step common-neighbour test.
- The auxiliary graph is the $(2m-1)$-row graph of the adjacency matrix in the terminology of [Eoh, Hong, Kim and Lee, Definition 2.1](https://arxiv.org/pdf/1905.10966#page=3).
- [Zhu, Chen, Gerbner, Győri and Hama Karim, Observation 1 and Lemma 1](https://arxiv.org/pdf/2207.10162#page=6) use the same threshold for edges of a fan-free graph. The recognition test here considers all vertex pairs, including nonedges.

## Verification and citation

The four PDF files and their sources are listed in [SHA256SUMS](SHA256SUMS). To rebuild any manuscript, run Tectonic on its TeX file, or use `latexmk -xelatex` with a full TeX Live installation. The Chinese editions use `ctex` and Fandol. The two-step note uses TikZ.

Use [Xing2026FanShort or Xing2026FanPartition](../../CITATION.bib) and include the commit used. See [attribution and use](../../NOTICE.md) and the [AI assistance statement](../../docs/ai-use.md).
