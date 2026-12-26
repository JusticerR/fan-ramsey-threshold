# The sharp Ramsey goodness threshold for pairs of fans

**Jieming Xing (邢杰铭)** · School of Computer Engineering and Science, Shanghai University

Revised preprint · 26 December 2026

| Edition | Paper | Source |
| --- | --- | --- |
| English | [PDF, 28 pages](fan-ramsey-en.pdf) | [LaTeX](fan-ramsey-en.tex) |
| 中文 | [PDF，25 页](fan-ramsey-zh.pdf) | [LaTeX](fan-ramsey-zh.tex) |

The paper brings together the [shorter proof and the companion note](../short/README.md). It gives a combinatorial proof of the sharp Ramsey threshold and a separate theorem on recovering sparse partitions from common neighbours. The English and Chinese editions use the same theorem and equation numbers.

## Reading guide · 阅读索引

| Result | English pages | 中文页码 | Lean declaration in `FanShort` |
| --- | --- | --- | --- |
| Theorem 1.1 · 临界点 | 1, 24 | 1, 21 | [`main` and `least_threshold`](../../short-proof/lean/ShortMain.lean) |
| $R(F_4,F_6)=25$ · 四片扇的边界情形 | 11–19, 24 | 9–17, 21 | [`four_six_all`](../../short-proof/lean/ShortMain.lean) |
| Theorem 8.1 · 两步划分判据 | 24–25 | 22 | [`two_step_fan`](../../short-proof/lean/FiniteFan.lean) |
| Proposition 8.2 · 两族边界例子 | 25–26 | 23 | [`Boundary.counts_insufficient`](../../short-proof/lean/OppositeModel.lean) |

For a fixed $m\ge4$, the equality $R(F_m,F_n)=4n+1$ starts at $n=\binom{m}{2}$. Below that threshold, the construction of [Zhang, Broersma and Chen](https://doi.org/10.1017/S0004972715000398) gives $R(F_m,F_n)\ge4n+2$ for $m\le n<\binom{m}{2}$.

阅读中文稿时，可从第 1 节的星森林构造开始。第 3 节用赋权计数排除稀疏划分，第 4–7 节证明任何反例都必须具有这种划分，从而得到矛盾。第 8 节给出独立的两步判据和两族例子，说明仅凭一对顶点的公共邻点数为何有时无法判断它们是否同部。

## Reproduce the paper and proofs

Both LaTeX files include the bibliography and table. From this directory, run the following commands with Tectonic.

```sh
tectonic fan-ramsey-en.tex
tectonic fan-ramsey-zh.tex
```

Alternatively, use `latexmk -xelatex` with `elsarticle`, `unicode-math` and Latin Modern Math. The Chinese edition also needs `ctex` and Fandol. [SHA256SUMS](SHA256SUMS) lists the checksums of the distributed files. A rebuild may change the PDF timestamp.

The [Lean proof cited in Section 9](https://github.com/JusticerR/fan-ramsey-threshold/tree/761fd17db900becf1753de76e171c82c9968064b/short-proof) is pinned to the revision used for verification. The [reproduction instructions](../../short-proof/README.md) also explain the differences between the matching arguments in Lean and in the paper. The numbered proof map there follows the earlier short note.

[Original preprint](../README.md) · [AI assistance](../../docs/ai-use.md) · [Attribution](../../NOTICE.md)
