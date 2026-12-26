# 两个扇图的 Ramsey 良好性精确临界点

**邢杰铭（Jieming Xing）**  
上海大学计算机工程与科学学院

[中文论文](paper/revised/fan-ramsey-zh.pdf) · [英文论文](paper/revised/fan-ramsey-en.pdf) · [LaTeX 源码与阅读索引](paper/revised/README.md) · [Lean 证明](short-proof/README.md) · [引用信息](CITATION.bib) · [English](README.md)

设 $F_k=K_1+kK_2$ 为 $k$ 个共用一个中心、其余顶点两两不同的三角形所构成的图。包含指普通子图包含，允许额外的边。

**定理。** 对任意整数 $4\le m\le n$，

$$R(F_m,F_n)=4n+1\quad\Longleftrightarrow\quad n\ge\binom m2.$$

特别地，$R(F_4,F_6)=25$。固定任意 $m\ge4$，从此以后每个 $n$ 都使等式成立的最早起点恰为 $\binom m2$。

[Zhang、Broersma 和 Chen 于 2015 年发表的论文](https://doi.org/10.1017/S0004972715000398)在备注 1.6 中提出临界点问题，并给出了阈值以下的反例。本工作证明了 $m\ge4$ 时达到阈值即已足够。$m=n=3$ 是例外，[独立验证文件](lean/OddException.lean)采用了 [Zhao 和 Wei 命题 3.3](https://arxiv.org/abs/2211.02338) 的 13 点构造。

## 修订预印本 · 2026 年 12 月 26 日

[中文稿](paper/revised/fan-ramsey-zh.pdf)共 25 页，[英文稿](paper/revised/fan-ramsey-en.pdf)共 28 页，合并了短证明与两步判据。定理 1.1 给出精确临界点。第 2–7 节用赋权计数和邻域交集完成证明，其中 $m=4$ 的情形通过互换两个扇心处理。定理 8.1 说明在明确的度数条件下，如何由公共邻点数恢复唯一的稀疏划分。

[阅读索引](paper/revised/README.md)列出中英文页码和相应的 Lean 声明。[复验方法](short-proof/README.md)中的引理编号沿用此前的短证明。

## 早期短证明与补充札记

[中文短证](paper/short/fan-ramsey-short-zh.pdf)共 9 页。[英文版](paper/short/fan-ramsey-short-en.pdf)共 10 页，两版的引理编号一致。引理 7 互换两个扇心，把 $R(F_4,F_6)=25$ 并入所有 $n\ge6$ 的四片扇证明。引理 9、10 通过邻域的重叠找出所需划分。

[两步判据与反例](paper/short/two-step-zh.pdf)讨论一张无 $F_m$ 的图。在札记的最小度条件下，把公共邻点至少有 $2m-1$ 个的点对连起来，得到的两个连通分支就是唯一的稀疏划分。每个分支的直径至多为二。第三页给出两族反例，说明为什么只查一对点的公共邻点数可能不够。

[论文与 LaTeX 源码](paper/short/README.md) · [主定理](short-proof/lean/ShortMain.lean) · [新版证明与复验方法](short-proof/README.md) · [内核复验记录](short-proof/verification/replay.txt)

## 原预印本 v1.1.0 的阅读顺序

两版预印本的编号一致。主定理为定理 1.1。引理 2.4 完整处理不平衡分割，引理 3.7 排除辅助图中的五圈。只核验 $R(F_4,F_6)=25$ 时，读第 1.2 节、引理 2.1、第 4 节开头和第 4.1、4.2、4.4、4.5 节即可。正文给出了可独立核验的组合证明。

## 原版形式化及版本

[第一条公开记录](https://github.com/JusticerR/fan-ramsey-threshold/commit/cb19c2a0f6930390b0669286e4f8dde3f8344def)写入作者、定理、源码清单的摘要及完整证明目录的 Git 标识。[v1.0.0](https://github.com/JusticerR/fan-ramsey-threshold/releases/tag/v1.0.0) 的目录与该标识一致。论文对形式化中单列的若干情形作了合并。

原版请按[英文首页](README.md#check-the-result)中的命令复验。脚本在空目录内按依赖编译 181 个文件，检查公理清单，再从空内核环境重放入口声明和依赖。只检查源码摘要可运行 `python scripts/verify.py --integrity`。

## 引用

邢杰铭（Jieming Xing），*The sharp Ramsey goodness threshold for pairs of fans*，上海大学，[2026 年 12 月 26 日修订预印本](https://github.com/JusticerR/fan-ramsey-threshold/blob/1e7cd609c2ac242ea20160a18ed0600e35cf603a/paper/revised/fan-ramsey-en.pdf)。

引用合并后的论文请使用 [BibTeX](CITATION.bib) 中的 `Xing2026FanThresholdRevised`。其中也保留了原预印本、两篇札记和原版形式化的独立条目。

[原版研究说明](docs/result.md)列出证明结构和前人工作，[文献定位表](docs/sources.md)沿用原预印本的文献编号，[AI 参与说明](docs/ai-use.md)记录研究过程。
