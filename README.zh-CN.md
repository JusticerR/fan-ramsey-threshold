# 双扇图 Ramsey 数的精确临界点

**邢杰铭（Jieming Xing）**  
上海大学计算机工程与科学学院

[English](README.md) · [标准图论命题](lean/UniversalAudit.lean) · [定义](lean/StandardFan.lean) · [复验](docs/verification.md) · [引用信息](CITATION.cff)

设 $F_k=K_1+kK_2$ 为 $k$ 个共用一个中心、其余顶点两两不同的三角形所构成的图。包含指普通子图包含，允许额外的边。

**定理。** 对任意整数 $4\le m\le n$，

$$R(F_n,F_m)=4n+1\quad\Longleftrightarrow\quad n\ge\binom m2.$$

特别地，$R(F_4,F_6)=25$。固定任意 $m\ge4$，从此以后每个 $n$ 都使等式成立的最早起点恰为 $\binom m2$。

[Zhang、Broersma 和 Chen 于 2015 年发表的论文](https://doi.org/10.1017/S0004972715000398)在备注 1.6 中提出临界点问题，并给出了阈值以下的反例。本工作证明了 $m\ge4$ 时达到阈值即已足够。$m=n=3$ 是例外，[独立验证文件](lean/OddException.lean)采用了 [Zhao 和 Wei 命题 3.3](https://arxiv.org/abs/2211.02338) 的 13 点构造。

首版公开完整 Lean 源码。请按[英文首页](README.md)中的命令复验。脚本在空目录内按依赖编译 181 个文件，检查公理清单，再从空内核环境重放入口声明和依赖。只检查源码摘要可运行 `python scripts/verify.py --integrity`。

引用时请写明作者邢杰铭、论文题名、仓库地址以及所用版本或提交号。[研究说明](docs/result.md)列出证明结构和前人工作，[AI 参与说明](docs/ai-use.md)记录研究过程。
