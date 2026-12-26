# The sharp Ramsey goodness threshold for pairs of fans

**Jieming Xing (邢杰铭)**  
School of Computer Engineering and Science, Shanghai University

## Revised preprint · 26 December 2026

[English PDF](revised/fan-ramsey-en.pdf) · [中文 PDF](revised/fan-ramsey-zh.pdf) · [English LaTeX](revised/fan-ramsey-en.tex) · [中文 LaTeX](revised/fan-ramsey-zh.tex) · [Reading guide and checksums](revised/README.md)

The two editions give the complete threshold proof and the two-step partition criterion in one article. For this edition, use the [build instructions in `revised/`](revised/README.md#reproduce-the-paper-and-proofs).

## Earlier proof notes

[Shorter proof and companion note, 26 December 2026](short/README.md) · [中文短证](short/fan-ramsey-short-zh.pdf) · [两步判据](short/two-step-zh.pdf) · [New Lean project](../short-proof/README.md)

## Original preprint · v1.1.0

[English preprint](fan-ramsey-en.pdf) · [中文预印本](fan-ramsey-zh.pdf) · [English source](fan-ramsey-en.tex) · [中文源文件](fan-ramsey-zh.tex)

The English and Chinese editions have the same numbering for theorems, lemmas, propositions and equations. For the general case, see Lemma 2.4 and Proposition 3.8. To read the proof on 25 vertices, use Lemma 2.1, Section 4 through Lemma 4.5, and then Sections 4.4 and 4.5. The last step is Proposition 4.13.

### Building the original preprint

Each edition is a single self-contained LaTeX source with an inline bibliography. Use XeLaTeX with the Elsevier `elsarticle` class, Latin Modern Math, and for Chinese, `ctex` with Fandol fonts. From this directory run the following commands with a full TeX Live installation.

```sh
latexmk -xelatex fan-ramsey-en.tex
latexmk -xelatex fan-ramsey-zh.tex
```

The distributed PDFs were built with Tectonic 0.17.0. The equivalent commands are `tectonic fan-ramsey-en.tex` and `tectonic fan-ramsey-zh.tex`. [SHA256SUMS](SHA256SUMS) identifies the exact four published files. A new build may embed a different timestamp.

### Reading the original proofs

The mathematical argument in the manuscript is complete without running software. The separate [Lean proof release](https://github.com/JusticerR/fan-ramsey-threshold/releases/tag/v1.0.0) treats twelve small pairs after a general reduction. The paper combines eleven of these pairs with larger parameter ranges.

两份预印本的定理、引理、命题和公式编号一致。读者可按正文逐步核验，无需运行软件。若只关心 25 点情形，可先看引理 2.1 和第 4 节开头至引理 4.5，再看第 4.4 和 4.5 节。最后一步为命题 4.13。
