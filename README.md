# Deciding reducibility of quantifier patterns with realizability

Zirun Nie · Qiuzhen College, Tsinghua University · 14 December 2026 · Version 1.0

[Paper (PDF)](paper.pdf) · [Paper page](https://ghoulrabbit.github.io/quantifier-pattern-decision/) · [TeX source](paper.tex)

## Decision and counting problems for realizable many-one reductions

Is there an algorithm to decide many-one reducibility of two quantifier patterns with realizability? How many classes are there at each level?

The manuscript gives a polynomial-time algorithm for arbitrary strings of ordinary and infinitary number quantifiers. A fixed finite power of the target and continuous witness translations give the same positive order as one copy and computable translations. A third value in the comparison describes uniform reductions of all finite powers of the source.

The positive counts at level four are thirteen for Σ⁰₄ and six for Π⁰₄. There are seventeen di-degrees on either side. At all levels the di-counts satisfy D(n) = 2 D(n−1) + D(n−2), starting with one and three. The normal forms decide di-equivalence. The common-map order is computed through level four.

For nested infinite lists with closed tests, exactly k independent problems of depth k fit in a single problem of depth 2k−1. One further level accommodates any finite number. The proof separates row indices by their possible source supports, then mixes answers that need not be produced together by the encoder.

Run python -I verify.py IFE II to compare two words. E, A, F and I mean existential, universal, cofinitely many and infinitely many. The output also gives the positive representatives and the reverse comparison.

## 量词模式的实现性多一归约与等价类计数

天元会议第 3.1、3.2 题问，能否判定任意两串量词的实现性多一归约关系？各层有多少个等价类？

文稿给出任意有限层的多项式时间判定算法、两种等价关系的标准形和各层计数递推式。第四层正面归约的两侧各有十三类和六类，正反两面要求同一个实例变换时各有十七类。以闭条件结尾时，五层嵌套名单能携带恰好三份相互独立的三层名单问题，第六层足以携带任意有限多份。

## Relation to earlier work

Kihara classified levels two and three. His publication list records a fourth-level project with Glowacki and Takayanagi as in preparation. The present arguments were developed independently. No priority relative to the unavailable manuscript is asserted.

[Tianyuan, Problems 3.1 and 3.2](https://arxiv.org/pdf/2608.26628v2#page=7) · [Kihara, Questions 1 and 2](https://arxiv.org/pdf/2410.15795v1#page=42) · [Many-one reducibility with realizability](https://arxiv.org/abs/2403.16027v2) · [Kihara’s publication list](https://www.math.mi.i.nagoya-u.ac.jp/~kihara/paper.html)

## Verification and scope

Two implementations compare all 278,784 ordered pairs of reduced words through level seven. The tests check composition, the counts through level nine, 87,381 raw words, 3,249 common-map comparisons through level four, 191 list schedules and 446,631 finite encodings of cutoffs. These are finite checks. The proofs concerning arbitrary inputs use the mathematical arguments in the paper.

Run `python verify.py` with Python 3.10 or later with its standard library. [Verification code](verify.py) · [Recorded output](verification.txt). To build the paper, run XeLaTeX twice on `paper.tex` with Times New Roman and TeX Gyre Termes Math installed.

I set the goal of pursuing open problems in mathematical logic. Astra, an AI assistant from OpenAI, selected the specific problem, developed the proofs, checked the literature, wrote the manuscript and implemented and ran the finite verification.

PDF SHA-256 `2543c8709e90087503d25a3e5b4bf63790d1b5c33dca93357b8a4371ec217569`.

## Citation

Zirun Nie. Deciding reducibility of quantifier patterns with realizability. Preprint, version 1.0, 14 December 2026. https://ghoulrabbit.github.io/quantifier-pattern-decision/
