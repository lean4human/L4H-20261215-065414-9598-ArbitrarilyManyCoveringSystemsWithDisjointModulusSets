# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős’s unboundedness question for covering systems with pairwise disjoint modulus sets

## Original statement

    For an integer cutoff $x$, let $j_x$ be the maximum size of a family of covering systems in which every modulus is less than $x$ and all moduli used by the family are distinct. Does $j_x\to\infty$ as $x\to\infty$? Equivalently, for every $J\in\mathbb{N}$, is there a cutoff $x\in\mathbb{N}$ and a family of $J$ such systems?

## Source or original work

    Paul Erdős, A survey of problems in combinatorial number theory, Annals of Discrete Mathematics 6 (1980), 89–115. Section 2, printed p. 95, the divergence question in the paragraph beginning “Some more extremal problems”.

## Definitions and assumptions

    For each $i\in\{1,\ldots,J\}$ the $i$th system consists of finitely many congruences $z\equiv a^{(i)}_r\pmod{n^{(i)}_r}$, with $k_i\ge 1$, $a^{(i)}_r\in\mathbb{Z}$ and $1<n^{(i)}_1<\cdots<n^{(i)}_{k_i}<x$. Every $z\in\mathbb{Z}$ satisfies at least one congruence in each system. For any $i\ne i'$, the modulus $n^{(i)}_r$ of any congruence of system $i$ differs from the modulus $n^{(i')}_s$ of any congruence of system $i'$.

## Source attribution

Authors: Paul Erdős

Location: Section 2, printed p. 95 (PDF p. 7), paragraph beginning “Some more extremal problems”, sentence on divergence. Section 2 begins on printed p. 94 with display (1).

Bob Hough proved a universal upper bound on the least modulus of a distinct covering system in Theorem 1 of his 2015 paper. In Erdős’s family every member has a different least modulus, so Hough’s bound refutes the divergence of the maximum family size.

Previous manuscript commit: `84389868178823bfe59fc2f458f24bd126e50a65`

## 中文题名

Erdős 关于模数集两两不交的覆盖系最大族大小的无界性问题

## 中文题面

给定整数上限 $x$，记 $j_x$ 为一个覆盖系族可包含的最大系统数，其中所有模数都小于 $x$，且整个族中出现的模数两两互异。问 $x\to\infty$ 时是否有 $j_x\to\infty$？等价地，对每个 $J\in\mathbb{N}$，是否存在上限 $x\in\mathbb{N}$ 和一个由 $J$ 个这样的覆盖系组成的族？

## 中文假设

对每个 $i\in\{1,\ldots,J\}$，第 $i$ 个系统由有限多个同余式 $z\equiv a^{(i)}_r\pmod{n^{(i)}_r}$ 组成，其中 $k_i\ge 1$、$a^{(i)}_r\in\mathbb{Z}$，且 $1<n^{(i)}_1<\cdots<n^{(i)}_{k_i}<x$。对每个 $z\in\mathbb{Z}$，它在每一个系统中都至少满足一个同余式。若 $i\ne i'$，第 $i$ 个系统的任一模数 $n^{(i)}_r$ 都与第 $i'$ 个系统的任一模数 $n^{(i')}_s$ 不同。

## 中文来源说明

Paul Erdős，《组合数论问题综述》，Annals of Discrete Mathematics 6（1980），89–115 页。第 2 节印刷第 95 页，以“Some more extremal problems”开头的一段中关于趋于无穷的子问。

## Mathematical value

The statement makes explicit that a modulus cannot be reused by another system in the family. Formalizing this restriction connects the question to the Erdős minimum modulus problem and makes Hough’s disproof applicable.

## 中文价值说明

这一定式明确同一个模数只能由族中的一个覆盖系使用。形式化这一条件，可把原刊子问与 Erdős 最小模数问题联系起来，并将 Hough 的书面结论用于严格否证。
