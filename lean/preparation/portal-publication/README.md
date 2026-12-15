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
