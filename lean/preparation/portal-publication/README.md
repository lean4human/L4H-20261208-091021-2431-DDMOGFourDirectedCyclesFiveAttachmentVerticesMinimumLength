# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum common length of four directed cycles with five attachment vertices

## Original statement

    In Question 1.10 take $p=4$ and $s=5$. A length $L\ge 3$ is feasible if four vertex-disjoint directed cycles of common length $L$ form an ornament with exactly five attachment vertices on some finite difference distance magic oriented base. Prove that the least feasible length is $5$: exhibit feasibility at $L=5$ and show that every feasible $L$ satisfies $L\ge 5$.

## Source or original work

    Roza Aceska, McKailyn Lort, Allison Ripperger and Zach Wilcher (2026), Questions of minimality for DDMOGs and cycle ornaments, arXiv:2611.10196v1. Section 1.2, Question 1.10 at p = 4 and s = 5.

## Definitions and assumptions

    Use the unshifted weighted sum in Definitions 1.4 and 1.5. A finite simple oriented base has order $n$ and a bijective difference distance magic labeling by $1,\ldots,n$. The cycles are disjoint from the base and are labeled bijectively by $n+1,\ldots,n+4L$. The weight of a vertex is the incoming neighbor label sum minus the outgoing neighbor label sum, so the internal weight on a directed cycle is the predecessor label minus the successor label. For an internal weight $+a$ with $a>0$, add an arc from the cycle vertex to the base vertex labeled $a$. For $-a$ add the reverse arc. The union retains both internal arc sets and the two labelings. The joined graph must be oriented with a difference distance magic labeling, and exactly five distinct base vertices must meet cross arcs. Equivalently, exactly five distinct positive magnitudes $a\le n$ occur, and for each $a$ the sums of the actual cycle labels in the classes of weights $+a$ and $-a$ agree. The base order may vary, and edgeless bases are allowed.
