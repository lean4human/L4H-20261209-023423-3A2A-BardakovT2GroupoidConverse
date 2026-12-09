# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Do all elementary 2-solutions come from second tetrahedral 4-groupoids?

## Original statement

    Let \(X\) be a set and write \([x,y,z]\) for a ternary operation on \(X\) such that \(R(x,y,z)=(x,[x,y,z],z)\) is an elementary 2-solution of the set-theoretic tetrahedron equation. Must there exist four binary operations \(\ast,\circ,/,\cdot\) on \(X\) that make \(X\) a second tetrahedral 4-groupoid (\(T_2\)-groupoid) and recover this solution via
    \[
    [x,y,z]=x\cdot(y\circ z)\qquad(x,y,z\in X)?
    \]

## Source or original work

    Bardakov et al., Set-Theoretical Solutions of Simplex Equations (2022). arXiv:2206.08906v1, §9.3, p. 40, unnumbered question immediately after Proposition 9.10. The elementary 2-solution identity is in Corollary 9.3, Eq. (9.1.1), p. 38.

## Definitions and assumptions

    The tetrahedron equation for this map is equivalent, by Corollary 9.3, to the identity
    \[
    [[x,y,z],[x,a,b],c]=[x,[y,a,c],[z,b,c]]
    \]
    for all six variables in \(X\). The four binary operations are total and the following five axioms hold for all their variables in \(X\).
    \[
    \begin{aligned}
    x\cdot(y\ast z)&=(x\cdot y)\ast(x\cdot z),\\
    (x\circ y)/z&=(x/z)\circ(y/z),\\
    (x\ast y)\circ(z\ast w)&=(x\circ z)\ast(y\circ w),\\
    (x\cdot y)/z&=x\cdot(y/z),\\
    (x\ast y)/z&=x\cdot(y\circ z).
    \end{aligned}
    \]
