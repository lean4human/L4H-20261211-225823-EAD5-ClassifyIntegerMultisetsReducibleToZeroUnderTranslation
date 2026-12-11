# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Which Integer Multisets Reduce to Zero Under Every Translation?

## Original statement

    Find necessary and sufficient conditions on a nonempty multiset of integers $A=\{a_1,\ldots,a_k\}$ so that
    $$
    r(\{n+a_1,\ldots,n+a_k\})=0\qquad\text{for every }n\in\mathbb Z.
    $$
    
    Prove the following finite arithmetic criterion. For every such $A$, this equality holds for every integer shift if and only if $k$ is even and $B\in E_H(0)$, where $B$, $H$ and $E_H(0)$ are defined in the assumptions.

## Source or original work

    Dean Hickerson and Michael Kleber, Reducing a Set by Subtracting Squares, Journal of Integer Sequences, volume 2, 1999, Article 99.1.4. Open Problem Zero in Section Four, Translation invariant reductions. Section Zero, Introduction, defines the move and the minimum.

## Definitions and assumptions

    A move removes two occurrences of values $a,b\in\mathbb Z$ and inserts one occurrence of $\lvert a^2-b^2\rvert$. Equal values may be chosen when both occurrences are present. For a nonempty multiset $S$, let $r(S)$ be the least integer $q$ for which a finite sequence of moves takes $S$ to $\{q\}$. The sequence may be empty, so a singleton keeps its signed value. Cardinalities and translations count all occurrences.
    
    Put $k=|A|$, $B=\{a-\min A:a\in A\}$ with multiplicity, $D=\max A-\min A$, and $H=\lfloor k/2\rfloor$. Set
    $$
    T=1+\bigl(2(D+1)\bigr)^{2^{\max(H-1,0)}},\qquad U_j=(T+D)^{2^j}\quad(j\ge 0).
    $$
    
    At level $j$, each entry $E_j(q)$ contains only submultisets of $B$. Entries outside $0\le q\le U_j$ are empty. At level zero, place $\{b\}$ in $E_0(T+b)$ for every $b\in B$, with no other entries.
    
    For $0\le q\le U_{j+1}$, retain the members of $E_j(q)$ in $E_{j+1}(q)$. Add the following multiset sums whenever their multiplicities are bounded by those of $B$.
    
    - For $q=0$, add $M_1\uplus M_2$ for $M_1,M_2\in E_j(u)$ and any integer $u$ with $0\le u\le U_j$.
    - For $q>0$, take all integer pairs $1\le d\le e\le q$ with $de=q$ and $d\equiv e\pmod 2$. Add $M_1\uplus M_2$ when $M_1\in E_j((e+d)/2)$ and $M_2\in E_j((e-d)/2)$.
    
    Both summands contribute their multiplicities when they coincide.
