# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sharp tail origins for A281428 modulo 27 and 385

## Original statement

    Let $D_b$ be the derivation of $\mathbb Z[s,c]$ with $D_bs=c^b$, $D_bc=sc^{b-1}$, and $E(f)=f(0,1)$. Put $A_b(n,e)=E(D_b^{2n}c^e)$; this equals $(2n)![x^{2n}]C_b(x)^e$ for the flow $S'=C^b$, $C'=SC^{b-1}$, $S(0)=0$, $C(0)=1$. Let $u(n)=A_5(n,1)$ (OEIS A281428). Then: (i) $u(n+18)\equiv u(n)\pmod{27}$ for all $n\ge2$, but not for all $n\ge1$ (so origin 2 is exact); (ii) for no $0<P<18$ is there an $N$ with $u(n+P)\equiv u(n)\pmod{27}$ for all $n\ge N$, so 18 is the least eventual period; (iii) $385\mid u(n)$ for all $n\ge6$, and $u(5)\equiv105\pmod{385}$; (iv) for $(m,t)=(5,3),(7,4),(11,6)$: $m\mid u(n)$ for all $n\ge t$ and $m\nmid u(t-1)$, i.e. the zero tails modulo $5,7,11$ start exactly at $3,4,6$.

## Source or original work

    The cited manuscript, version 2.

## Definitions and assumptions

    None beyond the definition of $u$.
