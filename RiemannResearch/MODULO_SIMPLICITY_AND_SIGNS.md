# Simplicity and signed Vandermonde observations

## A finite test that needs no zero ordinates

Put $s(t)=1/2+it$, $g_2(j)=(j\bmod 2)/2$, and
$$
F(t)=\int_1^\infty g_2(\lfloor x\rfloor)x^{-s(t)-1}\,dx,\qquad
P_H(t)=\frac1{s(t)}\sum_{j=1}^H g_2(j)\left(j^{-s(t)}-(j+1)^{-s(t)}\right).
$$
The finite sum uses positive integers, real logarithms and elementary functions.
The exact remainder is the integral over $(H+1,\infty)$. The Lean bound is
$\big||P_H(t)|-|F(t)|\big|\le 2/\sqrt{H+1}$ uniformly in $t$.

For $R\in\mathbb N$, choose one integer $n\ge32$ and put $d=n^{-2}$.
For every integer $k$ with $|kd|\le R+1$, test
$$
|P_{n^8}(kd)|+|P_{n^8}((k+1)d)|>n^{-3}.
$$

**Theorem.** A passing grid excludes all multiple critical zeros in $[-R,R]$.
If every critical zero is simple, every fixed $R$ passes for all large $n$.
Consequently, assuming RH, simplicity of all nontrivial zeros is equivalent
to existence of one passing finite grid for each $R$.
The bounds are conservative. At $n=32$ the nominal cutoff is already $2^{40}$.
This is an exact criterion. No residue trials were performed.

To see the separation, at a multiple zero $c$ consider the analytic function
$F$ in the complex $s$ variable on the disk of radius $1/3$ about $s(c)$.
Its modulus is at most $3$ by $|g_2|\le1/2$ and $\Re s\ge1/6$.
Two vanishing orders and Schwarz's lemma therefore give
$|F(t)|\le27|t-c|^2$ for $|t-c|<1/3$.
The two adjacent grid points enclosing $c$ have squared distances summing
to at most $d^2$. Even after both tails the pair costs at most
$31n^{-4}<n^{-3}$. Conversely, at order at most one the local
factorization gives $|F(t)|\ge a_c|t-c|$ near $c$, with $a_c>0$.
Compactness makes the adjacent-pair lower bound effective for all
sufficiently fine meshes on a fixed compact interval, without an
explicit starting resolution.

## Why the exponent is intrinsic

The exact identity $F(t)=(1/2-2^{-s(t)})\zeta(s(t))/s(t)$ gives the
local form $|F(t)|=|t-c|^m V_c(t)$ with $V_c$ continuous at $c$ and
$V_c(c)>0$. The first factor in parentheses cannot vanish on the line.
Consequently for the angular, unnormalized single-column energy
$$
E_c(h)=\int_0^h |F(c+u)|^2\,du
\asymp_c h^{2m+1}.
$$
At a known zero simplicity is equivalent to $E_c(h)>h^4$ for arbitrarily
small positive $h$. This gives the cubic and quintic orders directly.
The universal coefficients of a limiting sine projection are not
coefficients of this single column. No LCM mesh or Palm-limit assumption enters.

## Two Vandermonde representations

Write $A_j=t+a_j/\ell_T$, $B_j=t+b_j/\ell_T$,
$\ell_T=\log T/(2\pi)$ and $E=\bigcup_j (a_j,b_j]$ with disjoint
components. Assume the left endpoints are pairwise distinct, and likewise the
right endpoints. Both descriptions below preserve the actual signs.

**1. A product over zero occurrences.** In any finite outer block
$(L,U]$ covering the intervals, retain the cross factors
$$
C(A,B)=\prod_j\prod_{L<\gamma\le U}
        [(\gamma-A_j)(\gamma-B_j)]^{m_\gamma}.
$$
Here $\gamma$ ranges over distinct heights and $m_\gamma$ totals all
multiplicities over that height. The proof takes the same product over
individual zeros, each raised to its analytic order. For good endpoints
with $1\le A_j<B_j$,
$$
\operatorname{sgn} C(A,B)=\prod_j\sigma(A_j,B_j).
$$
This is the part of the concatenated Vandermonde involving both lists.
When heights repeat, the internal Vandermonde vanishes, but this cross
product remains well-defined. With distinct heights, multiplicity one and
the two blocks separately sorted, it is the orientation of the concatenated
Vandermonde. Sorting the combined list would destroy the sign.
This distinction extends [ParetoVandermonde](RH/ParetoVandermonde.lean).

**2. An endpoint formula using only modulo features.**
For a list $u=(u_1,\ldots,u_m)$ let $q(u)=2^{-1/2-iu}$,
$\Delta(q)=\prod_{i<j}(q_j-q_i)$, and
$M(u)_{ij}=\widehat g_{2^j}(u_i)$ for $j=1,\ldots,m$.
Define
$$
D(u)=\frac{\det M(u)\prod_i e^{i\vartheta(u_i)}s(u_i)}
{\Delta(q(u))\prod_i(1/2-q(u_i))}.
$$
The dyadic power-difference identity gives $D(u)=\prod_i Z(u_i)$
when the phases are distinct. The identity after cross multiplication
holds even for repeated phases. For fixed distinct offsets there are no
phase collisions within each list once $T$ is sufficiently large, uniformly
in $t$. Then $D(A)D(B)/|D(A)D(B)|$ is exactly the desired sign product
with the convention $0/0=0$.

Thus the proposed GUE condition is
$$
\frac1T\int_T^{2T}\operatorname{sgn}(D(A)D(B))\,dt
\longrightarrow\det(I-2S_E).
$$
The averages on the left agree with the original ones for all large $T$.
The Fredholm limit on the right remains open. Squaring the dyadic
determinant gives the density of an auxiliary ensemble and removes the
orientation needed here. Parity sees multiplicity modulo two, so a triple
and a simple zero give the same sign change. The local energy distinguishes
them by orders seven and three.

## Remaining obligation

For each $R$, produce one passing grid independently of simplicity.
The compactness argument proves eventual success **under** simplicity and
cannot be reused to provide this missing premise. A failed grid at a
particular resolution is inconclusive.
