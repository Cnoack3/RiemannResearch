# Signed mixed words and high shifted pair tests

Assume RH. All sums retain the analytic multiplicities. Write
$L=\log T$, $D=TL/(2\pi)$, $S(u)=\sum_{0<\gamma\le T}e^{iu\gamma}$
and $v_{ij}=L(\gamma_i-\gamma_j)$. The [shifted pair test](FZShiftedPower.md)
is

$$
Q_T(r,c)=D^{-1}\sum_{i,j}\cos(cv_{ij})\operatorname{sinc}^2(rv_{ij}/2),
\qquad \operatorname{sinc}(y)=\sin(y)/y,\quad\operatorname{sinc}(0)=1 .
$$

The results below give an equivalent estimate involving only products
of **different mixed words**, and an improved estimate under RH alone near $c=1$.
The upper bound $1+o(1)$ for every fixed $0<r<1,\ c\ge1$ is **open**.

## An explicit finite statistic

Take $m=\lceil\log_2\lceil TL\rceil\rceil$, $M=2^m$ at large $T$.
Thus $TL\le M<2TL$. For $u\ge0$ factor the numerator and denominator of

$$
q_m(u)=\frac{2\lfloor M^4 e^u\rfloor+1}{2M^4}.
$$

The [word](../Analysis/FZMixedWord.lean) has positive exponents from the
numerator and negative exponents from the denominator. They are coprime
and both integers exceed one, so its Haar and prime-power coefficients
vanish. By [the exact mixed-ratio identity](../Analysis/CoprimeRatioPrimeWord.lean),
its signed FMZ remainder $R_T(u)$ satisfies $T R_T(u)=S(\log q_m(u))$.
The notation $R_T(u)$ always refers to the **rounded** word.

For $0\le i,j<M$ set $u_{ij}=cL+(i-j)rL/M$. Use the positive lags

$$
B_k=\frac{T^2}{DM^2}\sum_{i,j}
\Re\left(R_T(u_{ij}+k/(2T))\overline{R_T(u_{ij})}\right),
\qquad 1\le k\le m .
$$

Each pair uses two frequencies at least $1/(4T)$ apart at large $T$.
The repeated nodes in this display have triangular multiplicities.
There are $2M-1$ base nodes. The [signed test](../Analysis/FZMixedSampling.lean) is

$$
W_T(r,c)=\sum_{k=1}^m(-1)^{k+1}\binom{m}{k}B_k .
$$

Lean implements the coefficients by the recursion $P_0(B)=0$,
$P_{j+1}(B)=B_1+P_j(B_\bullet-B_{\bullet+1})$.
No square $|R_T(u)|^2$ is needed as input. In particular, for fixed
$r,c$ the word numerators are polynomial in $T$ up to log factors.
The [fixed-word RH estimate](../Analysis/PrimeWordFiniteHeightFMZ.lean)
grows with arithmetic height. Applying it separately to these words
loses too much and destroys the alternating cancellations.

## Moving offsets and coefficient mass

This paper calculation for the two-word test uses the
same multiplicity convention as the
[dyadic pair calculation](../Analysis/ActualDyadicMixedPair.lean).
The present statistic includes the whole equal-ordinate atom.

Group nodes by $\ell=i-j$, with $a_\ell=(M-|\ell|)/M^2$, $|\ell|<M$.
Write $\lambda_{\ell,k}=\log q_m(cL+\ell rL/M+k/(2T))$.
At a reference height $R$ the signed measure on the two offsets is

$$
\mu_{T,R}=\frac{T^2}{D}\sum_{|\ell|<M}\sum_{k=1}^m
a_\ell (-1)^{k+1}\binom mk
\delta_{(T(\lambda_{\ell,k}-\log R),\,T(\lambda_{\ell,0}-\log R))}.
$$

The index $\ell$ includes zero and both signs.
For fixed $r>0$ distinct base frequencies are separated before rounding
by at least $r/(2T)$. Within a row the lag spacing is $1/(2T)$.
Rounding changes each coordinate by at most $M^{-4}$ in log frequency,
so these ordered pairs are distinct for large $T$. Thus

$$
\mu_{T,R}(\mathbb R^2)=T^2/D,\qquad
\|\mu_{T,R}\|_{\rm TV}=(M-1)T^2/D\asymp T^2 .
$$

For $0<r<1\le c$ both frequencies exceed $(c-r)L-M^{-4}$.
For every fixed prime power $R$ the entire sum eventually lies outside
every fixed neighborhood of $\log R$. At the moving center $R=T^c$,
the atom $\ell=0,k=3$ tends in location to $(3/2,0)$ with weight
$T^2\binom m3/(DM)\asymp L$. A small fixed box of radius $r/8$ around
that point contains no other atom for large $T$. Even the local signed
measures there cannot have a finite vague limit. The cancellation must
be tested against the actual products. This calculation concerns the
chosen representation and gives no counterexample to the desired bound.

## The signed error

Let $H_k$ use the unrounded $S(u)$ in place of $T R_T(u)$.
Put $z_{ab}=rL(\gamma_a-\gamma_b)/(2M)$ and
$G_M(z)=M^{-2}|\sum_{j=0}^{M-1}e^{2ijz}|^2$.
The [exact grid calculation](../Analysis/FZMixedGrid.lean) gives

$$
H_k=\frac1D\sum_{a,b}G_M(z_{ab})
  \cos\left(cv_{ab}+k\gamma_a/(2T)\right).
$$

The full error is $(Q_T-H_0)+(H_0-P_m(H))+(P_m(H)-P_m(B))$.

1. The [grid defect](../Analysis/FZMixedQuadrature.lean) in $H_0-Q_T$
   is the signed cosine times $G_M(z)-\operatorname{sinc}^2(Mz)$,
   summed over pairs and divided by $D$. Since $|z|\le1$, it costs at
   most $K/M^2$ where $K=N(T)^2/D$.
2. The [difference identity](../Analysis/FZMixedDifference.lean)
   makes the middle term the same grid sum with the cosine replaced by
   the real part of
   $e^{icv_{ab}}(1-e^{i\gamma_a/(2T)})^m$. Its
   [absolute bound](../Analysis/FZMixedControl.lean) is
   $2^{-m}(Q_T(r,0)+K/M^2)$. Nonnegativity of $G_M$ is essential here.
3. The log rounding error is at most $M^{-4}$, so each lag costs at
   most $2KT/M^4$. The alternating coefficients have absolute sum
   $2^m-1$. The entire third term therefore costs at most
   $(2^m-1)2KT/M^4$.

Since $K\le4M$ eventually and $Q_T(r,0)\to U=1/r+r/3$ under RH,
[the uniform estimate](../Analysis/FZMixedLimit.lean) is, for each
fixed $0<r\le1$ and all sufficiently large $T$,

$$
\sup_{c\ge r}|Q_T(r,c)-W_T(r,c)|\le\frac{U+14}{M}.
$$

The [criterion](../Analysis/FZMixedCriterion.lean) proves the actual
limit $W_T(r,c)\to c$ on $r\le c\le1-r$, including both ends.

## Where the target one comes from

This paper calculation explains the sign required in the open
estimate. Expand both word sums into zero **labels**. At a base node
$u$ write $\lambda(u)=\log q_m(u)$ and

$$
b_{ab}(k,u)=\cos(\gamma_a\lambda(u+k/(2T))-\gamma_b\lambda(u)).
$$

For $a=b$ each term differs from $\cos(k\gamma_a/(2T))$ by at most
$2T/M^4$. Applying the difference and perturbation bounds above gives

$$
|P_m(b_{aa}(\cdot,u))-1|\le M^{-1}+(M-1)2T/M^4.
$$

After the grid average the equal-label contribution to $W_T$ is
$N(T)/D+O(N(T)/(DM))=1+o(1)$. Thus the remaining task can be written
as the signed upper estimate

$$
\frac1{DM^2}\sum_{i,j<M}\sum_{a\ne b}P_m(b_{ab}(\cdot,u_{ij}))
\le o(1).
$$

Labels at a repeated ordinate stay in this sum if they are different.
Discarding those terms would change the problem. The formal equivalences use
the full signed statistic directly.

## Combining the reflected frequencies

For $1\le c$, let $d=2(1-r)-c$ and suppose $d\ge r>0$.
Take $d_i=d-2ri$ for $0\le i<n=\lfloor(d+r)/(2r)\rfloor$.
The [exact nonnegative loss](../Analysis/FZMixedReflection.lean)
is the pair mean of

$$
2\operatorname{sinc}^2(rv/2)
\left(\sin(cv/2)+t\sum_{i<n} d_i\sin(d_i v/2)\right)^2 .
$$

The inner product at frequencies $a,b$ is
$Q_T(r,|a-b|/2)-Q_T(r,(a+b)/2)$. Except for the high diagonal,
the center limit and the low ramp determine every entry. The
high-to-low entries tend to $-d_i$. The [low matrix](../Analysis/FZMixedGain.lean)
tends to $U I-(\min(d_i,d_j))_{ij}$. In particular the mixed terms
between different reflections contribute with a favorable sign.

Put $S_2=\sum_i d_i^2$. Since $\min(d_i,d_j)\ge w d_i d_j$ whenever
$0\le w\le 1/d$, we get

$$
Q_T(r,c)\le U-2tS_2+t^2(U-w S_2)S_2+o(1)
$$

for every fixed $t$. With $w=1/d$ we have $S_2/d\le n\le 1/r<U$.
Taking $t=1/(U-S_2/d)$ and applying the signed transfer yields
[the joint estimate](../Analysis/FZMixedSaving.lean)

$$
\max\{W_T(r,c),Q_T(r,c)\}\le U-\frac{S_2}{U-S_2/d}+o(1).
$$

The first node already gives $S_2\ge d^2$. This recovers the
[one-reflection bound](FZShiftedPower.md) and strictly improves it
whenever there is a second node. For $r=1/5$ and $c=1$ the nodes are
$3/5,1/5$, so $S_2=2/5$. The saving is $1/11$ and the bound is
$821/165$ in place of $5011/1005$.

There is also a formula without a finite sum. Telescoping cubes gives
$S_2\ge s=(d^3-r^3)/(6r)$. Using $w=1$ and $t=1/(U-s)$ yields

$$
\max\{W_T(r,c),Q_T(r,c)\}
\le U-\frac{d^3-r^3}{6+2r^2-(d^3-r^3)}+o(1).
$$

At $c=1$, the saving tends to $1/5$ as $r\downarrow0$, after the
large-height estimate at each fixed radius. The previous one-reflection
saving tends to zero. At a prescribed radius the joint estimate
retains the larger saving.

## Conditional research reduction

**Open.** `MixedWordUpper` requires $W_T(r,c)\le1+o(1)$ at each
fixed $0<r<1$ and $c\ge1$. Under RH it is equivalent to
`ShiftedPairUpper` and `HighZeroPowerUpper`. The signed transfer
proves that any excess above one persists in the actual mixed words
up to a vanishing error. It does not exclude that excess. The argument
uses neither simplicity, PCC nor GUE.
