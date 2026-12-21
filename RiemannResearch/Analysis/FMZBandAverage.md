# Averaging disjoint bands in the shift-two detector

This note continues Christian Noack's *FMZ Shift Two*, final section, and
[Multi-prime limits, §§8–10](https://fmz-haar-primes.dreamymeter1.chatgpt.site/#multiprime/8).
The standing assumptions are RH, GRH, ERH and simplicity. The reconstruction
uses the RH paper estimates. The counting step below also works with
multiplicities. No pair correlation or GUE hypothesis enters.

## What the average determines

Use $L=\log((2X+3)^2)$, $U=L/\log L$, $r=100\lceil\sqrt U\log L\rceil$,
$w=8r/U$. Take all $M$ centers $a_j=(2+3j)w\le(\log L)^{-3}$,
starting at $j=0$. Write $Q_j=Q_X(a_j)$ for the real signed response in
the annular construction, and $m=M^{-1}\sum_j Q_j$. For clarity, if
$p=(i,k)$ has $|\gamma_i-\gamma_k|\in[a_j-w,a_j+w]$, its contribution is

$$
A_p=\frac2X\int_X^{2X}
\frac{m_0(\gamma_i/v)m_0(\gamma_k/(v+2))}{\sqrt{v(v+2)}}
\Re\left(e^{i(\gamma_i\log v-\gamma_k\log(v+2))}
\widehat K_{a_j}(\gamma_k-\gamma_i)\right)\,dv.
$$

Here $m_0$ denotes the smooth multiplier called $m$ in the shift-two note.
The angular transform uses the negative sign. Keep both orders and the
imaginary part of the transform. Each row has one band tag $j(p)$.
Restrict heights to $\pi(2X+2)$ by support. Thus $Q_j=\sum_{j(p)=j}A_p$.

Use the following **paper inputs** from the modulated kernel construction.

* $|Q_j-t_X|\le\varepsilon_X\to0$ uniformly, where
  $t_X=(2X)^{-1}\sum_{X<n\le2X}\Lambda(n)\Lambda(n+2)\ge0$.
* $\sup_j\|K_{a_j}\|_1\le e^{2r}$ eventually. For fixed precision the
  polynomial factor costs $e^{o(r)}$, the larger Chebyshev kernel costs
  $6^r e^{o(r)}$, and the modulation has modulus at most one. Increase the
  precision cutoffs to keep the bound uniform.

Then $|m-t_X|\le\varepsilon_X$ and $|m-Q_0|\le2\varepsilon_X$.
In particular $\liminf Q_0\ge0$. No strictly positive lower bound has
been used. Uniform agreement allows zero as a common value.

## Removing products from the same band

The following identity is exact for $M\ge2$.

$$
C_X=\frac{\sum_{j\ne k}Q_j Q_k}{M(M-1)}
=m^2-\frac{\sum_{j,k}(Q_j-Q_k)^2}{2M^2(M-1)}.
$$

The correction is in $[0,2\varepsilon_X^2/(M-1)]$. The factor $1/(M-1)$
applies only to the spread between responses. The shared reconstruction
error can survive unchanged in the average.

## Removing nearby pairs of rows

For $p=(i,k)$ use anchor $y_p=\gamma_i$. Let $E_X(H)$ be the sum of
$A_p A_q/[M(M-1)]$ over $j(p)\ne j(q)$ and $|y_p-y_q|>H$.
For $1\le H\le X$, the standard unit-interval zero count from
Riemann–von Mangoldt is $O(L)$ up to the height cutoff. All admitted gaps
are below one eventually. Each anchor has $O(L)$ partners across the
**entire union**. Hence the number of rows is $O(XL^2)$ and for a given
row at most $O((1+H)L^2)$ rows have anchor distance at most $H$.
The integral gives $|A_p|\le2 e^{2r}/X$ since $|m_0|\le1$. Consequently

$$
|E_X(H)-m^2|\le
\frac{2\varepsilon_X^2}{M-1}
+O\left(\frac{(1+H)L^4 e^{4r}}{M(M-1)X}\right).
$$

In particular take $H=X e^{-5r}=X^{1-o(1)}$. The last term is
$O(L^4 e^{-r}/[M(M-1)])=o(1)$. Across the two pairs every distance
exceeds $H-2$. Within each pair the gap is positive. The retained products
therefore involve four distinct heights. The same counting argument for
$m^2$ with all band tags uses denominator $M^2$.

Since $m\ge-\varepsilon_X$, the signed sum now satisfies

$$
\liminf E_X(H)\ge0,\qquad
\limsup Q_X(2w)>0\ \Longleftrightarrow\ \limsup E_X(H)>0.
$$

This is a reduction. The positive square terms lie among the deleted
products and have vanishing total weight. A positive constant must come
from the signed correlation of the remaining pairs.

## Scope of Lean

[FMZAnnularShift](FMZAnnularShift.lean) checks the finite support algebra,
background correction and conditional transfer.
[FMZBandAverage](FMZBandAverage.lean) checks the mean and tagging rules,
the exact square split, degree bound and the conditional strict equivalence
for the all-tag far sum via BandData.first_iff_tail. The cross identity
and spread bound apply separately to the different-tag comparison.
The analytic kernel construction, its approximation of the zeta statistic,
the zero-count substitutions and the asymptotic choice of $H$ above are
paper arguments. Strict positivity is open here.
