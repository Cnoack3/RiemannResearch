# Signed width averages for positive-gap pair correlation

**The fixed-width inequality is open.** The verified lower estimates below
apply to the actual zeta ordinates without a zero-location or spacing premise.
There is also a reduction in which discrepancies at two neighboring widths can
cancel. The unweighted reduction uses Fujii's estimate. A weighted variant
needs only the specified comparison.

## 1. What is being compared

Set $L=(\log T)/(2\pi)$, $D=TL$, $\nu=N(T)/D$. Use the complete list of
ordinates with $0<\gamma\le T$, including analytic multiplicity. Write

$$
P_T(u)=D^{-1}\#\{(i,j):0<L(\gamma_j-\gamma_i)\le u\},\quad
M_T(u)=P_T(2u)-P_T(u),\quad I_T(r)=\int_0^r M_T(u)\,du .
$$

Write $G(u)=\int_0^u (1-\operatorname{sinc}^2(\pi x))\,dx$ and
$I_*(r)=\int_0^r(G(2u)-G(u))\,du$. The sinc function is $\sin x/x$ with
value one at zero. The [previous reduction](MiddleIntervalPCC.md) asks for
$I_T(r)\ge I_*(r)-o(1)$ at every fixed positive rational $r$.

We prove that, with the same argument-moment input, it suffices to show

$$
\boxed{I_T(r)+\tfrac14 I_T(2r)
       \ \ge\ A_T(r)+\tfrac14 A_T(2r)-o(1).}
$$

Here $A_T$ is the integrated, intensity-matched **finite prime** prediction.
With $a_n=\Lambda(n)/(n\log T)$, $\theta_n=2\pi\log n/\log T$,
$\Phi_T(x)=\sum_{n\le T}a_n e^{ix\theta_n}$ and $m_T=\Phi_T(0)$, it is

$$
A_T(r)=\frac{\nu^2}{m_T^2}\int_0^r\int_u^{2u}
                   (m_T^2-|\Phi_T(x)|^2)\,dx\,du .
$$

The zero-denominator convention in Lean gives zero when $m_T=0$.
[Finite determinant estimates](../Analysis/MontgomeryAveragePrimeMiddle.lean)
give $A_T(r)\to I_*(r)$ for fixed $r>0$, and, for all $T>1$ and $r\ge0$,

$$
0\le A_T(r)\le \nu^2\min\{r^2/2,2\pi^2 r^4\}.
$$

Indeed each pair contributes $a_n a_m(1-\cos(x(\theta_n-\theta_m)))$.
The frequencies belong to $[0,2\pi]$. The quadratic cosine bound works
even when the interval shrinks with height.

## 2. Exact cancellation and the unconditional signed estimate

Write $E_T(r)=D^{-1}\sum_{i,j}(r-L|\gamma_i-\gamma_j|)_+$,
$H_T(r)=E_T(r)/r^2$ and $E_*(r)=r+2\int_0^r G(u)\,du$. Integrating the
middle interval gives the [exact formula](../Analysis/MontgomeryAverageMiddleEnergy.lean)

$$
4I_T(r)=E_T(2r)-2E_T(r),\qquad
2I_T(r)=\frac1T\int_{\mathbb R} W_h(t)W_h(t+h)\,dt,\qquad h=r/L .
$$

Here $W_h(t)$ counts entries of the same list in $[t,t+h)$. No endpoint
is dropped. Every coincident pair cancels, including distinct copies at a
shared ordinate. The difference between the corresponding two squares
and twice the product is the translation loss
$J_T(r)=T^{-1}\int (W_h(t)-W_h(t+h))^2dt$. Thus
$4I_T(r)+J_T(r)=2E_T(r)$.

Fix $a>0$, $r_j=2^j a$, $R=2^N a$. The following sums have $0\le j<N$.

$$
S_T=\frac1R\sum_j\frac{2(A_T(r_j)-I_T(r_j))}{r_j},
\qquad
Q_T=\frac1R\sum_j\left(\nu^2r_j-\frac{2A_T(r_j)}{r_j}\right)\ge0.
$$

The [signed block identity](../Analysis/MontgomerySignedAverageChain.lean)
keeps every contributing term,

$$
S_T+Q_T=2^{-N}(H_T(a)-\nu^2)-(H_T(R)-\nu^2)
\le 2^{-N}(H_T(a)-\nu^2)+\frac{\nu^2 R}{D+R}.
$$

The exact cancellation is $2I_T(r)/r=2rH_T(2r)-rH_T(r)$. The inequality
uses the finite-support mean bound $H_T(R)\ge \nu^2/(1+R/D)$.
Consequently, one constant $C$ works at every sufficiently large height
for **all** $a\ge1$ and all $N$,

$$
\boxed{S_T\le C\,2^{-N}+2R/D.}
$$

In particular $(S_T)_+\to0$ along every moving family with $N\to\infty$,
$a\ge1$ eventually and $R=o(D)$. The first-width contribution is
exponentially small in the number of doublings. This is an estimate after
summing with signs. For fixed $j$, the weight $r_j/R$ of its relative error
also tends to zero. A persistent shortage at that width is still possible.

## 3. What holds without cancellation across widths

For every $0<b<r$ define $F(r)$ to be the right slope of $E_T$ and set

$$
B_+=E_T(2r)-E_T(r)-rF(r),\qquad
B_-=(r-b)F(r)-E_T(r)+E_T(b).
$$

Both are nonnegative by convexity. The [three-width identity](../Analysis/MontgomeryAverageMiddleFloor.lean) is

$$
4(2r-b)I_T(r)=bE_T(2r)-2rE_T(b)+2((r-b)B_++rB_-).
$$

Take an eventual uniform bound $C_0$ for $H_T(x)$ on $x\ge1$ from the
microscopic second moment, put $K=6C_0+2$ and choose $b=r/K$.
If $K\le r\le D$, the mean bound and $\nu^2\ge1/2$ give
$E_T(2r)\ge 2r^2/3$. Also $E_T(b)\le r^2/(6K)$. Thus

$$
\boxed{I_T(r)\ge r^2/(24K)\qquad(K\le r\le D).}
$$

The same height threshold covers every real width in this interval. The
proof does not compute a numerical $K$. Its coefficient is below the
one needed for the limiting model.

The [positive parts of the relative shortages](../Analysis/MontgomeryAveragePrimeChains.lean)
satisfy, for every $a>0$ even below one,

$$
\sum_j \left(\frac{2(A_T(r_j)-I_T(r_j))}{r_j^2}\right)_+
\le C_0+8\pi^2\nu^2+2\nu^2(R-a)/D.
$$

Above unit width the positive part is bounded by
$H_T(r)-H_T(2r)+2\nu^2r/D$. Below it the quartic estimate for $A_T$
gives $4\pi^2\nu^2r^2$. The latter bound is summable down to zero.
The [two-width arithmetic comparison](../Analysis/MontgomeryAverageArithmeticTest.lean)
also has bounded total relative shortage on every chain with $2R\le D$.

## 4. Why the new one-sided comparison suffices

Let $V_T=E_T-E_*$ and $X_T(r)=V_T(r)/(r w(r))$, where $w\ge1$.
The [weighted gain](../Analysis/MontgomeryAverageBlendedTest.lean) is

$$
g_T(r)=\frac{I_T(r)-I_*(r)+(1-w(2r)/w(r))V_T(r)/2}{w(2r)} .
$$

There is an exact identity

$$
g_T(r)+\tfrac14g_T(2r)
 =\frac r4\{X_T(2r)+X_T(4r)-2X_T(r)\}.
$$

The open test is that the left side is at least $-o(1)$ at every fixed
positive rational width. The [two-scale proof](../Analysis/MontgomeryTwoScaleSqueeze.lean)
uses only an upper bound tending to zero at large widths and a lower bound
tending to zero at small widths. Each width has its own height threshold.

* Bound $X_T(r)$ from above by the average at $2r$ and $4r$ plus a
  vanishing error. Start with two consecutive large widths and work back.
* The same inequality propagates a lower bound for
  $2X_T(r)+X_T(2r)$ from arbitrarily small widths. The upper bound already
  obtained for $X_T(2r)$ gives the lower bound for $X_T(r)$.

All iterations are finite before $T$ tends to infinity. The two bounds
give the full sine second moment. Its secants and its behavior at zero
give ordinary positive-gap PCC and the GLSS counts, including density one
of simple critical-line occurrences.

[Endpoint estimates](../Analysis/MontgomeryAverageScaleEnds.lean) separate
two choices of weight.

* For $w=1$ the test is the boxed arithmetic inequality in section 1,
  using the fixed-width convergence of $A_T$. The large-width estimate
  uses Fujii's unconditional theorem as recorded in
  [GLSS I, Proposition 2 (5.6)](https://arxiv.org/pdf/2503.15449#page=4).
  The Lean implication takes this argument bound explicitly.
* Fix any $B>0$. Set $w(r)=1$ for $r\le B$ and
  $w(r)=(r/B)(1+\log(r/B))$ for $r>B$. Both endpoint estimates are then
  proved in Lean without the Fujii premise. The comparison is unchanged
  when $4r\le B$. It includes the displayed variance correction above
  that range. The weighted lower test itself is open.

The remaining step is a lower comparison **at each prescribed width**.
The growing-block theorem, the uniform positive fraction and the
summable relative errors do not imply this quantifier.
