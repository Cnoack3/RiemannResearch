# Moving energy and the remaining signed shifts

## Start here

Work in `Cnoack3/RiemannResearch` on the latest verified `main`. Try to prove
`ConreyBaluyot.MovingBeyondUpper (3 / 7) H` for a **fixed** natural number
$H$ of your choice. The next target is $B=75/14$. All names below live
under `RiemannResearch.Analysis`. Keep the arithmetic hypothesis explicit
until it is actually proved. Do not assume RH, GUE, PCC or the detector.

The positive mean square remains open at both widths. The linear term,
the reduction to a finite polynomial, its diagonal and the contribution
of every fixed band of shifts have proofs in Lean.

## Normalizations

Let $T$ be the dyadic **upper** height and write $L=\log T$. The interval
is $[T/2,T]$. One constant must work for all sufficiently large $T$ and
all integers $2\le k\le B\log L$. Put
\[
 \sigma=\tfrac12+k/L,\quad y=\exp(L-L/k),\quad
 N=\min(\lfloor y^2\rfloor,\lceil10yL\rceil),\quad X=4TN .
\]
For the actual Mellin weight $W_\sigma(x)=\Re(\mathrm{weight}\ \sigma\ x)$
use
\[
 a_d=\mu(d)\frac{W_\sigma(y/d)}{W_\sigma(y)},\qquad
 b_n=\sum_{\substack{d\mid n\\d\le N}}a_d,\qquad
 c_n=n^{-\sigma}b_n\int_1^2 {\bf1}_{n\le Xu}\,du
\]
on $S=\{n\in\mathbb N:T<n\le 8TN\}$. The object sought in
[MovingEnergy](Analysis/ConreyBaluyotMovingEnergy.lean) is
\[
 \int_{T/2}^T\left|\zeta(\sigma+it)
       \sum_{d\le N}a_d d^{-\sigma-it}-1\right|^2dt\ll_B Te^{-2k}.
\]

## What Lean removes

1. [Euler cell cancellation](Analysis/EulerCellCancellation.lean) and
   [height truncation](Analysis/EulerHeightTruncation.lean) give
   $|\zeta(s)-\sum_{j\le M}j^{-s}-M^{1-s}/(s-1)|\le 6M^{-\Re s}$
   for $\Re s\ge1/2$, $s\ne1$, integer $M\ge1$ and $M\ge2\lVert s+1\rVert$.
   The proof sums consecutive cell differences before bounding them.
2. [The real cutoff](Analysis/ConreyBaluyotRealCutoff.lean) and
   [the tapered product](Analysis/ConreyBaluyotTaperedProduct.lean)
   integrate the Euler pole in the cutoff parameter. With $X=4TN$ the
   pointwise error for the whole centered polynomial through $8TN$ is
   at most $47\sqrt{N/T}$. This saves every fixed inverse power of $L$
   on the grid. The low polynomial through $T$ already satisfies the
   required mean-square bound by [ProductHead](Analysis/ConreyBaluyotProductHead.lean).
3. `moving_energy_iff_high` in [MovingTaper](Analysis/ConreyBaluyotMovingTaper.lean)
   gives the exact equivalence with the upper bound for
   $\int_{T/2}^T|\sum_{n\in S} c_n n^{-it}|^2\,dt$.
   The diagonal obeys $\sum_{n\in S}c_n^2\le(8e^2+8)e^{-2k}$.
4. In [FiniteSine](Analysis/ConreyBaluyotFiniteSine.lean),
   `moving_energy_iff_sine` gives an equivalent one-sided bound
   for the **full** signed sum over distinct ordered pairs. With
   $q_{mn}=\log(n/m)$ the bound is
   \[
     \sum_{\substack{m,n\in S\\m\ne n}} c_mc_n
     \frac{\sin(Tq_{mn})-\sin(Tq_{mn}/2)}{q_{mn}}
     \le C_B Te^{-2k}.
   \]
   The diagonal contributes exactly $(T/2)\sum_{n\in S}c_n^2$ to the integral.

## A sufficient local target

Let $\Lambda(v)=(1-|v|)_+$ and
$K(v)=2\Lambda(v)-\Lambda(v-1)-\Lambda(v+1)$.
[AdjacentIntervalEnergy](Analysis/AdjacentIntervalEnergy.lean) proves
the exact autocorrelation identity for a difference of adjacent unit
intervals and a Plancherel upper bound. [LocalPairs](Analysis/ConreyBaluyotLocalPairs.lean)
applies it at the coordinates $T\log n$ with factor $128\pi T$.
The support condition $|Tq_{mn}|<2$ implies $|m-n|<16N$.

[ShiftRange](Analysis/ConreyBaluyotShiftRange.lean) bounds the absolute
contribution of $0<|m-n|\le H$ by $2(2H+1)\sum_{n\in S}c_n^2$. It is
therefore sufficient to prove
\[
 \boxed{\displaystyle
 \sum_{\substack{m,n\in S\\H<|m-n|<16N\\|Tq_{mn}|<2}}
 c_mc_n K(Tq_{mn})\le C_{B,H} e^{-2k}.}
\]
Use a fixed $H$. The proved bound grows linearly in $H$, so taking
$H$ proportional to $N$ would lose uniformity. The implication from
this local bound to the energy bound is proved only in the forward
direction. The full sine criterion above remains available if this
majorant is too strong.

## Next calculation to try

Use symmetry to write $n=m+h$ with $h>H$ and double the sum. Expand the
two divisor coefficients before estimating. For divisors $d,e\le N$
the variable $m$ satisfies
\[
  m\equiv0\pmod d,\qquad m\equiv-h\pmod e .
\]
The compatibility condition is $\gcd(d,e)\mid h$. For compatible pairs
there is one progression modulo $\operatorname{lcm}(d,e)$. Try summing
the progression main terms against both signs of $K$ and retaining the
signed discrepancy. Although $\int_{\mathbb R}K=0$, replacing a discrete
weighted progression by that integral requires an error estimate. The
resulting cancellation has not been proved. A termwise absolute bound
or a constant growing with the number of shifts would leave the problem open.

## Lean entry points

```lean
import RiemannResearch.Analysis.ConreyBaluyotShiftRange
import RiemannResearch.Analysis.ConreyBaluyotFiniteSine

open RiemannResearch.Analysis.ConreyBaluyot

#print MovingBeyondUpper
#check moving_bounded_shifts
#check moving_local_iff_beyond
#check moving_energy_three_sevenths_of_beyond
#check moving_energy_75_14_of_beyond
#check moving_energy_three_sevenths_iff_sine
#check moving_energy_75_14_iff_sine
```
