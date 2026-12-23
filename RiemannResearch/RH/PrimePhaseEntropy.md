# How much phase information does prime passage need?

This note extends [the finite Haar inequality](../Analysis/FiniteHaarDistortion.lean)
at [d6d465b9](https://github.com/Cnoack3/RiemannResearch/commit/d6d465b9d37f0feb5c42e457db14cce019f1c7fc).
The finite Lean results are in [FiniteHaarEntropy](../Analysis/FiniteHaarEntropy.lean)
and [FiniteGaussianGridCoupling](../Analysis/FiniteGaussianGridCoupling.lean).
[The cubic coupling theorem](../Analysis/PrimePassageCubicCoupling.lean)
now verifies the uniform character input and the full-phase coupling
bound. The analytic optimization of the wrapped integral and the Gaussian
asymptotics below are paper arguments.

## Selector cells and the exact remainder

Use natural logarithms, radians and **summed** squares. For each fixed
label $i$ the vector of $m>0$ errors has product uniform law on
$(-\pi,\pi]^m$. Let $Z_i$ be its squared Euclidean norm,
$A_i=\{I=i\}$ measurable, $p_i=P(A_i)$, $Z=Z_I$ and
$H=-\sum_{p_i>0}p_i\log p_i$. Dependence between labels and dependence
of the selector on the target are unrestricted.

For $t>0$ put $L_i=E\exp(-tZ_i)$ and choose $B\ge L_i$. On a positive
cell set $h_i=\log(p_i/B)$ and $u_i=h_i-tZ_i$. The exact identity is

$$
tE[1_{A_i}Z]-p_i h_i
=E[1_{A_i}(e^{u_i}-1-u_i)]
 + e^{h_i} E[1_{A_i^c}e^{-t Z_i}]
 + e^{h_i}(B-L_i).
$$

Each remainder is nonnegative. Null cells have zero integral and are
omitted. Equivalently use $h_i=-R$ there in the original weighted bound
and send $R$ to infinity. Assigning a null label the real number
$\log 0$ inside an exponential would leave an erroneous penalty.
Summing gives $E Z\ge(-H-\log B)/t$. For all positive masses this
is precisely the substitution in the original theorem, since the penalty
is $\sum_i p_i/t=1/t$.

## Common tilt, separate tilts and grouping

The whole-line envelope is $B=b(t)^m$ with
$b(t)=\sqrt{\pi/t}/(2\pi)=(4\pi t)^{-1/2}$. The objective is
$F(t)=[(m/2)\log(4\pi t)-H]/t$. Let $t_*=\exp(1+2H/m)/(4\pi)$.
Writing $x=t/t_*$ gives the exact gap

$$
F(t_*)-F(t)=\frac{m}{2t}(x-1-\log x)\ge0.
$$

Thus $E Z\ge(2\pi/e)m\exp(-2H/m)$. On each positive cell take
$t_i=t_*(m,-\log p_i)$ instead. This gives

$$
E Z\ \ge\ \frac{2\pi}{e}m\sum_i p_i^{1+2/m}
\ \ge\ \frac{2\pi}{e}m e^{-2H/m}.
$$

The second inequality is Jensen with weights $p_i$. It is strict unless
the positive masses are equal. For labels with identical phase vectors,
sum the masses first. The selected cost stays unchanged and entropy drops
by the mean within-group entropy. The power sum increases under merging.
With $N$ equally weighted occurrences and group counts $c_j$,

$$
H=\log N-N^{-1}\sum_j c_j\log c_j.
$$

For two or more distinct primes, phase equality forces equal ordinates.
A nonzero ordinate difference would make the ratio of their logarithms
rational, contrary to unique factorization. Thus these groups retain all
multiplicities, including coincident ordinates. The projected path can have
coarser groups. Merging by projected path is legitimate only in a bound
for that projection.

More generally, imposing $E Z\le\epsilon$ forces
$H\ge(m/2)\log(2\pi m/(e\epsilon))$. In particular, if there are at
most $N$ labels and $m\sim c\log N/\log\log N$, the total-error lower
bound is at least $(\log N)^{1-2/c+o(1)}$. It diverges for $c>2$.
At the borderline one must keep the lower-order terms. Below that
threshold the cardinality bound alone supplies no construction.

## Exact interval

Put $q(t)=\int_0^\pi e^{-t x^2}\,dx/\pi=b(t)\operatorname{erf}(\pi\sqrt t)$.
The exact Laplace integral is $q(t)^m$. At $t_*$ the lower bound increases
strictly by $-(m/t_*)\log\operatorname{erf}(\pi\sqrt{t_*})$.
A further optimization uses the tilted second moment
$D(t)=-(\log q)'(t)$ and $R(t)=-\log q(t)-tD(t)$. Differentiation
under the integral is valid on the bounded interval. Then
$D'=-\operatorname{Var}_t(X^2)<0$ and $R'=t\operatorname{Var}_t(X^2)>0$.
Integration by parts gives

$$
D(t)=\frac{1-e^{-\pi^2t}/q(t)}{2t}.
$$

Thus $R(0)=0$ and $R(t)=\tfrac12\log(4\pi t)-\tfrac12+o(1)$ at
infinity. For $r>0$ there is a unique $t_r$ solving $R(t_r)=r$.
The derivative of $(-r-\log q(t))/t$ is $(r-R(t))/t^2$.
Consequently, with $d(r)=D(t_r)$ and $d(0)=\pi^2/3$,

$$
E Z\ \ge\ m\sum_{p_i>0}p_i d(-\log p_i/m)
\ \ge\ m d(H/m).
$$

Here $d$ is convex as a supremum of affine functions of the rate.
At zero rate the supremum is the limit at $t\downarrow0$ and the
constant selector attains it. At high rate $d(r)\sim(2\pi/e)e^{-2r}$.
At low rate Taylor expansion with $\operatorname{Var}(X^2)=4\pi^4/45$
gives $d(r)=\pi^2/3-\pi^2\sqrt{8r/45}+O(r)$.
These are optima of the dual bounds. Attainability by finite labels
does not follow.

## Cubic schedule and a conditional upper bound

Use the [original schedule and character estimate (2)](PrimePhasePassageAirySheet.md).
Write $L=\log T$, $n=\lfloor(\log L)^{1/5}\rfloor$, $M=n^3$ ticks
per unit time, and $D=3nM=3n^4$ phases. Here $m=D$ in the entropy bound.
The occurrence count gives $\log N=L+\log L+O(1)$.
The ungrouped rate is $\sim L/(3n^4)$, far above any fixed multiple
of $\log n$. With grouping use the actual entropy. For example a maximum
group size $C$ gives $H\ge\log(N/C)$. No simplicity assumption is needed
for the ungrouped estimate.

Per-angle mean square tending to zero requires $H/D\to\infty$.
Total error tending to zero requires $2H/D-\log D\to\infty$.
For the angular comparison with the scaled passage, fractional step
overlaps along one path lie in $[0,1]$ and sum to at most $3M$.
Cauchy–Schwarz and the $\sqrt2$ Lipschitz constant of the cosine reward
bound the scaled discrepancy uniformly by $\sqrt6\, n^{1/6}\sqrt Z$.
The scalar discrepancy is at most $\sqrt{2Z}$. Thus a sufficient
full-phase budget is $E Z=o(n^{-1/3})$. To meet this budget one needs

$$
H/D-\tfrac{13}{6}\log n\to+\infty .
$$

This restriction concerns the chosen sufficient budget. Cancellation can
make passage errors small even with large angular errors. A stronger
row-by-row comparison $2n^{1/6}\sum_j\|\Delta W_j\|_\infty$
costs at most $2\sqrt6\, n^{2/3}\sqrt Z$ and asks for
$E Z=o(n^{-4/3})$, with threshold $(8/3)\log n$ per angle.

Here is the proof of (2) used by [uniform_character](../Analysis/PrimePassageSqrtBand.lean).
Let $a/b=\prod_{p\in P}p^{k_p}$ using the positive and negative exponents.
Unique factorization gives $a\ne b$ for a nonzero mode. The rational weight is
$W=1+\log a+\log b=1+\sum |k_p|\log p\le1+\sqrt L$.
The slope-one [Selberg estimate](../Analysis/ActualSelbergOne.lean) in
[the rational remainder theorem](../Analysis/ActualRationalFMZRate.lean)
bounds the difference between the ordinate sum divided by $T$ and its
arithmetic main term by $BW^2/L\le4B$ eventually. The main term has
modulus at most one, including exact prime powers. Since $N(T)\ge TL/(16\pi)$
eventually, division by $N(T)$ instead of $T$ gives the uniform bound
$16\pi(4B+1)/L$. The main term and the horizontal correction both enter
before the estimate. No zero is removed for sharing an ordinate.

Convolve the empirical phase law with independent
normalized squared Fejér kernels of order $J$ on the circles. With
$F_J(x)=J^{-1}(\sin(Jx/2)/\sin(x/2))^2$, the squared kernel has
Haar integral comparable to $J$ by Parseval. The normalized density
is bounded by $C\min(J,J^{-3}|x|^{-4})$, so its angular second moment
is $O(J^{-2})$. Its degree is $2J-2$ and every Fourier coefficient has
modulus at most one. The smoothed law has total variation distance from
Haar at most $C(4J+1)^{D/2}/L$. Indeed twice that distance is the
Haar $L^1$ norm of the density minus one. Its $L^2$ norm is bounded by
Parseval since each nonconstant coefficient is $O(1/L)$ and there are
at most $(4J+1)^D$ such coefficients.

The smoothed law can be coupled to Haar by retaining their common
density and pairing the excess with the deficit. Glue this plan to
the smoothing step along its second marginal. This keeps the original
analytic copy. In period-one units the distance in a coordinate is at
most $1/2$, so changing one endpoint from $y$ to $z$ changes squared
distance by at most $d(y,z)$. Thus the correction contributes at most
$D/4$ times the $L^1$ density error in these units.

For the exact second-moment estimate let $S_J$ denote the sum of the
first $J$ consecutive Fourier modes starting with zero. The noise
density in period-one units is $|S_J|^4/M_J$ with
$M_J=J(2J^2+1)/3$. The chord inequality and geometric sum give
$4\|x\|\,|S_J(x)|\le 2$, with $\|x\|$ the geodesic norm. Thus
$\int\|x\|^2 |S_J|^4/M_J\le J/(4M_J)\le J^{-2}$. Tensorization
and multiplication by $(2\pi)^2$ now give, for character constant $C$,

$$
E Z\le (2\pi)^2 D\left[J^{-2}+\frac{C(4J+1)^{D/2}}{4L}\right].
$$

[The Lean proof](../Analysis/PrimePassageCubicCoupling.lean) takes
$J=\lfloor e^{2n/3}/64\rfloor$ to simplify the rounding bounds.
For $n\ge192$, $J^{-2}\le16384e^{-4n/3}$ and $4J+1\le e^{2n/3-1}$.
Bertrand's bound gives $2J\sum_{j\le D}\log p_j\le 2JD^2\le e^{9n}\le\sqrt L$.
Since $\log L\ge n^5=Dn/3$, the Fourier factor $(4J+1)^{D/2}/L$
is at most $e^{-D/2}\le e^{-4n/3}$. This proves the first estimate below
with constant $(2\pi)^2(16384+C/4)$.

$$
E Z=O(D e^{-4n/3}),\qquad H_{\rm grouped}/D\ge 2n/3-O(1).
$$

The second assertion follows by applying the entropy lower bound to
this coupling. Both sufficient budgets hold, with repetitions preserved.
This construction uses arithmetic information beyond entropy.

## A separate question about projected Gaussian grids

Suppose one occurrence selects a deterministic path array and the target
has $d$ independent centered Gaussian increments of variance $v>0$.
On success at all vertices within $r$, each increment is within $2r$.
Write $p_i$ now for masses of distinct arrays and $H_P$ for their entropy.
The exact centered Gaussian interval maximizes mass among translates
(by differentiating in the center), so set
$a=[2\Phi(2r/\sqrt v)-1]^d$. The earlier peak-density bound uses
$a=(4r/\sqrt{2\pi v})^d$ when this is smaller than one. In either case,
for $0<a<1$,

$$
P(\mathrm{success})\le\sum_i\min(p_i,a)
 \le \min\{1,Na,\ a+(1-a)H_P/\log(1/a)\}.
$$

For $p\le a$ use $-\log p\ge-\log a$ on positive cells. For $a\le p\le1$
use concavity of $-p\log p$ above the chord from $a$ to 1. This gives
$\min(p,a)\log(1/a)\le pa\log(1/a)-(1-a)p\log p$ in both cases.
The Lean entropy corollary uses the peak-density version.
At $r=0$ with $d>0$ the success probability is zero.

For a different loss, let $G$ be the increment vector and $x_I$ its
finite reconstruction. Then

$$
E\|G-x_I\|^2\ge d v\, e^{-2H_P/d}.
$$

Indeed $h(G\mid I)\ge h(G)-H_P$. Translation by $x_I$ conditionally
preserves differential entropy, and the Gaussian entropy maximum and
Jensen bound the conditional entropy by
$(d/2)\log(2\pi e E\|G-x_I\|^2/d)$. This yields
$E\|\Delta W\|_\infty^2\ge(v/4)e^{-2H_P/d}$ by the endpoint inequality.

### The bounded cosine steps force a logarithmic error

For the actual cubic grid, $d=D$ and $v=1/M$ at one tick. The
ungrouped label-count estimate is weak at polynomial scales. There is
a stronger restriction independent of the number of labels. Every
block of $k$ ticks in an empirical row has absolute increment at most
$\sqrt2 k/\sqrt M$. Use $d_k=n\lfloor3M/k\rfloor$ disjoint blocks.
If $R$ is the maximum vertex error over all rows, the common-box
lemma gives, for every coupling,

$$
P(R\le r)\le
\left[2\Phi\left(\frac{\sqrt2 k+2r\sqrt M}{\sqrt k}\right)-1\right]^{d_k}.
$$

In particular take $k=\lfloor(\log D)/4\rfloor$ eventually.
For $r=c\log D/\sqrt M$, $0<c<1/(4\sqrt2)$, the argument of
$\Phi$ is $(1/\sqrt2+4c+o(1))\sqrt{\log D}$, strictly below
$\sqrt{2\log D}$ by a fixed factor. Integrating the normal density on
$[x,x+1/x]$ gives $1-\Phi(x)\gg e^{-x^2/2}/x$ for $x\ge1$.
Since $d_k\asymp D/\log D$, the displayed probability tends to zero.
The choice of block length maximizes
$(\sqrt{2s}-\sqrt2 s)/2$ over $k\sim s\log D$.

For an upper comparison, assume (2) and the [scalar KMT exponential](https://www.renyi.hu/~major/articles/KMT2.pdf#page=1)
tail (Theorem 1, (1.1)) for iid bounded cosine steps used in the
[prime-phase argument](PrimePhasePassageAirySheet.md). The steps have mean zero, variance one and finite exponential moments. Couple via the
common Haar vector using conditional distributions. The change in
maximum row error is bounded by $\sqrt{6Z}$ from the phase coupling.
The independent Haar rows each admit a KMT coupling with
$P(\sqrt M R_j>C\log(3M)+x)\le C'e^{-c'x}$ for $x\ge0$.
A union bound over rows and tail integration then give
$E R=O(\log D/\sqrt M)$. Thus the logarithmic order is forced for this
grid metric and achievable under these inputs. In the cubic schedule
$n^{7/6}\log D/\sqrt M=O(n^{-1/3}\log n)\to0$.

The lower bound concerns simultaneous grid approximation. It supplies
no lower bound for the difference of maximized passage values and no
limit theorem for intrinsic zero gaps.
