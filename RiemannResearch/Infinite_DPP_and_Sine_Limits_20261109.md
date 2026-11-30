# Infinite arithmetic DPPs and the sine-kernel limit

## Status

This continuation separates the integer-site process, an auxiliary process made
from nonzero residue classes, the legal Ramanujan Mellin sampling process, and
the deterministic zeta-zero sequence.

New Lean modules:
- `RH/IntegerDPPLawLimit.lean`: convergence of finite inclusion probabilities,
  finite-hole probabilities, and multivariate finite-window generating functions.
- `RH/ParetoResidueSineLimit.lean`: exact phase cancellation in every finite
  determinant; a moving-frequency determinant limit with explicit error
  hypotheses; an unconditional fixed-center microscopic determinant limit.
- `RH/ParetoResidueFrequencyKernel.lean`: the exact feature-sum kernel and
  normalization connecting the nonzero residue partition to the grouped Gram.

The auxiliary process construction and weak convergence described below are
mathematical deductions using Mellin--Plancherel and the published DPP convergence
theorem. They are not claimed as a completed Lean formalization of a continuous
infinite point process. The finite-k Gram limit and the displayed algebraic
kernel identities are the Lean results.

## 1. The infinite integer law

Let V_n be the legal conductor-prefix spaces in the counting realization of
the complete Pareto Hilbert space, and V their closed union. The existing
definitions give
```
integerKernel n i j = <P_{V_n} e_i, P_{V_n} e_j>
limitingKernel i j = <P_V e_i, P_V e_j>.
```
The existing `integerKernel_tendsto` and `limitingLaw_isDPP` prove entrywise
kernel convergence and the existence of the limiting countable DPP without RH.

The new results take the actual finite laws to the actual limiting law for all
finite inclusion events, all finite-hole events, and all multivariate window
generating functions. Finite-dimensional convergence follows by finite
inclusion-exclusion. On the compact product {0,1}^N this determines the usual
weak limit. The latter packaging is a mathematical consequence, not an
additional Lean declaration in this change.

For a finite window A, the limiting hole probability is det(I-K_A). The
complement process has kernel I-P_V. Negative association and monotone
couplings for nested projection spaces are available from Lyons [1]; the
repository's construction of a full spatial coupling still retains its
finite-transport obligation. The new law-limit statements do not need it.

## 2. A genuine auxiliary sine-process limit

Put L=N+1>1 and ell=log L. For 1<=r<L set
```
w_L(r) = sum_{n>=1, n mod L=r} 1/[n(n+1)],
b_{L,r}(n) = 1_{n mod L=r}/sqrt(w_L(r)), n>=1.
```
Set the anchor value to zero. These are bounded orthonormal vectors of the
complete Pareto Hilbert space. The multiples class is excluded; this matches
the existing `classCrossSum` exactly.

Write s_t=1/2+it. Their Mellin transforms are
```
Phi_{L,r}(t)
 = [sum_{k>=0} ((r+kL)^(-s_t)-(r+kL+1)^(-s_t))]
   / [s_t sqrt(w_L(r))].
```
Mellin--Plancherel makes these an orthonormal family for dt/(2 pi).
Consequently the rank-(L-1) kernel
```
Q_L(t,u) = sum_{r=1}^{L-1} Phi_{L,r}(t) conjugate(Phi_{L,r}(u))
```
defines a finite projection DPP by the standard orthonormal-feature
construction [2]. The existing grouped numerator is therefore
```
classCrossSum(t,u,N) = s_t conjugate(s_u) Q_L(t,u),
phaseStrippedCross(t,u,N) = Q_L(t,u)/ell.
```
The new frequency-kernel module formalizes these algebraic equalities.

Fix any real t0 and rescale sampled frequencies by
```
x = ell (t-t0)/(2 pi).
```
Since dt/(2 pi)=dx/ell, the kernel relative to dx becomes
```
Qtilde_L(x,y)
 = Q_L(t0+2 pi x/ell, t0+2 pi y/ell)/ell
 -> exp(-i pi(x-y)) sin(pi(x-y))/(pi(x-y)).
```
The existing quantitative Gram bound is uniform for x,y in each fixed compact
set: its error budget is continuous and bounded there, and is divided by ell.
Thus the convergence is locally uniform, including the diagonal.

The phase is a unitary gauge. Every fixed-k determinant has the exact limit
```
det[S(x_i-x_j)]_{i,j=1}^k,
S(h)=sin(pi h)/(pi h), S(0)=1.
```
The new `phaseStrippedCross_det_fixedCenter_tendsto` proves this for any fixed
finite index type and every cofinal period sequence, with no RH or zero premise.

Here S(x-y) is the Fourier projection kernel for the band [-1/2,1/2].
The local trace convergence follows from the diagonal convergence. Together
with bounded projection operators and convergence on compactly supported
test functions, this gives the weak-operator and local-trace hypotheses of
Soshnikov [3, Theorem 5]. Hence the rescaled auxiliary residue-partition DPP
converges to the stationary sine process: the GUE/CUE bulk limit.

Without rescaling, its intensity is ell/(2 pi)+O_I(1) on each fixed bounded
frequency window I. Its mean count on I grows like |I| ell/(2 pi), and the
DPP count variance is at most its mean. Thus counts on positive-length bounded
intervals tend to infinity in probability. There is no locally finite
unscaled limit for this auxiliary family.

## 3. What structure this supplies

For the limiting auxiliary process:
- Unit density and a band-limited Fourier projection (free-fermion structure).
- Pair intensity 1-S(h)^2 = pi^2 h^2/3 + O(h^4): quadratic repulsion.
- Number variance on an interval of length R grows as (1/pi^2) log R.
  See [3, Section 3, equation (3.15)].
- Interval gaps are Fredholm determinants det(I-S_I); see [4].
- Counts in bounded regions are sums of independent Bernoulli variables with
  the compressed-kernel eigenvalues; diverging variance yields Gaussian
  count fluctuations [2, Theorems 7 and 24].

Wolfram independently checked the phase identity, a symbolic 3x3 determinant
cancellation, the Fourier-band integral, and the expansion
1-S(h)^2 = pi^2 h^2/3 - 2 pi^4 h^4/45 + pi^6 h^6/315 + O(h^8).
These checks are not the proof of the infinite-process assertion.

## 4. A reduced-Palm comparison at an actual critical zero

The following is a mathematical deduction from the finite projection geometry;
its full specialization to the legal frequency kernel is not formalized in
these new modules.

Let A_L be the Mellin projection kernel of the full-divisor legal space and
let gamma be a fixed actual critical-line zero. Every legal Mellin feature
vanishes at gamma. Since the legal space is contained in the nonzero
residue-partition space, the evaluation vector at gamma is orthogonal to it.
Whenever Q_L(gamma,gamma)>0, orthogonal projection order gives the exact
positive-semidefinite kernel comparison
```
A_L <= Q_L^gamma,
Q_L^gamma(t,u)
 = Q_L(t,u) - Q_L(t,gamma) Q_L(gamma,u)/Q_L(gamma,gamma).
```
This is the familiar reduced-Palm projection kernel [6]. The positivity of
its denominator holds for all sufficiently large L by the proved diagonal
Gram limit.

At the microscopic scale centered at gamma, the upper comparison kernel,
after removing the phase, converges to
```
S^0(x,y) = S(x-y) - S(x) S(y).
```
Consequently the normalized legal diagonal satisfies
```
limsup_{L->infty} A_L(gamma+2 pi x/log L,
                    gamma+2 pi x/log L) / log L <= 1-S(x)^2.
```
This is an upper comparison, not an equality or a proof that the legal process
converges to the reduced-Palm sine process. It explains why a window pinned at
a known zero has a natural density depression rather than stationary unit
sine intensity. A sufficient transfer condition would be vanishing local trace
of Q_L^gamma-A_L after the same rescaling. That quantitative condition is OPEN.

## 5. Why this does not settle the legal Mellin DPP or RH

The auxiliary space contains all nonzero residue-class indicators, of
dimension L-1. The full-divisor legal space has dimension tau(L)-1 and lies
inside that space. The indicators are generally not legal conductor
combinations. Replacing the legal space by the larger partition space changes
the problem: the latter already approximates the constant by deleting only
the multiples class, whose complete Pareto mass tends to zero.

The legal Mellin sampling kernel is the packet inverse-Gram kernel with the
zeta envelope. No theorem above identifies it with Q_L or proves that its
rescaled kernel has the same limit. A vanishing local trace difference could transfer the auxiliary sine limit
at centers away from prescribed zeros; establishing such an estimate is OPEN.
At a window pinned to an actual zero, that unconditioned transfer is impossible:
the Palm comparison leaves a limiting local trace deficit at least the integral
of S(x)^2 on the window. The appropriate comparison there is Q_L^gamma,
whose additional difference from the legal projection still requires a bound.

For actual zeta zeros near height $T$, the customary unfolding uses
$\log T/(2\pi)$ [5]. The fixed-center error estimate is of order $T$
at these heights. Section 6 derives a uniform bound using the first
residue cell estimates on either side of $T$.

The constant-target vacancy remains
```
E_M = ||1-P_{V_M}1||_P^2 -> ||1-P_V 1||_P^2.
```
For the full legal conductor program, proving that this limit is zero is still
the RH task. The auxiliary sine law alone supplies no bound forcing it to zero.

## 6. Auxiliary sine law at the physical height

Let $T\ge2$, let $L\ge2$ be an integer, and let $0<c<C$ be fixed. Write
$s_t=1/2+it$. In the notation of Section 2, uniformly for $cT\le t,u\le CT$,
a direct estimate gives
$$
 Q_L(t,u)=\int_T^{\max(T,L)} x^{-1-i(t-u)}\,dx+O_{c,C}(1).
 \tag{1}
$$
In particular $Q_L(t,t)=\log^+(L/T)+O_{c,C}(1)$, where
$\log^+ v=\max(0,\log v)$. The kernel is relative to $dt/(2\pi)$.
This estimate concerns the complete nonzero residue partition.

To prove (1), put $b_n=1/[n(n+1)]$ and
$$
 A_n(t)=\frac{n^{-s_t}-(n+1)^{-s_t}}{s_t}
       =\int_n^{n+1} v^{-3/2-it}\,dv,\qquad
 B_r(t)=\sum_{k\ge1}A_{r+kL}(t).
$$
For $1\le r<L$, the feature is $(A_r(t)+B_r(t))/\sqrt{w_L(r)}$.
Absolute integration and the endpoint formula give
$$
 |A_n(t)|\le\min\{n^{-3/2},2n^{-1/2}/|s_t|\},\qquad
 |B_r(t)|\le L^{-3/2}\sum_{k\ge1}k^{-3/2}.
$$
Also $w_L(r)=b_r+E_r$ with $0\le E_r\le L^{-2}\sum_{k\ge1}k^{-2}$.
In particular $w_L(r)^{-1}\le r(r+1)$ and
$$
 w_L(r)^{-1}-r^2
 =r-\frac{E_r}{b_r(b_r+E_r)},\qquad
 |w_L(r)^{-1}-r^2|\ll r+r^4/L^2 .
$$
The exact difference between $Q_L(t,u)$ and
$\sum_{r<L}r^2 A_r(t)\overline{A_r(u)}$ is the sum of
$$
 \sum_{r=1}^{L-1}(w_L(r)^{-1}-r^2)A_r(t)\overline{A_r(u)}
$$
and
$$
 \sum_{r=1}^{L-1}\frac{
 A_r(t)\overline{B_r(u)}+B_r(t)\overline{A_r(u)}+
 B_r(t)\overline{B_r(u)}}{w_L(r)}.
$$
Their absolute bounds are respectively
$O(\sum_{r<L}(r^{-2}+r/L^2))$ and
$O(\sum_{r<L}(r^{1/2}L^{-3/2}+r^2L^{-3}))$, both $O(1)$.
All residue sums here start at $1$.

For $r<T$, the two endpoint bounds give
$r^2|A_r(t)A_r(u)|\ll_c r/T^2$, which has bounded sum.
For $r\ge T$, differentiate $v^{-3/2-it}$ on $[r,r+1]$ to obtain
$|A_r(t)-r^{-3/2-it}|\ll_C T r^{-5/2}$. Both terms being compared have
absolute value at most $r^{-3/2}$. Hence
$$
 r^2 A_r(t)\overline{A_r(u)}
   =r^{-1-i(t-u)}+O_C(T/r^2).
$$
The error has bounded sum. Finally, the difference between
$\sum_{T\le r<L}r^{-1-i(t-u)}$ and the integral in (1) is at most a
constant times $(1+|t-u|)/T$ by integrating the absolute derivative
$(1+|t-u|)x^{-2}$ over the unit cells and including the initial partial cell.
This proves (1), including $L\le T$.

Take $L=\lceil T^2\rceil$, any center $\tau\in[T,2T]$, and
$t_x=\tau+2\pi x/\log T$. Changing the reference measure to $dx$ divides
the kernel by $\log T$. For $x,y$ in any fixed compact set, (1) gives
$$
 \frac{Q_{\lceil T^2\rceil}(t_x,t_y)}{\log T}
  = e^{-3\pi i(x-y)}\,S(x-y)+O(1/\log T),\qquad
 S(h)=\frac{\sin(\pi h)}{\pi h},\quad S(0)=1 .
 \tag{2}
$$
Indeed, $v=\log x'/\log T$ in the integral in (1) gives the Fourier integral
of the interval $[1,2]$, with a rounding error of size $O(1/(T^2\log T))$.
Conjugation by the diagonal phases $e^{3\pi i x}$ removes the phase in (2).
Thus every fixed-order determinant converges to the sine determinant, locally
uniformly and uniformly in the center. The local diagonal integrals converge
as well. The unfolded operators are orthogonal projections, so local kernel
convergence on compactly supported functions implies weak operator
convergence by density. Soshnikov's Theorem 5 then gives convergence of
the auxiliary point process for every sequence of such centers.
The diagonal in (1) stays bounded at $L=\lceil T\rceil$.
At integer heights $H=M+1$, Lean proves the square-period kernel estimate, the
moving-center determinant limit at every fixed order, and convergence of the
two-point integrals on bounded windows. The real-height extension and the
point-process convergence above use the paper argument.
[Moving determinants and tested pair densities](RH/ParetoResidueMovingSineLimit.lean) ·
[Finite band and square-period sine estimate](RH/ParetoResidueMovingHeightBand.lean) ·
[Kernel normalization](RH/ParetoResidueFrequencyKernel.lean) ·
[Soshnikov, Theorem 5](https://arxiv.org/abs/math/0002099)

## 7. First intensity and joint spacings of the actual ordinates

Let $N(H)=\#\{0<\gamma_j\le H\}$ count all zero occurrences, including ties.
Put $a_T=\log T/(2\pi)$ and choose $U_T$ uniformly in $[T,2T]$.
For $f$ continuous and compactly supported, an exact change of variable gives,
for all sufficiently large $T$,
$$
 \mathbb E\sum_j f(a_T(\gamma_j-U_T)) =
 \frac1{T a_T}\int_{\mathbb R}f(x)
    [N(2T+x/a_T)-N(T+x/a_T)]\,dx .
$$
Boundary equalities change the integrand on a null set. Riemann--von Mangoldt
on the support of $f$ gives the first correlation
$$
 \mathbb E\sum_j f(a_T(\gamma_j-U_T))=
 \left(1+\frac{2\log 2-\log(2\pi)-1}{\log T}\right)\int_{\mathbb R} f(x)\,dx
 +O_f(T^{-1}).
 \tag{3}
$$
The smooth counting increment at the endpoints has its value at $x=0$ up
to $O_f(1)$, and the counting remainders are $O(\log T)$.
[Counting formula and GUE formulation, Sections 1.1 and 5.3](https://arxiv.org/html/2311.13441v2)

Write $g_j=\gamma_{j+1}-\gamma_j$. For a fixed prime $p$, let
$b=\log p$, $z_j=e^{ib\gamma_j}$ and
$k_r=\lfloor a_T\xi_r/b+1/2\rfloor$ for $r=0,\ldots,d-1$.
For $N(T)>0$, sum over the $N(T)-d$ genuine blocks when that number is positive, taking
an empty sum otherwise. Define
$$
 C_{T,d}^{(p)}(\xi)=\frac1{N(T)}\sum_{j=1}^{N(T)-d}
       \prod_{r=0}^{d-1}(z_{j+r+1}\overline{z_{j+r}})^{k_r},
 \qquad
 F_{T,d}(\xi)=\frac1{N(T)}\sum_{j=1}^{N(T)-d}
       e^{i a_T\sum_{r=0}^{d-1}\xi_r g_{j+r}} .
$$
The product in $C$ is exactly $\exp(i b\sum_r k_rg_{j+r})$.
For each $r$, the sum of $g_{j+r}$ over these anchors is at most $T$.
The inequality $|e^{is}-e^{it}|\le|s-t|$ proves
$$
 \sup_{\xi\in\mathbb R^d}|C_{T,d}^{(p)}(\xi)-F_{T,d}(\xi)|
 \le \frac{d\log p}{2}\,\frac{T}{N(T)}.
 \tag{4}
$$
For fixed $p$ this also tends to zero when $d=o(\log T)$.
[Finite identity and uniform error](Analysis/ActualPrimeGapBlocks.lean)

Let $G^0_0,\ldots,G^0_{d-1}$ be successive forward gaps from a typical
point of the unit-intensity sine process, with its point at the origin.
The unresolved arithmetic condition, with just $p=2$, is
$$
 C_{T,d}^{(2)}(\xi)\longrightarrow
  \mathbb E_{\mathrm{sine}}^0
      \exp\!\left(i\sum_{r=0}^{d-1}\xi_r G^0_r\right)
 \quad\text{for every }d\ge1,\ \xi\in\mathbb Q^d .
 \tag{5}
$$
On paper (5) is equivalent to the full GUE hypothesis for the ordinates.
To see the unfolding step explicitly, let $B(t)=\vartheta(t)/\pi$. Stirling's
formula for the logarithmic derivative gives
$\int_0^T |B'(v)-a_T|\,dv=O(T)$, since
$\int_1^T\log(T/v)\,dv\le T$. For each fixed $r$, the genuine intervals
$[\gamma_{j+r},\gamma_{j+r+1}]$ have disjoint interiors. Replacing
$a_T g_{j+r}$ by $B(\gamma_{j+r+1})-B(\gamma_{j+r})$ therefore changes
the mean transform by $O(\|\xi\|_1 T/N(T))$.
The last $d$ blocks in a full ordinal average cost $O(d/N(T))$.
For general ordinal cutoffs, any jump of $N$ at height $y$ is at most
$N(y+1)-N(y-1)=O(\log(2+y))$, so using all occurrences through an endpoint
height also gives the same limit.

The physical transforms have Lipschitz constants at most $a_T T/N(T)$
in the $\ell^1$ frequency distance. These constants tend to $1$.
Continuity of the target transform extends (5) from rational to real
frequencies via (4). Lévy's continuity theorem gives convergence of every
joint gap vector. Taking cumulative sums of the coordinates converts adjacent
gaps into the distances to successive points used in Arias de Reyna and
Rodgers, Theorem 2(iv). Their theorem identifies this law with the GUE
correlation hypothesis. The converse follows by reversing these steps.
For $d=1$ the target cumulative distribution at $s\ge0$ is
$1+E'(s)$, with $E(s)=\det(I-\mathbf 1_{[0,s]}S\mathbf 1_{[0,s]})$,
where the operator $S$ has kernel $S(x-y)$. This follows from the first-gap
density $E''$ and $E'(0)=-1$. The values in (5) concern characters sampled at consecutive actual zero
occurrences. Equations (1) and (2) determine the law of a separate auxiliary
projection process.
[Arias de Reyna and Rodgers, Theorem 2 and Section 5.2](https://arxiv.org/html/2311.13441v2)

## References

[1] R. Lyons, Determinantal probability measures, Publ. Math. IHES 98 (2003),
167-212. https://arxiv.org/abs/math/0204325

[2] J. B. Hough, M. Krishnapur, Y. Peres, B. Virag, Determinantal Processes and
Independence, Probability Surveys 3 (2006), 206-229.
https://arxiv.org/abs/math/0503110

[3] A. Soshnikov, Determinantal random point fields, Russian Math. Surveys 55
(2000), 923-975. https://arxiv.org/abs/math/0002099

[4] H. Widom, Asymptotics for the Fredholm determinant of the sine kernel on a
union of intervals, Commun. Math. Phys. 171 (1995), 159-180.
https://arxiv.org/abs/hep-th/9405010

[5] J. Arias de Reyna and B. Rodgers, On convergence of points to limiting
processes, with an application to zeta zeros (2024 version), Section 5.1 and
Theorem 2. https://arxiv.org/abs/2311.13441

[6] J. Moller and E. O'Reilly, Couplings for determinantal point processes and
their reduced Palm distributions with a view to quantifying repulsiveness,
Section 2.1.3. https://arxiv.org/abs/1806.07347
