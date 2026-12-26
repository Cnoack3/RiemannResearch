# Pareto and Mellin observations of the prime subspace

Let \(H=\ell^2(\mathbb N_{\ge1},w)\), \(w_n=1/(n(n+1))\) and
\(g_p(n)=\{n/p\}\). We use the complexification of the real Pareto space.
For \(s=1/2+it\) the Nyman–Beurling step-function realization followed by
Mellin–Plancherel gives
\[
 (Uf)(t)=\int_1^\infty f(\lfloor y\rfloor)y^{-s-1}\,dy,\qquad
 Ug_p(t)=\frac{\zeta(s)}{s}(p^{-1}-p^{-s}).
\]
The integral for general \(f\) is understood in the \(L^2\) sense. With
\(u=\log y\), Fourier–Plancherel gives \(\|Uf\|_{L^2(dt/(2\pi))}^2
=\sum_n w_n|f(n)|^2\). This makes \(U\) unitary onto its closed range.

## Lean declarations

| Module | Declarations | Scope |
| --- | --- | --- |
| [MellinMovingHeight](Analysis/MellinMovingHeight.lean) | `mellin_avoids_countable_image`, `count_mean`, `movingHit_eq_probability`, `movingHit_bound`, `zeroHit_positive`, `moving_gap`, `mellin_gap` | Countable-image obstruction for the project's positive finite-rank Mellin law and an unconditional unit-window probability separation for subcritical global ranks |
| [PrimeMellinWindowMass](RH/PrimeMellinWindowMass.lean) | `scaledGenerator_weak`, `scaledGenerator_modulus`, `scaledGenerator_window` | Unconditional weak limit, uniform envelope estimate and window lower bound |
| [OneSidedSineTests](Analysis/OneSidedSineTests.lean) | `conditionI_iff_lower_and_covers` | Unconditional equivalence. Its use to establish GUE is a conditional research reduction |

**Lean obligations.** `LowerSineTests` is open. `UpperSineCovers` has the external argument below and is open in Lean. The fixed-center Mellin correlation limit has not been formalized here. No form of GUE is registered as established.

## Which observable is preserved?

Let \(P\) project onto a finite prime span and \(Q=UPU^*\). Both define
projection DPPs. Let \(A\) be an integer window and \(W\) a frequency
window. On the finite space \(PH\), the two count generating functions are
\[
 \det(I+(z-1)P1_A P),\qquad
 \det(I+(z-1)PU^*1_W UP).
\]
Here indicators are multiplication operators. Unitarity transports
\(1_A\) to \(U1_AU^*\). There is no general identity with \(1_W\).
Indeed, the finite Mellin density is absolutely continuous while a
deterministic function of a finite integer configuration has countable
range. Even at rank one, the generator at 2 gives an odd integer with
mass \(w_n/\log 2\), whereas its Mellin observation has a density.

## All prime modes at fixed scale

There is a direct obstruction to local trace class, independent of RH.
Write \(v_p=\sqrt p\,g_p\). The terms \(n<p\) give
\(p\sum_{n<p}w_n |g_p(n)|^2\le 1\), and the tail contributes at most
\(p\sum_{n\ge p}w_n=1\). For fixed \(n\) the coordinate tends to zero.
Density of the finitely supported vectors gives \(v_p\rightharpoonup0\).
On any bounded interval \(W\) of positive length, writing \(E(t)=\zeta(s)/s\),
\[
 \|1_W Uv_p\|^2
 =\int_W |E(t)|^2 |p^{-1/2}-e^{-it\log p}|^2\,\frac{dt}{2\pi}
 \longrightarrow\int_W |E(t)|^2\,\frac{dt}{2\pi}>0.
\]
The last inequality follows from isolated zeros. If \(Q\) now projects
onto the entire transformed prime span, then \(1_WQ\) cannot be compact,
since it acts on the weakly null sequence \(Uv_p\) as restriction.
Consequently \(1_W Q 1_W=(1_WQ)(1_WQ)^*\) cannot be trace class. The
ordinary locally trace-class DPP construction fails on this unscaled line.
On the discrete integer space every finite-window compression is finite rank.

## Two distinct limits

1. Fix a regular center \(c\) on the Mellin line and let the prime cutoff
   \(N\) grow. The proposed microscopic sine limit uses
   \(x=(t-c)\log N/(2\pi)\). The zero-centered reduced Palm law uses
   a different observation. Neither statement makes the center grow with \(N\).
2. Draw a **global** cloud of \(r(T)\) real points, independently of one
   uniform height in \((T,2T)\). At scale \(L_T=\log T/(2\pi)\), a point
   \(x\) hits the window \((0,1]\) for heights in
   \([x-1/L_T,x)\cap(T,2T)\). The hit probability is at most
   \(r(T)/(TL_T)\). This tends to zero for \(r(T)=o(T\log T)\).
   It includes the prime cutoff \(N=T\) and the full integer cutoff \(N=T\).

For actual zero labels the same random-height count \(X_T\) has
\(\mathbb E X_T\to1\) and \(\mathbb E X_T^2\le C\) for large \(T\).
With \(D=4(C+1)\), \(X_T\le D\min(1,X_T)+X_T^2/D\), so the actual
hit probability eventually exceeds or equals \(1/(4D)\). This separates
the two moving observations with a bounded test. It does not decide the
fixed-center comparison with the random-height zero law.

## A one-sided route to the fixed-center comparison

Let \(A_{k,T}(f)\) be the mean over one uniform dyadic height of the
sum of \(f\) over ordered distinct zero labels in unfolded coordinates.
Let \(S_k(f)\) be the integral against the determinant of
\(\operatorname{sinc}(\pi(x_i-x_j))\), with \(\operatorname{sinc}(u)=\sin(u)/u\).
Write \(R_T(f)=A_{k,T}(f)-S_k(f)\), suppressing \(k\).

The verified criterion uses two conditions for each \(k\ge2\).

* For each nonnegative continuous compact test \(h\),
  \(\liminf_T R_T(h)\ge0\).
* Given a real continuous compact test \(f\) and any \(\varepsilon>0\),
  choose a continuous compact \(g\ge |f|\) with
  \(R_T(g)\le\varepsilon\) eventually.

Then \(g\pm f\ge0\), so \(|R_T(f)|\le 2\varepsilon\) eventually.
The converse follows by taking \(g=|f|\). Order one is unconditional.
The project uses a zero-based index so order \(k\) has Lean index \(k-1\).

### How the classical restricted-support result supplies the upper condition on paper

For a fixed order choose a nonzero inverse Fourier transform \(u\)
of a smooth compactly supported bump in a sufficiently small interval
about zero. Pick \(a\) outside the countable difference set of the
real zeros of \(u\), and write
\[
 b(x)=|u(x)|^2+|u(x-a)|^2,\qquad B(x_1,\ldots,x_k)=\prod_j b(x_j).
\]
This is strictly positive, Schwartz, and its Fourier support can be
kept inside \(\sum_j |\xi_j|<2\). We only require an upper
bound for compact truncations of \(B\). This matters because the published
band-limited theorem uses a slightly different unfolding.

Choose \(M\) with \(MB\ge |f|\) on the compact support of \(f\).
Take \(0\le \chi_R\le1\) continuous, compactly supported, and equal to
one on an increasing exhaustion by boxes containing that support.
Set \(g=M\chi_R B\). In the coordinates of Lagarias and Rodgers,
Theorem 2.4, the positions are \(\theta(\gamma)=\gamma\log|\gamma|/(2\pi)\).
Let \(F(u)\ge0\) sum \(B\) over the tuples of these positions translated by
\(u\). Their theorem under RH gives \(\int_Y^{2Y}F(u)\,du=Y(S_k(B)+o(1))\).
Geometric summation gives \(\int_0^Y F(u)\,du=Y(S_k(B)+o(1))\), since
\(F\) is locally integrable by Schwartz decay and the zero count. Thus
\[
 \int_{\theta(T)}^{\theta(2T)} F(u)\,du = T L_T(S_k(B)+o(1)).
\]
On the fixed support of \(g\), the mean value theorem gives
\(\theta(\gamma)-\theta(t)=L_T(\gamma-t)+O_R(1/\log T)\) uniformly for
\(T\le t\le2T\). Strict positivity on compact sets and uniform continuity
give \(g((L_T(\gamma_i-t))_i)\le (1+o_R(1)) M
 B((\theta(\gamma_i)-\theta(t))_i)\) on the support and trivially off it.
Use \(u=\theta(t)\), with \(\theta'(t)/L_T\to1\) uniformly. It follows that
\[
 \limsup_T R_T(g)\le M S_k((1-\chi_R)B).
\]
This tends to zero by the sine Gram bound and integrability.
Choose \(R\) first, then \(T\). No uniform extension in Fourier support
is needed. This use of a published theorem is external
to the Lean criterion.

**Open.** Prove the lower inequality for unrestricted nonnegative tests
at every order. If a fixed regular Mellin sample has local sine correlation
limits, its limiting tests can replace \(S_k\) in this inequality. Neither
the Hilbert isometry nor the restricted-support theorem supplies it.
Arias de Reyna and Rodgers, Theorem 2, then identifies convergence of
correlations with convergence in distribution in the zeta setting.

### A bounded Hardy sign criterion on paper

There is a more concrete equivalent lower test. For \(\delta=2^{-m}\) let
\(I_m(x)=(a_m(x),b_m(x)]\) be the dyadic cell containing \(x\). For fixed
\(k\ge2\) and almost every \(x\in\mathbb R^k\) with distinct coordinates,
it suffices, under RH, to prove
\[
 \liminf_{m\to\infty}\delta^{-k}\liminf_{T\to\infty}
 \frac1T\int_T^{2T}\prod_{j=1}^k
 \frac{1-\operatorname{sgn}\big(
 Z(t+a_m(x_j)/L_T)Z(t+b_m(x_j)/L_T)\big)}{2}\,dt
 \ \ge\ \det[S(x_i-x_j)]_{i,j\le k},
\]
where \(Z\) is the real Hardy function and \(S(u)=\sin(\pi u)/(\pi u)\)
with \(S(0)=1\). The average is over one common physical translation.
The endpoint-zero heights have measure zero. Under RH each factor detects
an odd number of zero occurrences in its cell by the local sign change of
a real analytic function. Multiplicities are counted, so simplicity is
unnecessary here.

**Sufficiency.** Let \(h\ge0\) be continuous and supported inside a fixed
box with integer endpoints. On each ordered product of distinct cells
use the infimum \(h_m\) of \(h\) over the product. Set \(h_m=0\) on
products with repeated cells. Since an odd count is at least one and the
cells are disjoint, the weighted sum of the products of odd indicators
is bounded by the ordered factorial test on each configuration. Take the
height liminf at fixed mesh. There are finitely many terms. Equivalently,
\[
 \liminf_T A_{k,T}(h)\ \ge\
 \int h_m(x)\delta^{-k}\liminf_T
 \mathbb P_T(\text{all selected counts odd})\,dx .
\]
The integrand is nonnegative, constant on each product of cells, and
\(h_m\to h\) off the diagonals. Fatou in the mesh gives the required lower
estimate. No uniformity in \(x\), or exchange of height and mesh limits,
is required.

**Necessity.** Convergence in law to the sine process gives convergence
of the bounded joint parity probabilities at each fixed mesh since the
limiting process almost surely misses the endpoints. For distinct cells
and counts \(n_j\),
\[
 0\le\prod_j n_j-\prod_j\mathbf 1_{n_j\ {\rm odd}}
 \le\sum_i n_i(n_i-1)\prod_{j\ne i}n_j.
\]
This follows by telescoping and \(0\le n-\mathbf 1_{n\ {\rm odd}}\le n(n-1)\).
The sine expectation of the right side is at most \(k\delta^{k+1}\)
by the unit Gram bound at order \(k+1\). The expectation of the first
product is the integral of the sine determinant over the product of cells.
Divide by \(\delta^k\) and use continuity. This gives equality in the
displayed criterion. The lower estimate for the actual Hardy sign products
is open. This argument is external to the Lean verification.

### References and verification scope

* [Bagchi, discrete Nyman–Beurling realization](https://arxiv.org/abs/math/0607733).
* [Lyons, Determinantal Probability](https://rdlyons.pages.iu.edu/pdf/icm.pdf), §§2–3, for the two DPP constructions.
* [Lagarias and Rodgers](https://arxiv.org/abs/1905.12123), Theorem 2.4, for the restricted-support input and the limitations of such tests.
* [Arias de Reyna and Rodgers](https://arxiv.org/abs/2311.13441), Theorem 2, for the distributional interpretation.

The Lean modules cover the indicated finite-sample obstruction, the weak
and local mass estimates and the equivalence with the two test conditions.
The infinite projection argument, the use of external restricted-support
results and the passage to the point-process law above are paper arguments.
