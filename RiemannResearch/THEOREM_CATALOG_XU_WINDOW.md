# The local formula and the remaining mixed moments

21 December 2026. Companion to [the cube-root gap calculation](THEOREM_CATALOG_CUBE_ROOT_GAP.md).
All sums over zero **copies** include the analytic order. Write $C=\sum m^2$,
$N=\sum m$ and $N^*$ for the number of distinct critical-line zeros through
height $T$. RH identifies distinct nontrivial zeros with distinct ordinates.
Our normalization of the strict primitive is $N^{-1}\sum_{u_{ij}>0}(r-u_{ij})_+$.

## Status

* **Established in Lean under RH.** The uniform local multiplicity inequality
  below, including both poles and the archimedean error. The passage from
  local residuals to finite weighted inequalities is also checked.
  The independent Fourier certificate gives $C/N<1.3206893842$ and
  $2J_T(r)>r^2-1.3206893842r$ eventually at $r=\ell^{1/3}$.
* **Conditional research reductions in Lean.** The simple-count and
  distinct-count routes to $1.29160349$, and the distinct-count improvement
  to $1.28932512$. See the open inputs below. The numerical gap between
  these and the Fourier theorem has not been closed in this project.
* **Open.** Coefficient one. The comparison at the end bounds what can
  follow from the three scalar moments, even using all real tilts.

## Local analytic estimate

The reference is Yuanda Xu, [arXiv:2611.34546v1](https://arxiv.org/abs/2611.34546v1),
Lemma 3.1. The proof uses an adaptation of the bounded-variation formulation
of Kristian Muri Knausgård et al., with [source and license](Analysis/XuWindowSources.md).
The proof in this project takes RH as a hypothesis. The archived solution's
final theorem and proof of RH are not imported.

For a measurable complex function $g$ of bounded variation supported on
$[-1/2,1/2]$ with $\int g=1$, let $\check g(y)=\int g(x)e^{2\pi ixy}\,dx$,
$\phi(u)=\psi^{-1}\int g(x)\overline{g(x-u/\psi)}\,dx$ and $0<\psi\le1$.
Set $L=\log H$ and $U=2\pi H$. Thus $L=\log(U/(2\pi))$. Write

$$
J=\frac1L\sum_{n\le H^\psi}\Lambda(n)n^{-\rho}\phi(\log n/L),\qquad
Q=1-\phi(0)/2+J.
$$

Here $\phi(0)$ is real. Let $M$ be the full sum over all nontrivial zero
locations $z$ of $m(z)|\check g(\psi(\Im z-\Im\rho)L/(2\pi))|^2$.
The corrected expression $Q_0=1-M/2+i\Im J$ has
$\Re Q_0\le1-m(\rho)/2$ by the term at $z=\rho$. It is useful for a
pointwise inequality with no loss even at unbounded multiplicity.

* [XuWindowFourier](Analysis/XuWindowFourier.lean) proves the transform,
  support and variation estimates. [XuContinuousFormula](Analysis/XuContinuousFormula.lean)
  extends the explicit formula to the continuous test by mollification.
* [XuWindowIdentity](Analysis/XuWindowIdentity.lean) proves positivity of
  the other-zero matrix and the signed identity `Mfull_sub_eq`.
  [XuWindowError](Analysis/XuWindowError.lean) estimates the two poles and
  the gamma integral. The local error before the logarithmic approximation
  is explicit in `Mfull_err`.
* [XuLocalResidual](Analysis/XuLocalResidual.lean) gives the scalar identity
  and the one-sided estimate at a zero.
  [XuUniformWindow](Analysis/XuUniformWindow.lean) bounds the error profile
  by $(2+K(3+4\pi+2\pi/\psi))/H$ throughout $H\le\gamma\le4\pi H$
  when $2\pi\le\psi\log H$. On $[U,2U]$ the gamma main term contributes
  at most $\log(2)|\phi(0)|/L$ to twice the absolute error.
  Thus `witness_comparison` controls $2|\Re(Q-Q_0)|$ and
  `xu_local_uniform` gives, uniformly for $U\le\gamma\le2U$,

$$
\Re Q(1/2+i\gamma)\le 1-m(1/2+i\gamma)/2+C_{g,\psi}/L.
$$

The archimedean error and the weight of a multiple zero have separate
estimates. No assumption on simplicity, PCC or GUE enters the local proof.

## From a smooth cover to a sharp count

For each test in a finite family use $Y=1-\zeta'M_Y$ and $R=Q_0-\zeta'M_R$.
Each test may have a different $H,\psi,g$. Weights $w_i(\rho)$ are nonnegative
and sum to at least one at every zero through $T$. Write $[P]$ for the
sum of $m(\rho) w_i(\rho) P(Y_i,R_i)$ over the family and those zero
locations. In particular $[YR]$ denotes the real cross term
$[\Re(Y\overline R)]$. [XuProjection](Analysis/XuProjection.lean)
keeps the exact identity

$$
[|Y-tR|^2]=[|Y|^2]-2t[YR]+t^2[|R|^2].
$$

At a multiple zero $\zeta'=0$. Consequently $\Re(Y-tR)\ge1+t(m-2)/2$
for $t\ge0$. The following choice of $p$ matches both order two and
order three. With $t\ge1$ and $p=(3(t+t^2/4)-1)/2$,

$$
m(1+t(m-2)/2)^2+2(p-1)(m-1)-p(m^2-m)
=(m-2)(m-3)\left(mt^2/4-(p-1)/3\right).
$$

For integral $m\ge2$ this is nonnegative. For $m=1$ the required
inequality is just positivity of a square. The quantity to cover is
$(m-1)(p(m-2)+2)\ge0$. Thus [XuDistinctCharge](Analysis/XuDistinctCharge.lean)
and `covered_collision_of_RH` give the finite bound

$$
p(C-N)\le [|Y-tR|^2]+2(p-1)(N-N^*).
$$

The simple-count version is `covered_simple_of_RH` in
[XuSimpleTransfer](Analysis/XuSimpleTransfer.lean). For the tilt from
the earlier calculation, $t=(429/250)\tau$, $\sigma=(1+t/2)^2-1$,

$$
\sigma(C-N)\le[|Y-tR|^2]+(\sigma-1)\sum_{m\ge2}m.
$$

## Inputs still open in Lean

[The numerical transfer](Analysis/XuEndpoint.lean) and the simple-count
version use explicit hypotheses. The open analytic obligations are as follows.

1. **Open.** Prove `MomentBounds mixedB mixedD` under RH. For each
   $\varepsilon>0$ and all sufficiently large $T$, exhibit a common
   cover and tests with

$$
[|Y|^2]/N\le 8/27+\varepsilon,\qquad
[YR]/N\ge B-\varepsilon,\qquad [|R|^2]/N\le D+\varepsilon,
$$

$$
 B=\frac{352643608931}{71165952000000},\qquad
 D=\frac{6735054433292025624721100070697}{1004149296300294144000000000000000}.
$$

   This needs the averaged derivative and prime-power estimates,
   including the long mixed moment, passage to the endpoint and
   construction of a common family of weights. The uniform local estimate
   and finite arithmetic of the endpoint formulas are checked.
2. **Open for the simple route.** `SimpleEstimate` is the bound
   $\limsup N^{-1}\sum_{m\ge2}m\le0.28725934$ from Xu's Theorem 1
   under RH. `cubeRoot_of_simple_estimate` gives $1.29160349$ using
   this and item 1.
3. **Open for the distinct route.** `DistinctLower` is a lower bound
   for $\liminf N^*/N$. A rate of $0.856$ suffices for
   `cubeRoot_129160349`. For `cubeRoot_128932512` the rate is
   $34302470793/40000000000$ from [Sofia de la Cerda's external
   certificate](https://www.riemannzeta.fun/submissions/distinct-shared-gram-k24-r146-v2),
   for the cumulative interval. The published receipt is external evidence.
   This repository still needs a checked provider of this bound. Both
   distinct routes also require item 1.

## Paper evaluation using the cited inputs

The derivation below uses Xu's Lemmas 2.3 and 4.3, Proposition 4.2,
Corollary 4.4 and §4.5. Use $g_8$ and the twelve $b_j$ of the
[earlier calculation](THEOREM_CATALOG_CUBE_ROOT_GAP.md).
With its covariance notation $A,V,B^{\rm cov},G,D_J$ set
$y=(8/27)V^{-1}A$, $d=V^{-1}(B^{\rm cov}+(8/27)G A)$.
Use the mollifiers given by $\zeta'M_Y=y^\top F$ and $\zeta'M_R=d^\top F$.
In particular the polynomial of $M_Y$ is $4z/3-4z^2/9$. This calculation
uses fixed coefficients at interior exponents, followed by the limit
$(\theta,\psi)\to(1/2,1)$ from below.

[XuCovariances](Analysis/XuCovariances.lean) recomputes the rational
entries from the coefficient lists of $b_Y,b_R$ and $g_8(s-1/2)$.
The polynomial written as $b$ there has taper $P(x)=b((1-x)/2)$.
Only the coefficient arithmetic is formalized in that module. The
following integral interpretation uses the moment formulas on paper.

If $g_8(s-1/2)=\sum a_i s^i$, reflection and the beta integral give
$k(u)=\sum a_i a_j(1-u)^{i+j+1}i!j!/(i+j+1)!$ on $[0,1]$.
`kernel_table` verifies all ten coefficients. Put
$f_i=1/(i+1)$, $h_i=2^{-(i+1)}f_i$ and $e_i=\mathbf1_{i=0}$.
Then the mean, derivative covariance and mixed covariance on monomials
have entries

$
 A_j=e_j/2+h_j,\qquad V_{ij}=(e_i e_j+ij h_{i+j-2})/12,
$

$
 C_{ij}=f_i A_j-e_j(f_{i+1}+f_{i+2})/2-h_{i+j}/2+f_j h_{i+j+1}-h_i h_j.
$

The term with $ij=0$ vanishes. The mixed entry pairs $u^i$ in $k$ with
$u^j$ in the taper restricted to $[0,1/2]$. This follows by splitting
the integral for $B^{\rm cov}$ at one half. The prime-power mean before
the offset is $-\sum k_i f_{i+1}$ and its variance is
$\sum k_i k_j f_{i+j+1}$ minus the square of that mean.
`residual_table` and `residual_constants` check the resulting three
values over the rationals and their casts to the reals.

With probability weights proportional to a nonzero smooth square on
$(U,2U)$ the raw detector matrix is $V+AA^\top$. Its product with $y$
is $A$, since $A^\top V^{-1}A=19/8$. Its product with $d$ is the raw
detector column against $Q$, namely $B^{\rm cov}+A\mathbb E Q$ in the
real inner product. Taking the Schur complement therefore gives the
residual entries $8/27$, $B=(8/27)G$, $D=D_J+(8/27)G^2$. The uniform
comparison and Cauchy–Schwarz allow $Q_0$ in these averages because
$Q-Q_0$ is real and uniformly $O_{g,\psi}(1/\log H)$.

For a sharp cutoff, first work on a fixed compact subinterval of
$(0,\infty)$ in $\gamma/T$. A smooth partition by squares subordinate
to finitely many rescaled intervals $(a,2a)$ can be chosen to sum to
one on that compact interval and at most one everywhere, by dividing
bumps by their joint Euclidean norm and using a smooth cutoff.
The limiting weighted counts follow from Riemann–von Mangoldt.
At the upper boundary $T$, keep the scales of the bumps meeting that
boundary fixed and dominate their discarded tails by a smooth square
on a strip of relative length $O(\eta)$ at each of those scales. The
two squared norms cost $O(\eta)$ there by the same fixed-weight
formulas, taking the height limit first. The cross term obeys
$2|\Re(Y\overline R)|\le |Y|^2+|R|^2$. One can use a single bump on
a neighborhood of the boundary. Thus clipping the sums to the target
interval changes these normalized entries by $O(\eta)$.

Repeat on successive dyadic blocks, using the same finite patterns,
allowing overlaps only within strips of relative width $O(\eta)$.
Each fixed exponent choice and strip width has a common threshold for
the finitely many patterns. Geometric summation bounds the total strip
cost by $O(\eta)N$. Below the threshold a single fixed test on finitely
many zeros costs $O(1)$. Choose the exponent pair near the endpoint
and the strip width small, then take $T$ sufficiently large to obtain
the three required one-sided estimates. This is a paper argument. In
particular, no assertion of a uniform mixed moment for shrinking
supports has been used.

Putting $E(t)=8/27-2tB+t^2D$, the distinct-count route gives

$$
\limsup C/N\le1+\frac{E(t)+2(p-1)(1-\kappa)}{p}.
$$

With $t=3291/2000$, $p=95476043/32000000$ the right side is
$1.29140176246\ldots$ at $\kappa=0.856$ and $1.28932511652\ldots$ at
the stronger external rate. The simple route instead gives
$1.29160348498\ldots$ with the tilt above. The Lean transfers use
$\varepsilon=10^{-11}$ and strict rational slack at each normalization.

## Why a new estimate is needed for 1

Consider synthetic fractions $q_2=5519582981/20000000000$,
$q_3=266919339/40000000000$ of copies at double and triple zeros,
and $q_1=1-q_2-q_3$ at simple zeros. The distinct fraction equals
the external rate above. The simple fraction exceeds $0.715$ and
the collision ratio is $1+q_2+2q_3=1.289325116$.
For **every** real $x,y$,

$$
 q_2 x^2+q_3(x+y/2)^2\le (8/27)x^2-2Bxy+Dy^2.
$$

The left side uses $Y=1,R=0$ at doubles and $Y=1,R=-1/2$ at triples.
The remaining quadratic is positive definite, so it can be supplied
by a pair of real random variables on the simple copies.
`compatible_shares` and `compatible_moments` check the fractions
and the inequality by completing a square. This concerns the scalar
quadratic data and the two proportion lower bounds only. It does not
realize a zeta zero sequence. Retuning the scalar combination of these
two residuals therefore cannot deliver coefficient one.
