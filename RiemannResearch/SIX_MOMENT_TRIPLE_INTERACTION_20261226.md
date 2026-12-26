# Why six moments do not force the higher correlations in a general point process

This is a **point-process** separation argument. It does not produce
alternative zeta ordinates or establish a logical independence result
about any zeta or L-function hypothesis.

There exists a stationary simple point process on the line which has

* exactly the first and second factorial moment measures of the intensity-one sine process,
* the sine correlations at every order on the restricted tests in
  [Lagarias and Rodgers, Theorem 2.4](https://arxiv.org/abs/1905.12123),
* uniformly bounded local moments of every fixed order, and
* strictly less third factorial mass than sine on some open set of distinct triples.

We give the construction here. The file
[TripleInteraction.lean](Analysis/TripleInteraction.lean) checks the
nonnegativity, the cancellation of a marking denominator and the finite
Fourier cancellation used below. The construction, estimates for the
density and passage to the limit are on paper.

## A marked projection process

Take the circle of length $N$, an integer. Use $N$ labeled particles
with baseline density
$$
 \frac{1}{N!}D_{N,N}(x),\qquad
 D_{N,k}(x)=\det[K_N(x_i,x_j)]_{1\le i,j\le k},\qquad
 K_N(x,y)=N^{-1}\sum_{r=0}^{N-1}e^{2\pi i r(x-y)/N}.
$$
By orthogonality this is a rank-$N$ projection with unit diagonal.
Integrating one variable in $D_{N,k}$ gives $(N-k+1)D_{N,k-1}$ by
expanding the determinant and using the projection identity. Hence the
density integrates to one and the factorial densities are $D_{N,k}$.
The Gram bound gives $0\le D_{N,k}\le1$. In each variable separately
the determinant only uses integer harmonics of absolute value below $N$.
For fixed $k$ these densities converge locally uniformly to the sine
determinants $D_k$, by the geometric series formula with a diagonal phase.

Choose a real Schwartz function $h$ whose Fourier transform is smooth,
even, nonnegative, supported in small neighborhoods of $\pm4,\pm8$ and
strictly positive around those four points. Use Fourier phase $2\pi i$.
Then $\int h^3>0$ by convolution at $4+4-8=0$. Let $h_N$ and $v_N$ be
the periodizations of $h$ and $|h|$ with period $N$. Each Fourier
coefficient of $h_N$ at $|m|\le3N$ is zero. For a grid origin
$U$ uniform on $[0,1)$ put
$$
 H_r(x)=\theta h_N(x-U-r),\qquad w_r(x)=\theta v_N(x-U-r),\qquad
 r=0,\ldots,N-1 .
$$
Choose $\theta>0$ small independently of $N$ so $\sum_r w_r(x)\le1$.
This is possible by boundedness of the period-one sum of $|h|$.
Given the particles, assign independent labels, with probability $w_r(x)$
for label $r$ and the remaining probability for a dummy label. For a
fixed assignment write $G_r$ for the set of indices assigned to $r$.
Multiply the joint density including the assignment probabilities by
$$
 \prod_{r:|G_r|=3}\left(1-\prod_{i\in G_r}
                  H_r(x_i)/w_r(x_i)\right).
$$
The dummy label is excluded. Ratios at zero weight are defined to be zero.
All factors lie in $[0,2]$. Averaging over the origin makes the resulting
unlabeled law stationary on the circle since integer shifts permute the labels.

## Which terms survive

Fix an assignment and expand the product over subsets of active labels.
For a selected triple its three weight factors cancel, leaving three $H_r$
factors. All other marking weights depend separately on the corresponding
particles. Expand the baseline determinant and an exponential test into
individual monomials with integer frequencies $b_i,t_i$. If
$|t_i|\le2N$, a selected particle at $i$ integrates to zero, since
$|b_i+t_i|<3N$. One such particle in each active triple suffices to kill
every nonempty selection. In particular this holds for

1. any test monomial in the full frequency box $|t_i|\le2N$,
2. any test of at most two coordinates, with no frequency restriction, and
3. the constant function.

These are the algebraic steps in `band_cancellation` and `pair_cancellation`.
Thus the tilt is normalized, all pair marginals are unchanged and the
specified band tests coincide exactly. For arbitrary tests of $k$ observed
coordinates any selection involving an unobserved index vanishes by
integration in that index. What survives after grouping the expansion
is just the product over active triples entirely contained in the observed
indices. Its value is between $0$ and $2^{\lfloor k/3\rfloor}$. Consequently
the tilted factorial densities satisfy
$$
 0\le D'_{N,k}\le 2^{\lfloor k/3\rfloor}D_{N,k}.
$$

## A strict third-order deficit

For three observed points the only possible surviving nonempty selection
consists of exactly that triple. Given their distinct positions $x$,
write $\mathbb E_x$ for the baseline conditional distribution of the
remaining particles. Then
$$
 D'_{N,3}(x)=D_{N,3}(x)
 \left(1-\mathbb E_U\sum_r\prod_{i=1}^3 H_r(x_i)
              \mathbb E_x\prod_{j>3}(1-w_r(X_j))\right).
$$
The last expectation differs from one by at most $\theta\|h\|_1$,
since the conditional intensity $D_{N,4}(x,y)/D_{N,3}(x)$ is at most
one by Gram projection. Averaging the sum over $U$ integrates the center
over a whole period. The subtracted quantity is
$$
 \theta^3\int_0^N\prod_{i=1}^3 h_N(x_i-u)\,du+O_h(\theta^4).
$$
The error is uniform by the bounded periodized sup norms and the period
$L^1$ bound. The integral converges locally uniformly to
$\int_{\mathbb R}\prod_i h(x_i-u)\,du$ by Schwartz decay, using a
centered fundamental interval. This limit is positive near equal
coordinates. Fix a small open box there with compact closure avoiding
all diagonals. $D_3$ has a positive minimum on that closure by linear
independence of distinct exponentials on an interval. Choose $\theta$
small enough and then $N$ large. Throughout that box $D'_{N,3}$ lies
strictly below $D_3$ by a uniform positive amount.

## The limit on the line

Use representatives in $(-N/2,N/2]$. Bounded expected counts on each
compact interval give tightness of the counting measures in the vague
topology (choose count bounds on a compact exhaustion with summable
exceptional probabilities). Take a weakly convergent subsequence. Local
translation invariance follows from circle stationarity as the boundaries
recede. For fixed compact windows, the factorial bounds above give uniform
integrability of all fixed powers of the counts. Tested factorial sums on
continuous compact probes therefore pass to the limit, using
inclusion-exclusion on equal labels for continuity. Pair density $D_2$
assigns zero mass to the diagonal, so the limit is simple. The uniform
third-order deficit persists on the chosen box.

For a Schwartz test with Fourier support in $[-2,2]^k$ periodize in each
coordinate. Its circle frequencies lie in the verified box. The error
from all other period copies is bounded by $2^{\lfloor k/3\rfloor}$
times the absolute test integral outside the centered cube and tends
to zero. The same bound gives convergence for Schwartz probes by
truncation. The resulting stationary correlation differences have Fourier
support on $\sum_i\xi_i=0$. They vanish in the open box $(-2,2)^k$,
so they vanish against all restricted tests of Theorem 2.4, by the support
condition there and approximation by compact Fourier cutoffs.

Every six-moment expression depends only on the first two factorial
measures. In particular this process passes the sine six-moment thresholds
in the [dyadic criterion](THEOREM_CATALOG_HARDY_DESCENDANTS_20261226.md),
by the two-penalty estimate in the
[six-moment note](THEOREM_CATALOG_SIX_MOMENT_20261226.md).
On the deficient triple box the probability of three odd counts is at
most the expected product of the three counts. After division by cell
volume the strict third-order deficit remains. This isolates the need
for additional information about actual zeros at orders three and up.
