# Prime-orbit covariance and the Hilbert–Pólya spectrum

The input is the multiplicity-weighted empirical law of actual zero ordinates
in [61692002](https://github.com/Cnoack3/RiemannResearch/commit/61692002115ff281a0676876b347c08a72ba798f).
The perturbation question and the proposed second variation came from Christian Noack.
All limits below are for a fixed profile and a fixed positive Haar level.

## Which normalization gives the response?

Write $i=(p,k)$ for the coordinate with frequency $(k+1)\log p$. Put
$D=\operatorname{diag}(d_i)$, $d_i=|h_i|^2$, $E_T=C_T-D$, $L=\log T$,
$t=1/L$ and $F_T=L E_T$. The diagonal of $E_T$ vanishes exactly,
even for the probability used when the cutoff is empty. The count-normalized
estimate controls $(N(T)/T)E_T$. If $W$ is the sum of the committed
weighted entry masses, $a_T=T\log T/N(T)$ and $r_T$ is the repository's
horizontal log rate, the operator limit $B=2\pi C$ satisfies eventually

$$
 \|F_T-B\|\le |a_T|\,|K r_T|\sqrt W+|a_T-2\pi|\,\|C\|.
$$

The operator is compact and self-adjoint. Its only possible nonzero entries are

$$
 B_{(p,k),(p,l)}
 =-h_{p,k}\overline{h_{p,l}}\,\log p\,p^{-|k-l|/2},\qquad k\ne l .
$$

The factor $2\pi$ has already been absorbed into this formula.
The estimate separates the arithmetic error from the zero-count normalization.
No second-order FMZ theorem is required.

The operator here equals the one assembled by absolute entry summation in
[the nuclear response calculation](Analysis/PrimeOrbitCovarianceMass.lean).
The checked bridge `canonical_response` in
[PrimeOrbitResponseBound](Analysis/PrimeOrbitResponseBound.lean) proves this
identification under the squared-entry summability hypothesis. The bound
`responseOperator_norm_le` gives $\|B\|\le b:=4\|h\|^2$. The weighted
square sum used here can be strictly weaker than the absolute weighted
sum in [the trace-norm rate](Analysis/PrimeOrbitCovarianceTraceRate.lean).
For instance on powers of a fixed prime take amplitudes $(k+1)^{-3}$.
The fourth-moment test below sums a multiple of $(k+1)^{-2}$ at infinity.
Holding the other coordinate fixed, the nuclear weight has a harmonic tail.
This distinction matters for the operator-norm perturbation theorem.

## The simple level

For $d=d_i>0$ with multiplicity one let $P$ be its spectral projection
and let $R$ have diagonal $1/(d-d_j)$ off that level and zero on it.
Take $M>0$ bounding $\|R\|$. Such an $M$ exists since the masses are summable.
For any eigenvalue $\lambda=d+\delta$ of $A=D+E$ in the simple window
with $M(\|E\|+|\delta|)\le1/2$ and $E_{ii}=0$, normalize its eigenvector
to $e_i+y$ with $y_i=0$. The exact elimination gives

$$
 \delta=(Ey)_i,\qquad y-REe_i=R(Ey-\delta y).
$$

Consequently $\|y\|\le 2M\|E\|$ and
$|\delta-(ERE)_{ii}|\le4M^2\|E\|^3$.
The window theorem supplies the actual unique simple branch. With
$\epsilon_T=\|F_T-B\|$ the scaled error is at most

$$
 \left| L^2(\lambda_i(T)-d_i)-\sum_{j\ne i}\frac{|B_{ji}|^2}{d_i-d_j}\right|
 \le 4M^2 t \|F_T\|^3 + M(\|F_T\|+\|B\|)\epsilon_T .
$$

Both terms tend to zero. The series is absolutely summable. The first variation
is zero. The sign at the largest simple mass is nonnegative and is strictly
positive if another power of the same prime is active. Lower levels can have
both signs. Constants can diverge as the level approaches zero.

## Multiple levels

Let $P$ project onto the full level $d>0$ and compress $B$ to $P H$.
The compression is a finite self-adjoint operator. For each fixed slope $\mu$
put

$$
 w_T=\epsilon_T + t(\|F_T\|+|\mu|)M\|B\|+t .
$$

The direct sum of empirical eigenspaces in the closed disk of radius $tw_T$
around $d+t\mu$ eventually has exactly the dimension of
$\ker(PBP-\mu I)$ on $PH$. Here $w_T\to0$. The last $t$ gives strict
slack in the residual argument. Each slope is counted with its multiplicity.
For clarity, the following exhaustion argument is a consequence on paper
of the individual Lean rank comparisons. The finite collection of distinct
slope windows eventually separates.
The whole cluster injects into $PH$ for a fixed sufficiently small radius,
so the slope windows exhaust the cluster.

For a finite-height sufficient condition let $G$ bound the inverse of
$PBP-\mu I$ on the orthogonal complement of its kernel inside $PH$.
The quantity $\ell_T=Mt(\|F_T\|+|\mu|+w_T)$ bounds the relative norm
outside $PH$ for every vector in the empirical slope window.
The theorem `split_rank` gives equality of ranks whenever

$$
 \ell_T+G(w_T+\epsilon_T+\|B\|\ell_T)<1 .
$$

The lower comparison uses $x+tRBx$ for a compressed eigenvector $x$.
The upper comparison projects the empirical window onto $PH$ and then
onto the slope eigenspace. This gives a result even when a slope repeats
or equals zero. A zero slope at a repeated level does not justify the
simple second-variation formula there.

## Sparse profiles worth using

A sufficient condition is
$\sum_{p,k}d_{p,k}(1+(k+1)\log p)^4<\infty$.
Indeed the entry word's height is at most the product of the two individual
heights. Cancellation at the same prime can only decrease the height.
Every finitely supported profile qualifies.

| Active coordinates | Information obtained |
| --- | --- |
| At most one power per prime | $B=0$. Every simple positive branch has shift $o(t^2)$. |
| Two powers at prime $p$, masses $a\ne b$, separation $m$ | For globally simple levels, the two quadratic coefficients are $ab(\log p)^2p^{-m}/(a-b)$ and its negative. |
| An isolated equal-mass pair at $p$ | The two slopes are $\pm a\log p\,p^{-m/2}$. An equal pair on distinct primes has two zero slopes. |
| Equal mass on $n$ consecutive powers at $p$ | The compression is unitarily similar to $a\log p(I-K_n)$ with $(K_n)_{kl}=p^{-|k-l|/2}$. Diagonal phase changes remove all profile phases. |

The following infinite examples and matrix evaluations are direct consequences
on paper. The individual asymptotic summations are not separate Lean declarations.

* For two fixed powers per prime, choose masses $p^{-s}$ and
  $c p^{-s}$ with $s>1$ and $0<c<1$. The fourth moment is finite by
  comparison with the integer series. For simple levels exclude the countable
  set of $c$ giving cross-prime coincidences. The upper coefficient is
  $\frac{c}{1-c}p^{-s-m}(\log p)^2$. With $c=1$ distinct primes still
  have distinct positive levels, and the two slopes at $p$ have magnitude
  $p^{-s-m/2}\log p$. These are fixed-prime limits.
* At a single prime take $d_k=a q^k$ with $0<q<1$. The fourth moment
  converges by geometric decay. Splitting the sum above and below $k$ gives

$$
 a q^k(\log p)^2
 \left(\sum_{m\ge1}\frac{q^m p^{-m}}{1-q^m}
       -\sum_{m=1}^{k}\frac{p^{-m}}{1-q^m}\right).
$$

  In particular the ratio of this coefficient to $d_k$ tends to
  $-(\log p)^2/(p-1)$ as $k\to\infty$ `after` taking the height limit.
  No exchange of limits is used.


### Explicit arithmetic error budget

Set $W=\sum_{i,j}\operatorname{weightedEntryMass}(h)_{ij}$, $b=4\|h\|^2$ and
$$
 \eta_T=|a_T|\,|K r_T|\sqrt W
       +|a_T-2\pi|\,\frac{b}{2\pi},
 \qquad
 r_T=\frac{(\log\log T)^2}{\log T}.
$$
The theorem `canonical_response_error` proves
$\|F_T-B\|\le\eta_T$ eventually, and `responseError_tendsto_zero`
proves $\eta_T\to0$. No unnamed operator norm remains in this budget.
The constants and thresholds are existential; no numerical starting height
is claimed.

The theorem `actual_simple_quantified` in
[PrimeOrbitSpectralRates](Analysis/PrimeOrbitSpectralRates.lean) supplies an
actual real, unique simple branch and proves
$$
 \left|L^2(\lambda_i(T)-d_i)-\kappa_i\right|
 \le \frac{4M^2}{L}(b+\eta_T)^3+M(2b+\eta_T)\eta_T,
 \qquad
 \kappa_i=\sum_{j\ne i}\frac{|B_{ji}|^2}{d_i-d_j}.
$$
Thus the error after subtracting $d_i+\kappa_i/L^2$ is bounded by
$4M^2(b+\eta_T)^3/L^3+M(2b+\eta_T)\eta_T/L^2$.
The theorem `simpleError_tendsto_zero` verifies that the scaled error tends
to zero. The original exact Schur identities remain the primary equalities.

For a repeated level, `actual_width_quantified` bounds the existing
normalized window width by
$$
 w_T\le\eta_T+\frac{M b(b+\eta_T+|\mu|)+1}{L}.
$$
The physical eigenvalue-window radius is $w_T/L$. This statement uses the
same `split_rank` multiplicity theorem and its finite-height smallness test.
A zero first-order compression does not give a second-order repeated-level
law: the within-level off-diagonal arithmetic remainder may still dominate
$1/L^2$.

### Coefficient signs and finite cancellation

The module [PrimeOrbitCoefficientSigns](Analysis/PrimeOrbitCoefficientSigns.lean)
proves the exact antisymmetry
$\operatorname{secondTerm}(i,j)=-\operatorname{secondTerm}(j,i)$ and its finite
double-sum cancellation. It also proves that $\kappa_{p,k}\ge0$ whenever
$d_{p,k}$ is maximal within its own prime block, with no ordering assumption
on other primes. At a strict positive maximum and with the already verified
coefficient summability,
$$
 \kappa_{p,k}=0
 \quad\Longleftrightarrow\quad
 h_{p,l}=0\ \text{for every }l\ne k .
$$
Every additional active power gives strict positivity. These declarations
do not justify summing the coefficient series over all eigenvalues:
the inverse-gap constants can grow near zero.

### Simple splitting of an equal-mass pair

For a level supported on exactly two coordinates with a nonzero response
between them, [PrimeOrbitPairSplitting](Analysis/PrimeOrbitPairSplitting.lean)
proves `pair_slope_finrank` and `pair_slopes_simple`.
Both opposite compressed slopes have eigenspace dimension one.
`actual_two_simple_windows` transfers those dimensions to the actual
empirical windows, and `actual_two_simple_eigenvalues` produces the unique
simple eigenvalue in each window, together with its error bound.

For two powers of the same prime with common positive mass $d$, the
magnitude of the slope is $a=d\log p\,p^{-|k-l|/2}>0$.
The centers are $d\pm a/L$, and the radii are $o(1/L)$, so the two windows
are eventually disjoint. This final separation follows directly from
the positive slope and the two width limits; it is not a claim of
uniform separation when the prime or the profile changes with height.

## Consequence for the Hilbert–Pólya candidate

The pair experiment reads the prime-power interaction from an eigenvalue
shift. At equal mass, dividing the absolute slope by the mass measures
$\log p\,p^{-m/2}$. The ratio for separations $m+1$ and $m$ is $p^{-1/2}$.
Changing the magnitudes of the profile changes the Haar spectrum at will
within the summability constraint. Neither this freedom nor these prime
interactions give spectral coverage of the zeros.

The [bounded-operator obstruction](RH/HilbertPolyaProjectionObstruction.lean)
applies directly to $D$, $B$ and every $C_T$. Their bounded spectra cannot
contain all transformed zeros $(\rho-1/2)/i$. The samples retain only ordinates and occurrence counts. Moving real parts while preserving both
leaves every sample unchanged.

For an infinite positive support, on its closed span, one can instead form
the diagonal inverse of $D$ on the dense domain
$\{x:\sum_i |x_i|^2/d_i^2<\infty\}$. This inverse is self-adjoint and
unbounded. Its eigenvalues $1/d_i$ are prescribed by the profile.

There is a stronger obstruction. Suppose a trace-class operator $K$ has
orthonormal modes for the reciprocals of the positive zero ordinates,
counted with multiplicity. For the first $N(T)$ such modes,

$$
 \|K\|_1\ \ge\ \sum_{j\le N(T)}\operatorname{Re}\langle v_j,Kv_j\rangle
 \ \ge\ \frac{N(T)}T\ \sim\ \frac{\log T}{2\pi}.
$$

The Lean theorem `no_reciprocal_prefix` only needs a diagonal floor
of $1/T$ for those modes, and allows the orthonormal family to vary with $T$.
It excludes the direct inverse model even after restricting to the positive
support. The argument uses the occurrence count. It does not give the same
conclusion for a model that discards multiplicities.

The obstruction is specific to the reciprocal scale. A transform such as
$(1+H^2)^{-1}$ of an unbounded self-adjoint $H$ passes this growth test,
since the ordinate count gives a summable inverse-square tail by dyadic
summation. A compact transform would still need an independent arithmetic
identification, for instance a determinant identity with $\Xi(z)/\Xi(0)$ that includes
every zero with multiplicity. See the
[positive product target](RH/HilbertPolyaPositiveProduct.lean).
The covariance calculation provides a test of prime interactions for such
a model. It establishes neither that identity nor RH.
