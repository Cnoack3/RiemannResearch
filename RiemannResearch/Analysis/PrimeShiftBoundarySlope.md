# The boundary slope of the reversible Fourier energy

Continue [the inverse energy calculation](PrimeShiftEnergy.md). All occurrences
of zeta ordinates are retained. Write $\Delta_j$ for the number of twin starts
in $(2^j,2^{j+1}]$, $b_j=1_{\{\Delta_j>0\}}$, and

$$
B_j=\frac{(4\cdot2^j M_j^2)^j}{1+(4\cdot2^j M_j^2)^j}.
$$

Here $M_j$ is the width-two reversible mass. Use the normalized Haar integral
of the damped Fourier wave. Its [Parseval identity](PrimeShiftInfiniteWave.lean)
gives, for $s>0$,

$$
\mathcal E(s)=\sum_{j\ge0} B_j^2 2^{-js},\qquad
S(s)=\frac{\mathcal E(s)-\mathcal E(2s)}s.
$$

The normalized difference has an ordinary extended limit. To prove that
the limit is infinite for the actual observations is still open here.

## Exact boundary value

Let $a_j=j\log 2$ and $q_j(s)=e^{-sa_j}$. Then

$$
S(s)=\sum_j B_j^2 K_j(s),\qquad
K_j(s)=\frac{q_j(s)(1-q_j(s))}{s}.
$$

Applying $1+u\le e^u$ at both signs gives

$$
a_j q_j(s)^2\le K_j(s)\le a_j q_j(s)\le a_j.
$$

Thus for every finite set $F$ and $s>0$,

$$
S(s)\ge\sum_{j\in F} a_jB_j^2 e^{-2sa_j}.
$$

If the series of first moments converges, dominated convergence applies.
Otherwise, for every real bound a finite initial sum exceeds it. The finite
lower bound then exceeds it for all sufficiently small positive $s$. Hence

$$
\boxed{\lim_{s\downarrow0}S(s)=(\log 2)\sum_{j\ge1} jB_j^2}
$$

in the extended nonnegative reals. The Lean statements separate the
summable and nonsummable cases so a divergent real-valued `tsum` is never
used to represent infinity. The term at $j=0$ vanishes.

The kernel decreases weakly as $s$ increases. For $0<s\le t$ the same
exponential inequality gives
$q_j(t)\ge(1-(t-s)a_j)q_j(s)$ and $sa_j q_j(s)\le1-q_j(s)$.
Combining them gives $(1-q_j(t))/t\le(1-q_j(s))/s$.
Multiplication by the nonnegative decreasing factor $q_j$ proves the claim.

In particular the infinite limsup condition means exactly that every real
bound is exceeded somewhere in every punctured right neighborhood. Here
it implies divergence along **every** sequence decreasing to zero.

## Size of a single contribution

For $j>0$ and $0<s\le 1/j$, $q_j(s)\ge1/2$. Consequently

$$
 S(s)\ge\frac14 j(\log 2) B_j^2.
$$

Under RH the [occupancy estimate](PrimeShiftTupleOccupancy.lean) gives
$|B_j-b_j|\le 2^{-j^2}$ eventually. A sufficiently late occupied block
therefore forces $S(s)>j(\log 2)/8$ throughout $(0,1/j]$.

If twin starts are bounded, the eventual estimate is $B_j\le2^{-j^2}$.
Then the first moment is finite. This proves the equivalence of the
infinite slope, unbounded energy and unbounded twin starts under RH.
See [PrimeShiftBoundarySlope.lean](PrimeShiftBoundarySlope.lean).

## The signed discrepancy survives at first order

For real $0\le u_j\le1$ put $E_u(s)=\sum_j u_j q_j(s)$. Assume
$\sum_j a_j|B_j^2-u_j|<\infty$. For each positive $s$ subtract the two
absolutely convergent series before passing to the boundary. Then

$$
S(s)-\frac{E_u(s)-E_u(2s)}s
=\sum_j(B_j^2-u_j)K_j(s)
\longrightarrow \sum_j a_j(B_j^2-u_j).
$$

This retains the signed constant even when both slopes diverge. For $u_j=b_j$
the condition follows from RH. In fact the series with coefficients
$B_j^2-b_j$ converges absolutely at every complex argument.

For any reported count $Q_j$ set $c_j=\min(1,\max(0,Q_j))$.
Since $\Delta_j$ is a nonnegative integer,

$$
|b_j-c_j^2|\le2|Q_j-\Delta_j|.
$$

Take $u_j=c_j^2$. The signed limit applies as soon as
$\sum_j j|Q_j-\Delta_j|<\infty$. The manuscript *Twin-prime counts from
two separated bands of zeta zeros*, equation (2), proposes an
$O(2^{-3j})$ error on the dyadic sequence. The transfer needs only
$O(2^{-j})$. The theorem for arbitrary $Q$ has an explicit error
hypothesis. For $Q_j=M_j$ the proven reversible estimate supplies this
hypothesis under RH. See [PrimeShiftSlopeTransfer.lean](PrimeShiftSlopeTransfer.lean).

## The projection and grid

At $X=2^j$ take any positive modulus $Q(j)$. Define $u_j$ to be the
indicator that the corrected empirical band exceeds $(\log X)^2/(2X)$.
By [the corrected band theorem](PrimorialParseval.lean), $u_j=b_j$
eventually, uniformly over the choice of modulus. Thus the signed
discrepancy above has a finite limit. Under RH and Dirichlet GRH one may
also take $u_j$ to indicate a hit on the actual affine progression grid
with the constants supplied by [the grid theorem](PrimeShiftGrid.lean).
See [PrimeShiftSlopeReadout.lean](PrimeShiftSlopeReadout.lean).

## What would complete the argument

The missing input is a lower bound for the actual prime-pair observations.
For example, it would suffice to prove that the corrected empirical band
exceeds its half-pair threshold at arbitrarily large dyadic scales.
The exact inversion and small error do not supply that assertion.

There is a precise issue with trying to use uniqueness at positive
ordinates. If there were only finitely many twin starts, the series
$\sum B_j^2 z^j$ would converge absolutely throughout the complex plane.
In that case the resulting entire function would have values at least
$1/4$ on the nonnegative real axis, from the initial coefficient.
See `finite_positive_samples` in the transfer file. The hypothesis of
[ordinate uniqueness](OrdinateFourierRigidity.lean) requires exact
vanishing samples of a suitable function. No such sample identity follows
from the convergence argument here.
