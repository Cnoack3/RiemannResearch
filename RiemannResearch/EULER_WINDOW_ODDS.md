# Euler correction of finite Mellin window determinants

Fix a common inducing Dirichlet character, a change of level from $M$ to
$N$ with $M\mid N$, and a finite independent family of centered paired
character rows. The original and induced frequency features $v_i,v'_i$
satisfy $v'_i=Fv_i$ for the same finite Euler multiplier. Let $W$ be a
measurable frequency window. Write $G,H$ for the full and window Gram
matrices and use primes for the induced dictionary. Each full Gram matrix
has its own orthonormalizing frame. The resulting window compressions are
$A,A'$.

## Finite comparison

For a common nonzero coefficient vector $z$, write $h=z^*Hz$ and
$c=z^*(G-H)z$. These are the integrals of $|\sum_i z_i v_i|^2$ over
$W$ and its complement. In particular $h+c=z^*Gz>0$.
If $0<a\le |F|\le b$, the induced energies obey

$$
 a^2h\le h'\le b^2h, \qquad a^2c\le c'\le b^2c.
$$

Put $K=(b/a)^2$. For $p=h/(h+c)$ and $q=h'/(h'+c')$, the exact
identity $q-p=q(1-p)-p(1-q)$ is useful. The two cross terms obey

$$
 q(1-p)\le Kp(1-q),\qquad p(1-q)\le Kq(1-p).
$$

Generalized min–max transfers these inequalities to corresponding
eigenvalues $p=\lambda_j(A)$ and $q=\lambda_j(A')$, in decreasing
order with multiplicity. The rational form is

$$
 \frac{p}{p+K(1-p)}\le q\le\frac{Kp}{1-p+Kp}.
$$

The denominators are positive throughout $[0,1]$.
Thus $p=0\iff q=0$ and $p=1\iff q=1$, including their
multiplicities. The bounds for $p/(1-p)$ and $q/(1-q)$ hold when $p,q<1$.
Their ratio is defined when both eigenvalues lie in $(0,1)$.

For $p<1$, apply real Bernoulli to $x=p/(1-p)$.
The inequality $1+Kx\le(1+x)^K$ gives $(1-p)^K\le 1-q$.
The reversed comparison gives $1-q\le(1-p)^{1/K}$.
The unit endpoint contributes zero on both sides. Taking products yields

$$
 D^K\le D'\le D^{1/K},\qquad D=\det(I-A),\quad D'=\det(I-A').
$$

Taking sums of Bernoulli variances gives

$$
 K^{-1} V\le V'\le K V,\qquad
 V=\operatorname{tr}(A-A^2)=\sum_j\lambda_j(1-\lambda_j).
$$

The frame produces an orthonormal feature family in the original frequency
measure. The repository's finite projection law then identifies $D$ with
the hole probability and $V$ with the variance of the actual sampled count.
The count is under this dictionary's finite DPP. No identification of this
law with a process of Dirichlet zeros is needed.

## What transfers along a sequence

A uniform $K<\infty$ gives $D_m\to0\iff D'_m\to0$. If $D_m\to D>0$,
each limit point of $D'_m$ lies in $[D^K,D^{1/K}]$. The following
sufficient estimates serve different purposes.

| Estimate | Consequence |
| --- | --- |
| $K_m\to1$ | Every given limit of the original void determinant transfers, with no bound on the ranks or traces. |
| $\sum_{p\in S_m}p^{-1/2}\to0$ for the exceptional primes $S_m$ | The explicit Euler product bounds give $K_m\to1$, uniformly in the character. |
| Both quadratic forms, on $W_m$ and $W_m^c$, change by a common positive scale $c_m$ with relative error at most $\epsilon_m\to0$ for every coefficient vector | The effective odds constant is $(1+\epsilon_m)/(1-\epsilon_m)$ for $0\le\epsilon_m<1$. Global pointwise flatness is unnecessary for this criterion. |
| Bounded sums of the two window traces and $\sum_j\lvert\lambda'_{m,j}-\lambda_{m,j}\rvert\to0$ | Every given determinant limit of $\det(I+wA_m)$ transfers for fixed complex $w$. The finite error bound is uniform for $w$ in a bounded disk. |

For the complex determinant the finite comparison gives
$$
\left|\det(I+wA'_m)-\det(I+wA_m)\right|
\le |w|\exp\!\left(|w|(\operatorname{tr}A_m+\operatorname{tr}A'_m)\right)
       \sum_j\left|\lambda'_{m,j}-\lambda_{m,j}\right|.
$$

The odds bounds supply the spectral estimate
$\sum_j\lvert\lambda'_{m,j}-\lambda_{m,j}\rvert\le(K_m-1)V_m$.
For actual Euler lists, putting $s_m=\sum_{p\in S_m}p^{-1/2}$ gives
$1-s_m\le a_m\le1\le b_m\le e^{s_m}$.
These estimates provide sufficient conditions. Application to the
ordinary sine void series `PrimeCountingWindow.sineFredholmVoid` at a
particular unfolded width also needs a primitive convergence theorem
for that same sequence and width.

There is a simple obstruction to using flatness on the window alone.
Take a constant single row on two equally weighted points and let the
window contain one point. Multiplying the row by $2$ on the window and
by $1$ on its complement moves the eigenvalue from $1/2$ to $4/5$,
and the hole probability from $1/2$ to $1/5$. The multiplier is
perfectly constant on the window. This example concerns the sufficiency
of a general estimate and makes no assertion about a particular character.

The Fredholm comparison controls determinant values. A claim of convergence
of the rescaled kernels as operators would also require control of the
subspaces in a common Hilbert space, for example trace-norm convergence of
the difference of the restricted projections after a unitary phase change
that commutes with the window. The arithmetic sine limit, GRH and GUE are
not consequences of the finite comparison.

## Lean sources

- [Ordered eigenvalue odds](LinearAlgebra/WindowCompressionOdds.lean) proves the complementary-energy and generalized min–max estimates and the subspace criterion.
- [Void and variance bounds](Probability/WindowOddsStatistics.lean) proves the factorwise, finite-product and limit statements.
- [Fredholm comparison](Probability/WindowFredholmComparison.lean) gives the complex-parameter perturbation bound.
- [Normalized window laws](Probability/GramNormalizedWindowLaw.lean) relates the spectral statistics to the continuous DPP.
- [Euler multiplier flatness](Analysis/EulerMultiplierFlatness.lean) bounds the exceptional-prime distortion.
- [Actual centered rows](Analysis/EulerWindowOdds.lean) specializes the results to a common change of level and records the conditional limit transfer.
