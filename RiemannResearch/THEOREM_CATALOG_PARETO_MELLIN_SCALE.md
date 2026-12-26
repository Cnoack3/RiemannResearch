# Dyadic Mellin averaging for the actual Dirichlet zero packets

This continues [the joint phase comparison](THEOREM_CATALOG_PARETO_JOINT_PHASE.md),
especially (13), (15) and (17). The arithmetic application is a **conditional
research reduction** for Mixed TP-02. The limit (B) remains open. We take
RH and Dirichlet GRH in the analytic comparison and count zeros with their
multiplicities throughout. No simplicity, random-matrix law or prime-pair
asymptotic is assumed in the reduction.

## The fixed and moving families

Write $a=\log 2$, $L=\log X$, $S=2C_2$ and

$$
\nu_X=\sum_{p,p+2\ {\rm prime}}
 \frac{\log p\,\log(p+2)}{\sqrt{p(p+2)}}\delta_{\log(p/X)},
\quad \mu_X=\nu_X-S\,dx,\qquad
D(X)=\int e^{-x^2}d\mu_X(x).
$$

Use the Gaussian $g(x)=e^{-x^2/2}$, the transform with positive sign,
and the real even Schwartz spacing test $\psi$ of (15), with
$\widehat\psi(0)\ne0$. Let $c=\widehat\psi(0)/(2\sqrt\pi)$. Write

$$
B(X)=\frac1X\int_X^{2X}(\log Y)K_Y(1,0)\,dY .
\tag{B}
$$

In this expression the auxiliary family, weights and spacing scale all
change with $Y$. A termwise Mellin integral holding them fixed needs proof.
Assume the analytic comparison (13) with the Gaussian continuation and
the progression, explicit-formula and sieve inputs stated in the linked
catalog. Here is the transfer.

Use the family at $X$ throughout. In particular $h=2Q$, $W^2\mid Q$,
$H=2\lfloor L/32\rfloor$, $W=\prod_{p\le H}p$, $X/H\le Q\le
(1+L^{-4})X/H$ and no prime in $(H,L^8]$ divides $Q$. Let $K_X^{[t]}$
replace only the Gaussian by $g(x-t)$, $0\le t\le a$. In (13) the
translated product is $e^{-(x-t)^2-s^2}$. The errors in the argument
there are uniform on this compact set of translates. The Schwartz
seminorms are bounded, the plateau margin is at least $L/128-a$, and
the farther center is $X\exp(t+|s|)$, at least the old lower bound.
The cutoff of the Gaussian height sum at $\sqrt{20\log L}$ still works
since translation has modulus one on the transform side. The integrated
error from (13) is $O_N((1+\log H)^{1-N}+L^{1-N})$ for $N>1$.
Fourier inversion in the difference variable as in (15), followed by
$\mu_X(f(\cdot-t))=\mu_{Xe^t}(f)$, gives uniformly

$$
L K_X^{[t]}(1,0)=cD(Xe^t)+o(1)
=(L+t)K_{Xe^t}(1,0)+o(1).
$$

The second equality uses (17) at the moving scale. Hence

$$
B(X)=L\int_0^a e^t K_X^{[t]}(1,0)\,dt+o(1).
\tag{18}
$$

No overlap of the two sets of moduli is required. Individual moduli
cannot just be identified across the two families.

## The two frequencies

An ordered pair in the two complex-linear projections of (13) acquires
the factor $e^{it(\gamma+\gamma')}$. The spacing test is still
$\psi(L(\gamma-\gamma'))$. Thus in the frozen sum the new weight is

$$
m(u)=\int_0^a e^{(1+iu)t}\,dt=\frac{2^{1+iu}-1}{1+iu},
\qquad u=\gamma+\gamma'.
$$

In particular $m(0)=1$ and $1\le |m(u)|\sqrt{1+u^2}\le3$.
The triangle inequality on the integral also gives $|m(u)|\le1$.
Every fixed compact frequency interval has a bounded inverse. No power
of $L$ is gained there from this multiplier. This inversion statement
does not rule out cancellation among distinct pairs.

In the unprojected even-row expansion, the multiplier on the character
labels is the unit mean of $e(a'/Q)\chi(a')\eta(a')$, where
$e(v)=\exp(2\pi i v)$. The quotient convention of
[the character trace](THEOREM_CATALOG_PARETO_CHARACTER_TRACE.md)
uses $\eta\mapsto\bar\eta$ **and** $\gamma'\mapsto-\gamma'$.
Consequently a restriction on the product $\chi\eta$ in the linear
convention becomes one on $\chi\bar\eta$ in the conjugate convention.
The sum and difference frequencies exchange roles in that change.


## Signed cancellation that follows already

For $Y$ large write $P_Y(t)=(\log Y)K_Y^{[t]}(1,0)$ with its own frozen
family at $Y$. For any finite complex measure $\lambda$ on $[0,a]$ of
mass zero and total variation at most one, (18)'s uniform comparison gives

$$
\left|\frac1T\int_0^T\int P_{Xe^v}(t)\,d\lambda(t)\,dv\right|
\le \frac{2|c|\,a\sup|D|}{T}+o_X(1)
\qquad(T>0).
$$

Indeed subtract $P_{Xe^v}(0)$ exactly inside the inner integral. The
two translates of $D$ then cancel on their common log interval, leaving
two signed endpoint integrals of length $t$. The error is uniform in
$T$ since all base scales are at least $X$. For the finite ordinate
expansion this inserts precisely $\int e^{it(\gamma+\gamma')}d\lambda(t)$.
In particular, $\lambda=(e^t dt-\delta_0)/2$ on $[0,a]$ gives the
multiplier $(m(u)-1)/2$. This proves cancellation in the growing
logarithmic mean for that component of the actual signed sum, subject
to the analytic comparison. The mass-one term survives, and (B) asks
for a fixed-length interval. The two distinctions are essential.
## A finite-band criterion with an exponentially small signed tail

Fix an even, real, smooth $\chi_0$ equal to one on $[-1,1]$, vanishing
outside $[-2,2]$, and bounded by one. For $M\ge1$ define $g_M$ here by
$\widehat g_M(\gamma)=\sqrt{2\pi}\exp(-\gamma^2/2)\chi_0(\gamma/M)$.
This notation is local to this note. Take the frozen sum on the right
of (18) with $g_M$ in both rows, including its factor $L$, and call it
$Z_M(X)$. Only heights of absolute value at most $2M$ occur.

For each fixed $M$ apply (15) to $g_M(\cdot-t)$ and to the Gaussian,
with the same compact set of translates. The Fourier transform of the
difference of their $H_{g,0}$ kernels, in Gaussian minus cutoff order,
is exactly

$$
\pi e^{-\xi^2/4}\bigl(1-\chi_0(\xi/(2M))^2\bigr).
$$

It vanishes for $|\xi|\le2M$. Its $L^1$ norm and the $L^1$ norm of
its second derivative are $O(e^{-c_1M^2})$ for an absolute $c_1>0$
depending at most on the cutoff. Fourier inversion and two integrations
by parts bound the physical kernel by $C e^{-c_1M^2}/(1+x^2)$.
The two-form upper sieve gives $\sup_{X,b}|\mu_X|([b,b+1])<\infty$,
by applying it at scale $Xe^b$ and using a finite bound for small primes.
The integral of the error against $\mu_X$, including all $t\in[0,a]$,
therefore obeys the same exponential bound. In particular

$$
\limsup_{X\to\infty}|B(X)-Z_M(X)|\ll e^{-c_1M^2}.
\tag{19}
$$

This is a signed comparison after the $X$ limit. It does not require
uniform analytic estimates in a growing height window.

One can also confine the spacing test to $|\gamma-\gamma'|\le
2L^{-1+\epsilon}$ for any fixed $\epsilon>0$. Multiply $\psi(v)$ by
$\chi_0(v/L^\epsilon)$. The discarded test and its first two derivatives
have $L^1$ norms $O_A(L^{-A})$ for every $A$, so the discarded Fourier
transform has the same $L^1$ bound. Invert that test before summing.
For each Fourier variable each row has normalized $L^2$ norm $O_M(L)$
by the local zero count and Gauss Parseval, independently of the
translation phases. Cauchy and the outside $L$ thus cost $O_M(L^3)$,
which is absorbed. This step uses no new progression estimate beyond
the support of the original test.

The conductor restriction of the character trace applies here as well.
For each translated pair of rows the imprimitive part has norm
$O_M(L^{3/2}/L^8)$ and the correction to the quotient multiplier has
operator norm $O(L/L^8)$, by the local computations preceding (10)
there. Cauchy, the row bounds and the outside $L$ give a total
$O_M(L^{-4})$ after Fourier inversion, since the modified test has
uniformly bounded Fourier $L^1$ norm. In the linear convention the
remaining characters are even, both of conductor $2Q$, and their product
has conductor $Q$. Thus the only missing step in (19) after these
restrictions is to show
$\lim_{M\to\infty}\limsup_{X\to\infty}|Z_M(X)|=0$.
This is a restriction on a signed sum of the actual zeros. The absolute
row bounds above do not establish it.

## Analytic rigidity on sparse scales

A smaller set of assertions about the actual ordered pairs suffices.
For each fixed integer $j\ge1$, it is enough to prove

$$
 B(2^n e^{1/(j+2)})\longrightarrow0\quad(n\to\infty).
\tag{20}
$$

In particular no uniform bound in $j$ is requested. More generally,
any fixed bounded sequence of distinct real offsets accumulating at a
finite point works. The relevant continuation is that of the arithmetic
comparison, since the zero families themselves have jumps.

Put
$$
 F_n(z)=c\int_0^a e^t\int_{\mathbb R}
                 e^{-(x-z-t)^2}d\mu_{2^n}(x)\,dt .
$$
The unit-interval total-variation bound and
$|e^{-(x-z-t)^2}|=e^{(\Im z)^2-(x-\Re z-t)^2}$ show that the series
of local integrals converges normally on compact sets, including after
any fixed number of derivatives. Each $F_n$ is entire with
$|F_n(z)|\le C\exp((\Im z)^2)$ for the same $C$. By (17),
$B(2^n e^u)=F_n(u)+o(1)$ uniformly on each compact real interval.
Montel's theorem gives locally uniform subsequential limits along any
subsequence. Each limit vanishes at every sample offset by (20), so
the identity theorem makes it identically zero. If uniform convergence
failed on $[0,a]$, a subsequence with supremum bounded away from zero
would contradict this compact convergence. Hence $B(X)\to0$ through
all real scales. Conversely (B) gives (20) immediately.

A version allowing the sample locations to vary is also useful.
Suppose $|B(2^n e^u)|\le\epsilon_n\to0$ on a measurable subset of
$[0,a]$ of measure at least some fixed $\alpha>0$ for each large $n$.
After passage to a converging subsequence, for each $\delta>0$ the
set where the limit has absolute value at most $\delta$ has measure
at least $\alpha$. Continuity from above gives a zero set of positive
measure. The same identity theorem applies. Smallness at a single
offset is insufficient for this argument.

## From (B) to the genuine dyadic count

Extend $D$ continuously and boundedly below scale one. The differentiated
Gaussian kernel and the unit-interval bound give
$\sup_{X\ge1}|X D'(X)|<\infty$ on the original range, so
$|D(y)-D(x)|\ll\log(y/x)$ for $y\ge x\ge1$. By (17) we have
$(\log Y)\Re K_Y(1,0)=cD(Y)+o(1)$. The error averages to zero.
Let $p(X)=X^{-1}\int_0^X D(y)\,dy$. Then
$2p(2X)-p(X)=o(1)$ by (B). Boundedness gives $p(X)\to0$ by iterating
the contraction at $X/2$. For fixed $q>1$ the average on $[X,qX]$ is
$(qp(qX)-p(X))/(q-1)=o_q(1)$. The log modulus above gives
$\limsup|D(X)|\ll\log q$. Let $q\downarrow1$.

There is a direct probability argument for the final removal of the
Gaussian. Write $A(X)=D(X)+S\sqrt\pi$ for $X\ge1$. Then
$A(X)\to S\sqrt\pi>0$. The probability measure
$P_X(dx)=e^{-x^2}\nu_X(dx)/A(X)$ has moment generating function

$$
 \int e^{tx}dP_X(x)=e^{t^2/4}\frac{A(X e^{t/2})}{A(X)}
 \longrightarrow e^{t^2/4}.
$$

Completion of the square gives the equality for each fixed real $t$
once both scales are at least one. By the moment generating function
continuity theorem, $P_X$ converges weakly to the centered Gaussian of
variance $1/2$. The bounded test $e^{x+x^2}1_{(0,a]}(x)$ has only two
discontinuities and the limit charges neither. Thus
$\int_{(0,a]} e^x d\nu_X(x)\to S\int_0^a e^x dx=S$.
Uniformly for $X<p\le2X$ each mass in this last sum equals
$(\log X)^2/X$ times $1+O(1/\log X)$, proving the desired dyadic
asymptotic. The starting point here is (B), still an open hypothesis.

## Verification scope and sources

[ParetoMellinScale.lean](Analysis/ParetoMellinScale.lean), namespace
`RiemannResearch.Analysis.ParetoMellinScale`, establishes the following.

* `atom` uses `analyticOrderNatAt` for Mathlib's Dirichlet L-function
  on the supplied complete finite critical-line window of
  `ParetoJointPhase.Window`. `scale_shift` and `frozen_average` prove the
  ordered finite sum identity with arbitrary row coefficients and spacing
  test. `multiplier_eq`, `multiplier_zero`, `multiplier_bounds`,
  `multiplier_ne` and `undo_average` handle the Mellin factor and the
  exact pairwise inverse.
* `dyadic_contraction`, `difference`, `mean_bound`, `local_bound` and
  `dyadic_rigidity` prove the real dyadic averaging implication.
  `average_error` and `transfer_B` include an asymptotically negligible
  error for a locally integrable observable with a continuous bounded
  comparison and the stated local oscillation property.
* `sample_rigidity` proves uniform decay from accumulating samples under
  the explicit subsequential analytic compactness premise. For the
  application, take the target set to be the real interval $[0,a]$
  inside the complex plane. The required compactness follows on paper
  by Montel and extraction of a converging subsequence of target points.

The Lean file does not construct the zero windows or prove the analytic
comparison, the sieve input, the finite-band error for the infinite
family, Montel compactness of these particular profiles, (20), (B),
or the probability argument for unsmoothing. These are separate from
the named declarations. In particular there is no closing TP-02 theorem.

Supporting references for the paper arguments include the explicit
formula and GRH references in [2471](THEOREM_CATALOG_PARETO_PRIMITIVE_GAP.md),
[Ford, Sieve Methods, Theorem 2.5](https://ford126.web.illinois.edu/sieve2023.pdf)
for the two-form bound, and
[Mukherjea, Rao and Suen, A note on moment generating functions](https://doi.org/10.1016/j.spl.2005.12.026)
for the convergence theorem used in the last paragraph.
