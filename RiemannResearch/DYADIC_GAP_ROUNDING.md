# Single-prime tests for chronological zeta blocks

## Scope and notation

The Lean results are in [DyadicGapCoordinates](Analysis/DyadicGapCoordinates.lean),
[DyadicGapRoundingThreshold](Analysis/DyadicGapRoundingThreshold.lean),
[DyadicGapMellinCriterion](Analysis/DyadicGapMellinCriterion.lean) and
[DyadicGapLatticeEnergy](Analysis/DyadicGapLatticeEnergy.lean).
The analytic refinements below are paper arguments unless a declaration is
identified. They use no RH, PCC or GUE. No priority claim is intended.

List the positive ordinates with analytic multiplicities, starting at label
zero. Put $N=N(T)$, $D=N(2T)-N(T)$, $L=\log T/(2\pi)$ and
$\lambda=\log p$ for one fixed prime. Average over $N\le i<N+D$ using
$\mathbb E_T$. Keep all these roots even when a neighbor lies outside the
dyadic height window. For the two-sided block $-a\le r<b$ put $d=a+b$ and
$X_{ir}=\gamma_{i+r+1}-\gamma_{i+r}$. A tie contributes exactly zero.
The finite-height results also permit an arbitrary list of signed offsets.
For labels crossing zero Lean uses the reflected sequence of negative ordinates.

## What the prime tests see

For physical frequencies $u_r=L\xi_r$ write

$$
F_T(u)=\mathbb E_T \exp\big(i\sum_r u_r X_{ir}\big),\qquad
P_T(k)=F_T(\lambda k).
$$

Here and below the imaginary unit in an exponential is distinct from the root
label. Summing by parts gives powers $k_{r-1}-k_r$ on the original
ordinates, extending $k$ by zero at the two ends. In particular they sum to
zero. For an anchored position test $\sum_j v_j(\gamma_{i+s_j}-\gamma_i)$
the coefficient of edge $r$ is
$\sum_j v_j(1_{r<s_j}-1_{r<0})$. Combine these signed contributions before
rounding. The number of repeated position observations no longer enters.

The exact formula behind `edge_cost_identity` is

$$
D\mathbb E_T X_{ir}=M_r=\gamma_{N+D+r}-\gamma_{N+r}.
$$

Consequently for *any* orders the error is at most
$D^{-1}\sum_r |u_r-\lambda k_r|M_r$. For nearest orders the generic
$M_r\le 4T$ gives $2T\lambda d/D$ in the enlarged label range.
For $|r|\le\lfloor\log T\rfloor$ the stronger uniform statement
$M_r=T+O(1)$ follows by subtracting Riemann–von Mangoldt at points a
sufficiently large constant apart. The same count comparison bounds each
span of at most $\log T$ neighbors by an absolute constant $K$.
Thus the uniform error is at most $(\pi\lambda+o(1))d/\log T$.

`uniformEdgeRounding_iff` proves that for **each** sequence of prescribed
blocks containing the root, the error tends to zero uniformly over all real
vectors exactly when $d=o(\log T)$. To see necessity, take a subblock
containing the root with length $m=\min(d,\lfloor\log T\rfloor)$ and set
its physical coefficients to $\eta=\min(\lambda/4,\pi/(2K))$, zero
elsewhere. Every rounded order is zero. Every phase lies in $[0,\pi/2]$.
The imaginary part has one sign and is at least $2\eta/\pi$ times the
mean span. This gives a lower bound $\eta m T/(\pi D)$ for all sufficiently
large $T$. This proof uses the actual zeta sequence and works even for
oscillating lengths. It needs no gap moment theorem.

## The sharp profile on paper

Two unconditional inputs will also be used below.

* Fujii's power sums, recorded by [Ivić, (1.2)](https://arxiv.org/pdf/1610.01317),
  give $\mathbb E_T X_{ir}^k\ll_k L^{-k}$ for each fixed positive integer
  $k$ uniformly when the shifted labels remain in the positive list through
  height $4T$. Indeed the numerator is bounded by the full sum through
  $4T$ and $N(4T)/D=O(1)$. All fixed powers of $\log T$ fit.
* [Arias de Reyna and Rodgers, Theorem 34 and (37)](https://arxiv.org/pdf/2311.13441)
  give the unconditional second moment of the increment of $S$ used here.
  For $m\le A\log T$, $h=m/L$, on $[T/2,4T]$ they imply
  $\int |N(t+h)-N(t)-m|^2\,dt\ll_A T\log(3+m)$.
  Sum over three dyadic intervals. The smooth main increment is
  $hL+O_A(1)$ throughout.

Let $S_i$ be the span of $m$ consecutive edges in any such block with
endpoints within $A\log T$ labels of its root. The boundary estimate remains
$M_r=T+O_A(1)$ by enlarging $K$ in the same count comparison. Hence
$\mathbb E_T S_i=mT/D+O_A(m/D)=h+O_A(m/L^2)$.
For a starting label $j$ the excess above $h$ is the length of
$[\gamma_j,\gamma_{j+m}-h)$. At a given height $t$, the allowed starting
labels satisfy $N(t+h)-m\le j<N(t)$, with a further restriction to the sampled
starts. Thus, including all ties,

$$
\sum_i(S_i-h)_+\le\int_{T/2}^{4T}\big(m-N(t+h)+N(t)\big)_+\,dt.
$$

Cauchy–Schwarz and the mean identity give
$\mathbb E_T|S_i-h|\ll_A\sqrt{\log(3+m)}/L$.
The same identities count multiplicities on both sides of a boundary.

Let $W_T$ be the supremum of the nearest-rounding error on the prescribed
block. For $d\le A\log T$ one has

$$
W_T=2\sin\!\left(\min\left\{\frac{\lambda d}{4L},\frac\pi2\right\}\right)
       +O_{A,p}\!\left(\frac{\sqrt{\log(3+d)}}{L}\right).
$$

Indeed the row error is bounded by the displayed clipped chord evaluated at
the actual span in place of $d/L$. This chord is concave, so Jensen even
bounds the error by the chord of the exact mean span. For the reverse bound
choose all coefficients $-\min(\lambda/2,\pi L/d)$ for $d>0$. At a negative
half-step the project's floor convention rounds to zero. Compare the mean
phase with the phase at $d/L$ by the preceding absolute deviation estimate.
The empty block has zero error. For larger lengths pad a root-containing
subblock of length $\lceil 2\pi L/\lambda\rceil$ by zero, once it fits.
The universal upper bound is 2. This also proves the clipped chord formula
with uniform additive $o(1)$ over **all** lengths and splits.

For $1\le d=o(\log T)$ the relative statement is sharper. Taking every
coefficient $-\lambda/2$ and using $|\exp(ix)-1-ix|\le x^2/2$ gives

$$
0\le \frac{\lambda}{2D}\sum_r M_r-W_T
\le \frac{\lambda^2}{8}\mathbb E_T S_i^2
\ll_p d^2/L^2.
$$

Here $S_i^2\le d\sum_r X_{ir}^2$. In particular
$W_T\sim\pi\log(p)d/\log T$, down to a single gap. The limiting chord at
$d/\log T\to c$ is $2\sin(\frac{\pi}{2}\min\{c\log p,1\})$.

A related critical-order evaluation is available for the common shift.
If $d=O(\log T)$, $a_T$ is bounded and the physical residual vector
$e=\lambda k-u$ satisfies $\sum_r |e_r-a_T|=o(L)$, then, uniformly in
the base frequencies,

$
P_T(k)=e^{i a_T d/L}F_T(u)+o(1).
$

The error is at most $\sum_r |e_r-a_T|M_r/D+
|a_T|\mathbb E_T|S_i-d/L|$. In particular a fixed integer order $k_0$
on every edge gives the limit $e^{2\pi i c k_0\log p}$ for
$d/\log T\to c<\infty$. This is an evaluation of a lagged two-ordinate
prime character. It does not evaluate general microscopic transforms.

## Going beyond nearest rounding

### One character, chosen jointly

Write $\sigma_r^2=\mathbb E_T X_{ir}^2$ and let $t_r$ be the fractional
part of $u_r/\lambda$. At each step choose between the two adjacent orders
to minimize the updated mean squared phase discrepancy. For the current
residual vector $z$ and next column $X$ the exact convex combination is

$$
(1-t)\|z-t\lambda X\|_2^2+t\|z+(1-t)\lambda X\|_2^2
=\|z\|_2^2+t(1-t)\lambda^2\|X\|_2^2 ,
$$

with the norm under the empirical probability. Choosing the cheaper branch
and using Cauchy–Schwarz proves the Lean theorem
`exists_edgePrimeAverage_sq_le`

$$
\exists k,\quad |P_T(k)-F_T(u)|^2\le
\frac{\lambda^2}{4}\sum_r\sigma_r^2 .
$$

It gives one vector for the entire sample. Fujii therefore gives
$O_p(\sqrt d/L)$ and transfer for $d=o(L^2)$ for actual zeta gaps.
`joint_rounding_of_gap_moment` proves the implication in Lean with the
per-edge second moment displayed as a hypothesis. Selecting the vector
requires the sample or its Gram matrix. A limit theorem for one prescribed
sequence of orders need not apply to these selected orders.

### A sharper deterministic bound on paper

A variant keeps the two real components of the first variation fixed.
Let $\Phi_i=\sum_r u_rX_{ir}$, $v_r=\mathbb E_T e^{i\Phi_i}X_{ir}$,
$M=\max_r\mathbb E_T X_{ir}$, and initialize $b=t$ in the unit cube. Use

$$
V(b)=\left\|\sum_r (b_r-t_r)X_{\cdot r}\right\|_2^2+
3\sum_r b_r(1-b_r)\sigma_r^2.
$$

As long as three fractional coordinates remain, move on those three along a
nonzero real null vector of the complex row $v$. This preserves
$\sum_r(b_r-t_r)v_r=0$. Along any direction $h$ supported on at most three
coordinates, $V$ is concave since
$\|\sum h_r X_{\cdot r}\|_2^2\le3\sum h_r^2\sigma_r^2$.
Choose the endpoint of the feasible segment with smaller potential. At
least one coordinate becomes integral. Finish the last two coordinates by
the same rule on one coordinate at a time. These last changes cost at most
$2M$ in the complex linear term. For $k=\lfloor u/\lambda\rfloor+b$,
Taylor's inequality now gives

$$
|P_T(k)-F_T(u)|
\le 2\lambda M+\frac{3\lambda^2}{8}\sum_r\sigma_r^2
\ll_p L^{-1}+dL^{-2}.
$$

This improves the estimate inside the same range. It uses additional
information about the unrounded sample. It does not establish optimality
for joint rounding. For an empty block the error is zero.

### A predetermined combination of one-prime characters

If a linear combination is allowed, average over independent rounding with
upper probabilities $t_r$. The order weights depend only on the frequencies,
height and prime. For each root, the mean phase increment vanishes and its
second moment is $\lambda^2\sum_r t_r(1-t_r)X_{ir}^2$. Hence

$$
|\mathbb E_k P_T(k)-F_T(u)|\le
\frac{\lambda^2}{2}\sum_r t_r(1-t_r)\sigma_r^2
\le \frac{\lambda^2}{8}\sum_r\sigma_r^2 .
$$

This is a convex combination, so a uniform arithmetic error across the
orders suffers no amplification. The number of terms can be exponential.

A signed combination goes farther. For every fixed positive integer $m$
there is a finite Laurent polynomial $Q_t(e^{ix})$ for $0\le t\le1$ with
degrees bounded only in terms of $m$, modulus at most one everywhere, and
error $O_m(|x|^{2m})$ from $e^{itx}$. To construct it put
$q=\sin^2(x/2)$ and
$B_t=\sum_{j=0}^{2m-1}\binom tj(e^{ix}-1)^j$.
Taylor expansion of the principal power at 1 is uniform in $t$ on the
closed disk of radius $1/2$ about 1. Near zero it gives
$|B_t-e^{itx}|\le C_m q^m$. Elsewhere on $[-\pi,\pi]$ increase $C_m$
by compactness. In particular $|B_t|\le 1+C_m q^m$ periodically.
Choose an integer $H\ge C_m$ and take $Q_t=(1-q^m)^H B_t$.
The bound $(1-y)^H(1+Hy)\le1$ for $0\le y\le1$ proves contractivity,
and damping changes the local error by $O_m(|x|^{2m})$. Outside the
principal interval the claimed absolute error follows from boundedness.

Multiply $e^{i\lfloor u_r/\lambda\rfloor x}Q_{t_r}(e^{ix})$ over edges,
with $x=\lambda X_{ir}$ on edge $r$. The product telescopes against the
true product with no growth in the constants since all factors have
modulus at most one. Expanding and averaging gives one fixed prime, bounded
extra orders per edge and total error

$$
O_{m,p}\Big(\sum_r\mathbb E_T X_{ir}^{2m}\Big)
=O_{m,p}(d/L^{2m}).
$$

Thus **every fixed polylogarithmic dimension** is accessible by choosing
$2m$ larger than its exponent. This is an approximation of the observed
transform. Signed coefficient mass can grow exponentially in dimension,
so applying a termwise prime asymptotic requires a separate stability
estimate. Neither the number of terms nor the coefficient mass is controlled
by the pointwise contraction alone.

## A chronological extension of the FMZ comparison on paper

Ford, Meng and Zaharescu study several torus coordinates of **one** ordinate.
Their [Theorem 1](https://arxiv.org/pdf/1511.06814) gives a signed height-scale
bias for fixed admissible tests. Chronological sampling adds a different
term of precisely that scale. Here is a formulation that separates them.

Let $\alpha\in\mathbb R^n$ be arbitrary, $H$ the closure of
$\{\alpha t\bmod1:t\in\mathbb R\}$, and $\mu_H$ its Haar probability.
Fix a finite set of signed indices $R$, and a complex $C^1$ function
$F$ on $(\mathbb T^n)^R$. Put $\Delta x=(x)_{r\in R}$,
$f(x)=F(\Delta x)$ and $D_r=\alpha\cdot\nabla_r$. Then

$$
\lim_{T\to\infty}\frac1T\sum_i
\left[F((\alpha\gamma_{i+r})_{r\in R})-f(\alpha\gamma_i)\right]
=\int_H\sum_{r\in R} r (D_r F)(\Delta x)\,d\mu_H(x).
\tag{1}
$$

This difference law requires no Diophantine assumption. All sums over roots
in this section use the original $D$ roots. To prove it write
$Y_{ir}=\gamma_{i+r}-\gamma_i$. The boundary identity gives
$\sum_i|Y_{ir}|=O_R(T)$ and Fujii gives $\sum_i Y_{ir}^2=O_R(T/L)$.
Expand $F$ to first order along the path of displacements. On
$\max_r|Y_{ir}|\le\delta$ the total remainder divided by $T$ is at most a
constant times the modulus of continuity of its derivatives at
$O_{R,\alpha}(\delta)$. On the complement use the bounded derivative times
$\max_r|Y_{ir}|^2/\delta$. Send $T$ to infinity and then $\delta$ to zero.

For each continuous $g$ and fixed signed $r$ we claim

$$
\frac1T\sum_i g(\alpha\gamma_i)Y_{ir}
=\frac rT\int_T^{2T} g(\alpha t)\,dt+o(1).
$$

Expand $Y_{ir}$ as a signed sum of $|r|$ consecutive gaps. For each term
$X_{ih}$ replace $g(\alpha\gamma_i)X_{ih}$ by the integral over
$[\gamma_{i+h},\gamma_{i+h+1}]$. For Lipschitz $g$ the sum of absolute
errors is bounded by a constant times
$\sum_i X_{ih}(|Y_{ih}|+X_{ih})=O_{R,g,\alpha}(T/L)$.
The intervals concatenate exactly with endpoints within $O_R(1)$ of
$T$ and $2T$. Continuous $g$ follow by uniform approximation and the first
moment bound. The remaining orbit mean converges to Haar on $H$ by testing
characters, since nonconstant characters on $H$ integrate to $O(1/T)$
after normalization. Applying the claim to each derivative proves (1).

Under FMZ's hypotheses (1.1) on the Fourier decay of $f$ and (1.5) on
$\alpha$, $H=\mathbb T^n$. Subtract the FMZ formula at $T$ from its
formula at $2T$ and use (1). With normalized Haar measure $dx$,

$$
\frac{\sum_i F((\alpha\gamma_{i+r})_r)-D\int f\,dx}{T}
\longrightarrow
\int f(x)g_\alpha(x)\,dx+
\int\sum_r r(D_rF)(\Delta x)\,dx.
$$

Only the diagonal restriction must meet FMZ's Fourier condition. The
additional term acts on derivatives transverse to the diagonal. For
$F=\exp(2\pi i\sum_r m_r\cdot x_r)$ with $\sum_r m_r=0$, the diagonal is
one and the second term is $2\pi i\,\alpha\cdot\sum_r r m_r$.
For $F=\sin(2\pi(x_1-x_0))$ in one coordinate with
$\alpha=\log p/(2\pi)$ the diagonal vanishes identically and the signed
limit is $\log p$. In particular replacing every visit by the root loses
a first-order bias. The argument extends the observable and retains the
published one-ordinate main term wherever applicable.

There is also a moving balanced version. The Lean declarations
`edgeFourier_drift_identity` and `edgeFourier_drift_bound` retain the
exact signed endpoint term and the full quadratic remainder bound. For
$|r|\le A\log T$, $U=\sum_r |u_r|$, their paper consequence is

$$
\frac DT\big(F_T(u)-1\big)=i\sum_r u_r
+O_A\left(\frac UT+\frac{U^2}{L}\right).
$$

Use $M_r=T+O_A(1)$ and the $L^2$ triangle inequality for
$\sum u_r X_{ir}$. This is an additive $o(1)$ for $U=o(\sqrt L)$.
The elementary Taylor bound even gives the quadratic constant $1/2$
before estimating the moments. The Lean declaration uses the global
constant 2 from the existing phase library.

## Compact Orbit and sine-Palm

`dyadic_gap_iff_edge_mellin` tests only blocks of gaps indexed by
$-n,\ldots,n$ with rational frequencies. Their target is the unit-line
Mellin transform of the **exponentiated gaps** themselves. Any probability
law on the two-sided sequence is allowed. The empirical gap roots may
also be shifted forward by $o(D)$ labels. On the prime side the sample
always uses the original dyadic roots. The equivalence needs no moment
hypothesis on the target.

For a sine-Palm candidate $Q$ the required numerical value is

$$
\mathbb E_Q \exp\!\left(i\sum_{r=-n}^n q_r G_r\right).
$$

At $n=0$ this is the characteristic function of the next spacing. At
higher orders it requires the joint law, including dependence across the
root. The remaining problem is to evaluate the corresponding chronological
prime averages for each fixed rational test at orders of size $L$.
The signed expansion at much smaller total physical frequency does not
supply that evaluation. A uniform approximation of moving test vectors
also does not imply convergence to a moving-dimensional target. Such a
conclusion would need uniform errors in the prime comparison itself.
