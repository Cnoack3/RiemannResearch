# A low-frequency bound for SparseSignUpper

For $T>1$, write $D=N(2T)-N(T)$, $L=\log T/(2\pi)$ and $h=q/L$.
Use the clipped dyadic grid from [the sign note](CRITICAL_SIGN_PARITY.md).
The notation $P(T,q,n)$ includes the factor $L/D$ for integration over all
starts. Write $G_{2^n}(q)$ for the sine grid mass and $E_n=G_{2^n}-P$.
All labels count multiplicity.

## Result and scope

The following is an unconditional **paper estimate**, using the published
unconditional Montgomery formula. Put
$$
 C_*=\tfrac12+2^{-1/2}\cot(2^{-1/2})=1.3274992963\ldots .
$$
For every $\epsilon>0$ there are $d>0,T_0$ such that for **all**
$T\ge T_0$, $0<q\le d$ and integers $n\ge0$,
$$
 P(T,q,n)\ge(2-C_*-\epsilon)q,\qquad
 E_n(T,q)\le(C_*-1+\epsilon)q .
$$
In particular the sign average detects at least a lower fraction
$0.6725007\ldots$ of the first moment in the indicated limit.
The same estimate holds at depth zero, where only a two-point sign
correlation occurs. It improves on the $3/10$ obtained by subtracting
cumulative isolation bounds in the sign note. The target requires
arbitrarily small coefficients on the upper side at selected widths.

[SignCompression](Analysis/SignCompression.lean) proves the finite
energy decomposition and cell estimate in coordinates.
[OccupiedWindowCompression](Analysis/OccupiedWindowCompression.lean)
proves the clipped actual-zero comparison, the uniform transfer from a
normalized energy upper bound and the sufficient residual criterion.
The Fourier construction, dyadic pair estimate and evaluation of $C_*$
below are written arguments external to Lean.

## 1. A signed finite frame

Use an even smooth probability density $f$, compactly supported in
$(-1/2,1/2)$. Put $K(z)=\int e^{2\pi izu}f(u)\,du$ for complex $z$.
In $L^2(f\,du)$ take $v_z(u)=e^{2\pi izu}$. To a zero in the block
associate $z=-i(\rho-1/2)L$. Reflection acts by conjugation. Define
$$
 A=\sum_z v_z v_{\bar z}^*,\qquad
 \mathcal E=\operatorname{tr} A^2=\sum_{z,w}K(z-w)^2.
$$
Indeed $v_{\bar z}^*v_w=K(w-z)$ and $K$ is even. The square on the
right is the complex square. The operator is self-adjoint by reflection,
and every rank-one summand has trace one. All operators can be restricted
to the finite span of the vectors.

Let $R$ count the critical copies, $O=D-R$ the off-line copies.
Take one vector $v_z$ from each conjugate pair and let $\Pi$ project
onto their span, of dimension $r\le O/2$. Put $Q=I-\Pi$.
Both off-line summands of each pair vanish under compression on both
sides by $Q$, since one of their two factors lies in the range of $\Pi$.
For the real labels $i$, write $v_i=v_{L\gamma_i}$,
$a_i=\|\Pi v_i\|^2$ and
$$
 p_{ij}=\Re\langle\Pi v_i,\Pi v_j\rangle,\qquad
 g_{ij}=(K(L(\gamma_i-\gamma_j))-p_{ij})^2.
$$
The projected coordinates, split into real and imaginary parts, give
the real Gram matrix $p$. In particular $g_{ii}=(1-a_i)^2$.

Write $b_l$ for the diagonal of $\Pi A\Pi$ in an orthonormal basis
of its range space $\Pi H$. Then $\sum b_l=O+\sum a_i$. Define
$$
 E=\sum_l b_l^2+\sum_{i,j}g_{ij}.
$$
The exact square remainder is
$$
 W=\mathcal E-E=
 \|\Pi A\Pi-\operatorname{diag}(b)\|_{HS}^2+
 2\|\Pi A Q\|_{HS}^2+
 \sum_{i,j}(\Im\langle Qv_i,Qv_j\rangle)^2\ge0 .
$$
This follows by expanding the four orthogonal blocks and using
$QAQ=\sum_i Qv_i(Qv_i)^*$. The projection argument is motivated by
[Lamzouri](https://arxiv.org/abs/2609.02882). Here the parity test
permits all reflected pairs to be removed before charging critical
copies, even at coincident ordinates.

## 2. The parity charge

Fix $q>0$. Use $i\sim j$ for distinct critical labels whose ordinates
differ by at most $h$. Define
$$
 \lambda_i=2a_i+\sum_{j\sim i}g_{ij},\qquad
 H_T(q)=\sum_{\substack{i\ne j\\|\gamma_i-\gamma_j|>h}}g_{ij}.
$$
All distinct-label sums are ordered. Completing squares gives
$$
 \begin{aligned}
 M_T&=2(O-2r)+\sum_l(b_l-2)^2+\sum_i a_i^2,\\
 \mathcal E &=D+O+\sum_i\lambda_i+H_T(q)+M_T+W.
 \end{aligned}
$$
Each term beyond $D$ is nonnegative. Suppose $0\le c\le1$ and
$K(x)\ge c$ for $|x|\le q$. One can use
$c=1-\pi^2 q^2/2$ whenever this is nonnegative, by the support of $f$.

For $i\sim j$, the elementary inequalities $2p_{ij}\le a_i+a_j$
and $z^2\ge 2cz-c^2$ at $z=K-p_{ij}$ give
$$
 c^2\le g_{ij}+a_i+a_j.
$$
Consider the set $S$ of critical labels in one cell of width $h$.
If $k=|S|\ge2$, sum the last inequality over ordered pairs in $S$
and divide by $k-1$. This gives
$kc^2\le\sum_{i\in S}\lambda_i$, since $1/(k-1)\le1$.
If $k=1$, every parity grid detects the cell. The sole critical copy
belongs to exactly one subcell, and every reflected pair contributes
an even number in its subcell. For $k=0$ the lower bound is trivial.
Thus for every start $t$ and depth $n$,
$$
 \sum_{i\in S(t)}(c^2-\lambda_i)\le c^2\,\mathrm{grid}_n(t).
$$
Integration over all starts counts each critical label for exactly
$h$ units of length, including the two boundary strips. Consequently
$$
 \begin{aligned}
 c^2(1-P(T,q,n)/q)
 &\le (c^2 O+\sum_i\lambda_i)/D\\
 &=\frac{\mathcal E-D-H_T(q)-M_T-W-(1-c^2)O}{D}\\
 &\le\frac{\mathcal E}{D}-1 .
 \end{aligned}
$$
There is no minimum separation hypothesis or choice of an initial phase.
Keeping the far sum is important for the remaining arithmetic problem.

## 3. Evaluating the dyadic energy

Here is a direct localization of
[Baluyot, Goldston, Suriajaya and Turnage-Butterbaugh, Theorem 1](https://arxiv.org/abs/2306.04799).
For the weight removal compare [Kim, Lemma 4.1](https://hexagonmath.org/pdf/2611.00318v1).
Keep the common scale $L=\log T/(2\pi)$ at both height cutoffs.
Write $l=\log T$, $X=T$ or $2T$, $l_X=\log X$, $b=l/l_X$,
$\Delta=\rho-\rho'$ and $Q_f=f*f$. There is a fixed $\sigma<1$ such
that $Q_f$ is supported in $[-\sigma,\sigma]$. Two integrations by parts
give the exact identity
$$
 K(-i\Delta L)^2=
 \frac4{4-\Delta^2}\int
 \left(Q_f(u)-\frac{Q_f''(u)}{4l^2}\right)\exp(u\Delta l)\,du .
$$
Use the uniform theorem for the weighted sum through $X$ at
$\alpha=b|u|\le1$, using symmetry under interchanging the two zeros.
After normalization by $Xl_X/(2\pi)$ the integrand multiplier is
$$
 e^{-2|u|l}(l_X+O(1))+b|u|+O(l_X^{-1/2}).
$$
The first term gives $Q_f(0)+o(1)$ since $l_X/l\to1$ and
$l\exp(-2|u|l)$ is an approximate identity. The $Q_f''$ contribution
is $O_f(l^{-2})$ by integration of the uniform estimate. Thus each
prefix energy equals $(C(f)+o_f(1))N(X)$ at the same scale, where
$$
 C(f)=\int f^2 + \iint |u-v| f(u)f(v)\,du\,dv .
$$

Subtracting the prefixes also includes two cross sums over
$0<\gamma\le T<\gamma'\le2T$. To remove them, integration by parts
in the first displayed identity of this section, moving derivatives
onto the smooth test and using $|\Re\Delta|\le1$, gives
$$
 |K(-i\Delta L)^2|\ll_f T^\sigma(1+l|\gamma-\gamma'|)^{-3}.
$$
Indeed $|4/(4-\Delta^2)|\le4/3$ and for small differences the absolute
integral suffices. The unit slabs at distances $j,k\ge0$ on the two
sides of $T$ each contain $O(\log T)$ occurrences by Riemann–von Mangoldt.
The difference in height is at least $j+k$. The total cross error is
$O_f(T^\sigma\log^2 T)$ since $\sum_{j,k\ge0}(1+j+k)^{-3}<\infty$.
It is $o(D)$ for every fixed test used here. Therefore
$$
 \mathcal E / D \longrightarrow C(f).
$$
This step compares exact asymptotics at the two cutoffs. A lower
proportion alone cannot be differenced this way.

On $[-1/2,1/2]$ use the Montgomery–Taylor probability density
$$
 f_*(u)=\frac{\cos(\sqrt2\,u)}{\sqrt2\sin(1/\sqrt2)}.
$$
The function $f_*(x)+\int |x-y|f_*(y)\,dy$ is even and has second
derivative zero on the interior. Evaluation at $1/2$ gives $C_*$.
Integrate against $f_*$ to obtain $C(f_*)=C_*$. Even smooth cutoff
approximations, renormalized to integral one, converge in $L^2$ and
hence in $L^1$, so $C(f)\to C_*$. Fix the approximation **before**
the height limit. Let $q$ be sufficiently small so that $c^2$ is
sufficiently close to one. The bounds in §2, together with
$|G_{2^n}(q)-q|\le4e^2q^2$, prove the stated result.

The bare upper-bound method reaches its minimum here. For any other
probability density on this interval in $L^2$, let $g=f-f_*$ and
$J(x)=\int_{-1/2}^x g$. The cross term vanishes by the constant potential.
Integration by parts with $J$ zero at both endpoints gives
$C(f)-C_*=\int g^2-2\int J^2$. The Dirichlet Poincaré inequality on a
unit interval makes this at least $(1-2/\pi^2)\int g^2$.
This limitation applies only after dropping the nonnegative remainders.

## 4. The precise missing lower bound

Fix just one smooth $f$ as above. Write $B=C(f)-1$.
At this single frequency band it suffices to prove
$$
 \boxed{\quad
 \lim_{q\downarrow0}\liminf_{T\to\infty}
 \frac{H_T(q)+M_T+W}{D}\ \ge B .
 \quad}                                                     \tag{1}
$$
The inner limit in the display is a liminf. The outer limit exists by
monotonicity. One can thus choose a fixed small width before sending
the height to infinity. Indeed the exact expression
$$
 \frac{\mathcal E-D-H_T(q)-M_T-W}{D}
  =\frac{O+2\sum_i a_i+\sum_{i\sim j}g_{ij}}D                 \tag{2}
$$
is nonnegative. Under (1) the right side is arbitrarily small for some
arbitrarily small fixed widths, eventually in $T$. Apply §2 with
$c\ge1/2$ and use the uniform linear approximation of $G_{2^n}$.
This is the implication in `sparseSignUpper_of_compressed`.
The theorem `sparseSignUpper_of_far` gives a sufficient version using
$H_T(q)+M_T$ alone when the upper bound is on $E/D$.

**Necessity on paper.** By `sparseSignUpper_iff`, if the desired estimate
holds then for every $\eta>0$ and all sufficiently small fixed $q$ the
number of internal adjacent gaps at most $q/L$ is at most $\eta D$
eventually. Every label with another label within this distance is an
endpoint of at least one such gap. There are at most $2\eta D$ marked
labels, including every off-line copy by reflection. Thus
$O\le 2\eta D$ and
$$
 \sum a_i\le \sum b_l\le\sqrt{r\,\mathcal E}\ll_f\sqrt\eta\,D.
$$
For $q\le1$ count all other labels at distance at most $1/L$ from
each marked label. The sum of squares of these row counts, even over
all labels, is $O(D)$ by Fujii's third moment. Indeed, partition into
cells of length $1/L$ and enlarge each by its two immediate neighbors.
The contribution from a cell is bounded by the cube of its enlarged
count. Each enlarged cell is covered by a width $4/L$ window for
every start in the preceding cell of length $1/L$ measured from the
enlarged left endpoint. These start ranges are disjoint. Clip to the
block or bound the two boundary regions by $O(\log^3 T)$.
The integrated count moment is $O(T)$ by
[Arias de Reyna and Rodgers, Corollary 35](https://arxiv.org/abs/2311.13441).
Cauchy–Schwarz bounds the sum over the marked labels by
$O(\sqrt{\eta}D)$. Since $g_{ij}\le1$ by contraction of $Q$, the last
term in (2) divided by $D$ is $O(\sqrt\eta)$. This proves necessity.
No uniformity in the order of the moment is required.

The resulting equivalence does not supply (1). The known evaluation
of $\mathcal E$ sums over all separations. A lower bound on the portion
outside this narrow diagonal region still requires arithmetic control.

## 5. What fixed unit-band tests cannot determine

This section separates consequences of the known pair data from statements
about the zeros. The tests in this section are real even Schwartz functions
$u$ with Fourier transform $\widehat u$ supported inside $(-1,1)$, with
the $2\pi$ convention. We count ordered pairs **including** the self-pair.
The unit-intensity sine answer is
$$
 u(0)+\int u(x)(1-S(x)^2)\,dx
 =\widehat u(0)+\int_{-1}^1 |v|\widehat u(v)\,dv,\qquad
 S(x)=\frac{\sin\pi x}{\pi x}.
$$
The equality follows from Fourier inversion and the triangular transform
of $S^2$. Two different examples follow. Their atom sizes are different.

### A positive pair measure

Define $\phi(x)=4(S(2x)-S(4x))$. The measure
$$
 \nu=\tfrac{33}{32}\delta_0+
 \left(1-S(x)^2-\frac{\phi(x)}{32}\right)dx
$$
is positive. Indeed $\phi(x)=8S(2x)\sin^2(\pi x)$ and
$1-S(x)^2\ge\sin^2(\pi x/2)\ge\sin^2(\pi x)/4$.
For each $a\ge1$, integrating the cosine representation over $[-a,a]$
gives $2a\int u(x)S(2ax)\,dx=u(0)$. Thus $\int u\phi=u(0)$ and the
change in the continuous part cancels the extra atom **exactly**.
Every centered box of positive width has excess over the unit diagonal
at least $1/32$. [UnitBandAtom](Analysis/UnitBandAtom.lean) proves
positivity, the equality for all these tests, and the box inequality.
No realization of this particular measure is needed or asserted.

### A stationary counting process with double points

The following is a separate construction. Choose a finite random list
of positive rates $x_j$ and multiplicities $m_j\in\{1,2\}$, with
$\sum m_jx_j=1$. Independently translate each lattice of spacing $1/x_j$
by a uniform phase in a period, then give each of its sites multiplicity
$m_j$. The mean number of labels per unit length is one even conditionally
on the list. Distinct components almost surely have no common sites.

For $H=\widehat u$ let
$B(x)=x^2\sum_{k\ne0}H(kx)$. The conditional expected pair statistic
per unit length of the first label is
$$
 H(0)+\sum_j m_j^2 B(x_j).
$$
Indeed independent phases supply $(1-\sum m_j^2x_j^2)H(0)$ from
different lattices. Within a lattice the contribution is
$m_j^2 x_j\sum_k u(k/x_j)$, giving the displayed expression by Poisson
summation. These expectations are absolutely convergent by Schwartz
decay. In particular $B(1)=0$ for these tests.

Put $p=6/\pi^2$. With probability $1-p$ take one unit lattice. With the
remaining probability choose $n\ge2$ with conditional probability
$1/[n(n-1)]$, then choose the rates uniformly on the simplex
$\sum x_j=1$, all multiplicities one. These probabilities telescope.
Each coordinate has density $(n-1)(1-x)^{n-2}$. The expected counting
density of the rates in the simplex branch, conditional on that branch,
is therefore $\sum_{n\ge2}(1-x)^{n-2}=1/x$.
Consequently the nonconstant term averages to
$$
 p\int_0^1 \frac{B(x)}x\,dx
 =p\sum_{k\ge1}\frac{1}{k^2}\int_{-1}^1 |v|H(v)\,dv
 =\int_{-1}^1 |v|H(v)\,dv .
$$
The calculation with $|H|$ also justifies all interchanges.

Change only the branch $n=4$, $\max_j x_j<1/2$. Given $n=4$ it has
probability $1-4(1/2)^3=1/2$ by scaling the four disjoint corner
simplices. Here the conditional law is exchangeable and invariant under
$x_j\mapsto1/2-x_j$ simultaneously, an isometry of the section. Write
$X=x_1$ on this branch. Flip a fair coin.

* With probability one half use a unit lattice.
* Otherwise use two independently shifted lattices of rates $X,1/2-X$,
  **both with multiplicity two**.

The old conditional contribution beyond $H(0)$ was $4\mathbb E B(X)$.
The new one is $\tfrac12\cdot4\mathbb E[B(X)+B(1/2-X)]$, exactly the
same. The probability of the all-double outcome is
$$
 \frac6{\pi^2}\cdot\frac1{12}\cdot\frac12\cdot\frac12
 =\frac1{8\pi^2}.
$$
Since each branch has intensity one, this is also the mean fraction of
labels at double points. The averaged ordered-pair measure has atom
$1+1/(8\pi^2)$ at zero. On that outcome every grid misses every label.
Elsewhere the first moment bounds the detection probability by $q$.
Hence for every depth the detection probability divided by $q$ is at
most $1-1/(8\pi^2)$. Together with the uniform linear approximation
for $G_{2^n}$ this contradicts the model analogue of SparseSignUpper.

All fixed-window count moments are bounded. In a width $a$ a component
contributes $m_j(\lfloor ax_j\rfloor+\mathrm{Bernoulli}(\{ax_j\}))$.
For $t\ge0$, independence and $1+u\le e^u$ give
$\mathbb E e^{tN_a}\le \exp(a(e^{2t}-1)/2)$ since
$e^{m_j t}-1\le m_j(e^{2t}-1)/2$. Thus adding fixed-order moment
upper bounds cannot cure this particular loss of information.
[UnitBandLattices](Analysis/UnitBandLattices.lean) checks the geometric
series, harmonic integral, Basel normalization, conditional replacement
algebra and branch weight. The random construction and Poisson summation
argument are paper proofs.

### A single unfolded array

One can also realize the preceding **open-band averages** along one
deterministic array. The mixture itself is stationary and nonergodic,
so a typical sample of a single chosen list would not suffice.

Concatenate independent blocks with even integer lengths
$B_j=2\lceil\log(j+1)\rceil$, $j\ge1$. Draw a fresh list in each block.
For an all-single list round $B_jx_i$ to integers with the same sum by
taking floors and distributing the remaining units among the largest
fractional parts. In the doubled case round the two base counts with
sum $B_j/2$, then double. Omit empty components. Use the rounded
rates, still with independent uniform phases, on this one block of
length $B_j$. Each block now has exactly $B_j$ labels. At every partial
endpoint the count discrepancy from length is $O(\log(2+X))$ up to $X$.

Here are details to justify simultaneous limits.

* In each fixed window the exponential moment bound remains uniform
  after rounding and across boundaries, by independence. In a bounded
  window inside a single block the law converges to the stationary mixture.
  Couple with the same finite list and phase fractions. The rounded rates
  converge coordinate by coordinate, and a prescribed endpoint is almost
  surely avoided. The uniform moment bound permits expectations of local
  counts, their fixed powers, and continuous compactly supported pair
  scores to pass to the limit.
* For a compactly supported continuous pair function, sum the score over
  first labels in a block, keeping second labels there too. The expectation
  divided by $B_j$ tends to the pair statistic by the preceding coupling
  and translation invariance away from the endpoints. More explicitly,
  use unit subintervals for first labels and enlarge by the fixed support
  radius for second labels. The discarded boundary intervals have bounded
  expected score. The second moment of the block sum is $O(B_j^2)$ by
  Cauchy–Schwarz and the uniform fourth count moment. The same bound
  holds for integrals of any fixed power of local counts, using twice
  that moment order, and for the number of labels in doubled blocks.
* With $X_n=\sum_{j\le n} B_j$ one has
  $\sum_j B_j^2/X_j^2<\infty$. Kolmogorov convergence for the centered
  independent block sums divided by $X_j$, followed by Kronecker's
  lemma, gives the corresponding limits divided by $X_n$. Contributions
  across block boundaries for compactly supported scores are $o(X_n)$
  almost surely. Their absolute expectations and second moments per
  boundary are bounded, and splitting into odd and even boundaries
  restores independence after finitely many initial blocks. A partial
  final block costs at most a fixed power of $O(\log X_n)$.
* Take countable dense compact test families and all positive integer
  radii and moment orders. The resulting bound
  $\sum_{k\le X} N([k,k+1))^2=O(X)$ also follows by the same block
  argument. Uniform approximation now extends the compact tests.
  For pairs both in $[0,X]$ each integer difference of unit-cell
  indices costs $O(X)$ pairs by Cauchy–Schwarz, uniformly in the
  difference. Summable decay therefore extends the limit to Schwartz
  tests. Subtracting prefixes, with the compact boundary terms just
  estimated and then removing the tails, gives the same dyadic limits.

Fix a realization satisfying these simultaneous statements. In any
sufficiently long dyadic block the fraction of labels from doubled
components tends to $1/(8\pi^2)$. Every such pair gives a zero gap,
so the short adjacent-gap fraction has liminf at least $1/(16\pi^2)$
for every positive radius. Those pairs are invisible to every sign grid.
One can place the array on the critical line in the height coordinate by
inverting $X(t)=t\log(t/(2\pi e))/(2\pi)$ on its increasing large branch.
There the derivative on $[T,2T]$ is $(1+o(1))L$ uniformly, so bounded
unfolded distances change by $o(1)$ and the unit-cell estimates still
control tails. This array also has no exterior copies.

**Scope.** These examples concern fixed tests supported strictly inside
the known frequency band. The lattice mixture has a spectral atom at
the endpoint $1$. It does not reproduce a uniform finite-height estimate
at that endpoint, the prime explicit formula, or a Hardy function.
It rules out an inference from the limiting open-band pair tests,
fixed-window moment bounds and exterior counts alone. It is not a
counterexample to the conjecture for zeta.
