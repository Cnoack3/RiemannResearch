# Vandermonde orientation, Andréief and the actual zeta block

The [projection minor extension](PROJECTION_MINOR_TRANSFER.md) derives
the exact inclusion law, improves the quadratic deletion estimate below,
and treats all fixed correlation orders. The signed comparison with
sine is still open.

See [the bounded parity criterion](PARETO_MODULO_PALM.md). Throughout the
application to distinct zeta ordinates, assume RH and simplicity. Neither
assumption is used for the finite determinant identities.

## What the orientation records

Let $A=(a_1,b_1,\ldots,a_m,b_m)$ be strictly increasing, let $X$ be a
strictly increasing finite list disjoint from $A$, and put
$E=\bigcup_i(a_i,b_i]$. For the Vandermonde with increasing powers in
the columns, the exact identity is

$$
\Delta(A,X)=\Delta(A)\Delta(X)
\prod_{x\in X}\prod_{i=1}^m(x-a_i)(x-b_i).
$$

Both within-block factors are positive. With $w(x)=1-2\mathbf1_E(x)$,
the sign is $\prod_{x\in X}w(x)$. The result includes the empty list.
Sorting the concatenation would destroy the sign. Endpoint coincidences
make the determinant zero, even though the half-open count still exists.
If a test has adjacent components, merge them first. Positive affine
rescaling of both lists preserves all signs.

[The general proof](Analysis/VandermondeParity.lean) uses the actual matrix
determinant. [The zeta specialization](RH/ParetoVandermonde.lean) takes
$X$ to be the sorted image of the nontrivial zeros in $(L,U]$ under
$\rho\mapsto\Im\rho$. RH gives injectivity and simplicity replaces each
analytic multiplicity by one. For good test endpoints of height at least
one inside the block, it proves

$$
\operatorname{sgn}\Delta(A,X)=
\prod_i\operatorname{twoSign}(a_i,b_i)
=(-1)^{\sum_i N(a_i,b_i]} .
$$

All of the zero counts on the right refer to the same configuration.
There is no assumption on its point process law.

## Signed Andréief and the cancellation at full rank

For $r$ complex rows $f_i$, write $B(x)_{ij}=f_i(x_j)$ and
$G_\mu(w)_{ij}=\int f_i w\overline{f_j}\,d\mu$.
[Signed Andréief](Analysis/SignedAndreief.lean) proves, for a sigma-finite base measure and pairwise
integrability for the weighted entries,

$$
r!\det G_\mu(w)=
\int \prod_{j=1}^r w(x_j)\,|\det B(x)|^2\,d\mu^{\otimes r}(x).
$$

The proof puts the multiplier into just one determinant in the existing
[product integral](Analysis/PrimeGramAndreief.lean). For counting measure
on $n$ sites and $r=n$, every invertible $B$ gives

$$
\frac{\det(B\,\mathrm{diag}(w)\,B^*)}{\det(BB^*)}=\prod_j w_j.
$$

In particular, for any *fixed* zeta block and injective unfolding $g$,
take $B_{ij}$ to be the unrestricted centered Pareto residue Gram at
$g(X_i),g(X_j)$. Its determinant converges to a nonzero sine Gram
determinant as the auxiliary cutoff grows. The theorem
`twoSign_residue_ratio` gives eventual invertibility and the exact
quotient at every sufficiently large cutoff. No uniformity in the
height or the number of sites follows. The legal Mellin vectors vanish
at critical zeros. The unrestricted Gram is essential here.

This cancellation limits what the fixed-site kernel limit can prove. Even an
arbitrary deterministic lattice gives the same algebraic identity with
its own parity. Taking the auxiliary kernel limit on each fixed list
cannot change the law of the list.

## A rank loss bound

Keep $r\le n$ rows on the **whole block**, fixed as the test window
slides. Suppose at least one $r$-column minor is nonzero. For an ordered
$r$-tuple of labels $x$, put
$p_x=|\det B(x)|^2/\sum_y|\det B(y)|^2$. The sum is over all ordered
tuples, so no factorial is missing. Repeated labels have zero mass.
With $D_x$ the set of selected labels, $C_j$ the test positions seeing
site $j$ and $w_t(j)=1-2\mathbf1_{C_j}(t)$, write

$$
R_f(t)=\frac{\det G_{\rm count}(w_t)}{\det G_{\rm count}(1)}
       =\sum_x p_x\prod_{j\in D_x}w_t(j),\qquad
P(t)=\prod_{j=1}^n w_t(j).
$$

Multiplying by $P(t)$ gives the exact identity

$$
|P(t)-R_f(t)|=2\sum_x p_x\mathbf1_{\{\#\{j\notin D_x:t\in C_j\}\ {\rm odd}\}}.
$$

The [integrated deletion estimate](Analysis/ParityDeletion.lean)
and its [Gram specialization](Analysis/GramDeletion.lean) give

$$
\int|P(t)-R_f(t)|\,d\nu(t)\le 2(n-r)q,\qquad
q\ge\max_j\nu(C_j).
$$

The deleted set may be highly dependent. Only its size and a common
sampling law across tests matter. For the reverse comparison with the
empty configuration, the same counting argument gives
$\int|1-R_f|\,d\nu\le2rq$. Thus a negligible retained fraction can lose
all local information.

## What this reduces for actual GUE (paper argument)

Put $\ell_T=\log T/(2\pi)$ and take $t$ uniform on $[T,2T]$. Fix a
bounded finite union $E$ as above in unfolded coordinates. Use all zeros
in $(T-H/\ell_T,2T+H/\ell_T]$ for $H>\sup_{u\in E}|u|$, so there is
no cropping of any tested interval. Each site is seen on
$C_j=[T,2T]\cap(\gamma_j-E/\ell_T)$, of probability at most
$|E|/(T\ell_T)$. Bad endpoints have measure zero. The usual
Riemann–von Mangoldt formula gives $n_T/(T\ell_T)\to1$.
For any such rows and any complex number $D$,

$$
\big||\mathbb E P-D|-|\mathbb E R_f-D|\big|
  \le 2|E|\frac{n_T-r}{T\ell_T}.
$$

One concrete choice is the first $r$ rows of an invertible sampled
unrestricted Pareto Gram, choosing the cutoff separately on each block.
All row subsets of an invertible matrix are independent. Another choice
is a Fourier evaluation on the distinct sites
after mapping the enlarged block injectively to the circle.
The first $r$ powers then have nonzero Vandermonde minors on distinct labels.

For $r=\lfloor(1-\delta)n_T\rfloor$ the limiting cost is at most
$2\delta|E|$. This allows a positive fraction of rows to be removed
before taking the height limit. In particular the sufficient and
necessary comparison is

$$
\lim_{\delta\downarrow0}\limsup_{T\to\infty}
\left|\mathbb E_t R_{f_{T,\delta}}(t)-\det(I-2S_E)\right|=0
$$

for each fixed rational test. No sine law at a fixed positive deletion
fraction is required. The necessity follows by the same inequality.

## Testing the continuum replacement (paper argument)

Here is an explicit obstruction to replacing the unsigned Gram by its
continuum value. Use the Fourier choice on the enlarged block above.
Its unfolded length is $V=T\ell_T+2H$. Write $x_j$ for the unfolded
ordinates measured from the left edge, so $0<x_j\le V$. Put $n=n_T$,
$r=\lfloor\alpha n\rfloor$ with fixed $0<\alpha<1$, $\beta=r/V$, and

$$
F_{kj}=n^{-1/2}e^{2\pi i kx_j/V},\quad 0\le k<r,\qquad G=FF^*.
$$

The continuous comparison uses the same exponentials and uniform
probability on $(0,V]$, with no $n^{-1/2}$ factor. Its unsigned Gram
is $I_r$. For the discrete Gram the following limit holds under RH and
simplicity.

$$
\lim_{T\to\infty}\frac1r\|G-I_r\|_{\rm HS}^2=\frac{\alpha^2}{3}.
$$

Indeed, let $S(u)=\sin(\pi u)/(\pi u)$ with $S(0)=1$. For the enlarged
block,

$$
\frac1n\sum_{i,j} S(\beta(x_i-x_j))^2
\longrightarrow \alpha^{-1}+\alpha/3.
$$

The input is [Montgomery, *The pair correlation of zeros* (1973),
Corollary 1, equation (6)](https://public.websites.umich.edu/~hlm/paircor1.pdf),
which permits omitting the height weight. Here are the details needed
to pass from that cumulative formula to these sites.

* On $(0,Y]$, use bins of one unfolded unit at scale $\ell_Y$.
  Their occupancies $c_j$ satisfy $\sum c_j^2=O(Y\ell_Y)$ by (6)
  at parameter $1/2$, since $S(u/2)^2$ is bounded below for $|u|\le1$.
  Cauchy–Schwarz bounds every shifted bin correlation by the same
  quantity. Hence the normalized tails $|u|>M$ are $O_\alpha(1/M)$,
  uniformly in the parameter near $\alpha$. On bounded differences
  uniform continuity suffices. This justifies a varying parameter
  tending to $\alpha$, including the scale change from $\ell_{2T}$ to
  $\ell_T$.
* Subtract the cumulative sums at $2T$ and $T$. Across the cut at $T$
  each unfolded unit bin has $O(\log T)$ points by the usual local
  count bound. At bin distance $k$ at most $O(k+1)$ bin pairs cross
  the cut, so the discarded cross terms are
  $O_\alpha(\log^2 T\sum_{k\le 3V}(1+k)^{-1})=o(n)$.
  The fixed-width edge strips add $O_{\alpha,H}(\log^2 T)$ by the
  same bin bound and square decay.

For the finite Fourier sum put
$D_r(u)=\sin(\pi r u/V)/(r\sin(\pi u/V))$ with value one at zero.
Cyclicity of trace gives exactly

$$
\frac1r\|G-I_r\|_{\rm HS}^2=
\frac{r}{n^2}\sum_{i,j} D_r(x_i-x_j)^2-1 .
$$

For $|u|\le V/2$ the difference $D_r(u)^2-S(\beta u)^2$ is
$O_\alpha(V^{-2})$ by boundedness of $\csc^2 z-z^{-2}$ on
$[-\pi/2,\pi/2]$ after removal of the singularity. For $|u|>V/2$
use $D_r(u)^2\ll_\alpha(1+V-|u|)^{-2}$ and repeat the cut estimate
across the two ends. These errors contribute $o(1)$ in the trace
identity. Substitution gives the claimed $\alpha^2/3$.

## The remaining signed term

For the same Fourier rows in the continuum, compressing to the test
and using $\det(I+AB)=\det(I+BA)$ gives the counting determinant with
kernel $\beta D_r(u)$ after phase conjugation. This statement can
also be obtained by expanding the finite Andréief integral by minors.
The kernel converges uniformly on bounded differences to
$\alpha S(\alpha u)$. The absolute $k$-th Fredholm term is bounded by
$(2\beta |E|)^k/k!$ by Gram positivity and Hadamard. Hence the continuum
determinant tends to the sine counting determinant at intensity $\alpha$,
and then to the unit-intensity target as $\alpha\uparrow1$.

On the actual sites write $J_t$ for the diagonal indicator of the
translated test, $Q_t=FJ_tF^*$, and let $Q_t^0$ be its continuum analogue.
The exact finite discrepancy is

$$
\mathbb E_t\frac{\det(G-2Q_t)}{\det G}
           -\det(I_r-2Q_t^0).
$$

The second determinant is independent of $t$ by diagonal conjugation.
The constant terms agree. Even the difference of the linear terms is
$o(1)$ for fixed $\alpha$. Indeed, the diagonal entries of
$F^*G^{-1}F$ are in $[0,1]$ and sum to $r$. Outside the fixed-width
edge strips the probability of inclusion is exactly
$|E|/(T\ell_T)$, and the strips contain $O_H(\log T)$ sites. Thus
$\mathbb E\operatorname{tr}(G^{-1}Q_t)=r|E|/(T\ell_T)+o(1)$,
while $\operatorname{tr}Q_t^0=r|E|/V$.

The open estimate is that the signed sum of orders two through $r$
in the discrepancy has vanishing absolute limsup as $\alpha\uparrow1$.
The positive Hilbert–Schmidt limit above rules out a direct argument
by mean-square closeness of $G$ to $I_r$ in this basis. It leaves
cancellation in the quotient possible. Andréief evaluates the
integral against a product measure. It gives no replacement of the atomic base
measure by volume at this growing rank. The proof of actual GUE remains
open, even with RH and simplicity imposed.

### Removing the known frequencies from the quadratic term

For $\alpha\uparrow1$ let $P=F^*G^{-1}F$ denote the projection matrix
in this section, distinct from the scalar parity $P(t)$ above,
and $\phi(u)=|E\cap(E+u)|$. The order-two contribution in the discrete
determinant average is

$$
2L_T^P(\phi)+o(1),\qquad
L_T^P(h)=\frac1n\sum_{i\ne j} h(x_i-x_j)\det P_{\{i,j\}} .
$$

Indeed $4$ times the sum over unordered pairs becomes $2$ times the
ordered sum. Integrating the two indicators produces the overlap divided
by $T\ell_T$. The finitely wide edge strips cost $O_H(\log^2 T/n)$.
Replacing $T\ell_T$ by $n$ costs $o(1)$ by the bin bound above.

Choose a real even smooth cutoff $\psi$ compactly supported in $(-1,1)$
and equal to one near zero. Set $\widehat h=\psi\widehat\phi$ in the
$2\pi$ Fourier convention. Then $h$ is Schwartz. The contribution of
$h$ to the discrepancy vanishes in the successive limits. In fact,
writing $I$ for the identity on the labels,

$$
|L_T^P(h)-L_T^I(h)|\ll_h \sqrt{(n-r)/n}.
$$

For a proof let $d_i=1-P_{ii}$. Positivity of the principal minors of
$I-P$ gives $0\le 1-\det P_{\{i,j\}}\le d_i+d_j$. Also
$\sum d_i=n-r$ and $0\le d_i\le1$. Write $b_i=\sum_j|h(x_i-x_j)|$.
Cauchy–Schwarz reduces the estimate to $\sum_i b_i^2=O_h(n)$.
For the unit-bin counts above, $\sum c_j^3=O(n)$ by the microscopic
moment bound in [Arias de Reyna and Rodgers, §5.3](https://arxiv.org/pdf/2311.13441).
Indeed each bin lies in a sliding interval of length two for a full
unit of starting positions, disjoint up to boundaries across bins.
The outer strips are harmless by the local count bound. For
$k_j=\sup_{|u-j|\le1}|h(u)|$, Hölder and Young give
$\sum_i b_i^2\le\sum_j c_j(k*c)_j^2\le\|k\|_1^2\sum_j c_j^3$.

Montgomery's theorem, equations (2)–(4) in the same paper, gives
$L_T^I(h)\to\int h(u)(1-S(u)^2)\,du$. In detail, the limiting weighted
sum including the diagonal is $\widehat h(0)+\int |\xi|\widehat h(\xi)d\xi$.
Subtract $h(0)$ and use $\widehat{S^2}(\xi)=(1-|\xi|)_+$.
Removal of the height weight and passage to the dyadic block follow by
the same tail and cut estimates above, since the weight tends to one
uniformly on bounded unfolded differences. The continuum quadratic term
for $h$ is twice $\int h(u)\alpha^2(1-S(\alpha u)^2)\,du$ after the
height limit. It has the same limit as $\alpha\uparrow1$ by dominated
convergence.

Consequently, writing $H_{T,r}$ for the discrete minus continuous sum
of orders three through $r$ **at finite rank**, the exact remaining
target in the successive limits reduces to

$$
\lim_{\alpha\uparrow1}\limsup_{T\to\infty}
\left|2L_T^P(\phi-h)-
2\int (\phi-h)(u)\alpha^2(1-S(\alpha u)^2)\,du
+H_{T,r}\right|=0.
$$

This keeps the signed higher-order remainder intact. No passage through
an infinite series of actual-zero moments is needed. The cutoff can
equal one on any fixed closed subinterval of $(-1,1)$ containing zero
in its interior. The complementary frequencies and the higher orders
remain open. This reduction is a paper argument.
