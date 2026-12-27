# Sparse Mertens energy and simple zeros

This entry follows the user's Pareto Fourier question and the sparse Gaussian argument in
[the cubic energy note](THEOREM_CATALOG_MERTENS_CUBIC_20261226.md).
This entry gives a different proof using a finite Mellin transform. It also
records a direct convolution proof with constants below.

## Lean declarations

Module [RH/MertensSparseEnergy.lean](RH/MertensSparseEnergy.lean), namespace
`RiemannResearch.RH.MertensWeightedEnergy`.

Write $M(x)=\sum_{n\le x}\mu(n)$ and
$$
 E(X)=\int_1^X |M(x)|^2\frac{dx}{x^2},\qquad
 Y=\log X,\qquad f(u)=e^{-u/2}M(e^u).
$$
Thus $E(e^Y)=\int_0^Y|f(u)|^2\,du$ for $Y\ge0$.

- `SparseCubic` says that for every $\varepsilon>0$ and every real $L$ there is
  $X\ge1$ with $\log X\ge L$ and $E(X)\le\varepsilon(\log X)^3$.
- `rh_and_simple_of_sparse_sequence` proves RH and simplicity of every
  nontrivial zeta zero from $X_j\to\infty$ and $E(X_j)=o((\log X_j)^3)$.
  `sparseCubic_of_sequence` passes to the preceding quantifiers.
  `SparseCubic.rh` and `simple_on_line_of_sparse` give the separate implications.
- `multiple_forces_cubic` proves that if $\rho$ is a critical-line zero
  with $\zeta'(\rho)=0$, there exists $c>0$ such that
  $E(X)>c(\log X)^3$ for **every** sufficiently large real $X$.
- `stopped_sq` bounds the finite Mellin transform, including the complete last cell.
  `pareto_le_prefix` in the preceding module is now public for reuse.

## Conditional research reduction

**Open** — supply the sparse sequence for the actual Möbius function, even assuming RH
and Dirichlet GRH. The implication has no RH, GRH, Hardy–Littlewood, simplicity or
GUE hypothesis. It has no bound on the ratios of successive good cutoffs.
It makes no claim of simplicity for other $L$-functions.

The theorem `sparse_iff_signed` gives an equivalent arithmetic target. For
every $\varepsilon>0$ find arbitrarily large integers $N$ such that
$$
  2\sum_{1\le a<b\le N}\mu(a)\mu(b)
      \sum_{n=b}^N \frac1{n^2}
   \le \varepsilon\log^3(N+1).
$$
The signed sum is `offDiagonal 0 N` by `offDiagonal_pair_sum`. Indeed
$\sum_{n\le N}M(n)^2/n^2$ equals this sum plus the nonnegative diagonal
$\sum_{n\le N}n^{-2}\sum_{a\le n}\mu(a)^2\le 1+\log(N+1)$.
The exact Pareto weight of a complete cell is $1/(n(n+1))$.
The two weights differ by a factor between 1 and 2. Passing to the last
complete cell at a real cutoff costs at most $\log 2$ on the logarithmic
scale. Only an upper bound on the signed sum is required.

## How the Lean proof works

Put $N+1=\lfloor X\rfloor$. Take a center $\rho$ on the critical line,
$s=\rho+z$ and $A(s)=(s-1)\zeta(s)$ with the removable value at 1. Write
$$
 P_N(s)=\sum_{n=1}^N M(n)(n^{-s}-(n+1)^{-s})
       =s\int_0^{\log(N+1)} f(u)e^{-(s-1/2)u}\,du,\qquad
 R_N(s)=s-1-A(s)P_N(s).
$$
On the half-disk $|z|\le4$, $\Re z\ge0$, the discrete Cauchy–Schwarz estimate gives
$$
 |P_N(s)|^2\le |s|^2(1+\log(N+1))\sum_{n\le N}M(n)^2/n^2.
$$
Consequently $P_N=o(Y^2)$ uniformly there along any good sequence.
On $\Re z\ge2$ the absolutely convergent reciprocal zeta series gives
$R_N=A(s)(P_\infty-P_N)=O_\rho((N+1)^{-1})$.
This estimate uses only absolute convergence far to the right.

If $\rho$ is a multiple zero, $|A(\rho+z)|\le B|z|^2$ on the half-disk.
Apply the maximum modulus principle to
$$
  p(z)R_N(\rho+z)\frac{\exp(Y(z+z^2)/32)}{(1+Yz)^2}
$$
with $p=1$. On the boundary either $\Re z\ge2$ and the exponential costs
at most $e^Y$, or $\Re(z+z^2)\le0$. In the second case use
$|1+Yz|^2\ge1+Y^2|z|^2$. The bound in the half-disk is independent of $Y$.
At $z=K/Y$ with $K>0$ fixed, the absolute value tends to
$|\rho-1|e^{K/32}/(1+K)^2$. Taking $K$ large contradicts the bound.
Lean chooses $K$ first, then a small energy tolerance and a single good cutoff.

For a putative zero $s=\rho+t$, $0<t<1/2$, use $p(z)=z^2$. Now
$|p(z)A(\rho+z)|\le B|z|^2$ automatically. At $z=t$ the numerator
has modulus $t^2|s-1|\exp(Y(t+t^2)/32)$, again impossible.
The existing analytic continuation criterion for the reciprocal zeta function
then yields RH.

## A direct Fourier proof with quantitative constants

This section records the original calculation. The
[all-order theorem](THEOREM_CATALOG_MERTENS_MULTIPLICITY_20261227.md) gives the finite-set bound in Lean,
including the double-zero case, and an explicit mixed-order remainder on paper.

The following calculation gives a second proof and an explicit bound. It uses
no estimates on $M$ beyond the chosen cutoff. Extend $f$ by zero for negative
arguments. On $u\ge0$ define
$$
 g(u)=e^{-u/2}(\lfloor e^u\rfloor-2\lfloor e^u/2\rfloor)
$$
and extend it by zero too. Then $|g(u)|\le e^{-u/2}$ for $u\ge0$ and the
convolution identity holds exactly.
$$
 q(u)=(f*g)(u)=e^{-u/2}\{u-2(u-\log 2)_+\},\qquad u\ge0.
$$
Indeed the first floor gives $\sum_{dn\le e^u}\mu(d)(u-\log(dn))=u$
after removing $e^{-u/2}$, by $\sum_{d\mid k}\mu(d)=\mathbf1_{k=1}$.
The second floor shifts $u$ by $\log 2$.

Use transforms with kernel $e^{-zu}$, and put $s=1/2+z$. Then
$$
 G(z)=(1-2^{1-s})\zeta(s)/s,\qquad Q(z)=(1-2^{1-s})/s^2 .
$$
The first identity follows by expanding the floors for $\Re s>1$, then by
analytic continuation to $\Re s>0$ since $g$ decays exponentially. The
second follows directly. Derivatives under these integrals are justified by
the same decay. No transform of $f$ on the critical line is assumed.

If $\rho=1/2+i\gamma$ is a multiple zero, $G(i\gamma)=G'(i\gamma)=0$,
while $Q(i\gamma)\ne0$. Thus
$$
 K(t)=\int_0^t g(v)e^{-i\gamma v}(t-v)^2\,dv
 =G''(i\gamma)-\int_t^\infty g(v)e^{-i\gamma v}(t-v)^2\,dv,
 \qquad |K(t)|\le |G''(i\gamma)|+16e^{-t/2}.
$$
By Fubini on a finite triangle,
$$
 Q(i\gamma)Y^2+O(Y)
 =\int_0^Y q(u)e^{-i\gamma u}(Y-u)^2du
 =\int_0^Y f(u)e^{-i\gamma u}K(Y-u)\,du.
$$
Cauchy–Schwarz bounds the modulus by
$(|G''(i\gamma)|+16)\sqrt{Y E(e^Y)}$. This alone proves the positive cubic
lower bound. To see RH directly, if $1/2<\Re\rho<1$, let
$\lambda=\rho-1/2$. Since $G(\lambda)=0$,
$$
 \left|\int_0^Y q(u)e^{-\lambda u}du\right|
 \le 2 e^{-(\Re\lambda)Y}\sqrt{YE(e^Y)}.
$$
Indeed the inner integral over $0\le v\le Y-u$ equals the negative tail
and is bounded by $2e^{-(\Re\lambda+1/2)(Y-u)}$.
The left side tends to $|Q(\lambda)|>0$. The functional equation accounts
for the other side of the strip.

### Contributions of any finite set of multiple zeros

Assume $E(e^Y)/Y^3$ stays bounded along a sequence tending to infinity.
Use $\phi(x)=1-3x/2+x^3/2$ in place of the quadratic weight in the
preceding finite triangle. For a multiple zero, uniformly on $0\le u\le Y$
and $Y\ge1$,
$$
 \int_0^{Y-u}g(v)e^{-i\gamma v}\phi((u+v)/Y)\,dv
 =\frac{3uG''(i\gamma)-G'''(i\gamma)}{2Y^3}
  +O(Y^{-2}e^{-(Y-u)/2}).
$$
Extend the polynomial to infinity and use $G=G'=0$. The subtracted tail
has the stated bound because $\phi(1+w)=(3w^2+w^3)/2$. After integration
against $f(u)e^{-i\gamma u}$ the two error terms cost $O(Y^{-1})$
and $O(Y^{-1/2})$ by Cauchy–Schwarz. The left side of the convolution
identity tends to $Q(i\gamma)$ by dominated convergence. Therefore
$G''(i\gamma)\ne0$, which rules out any zero of order at least three on
the line under this boundedness assumption, and
$$
 \int_0^1 \frac{f(Yx)}Y\,x e^{-i\gamma Yx}\,dx
 \longrightarrow \frac{2}{3\rho\zeta''(\rho)}.
$$
For any finite set $F$ of distinct double zeros on the line, the Gram matrix
of the tests $x e^{i\gamma Yx}$ tends to $I/3$ by integration by parts.
Projecting $f(Yx)/Y$ onto their span and choosing a sequence realizing the
liminf gives
$$
 \liminf_{X\to\infty}\frac{E(X)}{\log^3 X}
 \ \ge\ \frac43\sum_{\rho\in F}\frac1{|\rho\zeta''(\rho)|^2}.
$$
If the liminf is infinite this holds trivially. One conjugate pair alone
gives $8/(3|\rho\zeta''(\rho)|^2)$. The original `multiple_forces_cubic` supplies an unspecified positive constant.
The subsequent `Fourier.finite_order_energy` gives the displayed finite-set
constant in eventual form.
