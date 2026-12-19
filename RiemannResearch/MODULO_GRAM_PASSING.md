# How far Pareto Gram estimates prove passing

For the grid and normalization see [the finite criterion](MODULO_SIMPLICITY_AND_SIGNS.md).
The all-height conclusion under RH alone remains open. The proof splits
into a direct interval certificate, a sharp growth law, and an estimate
for a growing block of the Gram matrix.

## An unconditional passing interval

Let $g_j(n)=(n\bmod j)/j$, $s=1/2+it$ and
$M_s f=\int_1^\infty f(\lfloor x\rfloor)x^{-s-1}\,dx$.
For $n\ge1$ the exact residual
$r=1-g_2-g_3-g_6$ equals $1$ at $0\bmod 6$, $-1$ at $5\bmod 6$,
and zero elsewhere. Put $w(x)=|r(\lfloor x\rfloor)|x^{-3/2}$
on $x>1$ and extend by zero. Among $w(x),w(x+2),w(x+4)$ at most one
is nonzero. Every nonzero term samples an argument at least 5.
Almost everywhere this gives

$$
w(x)+w(x+2)+w(x+4)\le
  \frac9{100}\mathbf 1_{(1,5]}(x)+x^{-3/2}\mathbf 1_{(5,\infty)}(x).
$$

Translation invariance gives
$3\int w\le 36/100+2/\sqrt5\le 63/50$, so $|M_sr|\le21/50$.
The exact arithmetic identity is
$M_sg_j=(1/j-j^{-s})\zeta(s)/s$. Each symbol has modulus at most 2,
while the modulus at $j=2$ is at least $1/6$ by the reverse triangle
inequality. Thus

$$
  1/|s|\le 21/50+36|M_sg_2|.
$$

For $|t|\le23/10$ we have $|s|\le59/25$, hence
$|M_sg_2|>1/12000$. The truncation error at $n^8$ terms is at most
$2n^{-4}$. For every $n\ge32$ this leaves more than $n^{-3}$ in
the first reading alone. This proves the cases $R=0,1$ of the
integer-height criterion with $R+1$. The proof uses no numerical
zero locations. This interval is zero-free, so it does not test an
interval known to contain zeros.

## A sharp cost at every fixed ordinate

For real coefficients indexed by $2\le j\le N+1$, put

$$
 v_a=\sum_j a_jg_j,\qquad D_a(s)=\sum_j a_j(j^{-1}-j^{-s}),\qquad
 K(s)=\sup_{N,a:\,v_a\ne0}\frac{|D_a(s)|^2}{\|v_a\|_P^2}.
$$

Lean formulates $K(s)\le B$ as the family of inequalities
$|D_a(s)|^2\le B\|v_a\|_P^2$ over every $N,a$.
Here $\|v_a\|_P^2=a^\top G_Na$ uses the full physical Pareto norm,
including the infinite tail. For $s=1/2+\delta+ic$, $\delta>0$
and $s\ne1$, the exact identity
$M_sv_a=(\zeta(s)/s)D_a(s)$ and Cauchy–Schwarz yield

$$
 K(s)\le\frac{1}{2\delta\,|\zeta(s)/s|^2}
$$

when $\zeta(s)\ne0$.

Under RH the finite residue spans are dense in the full Pareto space.
Consequently any bound $B$ on the Gram quotients gives
$|M_sf|^2\le C\|f\|_P^2$ for every real $f$, where
$C=B|\zeta(s)/s|^2$. To see how much this costs, let $e$ be the indicator
of the first physical site and put $Tf(x)=2f(x/2)$ in step coordinates,
with zero below 2. Then

$$
 \|Tf+u e\|_P^2=2\|f\|_P^2+u^2/2,\qquad
 M_s(Tf)=pM_sf,\qquad p=2^{1-s},\quad M_se=(1-2^{-s})/s.
$$

The real two-vector functional
$J(f,g)=2\Re M_sf+2\Im M_sg-\|f\|_P^2-\|g\|_P^2$ is at most $2C$.
Apply $T$ to the pair
$((\Re p)f-(\Im p)g,(\Im p)f+(\Re p)g)/2$ and add
$2(\Re M_se,\Im M_se)e$. The resulting value satisfies the exact recursion

$$
 J_{\rm new}=2^{-2\delta}J_{\rm old}+2|M_se|^2.
$$

If $|M_se|^2>(1-2^{-2\delta})C$, each step increases $J$ by a
fixed positive amount, contradicting the bound. This proves

$$
 \frac{|(1-2^{-s})/s|^2}{(1-2^{-2\delta})|\zeta(s)/s|^2}\le K(s).
$$

At a point of order $m$ (including $m=0$), analytic factorization now
gives $K(1/2+\delta+ic)\asymp_c\delta^{-(2m+1)}$ as $\delta\downarrow0$.
All constants may depend on $c$. Under RH the existence of arbitrarily
small positive shifts with $K(s)\le\delta^{-4}$ at every fixed $c$ is
equivalent to passing at every height. A single double zero would force
failure at all sufficiently small shifts at that ordinate.

## A block that meets the test at all heights

For a finite section of rank $N$, let $H=N+1$. Möbius inversion gives
$a_j=-\sum_{k\mid j}\mu(j/k)\Delta v_a(k)$ for $2\le j\le H$, with
$\Delta v(k)=v(k)-v(k-1)$ and $v(0)=0$. For $\Re s\ge1/2$
the modulus of each symbol is at most $2/\sqrt j$.
Reversing the divisor summation gives

$$
\begin{aligned}
 |D_a(s)|&\le2\sum_{k\le H}|\Delta v_a(k)|
 \sum_{j\le H:\,k\mid j}j^{-1/2}\\
 &\le4\sqrt H\sum_{k\le H}|\Delta v_a(k)|/k
 \le8 H\|v_a\|_P.
\end{aligned}
$$

The final step uses Cauchy–Schwarz and the physical difference energy
$\sum_{k\le H}|\Delta v_a(k)/k|^2\le4\|v_a\|_P^2$. The fourth-power
inequality therefore holds simultaneously at every height whenever
$8H\delta^2\le1$. This estimate grows with $N$.

## The remaining orthogonal estimate

Take $\delta_k=1/(4(k+1))$ and $M_k=(k+1)^2-1$. Then
$16(M_k+1)\delta_k^2=1$. Project in the physical Gram norm onto
the first $M_k$ atoms. On this subspace the symbol norm is at most
$1/(2\delta_k^2)$ times the physical norm, by the preceding bound.
It suffices to prove that for every fixed $c$, for arbitrarily large
$k$, the following holds simultaneously for all $N\ge M_k$ and all
real coefficient vectors satisfying the indicated constraints.

$$
 v_a\perp_P\operatorname{span}\{g_2,\ldots,g_{M_k+1}\}
 \quad\Longrightarrow\quad
 2\delta_k^2 |D_a(1/2+\delta_k+ic)|\le\|v_a\|_P .
$$

The vector can have nonzero coefficients on the first block. The
restriction concerns the full inner product. Pythagoras and the triangle
inequality then give $K(s)\le\delta_k^{-4}$. Conversely, if the order is at most one,
the sharp upper estimate is at most $U_c\delta_k^{-3}$ for all large $k$.
Then $4U_c\delta_k\le1$ gives the displayed inequality on the whole
space of finite combinations, hence also on the specified complement.
Under RH this makes the orthogonal estimate equivalent to passing at
every height. Its independent proof is **open**. The RH density argument supplied the lower
estimate and gave no uniform upper estimate on those directions.
