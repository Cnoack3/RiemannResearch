# Weighted endpoint counts at one prescribed circle scale

This continues [the endpoint estimates](FZEndpointEstimates.md). The main unconditional result is a necessary and sufficient short-arc count for `LocalMass`. The main sufficient condition on sampled analytic products allows a weak distribution estimate in place of a first moment. Proving that estimate for a mollifier and constructing the smooth approximant are open here.

## Exact decomposition and the unconditional reduction

Fix $\alpha>0$. Count every occurrence of $\rho=\beta+i\gamma$ with $0<\gamma\le T$ according to its analytic multiplicity. Put $L=\log T$, $d=|\beta-1/2|$, $x=\{\alpha\gamma\}$ and write $\|x-z\|$ for distance modulo one. Let $N_>(v)$ count $d>v$. For $0\le\delta\le1/2$ we have the finite identity

$$
\sum_{d>\delta}e^{cLd}
=e^{cL\delta}N_>(\delta)+
\int_\delta^{1/2} N_>(v)cL e^{cLv}\,dv .
$$

Equality at the cutoff belongs to the core. In the soft sum below, splitting each summand into its core and exterior contributions is exact before dropping the exterior denominator. See `exterior_identity` and `soft_split`.

The repository's reflected Ingham estimate gives $N_>(v)\le CTL^3e^{-4Lv/3}$. For $0\le c<4/3$, $T\ge\max(2,e)$ and $g\ge0$, the identity gives

$$
\sum_{Ld>(3\log L+g)/(4/3-c)} e^{cLd}
\le C\left(1+\frac{c}{4/3-c}\right)T e^{-g}.
$$

The sum vanishes when the cutoff exceeds the strip. This estimate controls the exterior **simultaneously for every center and every scale**. In particular, any $g(T)\to\infty$ gives an $o(T)$ exterior.

Set $\delta_c=3\log L/((4/3-c)L)$. Then the following two conditions are equivalent for fixed $c$ in that range, with constants independent of $T$ and $z$.

$$
\sup_{z\in[0,1]}\ \sum_\rho
  \frac{e^{cLd}}{(1+L\|x-z\|)^2}=O(T)
\quad\Longleftrightarrow\quad
\sup_{z\in\mathbb R}\ \sum_{\substack{d\le\delta_c\\L\|x-z\|\le1/2}}
   e^{cLd}=O(T).
$$

Indeed a closed window costs at most $9/4$ times the soft sum. Conversely, shift the center in both directions by $(n+1/2)/L$ and use the telescoping weights $2(1/(n+1)-1/(n+2))$. For $L>1$ this bounds the soft core by four times the largest window. Add the exterior estimate at $g=0$. These are the constants in [FZCircleWindows](../Analysis/FZCircleWindows.lean) and [FZCoreMass](../Analysis/FZCoreMass.lean).

For example, $c=1/8$ gives the unconditional cutoff $Ld\le(72/29)\log L$. A separate **conditional** calculation with a uniform one-log slope $9/8$ gives $Ld\le\log L$. The latter uses only a fixed interior slope. Neither reduction proves the remaining window estimate.

## A weaker sufficient estimate on sampled products

Use the same $c$. Fix $\kappa\ge1$ with $2\alpha\kappa\ge1$, $K\ge0$ and $b>c\kappa$. For every large real $T$ and every $z\in[0,1]$ let

$$
 t_j=(j+z)/\alpha,\quad -1\le j\le\lfloor\alpha T\rfloor+1,
 \quad |t_j|\le T+1,\qquad h=(2\alpha L)^{-1}.
$$

Each zero in the closed window has $|\gamma-t_j|\le h$ for one of these indices. The endpoint padding includes wrapping arcs. Choose numbers $A_j\ge1$ and put $r_j=\kappa(1+\log A_j)$. The sufficient estimate `WeakProductBudget` has two parts.

1. The disjoint bins have counts
   $$
   \#\{j:e^n\le A_j<e^{n+1}\}\le BT e^{-bn},\qquad n=0,1,\ldots,
   $$
   with $B$ independent of $T,z,n$.
2. At each index with $256r_j<L$, write $r=r_j$, $t=t_j$ and $a=1/2+r/L+it$. There is a multiplier $m$ analytic on a neighborhood of the closed disk $|s-a|\le6r/L$. For $Q=\zeta m$ the following bounds hold.
   $$
   |Q(s)|\le A_j e^{Kr}\qquad(|s-a|=6r/L),
   $$
   $$
   |Q(s)-1|\le A_j e^{-L(\Re s-1/2)/\kappa}
   \quad\left(|\Im s-t|\le h,\quad 0\le\Re s-1/2\le\max(\delta_c,r/L)\right).
   $$
   Only the displayed values enter the hypotheses. At larger radii the test imposes no bound on $Q$.

**Why these suffice.** The second estimate gives $|Q-1|\le e^{-1}\le1/2$ at the center and throughout the right-hand part of the tube with $\Re s-1/2\ge r/L$. Reflect at the same ordinate. Every core zero in this tube satisfies $Ld\le r$. Its distance to $a$ is at most $3r/L$. The outer disk misses the pole and has left edge $1/2-5r/L>1/2-1/32$. For $0<u<R$, the product divisor counts the zeta order plus the multiplier order. The [Jensen bound](../Analysis/FZMollifiedJensen.lean) on the closed inner disk is

$$
 \#\{\rho:|\rho-a|\le u\}
 \le \frac{\log(M/|Q(a)|)}{\log(R/u)}
 \quad (M\ge1,\ |Q|\le M\text{ on }|s-a|=R).
$$

Take $u=3r/L$, $R=6r/L$ and $M=e^{(K+1)r}$. This gives $O_K(r)$ occurrences with multiplicity. For $256r\ge L$, the unit-interval count gives $O(L)=O(r)$, and $\delta_c\le1/256$ eventually gives $Ld\le r$ directly. The two cases have the same weighted cost $O_K(r e^{cr})$.

**Why a first moment is dispensable.** The exact finite partition in `logBand_sum` retains the last occupied bin. Choose $c<d'<b/\kappa$. In bin $n$,

$$
 r e^{cr}\le \frac{e^{d'r}}{d'-c}
 \le\frac{e^{2d'\kappa}}{d'-c}e^{d'\kappa n}.
$$

The resulting sum is at most $BT e^{2d'\kappa}/((d'-c)(1-e^{-(b-d'\kappa)}))$. In particular $b=1$ permits a weak $L^1$ bound. A first moment $\sum_j A_j\le BT$ implies that bin bound, whereas $A_j=N/j$ for $1\le j\le N$ obeys the bin bound with $N$ in place of $BT$ and has sum $N\sum_{j=1}^N1/j$. This numerical example distinguishes the two distribution assumptions. It makes no assertion about realizing those levels with a zeta product.

## What remains

The theorem `localMass_of_weak_product` uses the two sampled conditions above. There is no RH premise. **The estimates for actual sampled products are open in this development.** A possible next step is to bound the bin counts directly for the local weighted energies of the Dirichlet polynomial in [§2 of the proposal](FZEndpointEstimates.md#2-a-local-estimate-that-retains-multiplicities). That argument uses shell heights and the shell logarithm. One must still justify uniformity in the shift, the analytic estimates for the product and the change to the full height normalization here.

With a separate `SmoothMajorant` at the same tilt, `hlawka_of_weak_product` gives $D^*(T)=O_\alpha(1/\log T)$. For the matched absolutely continuous profile with zero endpoint values, `ac_of_weak_product` gives the signed limit for all periodic absolutely continuous complex tests. A bound of this order alone gives neither the sharp upper constant nor uniform convergence in Conjecture A. The sampled-product route and the separate exceptional-length criterion address different upper bounds.
