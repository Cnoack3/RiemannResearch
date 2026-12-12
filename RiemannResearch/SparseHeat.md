# Sparse Gaussian determinant tests for a closed strip

**Paper corollary, 12 December 2026.** The linear power inequality and Ingham's density theorem shorten the list of prime tests. A second version uses a much shorter list on almost all block indices. Neither argument proves the prime bound.

## The test and inverse formula

Use the [two-scale prime sums](TwoScalePrimeSign.md). For integers $k,m\ge1$ put $H=k^4$, $n=mH$, $a=mk^2$ and

$$
 P_m=\frac1{\sqrt{\pi a}}\sum_{p\le e^{2n}}(\log p)e^{-(\log p-n)^2/a},\quad
 B_m=\frac{e^{n+a/4}-P_m}{e^{n/2+a/16}},\quad
 \Delta_m=B_m^2-B_{2m}.
$$

Thus $\Delta_m\le0$ means $P_m^2+P_{2m}\le2e^{n+a/4}P_m$. Let $D=\sup_\rho|\Re\rho-1/2|$ over the nontrivial zeta zeros. Fix $0\le\theta<1/2$ and for sufficiently large $k$ set

$$
 q(x)=\frac{4x}{3-2x},\qquad
 L_k=\left\lfloor k^{\,1-q(\theta)-1/\log\log k}\right\rfloor .
$$

Choose any positive integers $h=h_k$, including $h=1$. Only the indices $m=hr$ and $2hr$ with $1\le r\le L_k$ are needed. Then

$$
 \boxed{\quad
 \lim_{k\to\infty}\max_{1\le r\le L_k}
 \frac{\log(1+e^{-2hrH\theta}[\Delta_{hr}]_+)}{2hrH}
 =(D-\theta)_+ .\quad}
$$

In particular $\theta=0$ recovers $D$ with $L_k=o(k e^{-\sqrt{\log k}})$. Arbitrarily large gaps between tested values of $k$ are allowed. For every fixed $\theta$, each of the following conditions is equivalent to **all nontrivial zeros lying in the closed strip** $|\beta-1/2|\le\theta$.

* At arbitrarily large $k$, $\Delta_{hr}\le e^{2hrH\theta}/4$ for every $1\le r\le L_k$.
* At arbitrarily large $k$ the single aggregate
  $L_k^{-1}\sum_{r=1}^{L_k}e^{-4hrH\theta}\Delta_{hr}^2$ is at most 1.

At $\theta=0$ one may require the exact sign $\Delta_{hr}\le0$ instead. The aggregate uses both signs of the defect and requires no maximization. If $S$ is the set of tested slopes $\theta\in[0,1/2)$ passing either criterion cofinally, then $D=\inf(S\cup\{1/2\})$.

## Proof

The [heat contour estimate](HeatPrimeTest.md), uniform in all $m\ge1$ since $n\ge k^2$, gives

$$
 B_m=2\Re\sum_{0<\gamma\le2k}z_\rho^m+\tfrac12+o(1),\qquad
 z_\rho=e^{H\lambda_\rho},\qquad
 \lambda_\rho=\rho-\tfrac12+\frac{\rho^2-1/4}{4k^2}.
$$

Copies count with multiplicity. There are $O(k\log k)$ in all. Put $d_k=\max\Re\lambda_\rho$ over this list. Since $\gamma>1$, $d_k\le D-1/(16k^2)$. Reflection and eventual inclusion of every fixed positive ordinate give $d_k\to D$. The bound $|\Delta_m|\ll(k\log k)^2 e^{2mH[d_k]_+}$ gives the upper limit in the box. If $D\le\theta$ and $\theta>0$, the scaled readings $e^{-mH\theta}B_m$ tend uniformly to zero. If $D=\theta=0$, $B_m\to1/2$ uniformly. The aggregate therefore tends to 0 in the first case and $1/16$ in the second.

Suppose $D>\theta$. Fix $\theta<s<c<D$ and retain only the $N_s$ copies with $\beta>1/2+s$. For $\theta=0$ one can take $s=c/2$. Ingham gives

$$
 N_s\le k^{1-q(s)+o(1)},\qquad 256N_s\le L_k
$$

eventually since $q(s)>q(\theta)$. The list contains a maximizer for all large $k$, because the discarded exponents have real parts at most $s$. Set

$$
 X_r=e^{-chrH} B_{hr},\qquad w_\rho=(e^{-cH}z_\rho)^h .
$$

The discarded sum costs $O(k\log k)e^{-(c-s)hrH}$ and the original remainder costs $O(e^{-chrH})$. Thus $|X_r-2\Re\sum_{\rm retained}w_\rho^r|\le1$ throughout $1\le r\le256N_s$. The largest modulus is $e^{hH(d_k-c)}\ge3$ eventually. By [linear_power_defect](Analysis/LinearPowerDefect.lean), some $1\le r<128N_s$ satisfies

$$
 e^{-2chrH}\Delta_{hr}=X_r^2-X_{2r}>
 \frac{e^{2hrH(d_k-c)}}{50},\qquad
 \Delta_{hr}>\frac{e^{2hrHd_k}}{50}.
$$

Removing the auxiliary tilt loses nothing in the exponent. This proves the lower limit. The same term forces the aggregate above $e^{4hH(d_k-\theta)}/(2500L_k)$, which tends to infinity. This proves the stated inverse tests, including the strip boundary.

The subtraction $1/\log\log k$ in the horizon may be replaced by any positive sequence tending to zero. Any strictly improving fixed-abscissa density exponent can also replace Ingham locally. For example, for $1/5\le\theta<9/32$ take $q(x)=(40x-4)/(11+10x)$ from Guth–Maynard and choose $s$ just above $\theta$. See [the density profile](TiltDensityProfile.md) for the estimates and references.

## A shorter list when several block indices are available

Use the original Ingham $q$ and replace $L_k$ **inside each test** by $M_k=\lceil\log k/\sqrt{\log\log k}\rceil$. On the strip all large $k$ still pass. Outside it, for every fixed $\theta<s<D$, at most $K^{1-q(s)+o(1)}=o(L_K)$ integers $k\in[K,2K]$ can pass. Consequently it suffices to have at least $L_K$ passing integers there for arbitrarily large $K$, with the original $L_K$ counting block indices. One may preselect any $L_K$ distinct integers in that interval and demand success on all of them.

Indeed consider the upper envelope of $x(\beta-1/2)+(\beta^2-1/4-\gamma^2)/4$ near $x=k^2$. For $K^2/2\le x\le5K^2$ all leaders have $\beta>1/2+s$ eventually, by comparison with one fixed zero farther right. Their heights are $O(K)$, so the number of corners is at most $K^{1-q(s)+o(1)}$ by Ingham and the linear-envelope argument in [FourPrimeReadings, section 3](FourPrimeReadings.md). A corner excludes at most one square $j=k^2$ within distance $(\log j)^4$ because successive squares are separated by at least $2K$.

At every other square retain the copies with $d_k-\Re\lambda_\rho\le\epsilon=(\log j)^4/(100j^2)$. Section 3 of that note bounds their count by $O(\log j/\log\log j)$, so $256$ times the count fits $M_k$ eventually. Use the preceding tilt proof with $c=d_k-\epsilon/2$. The discarded trace costs $O(k\log k)e^{-H\epsilon/2}=o(1)$, the tilted remainder tends to zero since $c\to D>0$, and the maximal modulus is at least $e^{H\epsilon/2}$. This proves the same violation at every nonexcluded square.

**Limits of sparsification.** The dilation $h_k$ may grow arbitrarily fast. A purely dyadic list of powers need not detect a finite family. Take all three cube roots of unity times $R>3$. At every dyadic $m$, both power sums at $m$ and $2m$ vanish. Adding $1/2$ to the doubled real trace gives $\Delta_m=-1/4$ on the entire dyadic list. A dyadic-only conclusion would need additional input about the actual zeros.

The finite lemma is in [LinearPowerDefect.lean](Analysis/LinearPowerDefect.lean). The prime comparison, density compression and sparse inverse formulas above are paper arguments. The density input is [Chourasiya and Simonič, Theorem 1](https://arxiv.org/abs/2507.15184), also used in [the repository's Ingham analysis](Analysis/ActualInghamLittlewoodDensity.lean).
