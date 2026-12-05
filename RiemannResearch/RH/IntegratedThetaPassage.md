# An integrated prime-counting reward on the passage rows

For the original row-major prime array, replace each slope by a normalized integral of the Chebyshev error. Keep the row order, switching rule and unit clock interval. A nonpositive optimal score at arbitrarily large row counts is equivalent to RH. The score is a finite function of the primes through the last array entry. Its proposed upper bound is open. The [Lean passage criterion](../Analysis/IntegratedThetaPrimeTwoInputs.lean) uses two analytic inputs. They are the integrated ψ explicit formula with a normalized remainder bounded by C/√x, and the count of ordinary primes in short intervals of length x^(9/10). The [growth theorem](../Analysis/IntegratedThetaPrimeCriterion.lean) needs only a uniformly bounded normalized remainder for its exponent calculation. The Gaussian prime-sum alternative later in this note is a separate written argument. No Airy limit for the changed rewards is asserted.

## The arithmetic computation

Put $\theta(x)=\sum_{q\le x}\log q$ over primes. For real $x\ge2$ define

$$a(x)=x^{-3/2}\int_2^x(\theta(t)-t)\,dt
=x^{-3/2}\left[\sum_{q\le x}(x-q)\log q-\frac{x^2-4}{2}\right].$$

For $m=n^3$, fill $n$ rows of $3m$ columns with the first $D=3nm$ primes in increasing row-major order. Put $Q=p_D$. In the clock cell of prime $p$ use constant slope $a(p)$, so an entire cell contributes $a(p)/m$. The rows cover $[-1,2]$. Let $V_n$ be the maximum score on $[0,1]$ over paths visiting rows $n,\ldots,1$ with nondecreasing switch times. The zero-duration visits permit a path to stay entirely in any chosen row. There is no centering in this statistic. Equivalently, start with the cumulative integral of the first visited row and update at each subsequent row $W$ by $G_{\mathrm{new}}(t)=W(t)+\max_{0\le s\le t}(G_{\mathrm{old}}(s)-W(s))$, with $W$ the integrated slope.

[Johnston, Theorem 1.2](https://arxiv.org/pdf/2201.06184#page=2) ([published paper](https://doi.org/10.4153/S0008439522000212)) proves that RH is equivalent to strict negativity of the integral for every real $x>2$. In particular RH implies $V_n\le0$ for all $n$. We show the stronger alternative that if RH fails, then **every sufficiently large array contains a complete row of large positive slopes**. In fact, with $d_*=\sup_\rho(\Re\rho-1/2)$ over nontrivial zeros,

$$\lim_{n\to\infty}\frac{\log(1+(V_n)_+)}{\log Q}=d_*.$$

This recovers the same exponent as the [reflected passage on a cumulative zero prefix](ReflectedPassageOriginRigidity.md). Thus a bounded positive part along an unbounded sequence suffices for RH. The same conclusion holds for subpolynomial positive growth along such a sequence.

## A trace for the proof

Let $z=\rho-1/2=\delta+i\gamma$ and $c_\rho=-1/[\rho(\rho+1)]$. Sum over all nontrivial zeros with multiplicities. The [integrated explicit formula for $\psi$](https://sites.unimi.it/molteni/research/papers-pdf/36-molteni-Primes_in_explicit_short_intervals_on_RH.pdf#page=2) gives

$$\int_2^x(\psi(t)-t)\,dt
=\sum_\rho c_\rho x^{\rho+1}+O(x),\qquad
F(u)=\sum_\rho c_\rho e^{uz}.$$

This formula is unconditional. Since $\psi(x)-\theta(x)=\sum_{2\le k\le\log_2 x}\theta(x^{1/k})=O(\sqrt x)$ by Chebyshev's bound on $\theta$, integration gives $a(x)=F(\log x)+O(1)$. The series for $F$ is real by conjugation. The [zero count](https://mathworld.wolfram.com/Riemann-vonMangoldtFormula.html) implies $\sum_\rho |c_\rho|(1+|z|)^{1/2}<\infty$. Reflection gives $|\delta|\le d_*$, so $|F(u)|\ll e^{d_*|u|}$ for all real $u$. For $u\ge0$, $|h|\le1$, the bound $|e^{hz}-1|\ll\min(1,|hz|)\le|hz|^{1/2}$ gives

$$|F(u+h)-F(u)|\ll e^{d_*u}|h|^{1/2}.$$

The deterministic upper bound $V_n\ll1+Q^{d_*}$ follows from the unit path length.

## A large positive value near every large cutoff

Assume $d_*>0$. Fix $\max(0,d_*-0.04)<\lambda<d_*$. Let $U=\log Q$ and choose $0<\eta<1/20$ so $(1-\eta)d_*>\lambda$. For a sufficiently small fixed $b>0$ put $d_b=\max_\rho\Re(z+bz^2)$. This maximum exists since the real exponent tends to $-\infty$ with $|\gamma|$. Also $d_b\to d_*$ as $b\downarrow0$, by testing each fixed zero for the lower bound and using $d_b\le d_*+b/4$ for the upper bound. Choose $b<\eta^2/1000$ so $(1-\eta)d_b>\lambda$.

Convolve in the proof with the Gaussian density $g_{bt}(r)=e^{-r^2/(4bt)}/\sqrt{4\pi bt}$ for $t>0$. Absolute summability and the exponential bound justify integration term by term. The Gaussian transform gives

$$\int_{\mathbb R}F(v)g_{bt}(v-t)\,dv
=\sum_\rho c_\rho e^{t(z+bz^2)}
=e^{td_b}\big(P_b(t)+O_b(e^{-\kappa_b t})\big).$$

Here $\kappa_b>0$ separates the finite maximal set from the other real exponents. The real trigonometric polynomial $P_b$ has nonzero frequencies $\gamma(1+2b\delta)$, since ζ has no real nontrivial zero. At the maximizing real part the frequencies of distinct zeros are distinct, because $z\mapsto z+bz^2$ is injective for $|\Re z|\le1/2$ when $b<1$. Multiplicities reinforce the coefficients. Hence $P_b$ has zero mean and positive mean square, implying it takes positive values. A neighborhood of a positive value in the compact closure of the phase orbit is visited with bounded gaps. Indeed, translates of this neighborhood cover the compact subgroup, and a finite subcover suffices.

Consequently some $t=(1-\eta)U+O_b(1)$ gives a convolution $\gg_b e^{d_b t}$. The part outside $[(1-2\eta)U,U]$ is $o(1)$. To verify this, write $r=v-t$, so $|r|\ge\eta U/2$ outside. The absolute integral there is at most $C\exp(d_* t+2bt d_*^2-\eta^2 U/(64b))$ for large $U$, using $d_*|r|\le r^2/(8bt)+2bt d_*^2$ and a Gaussian tail bound. Our choice of $b$ makes the exponent negative. Since the kernel is positive of mass one, some $v$ in the indicated interval satisfies $F(v)\ge2Q^\lambda$ for every sufficiently large $Q$.

## From one positive value to one full row

Put $x=e^v\in[Q^{1-2\eta},Q]$. For $y\in[x-x^{0.9},x]$, the logarithmic displacement is $O(x^{-0.1})$. The Hölder estimate bounds the loss by $O(Q^{d_*}x^{-0.05})=o(Q^\lambda)$ since $0.05(1-2\eta)>0.04$. Thus $a(y)\ge Q^\lambda$ on the entire interval. The unconditional [prime number theorem in short intervals, Guth–Maynard](https://annals.math.princeton.edu/2026/203-2/p06), gives $\gg x^{0.9}/\log x$ consecutive primes there. This exceeds $6m$ eventually since $0.9(1-2\eta)>3/4$ and $m=O(Q^{3/4})$. The run lies within the first $D$ primes and contains a complete aligned row of $3m$ cells. Staying in that row on $[0,1]$ gives $V_n\ge Q^\lambda$. Letting $\lambda\uparrow d_*$ proves the limit.

**The outstanding prime inequality** is $V_n\le0$ along arbitrarily large row counts, or even $(V_n)_+=Q^{o(1)}$ along such counts in the sense $\log(1+(V_n)_+)/\log Q\to0$. The heat parameter and zeros occur only in the proof of the converse. Computing $V_n$ uses the primes through $Q$ and the finite path rule. The Airy weak limit for the cosine rewards supplies no upper bound for these integrated rewards.

## An alternative using a Gaussian prime sum

The primes and row order are those of the three passage fields. The statistic below averages a signed explicit formula over the middle third of each row. It has no random zero label. Its growth exponent recovers the largest horizontal displacement after a second limit in a Gaussian parameter. The required arithmetic upper bound is open. This is an analytic deduction from the explicit formula and the prime number theorem.

### A finite test on each row

Fix $a>0$ and $0<b<1/8$. Set $t(u)=a+bu$ and $g_t(v)=e^{-v^2/(4t)}/\sqrt{4\pi t}$. For a prime $p$ put $u=\log p$ and form the deficit

$$B_{a,b}(p)=e^{a/4}p^{1/2+b/4}-\sum_{2\le k\le p^2}\frac{\Lambda(k)}{\sqrt k}g_{t(u)}(u-\log k).$$

Here $\Lambda$ is the von Mangoldt function, so only prime powers contribute. For $n$ rows put $m=n^3$, $D=3nm$, $Q_n=p_D$ and $I_j=\{3m(j-1)+m+1,\ldots,3m(j-1)+2m\}$. Those $m$ cells are the clock interval $[0,1]$ inside row $j$ on $[-1,2]$. Define

$$M_n(a,b)=\max_{1\le j\le n}\left(\frac1m\sum_{i\in I_j}B_{a,b}(p_i)\right)_+.$$

The positive part is taken **after** averaging. For fixed $b$ let $d_b=\max_\rho\{\delta+b(\delta^2-\gamma^2)\}$, where $\rho=1/2+\delta+i\gamma$ ranges over all nontrivial zeros. Then

$$\lim_{n\to\infty}\frac{\log(1+M_n(a,b))}{\log Q_n}=\max(0,d_b).$$

In particular $M_n$ is bounded when $d_b\le0$, and $M_n\asymp_{a,b} Q_n^{d_b}$ when $d_b>0$. The constants can depend on the fixed parameters.

### The all-height trace

Write $z=\rho-1/2$ and sum with multiplicity over both signs of the ordinate. Let $F(u)=\sum_\rho e^{az^2}e^{u(z+bz^2)}$. This converges absolutely for $u\ge0$ by Gaussian decay and the [zero count](https://mathworld.wolfram.com/Riemann-vonMangoldtFormula.html). It is real by conjugation. Apply the unconditional [Guinand–Weil formula, Proposition 5](https://link.springer.com/article/10.1007/s00209-021-02820-9), with the even entire test $h(r)=e^{-t r^2}\cos(ur)$, $t=t(u)$. Its Gaussian decay in a fixed horizontal strip suffices for each fixed $u$. Reflection $z\mapsto-z$ makes the sum of $h(z/i)$ equal to $F(u)$. The Fourier transform with angular frequency $v$, divided by $2\pi$, is $(g_t(v-u)+g_t(v+u))/2$. Thus

$$F(u)=2e^{t/4}\cosh(u/2)+A_t(u)-\sum_{k\ge2}\frac{\Lambda(k)}{\sqrt k}\big[g_t(u-\log k)+g_t(u+\log k)\big],$$

where $A_t(u)=(2\pi)^{-1}\int_{\mathbb R}h(r)[\Re\psi(1/4+ir/2)-\log\pi]\,dr$ and $\psi=\Gamma'/\Gamma$. This integral is bounded uniformly since $t\ge a$ and the bracket is $O(\log(2+|r|))$.

The omitted pole term $e^{t/4-u/2}$ is bounded. For large $u$ take $b<b'<1/4$ with $t\le b'u$. Writing $v=\log k$, one has $(u+v)^2/(4t)\ge v/b'$ and, for $v>2u$, $(v-u)^2/(4t)\ge v/(8b')$. The omitted sums are bounded by convergent series since $\Lambda(k)\le\log k$ and $1/2+1/(8b')>1$. Consequently $B_{a,b}(p)=F(\log p)+O_{a,b}(1)$ uniformly.

### A positive interval and a complete row

As $|\gamma|\to\infty$, $\Re(z+bz^2)\to-\infty$. Hence $d_b$ is attained by finitely many distinct zeros, with a positive gap $\eta$ to the remaining exponents. Combining multiplicities gives

$$e^{-d_b u}F(u)=P(u)+O_{a,b}(e^{-\eta u}),$$

where $P$ is the real trigonometric polynomial from these maximal exponents. Its frequencies $\gamma(1+2b\delta)$ are nonzero, since ζ has no real nontrivial zero. They are distinct at the maximal real part because $z+bz^2=w+bw^2$ implies $(z-w)(1+b(z+w))=0$ and $\Re(1+b(z+w))\ge1-b>0$. Its coefficients are nonzero. Thus $P$ has mean zero and strictly positive mean square. It is positive somewhere, since otherwise $P^2\le-\|P\|_\infty P$ would contradict these two means.

There are constants $c,\ell,H>0$ such that every interval of length $H$ contains a subinterval of length $\ell$ with $P\ge c$. Indeed, the vector of phases moves by translation in its compact orbit closure, a torus subgroup. Every orbit is dense there. Translates of an open region with $P>2c$ cover the subgroup, and a finite subcover gives a bounded waiting time to that region. Uniform continuity gives the common interval length. This argument uses only the finitely many maximizing frequencies.

If $d_b>0$, take such an interval $[v,v+\ell]$ within $[\log Q_n-H,\log Q_n]$. Its whole prime range has $B_{a,b}(p)\gg_{a,b} Q_n^{d_b}$ eventually. By the [prime number theorem](https://dlmf.nist.gov/27.12), $[e^v,e^{v+\ell}]$ contains $\gg_{a,b}Q_n/\log Q_n\asymp D$ consecutive primes, hence more than $6m$ eventually. They contain a complete aligned row. Its middle third gives the lower bound on $M_n$. The upper bound follows from $|F(u)|\ll_a e^{d_b u}$. If $d_b\le0$ this same estimate gives bounded deficits.

### The remaining prime inequality

Set $d_*=\sup_\rho\delta$. Reflection gives $d_*\ge0$, with equality equivalent to RH. Since $d_b\le d_*+b/4$ and each fixed zero gives $\liminf_{b\downarrow0}d_b\ge\delta$, one has $d_b\to d_*$. Fix any sequence $b_r\downarrow0$ in $(0,1/8)$. **RH is equivalent to a bounded $M_n(a,b_r)$ along an unbounded sequence of row counts for every fixed $r$.** Each $r$ may have its own constant and subsequence. Subpolynomial growth along such subsequences also suffices. Under RH the bound holds for every row count at each fixed $r$. No rate uniform as $b\downarrow0$ is asserted. The missing estimate is a lower bound for the finite Gaussian prime sum, averaged over each middle row, to within a bounded additive error of its pole term. The weak Airy law controls a different statistic.
