# One Airy-sheet tail comparison equivalent to RH

Draw one zero occurrence uniformly from $0<\gamma\le T$, counting analytic multiplicity, and write $N=N(T)$ for their number. Use the [original reflected array](ReflectedPassageOriginRigidity.md) with $n$ rows, $m=n^3$, unit-interval passage $P_n$ and centered origin $S_n=n^{1/6}(P_n-2\sqrt n)$. Put
$$
b_n=n^{1/6}(\sqrt{2m}-2\sqrt n)=\sqrt2\,n^{5/3}-2n^{2/3}.
$$
The event $S_n>b_n$ means $P_n/\sqrt{2m}>1$. Every critical-line zero satisfies the opposite inequality because each normalized cell slope is at most one. For each fixed off-line zero the ratio tends to infinity. Indeed the [phase-band argument](ReflectedPassageOriginRigidity.md#why-one-fixed-zero-survives-the-maximum) gives a full row of primes $p\asymp_\gamma p_{3nm}$ with $\cos(\gamma\log p)\ge1/2$. Staying in that row gives a normalized reward $\gg_\rho p_{3nm}^{|\beta-1/2|}$. Thus, for any $n(T)\to\infty$, the exceedance probability $p_T$ vanishes under RH and is at least $1/N$ eventually if RH fails. The cumulative prefix retains the fixed witness.

## Calibrating the model tail

The Airy-sheet origin $\mathcal S(0,0)$ has the GUE Tracy–Widom distribution by [Dauvergne–Ortmann–Virág, Definition 1.2 and Theorem 2.3](https://arxiv.org/pdf/1812.00309#page=3). For $q(b)=\Pr(\mathcal S(0,0)>b)$, [Dumaz–Virág, Theorem 1](https://www.numdam.org/article/AIHPB_2013__49_4_915_0.pdf#page=3) gives $\log q(b)\sim-\tfrac43 b^{3/2}$. Take $n_f=\lceil(\log T)^{2/5}\rceil$ for every label. Since $b_{n_f}^{3/2}\sim 2^{3/4}\log T$ and [Riemann–von Mangoldt](https://math-sites.uncg.edu/number-theory/wp-content/uploads/sites/6/2018/01/rie.pdf#page=35) gives $\log N\sim\log T$,
$$
\frac{\log[N q(b_{n_f})]}{\log T}\longrightarrow 1-\tfrac43 2^{3/4}<0.
$$
**RH is equivalent to the following one-sided comparison along some sequence $T\to\infty$**, for a fixed finite $C\ge0$,
$$
p_T\le C q(b_{n_f})+o(1/N).
$$
Under RH the left side is zero. Conversely the upper bound eventually falls strictly below the mass of one occurrence. Any bound strictly below $1/N$ at arbitrarily large heights suffices. Replacing both thresholds by $2b_{n_f}$ works too, since a fixed off-line zero eventually exceeds every fixed multiple of the cap. **The arithmetic upper comparison remains open.** This analytic reduction needs only the model’s one-point tail. A field limit for this faster common row count is unproved here.

At the [established slow row count](https://prime-zero-airy-atlas.dreamymeter1.chatgpt.site/orbit-limit.html) $n_s=\lfloor(\log\log T)^{1/5}\rfloor$, $-\log q(b_{n_s})\asymp\sqrt{\log\log T}$, so $N q(b_{n_s})\to\infty$. Even a fixed-factor comparison at that cap would allow individual defects. Weak convergence gives no error at the required $1/N$ scale.

## An adaptive experiment with the joint weak limit

Keep the same uniform draw and use $n_f$ in all three fields when $\gamma\le\sqrt T$, and $n_s$ otherwise. This changes the row count according to the sampled height. On each compact endpoint domain the triple law differs from the [slow triple law](https://prime-zero-airy-atlas.dreamymeter1.chatgpt.site/ingham-selberg.html#mean-square) in total variation by at most $N(\sqrt T)/N(T)\to0$, by coupling on the same occurrence. The joint weak limit remains $(\mathcal S,\mathcal S,\mathcal S)$. Test the reflected origin at the single threshold $b_{n_f}$. Under RH both caps are at most $b_{n_f}$ eventually. Any fixed off-line witness eventually uses $n_f$ and exceeds $b_{n_f}$. The same sharp tail criterion applies. The weak-limit argument leaves its one-sided estimate open.

## An explicit finite bound for the Airy model

Let $q(b)=\Pr(\mathcal S(0,0)>b)$ for the unit-duration Airy sheet. For every $b>0$,
$$q(b)\le U(b)=\frac{\exp(-4b^{3/2}/3)}{16\pi b^{3/2}}.$$

The sheet origin has the law of the largest particle of the Airy point process. Its exceedance probability is at most the expected number of particles above $b$. Integrate the diagonal of the [Airy kernel, Tracy–Widom (4.5)](https://www.math.ucdavis.edu/~tracy/selectedPapers/1990s/CV47.pdf#page=15) and apply Tonelli to obtain
$$q(b)\le \int_b^\infty\int_0^\infty\operatorname{Ai}(x+z)^2\,dz\,dx
=\int_b^\infty(y-b)\operatorname{Ai}(y)^2\,dy.$$
For $y>0$ the Airy function is positive and [Olver’s bound, DLMF 9.7.15](https://dlmf.nist.gov/9.7.E15) gives $\operatorname{Ai}(y)\le e^{-2y^{3/2}/3}/(2\sqrt\pi y^{1/4})$. For $y=b+u$ with $u\ge0$, convexity gives $y^{3/2}\ge b^{3/2}+\tfrac32\sqrt b\,u$. The integral is therefore at most
$$\frac{e^{-4b^{3/2}/3}}{4\pi\sqrt b}\int_0^\infty u e^{-2\sqrt b\,u}\,du=U(b).$$

For $N(T)>0$, an upper estimate $p_T\le C q(b_{n_f})+e_T$ for the actual reflected exceedance would exclude every exceedance at that height if $C\ge0$ and $C U(b_{n_f})+e_T<1/N(T)$. Meeting this inequality along unbounded heights is sufficient for RH. The model bound above leaves the arithmetic estimate for $e_T$ open.
