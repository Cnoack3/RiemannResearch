# Four prime cells and the mean of a passage field

With the stated original joint weak limit and Selberg density estimate, changing four cells in the prime array preserves the Airy limit. It also makes the first moment at one endpoint sensitive to a single off-line zero. The resulting uniform integrability criterion is equivalent to RH. Its arithmetic upper bound remains open. The [Lean first-moment proof](../Analysis/SparsePrimeCellMoment.lean) establishes both RH equivalences for the actual modified prime array. The [weak-limit comparison](../Analysis/SparsePrimeCellPerturbation.lean) retains the Selberg density and original law hypotheses. The [Brownian origin-mean comparison](../Analysis/SparsePrimeOriginBrownian.lean) identifies a further probabilistic input for the Tracy–Widom conclusion.

## The modified experiment

Draw one nontrivial zero occurrence $\rho=\beta+i\gamma$ uniformly from $0<\gamma\le T$, with analytic multiplicity. Put $d=\beta-1/2$, $L=\log T$, $n=\lfloor(\log L)^{1/5}\rfloor$, $m=n^3$, $D=3nm$ and $h=\sqrt{\log n}$. Take $T$ large enough that $n\ge5$. Start with the first $D$ primes in row-major order on $n$ rows of $3m$ cells covering $[-1,2]$. In the column $[\lfloor m/2\rfloor/m,(\lfloor m/2\rfloor+1)/m]$ replace the prime in row $j$ by the least prime $P_j\ge\exp(jLh)$, for $1\le j\le4$. The [prime number theorem](https://dlmf.nist.gov/27.12) gives $\log P_j=jLh+o(1)$, since $(z,(1+\eta)z]$ contains a prime eventually for every $\eta>0$. All entries are distinct eventually. Every other cell retains its original prime at that cutoff.

In each cell put $c=\sqrt2\cos(\gamma\log p)$. The three polygonal row increments are $c/\sqrt m$ (orbit, $O$), $c\cosh(d\log p)/\sqrt m$ (reflected, $P$) and $cp^d/\sqrt m$ (signed, $I$). Each path visits rows $n,\ldots,1$ in order, allowing zero time in a row. Maximize its total increment between $2xn^{-1/3}$ and $1+2yn^{-1/3}$, subtract $2\sqrt n+2(y-x)n^{1/6}$ and multiply by $n^{1/6}$. Write $F^v$ for this field and $S^v$ for its original version.

## Why the weak limit survives

Every path spends at most $1/m$ time in the modified column. Its scaled change is bounded by the maximum change in scaled slope times $1/m$. Maximizing preserves the bound, uniformly on each compact endpoint set $K$. Thus

$$\max_v\|F^v-S^v\|_K\le C n^{-4/3}\exp((4Lh+o(1))|d|).$$

[Selberg's density estimate, Ford–Zaharescu Lemma 2](https://ford126.web.illinois.edu/wwwpapers/fz.pdf#page=7), reflection and $N(T)\asymp T\log T$ give $\Pr(L|d|>u)\ll e^{-u/4}$. Hence $L|d|$ is tight. Since $h=o(\log n)$, the displayed bound tends to zero in probability. The [cumulative orbit limit](https://prime-zero-airy-atlas.dreamymeter1.chatgpt.site/orbit-limit.html), the [mean-square marked comparison](https://prime-zero-airy-atlas.dreamymeter1.chatgpt.site/ingham-selberg.html#mean-square) and Slutsky's theorem give $(F^O,F^P,F^I)\Rightarrow(\mathcal S,\mathcal S,\mathcal S)$ on $C(K)^3$ for cumulative sampling. The four replacements require no Fourier estimate at the large primes. The weak comparison also holds on $(T/2,T]$, but the cumulative law retains a fixed low zero.

## A first-moment dichotomy

For either $v=P$ or $I$, put $Z_T=(F^v(0,0)-F^O(0,0))_+$. The joint limit gives $Z_T\to0$ in probability. Under RH, $Z_T=0$ identically. Suppose RH fails. By the symmetries of ζ there is a fixed zero with $\gamma>0$ and $d=\delta>0$. Among the five angles $0,\gamma Lh,\ldots,4\gamma Lh$ modulo $2\pi$, a circular gap is at most $2\pi/5$. Its endpoints differ by $j\gamma Lh$ up to sign, for some $1\le j\le4$. Since $\gamma$ is fixed, $\cos(\gamma\log P_j)\ge\frac12\cos(2\pi/5)>0$ eventually, with $j$ allowed to vary.

At $(x,y)=(0,0)$ a feasible path stays in row $j$ throughout $[0,1]$ by making its other switches at the endpoints. It takes the favorable cell in full and avoids the other replacements. Its scaled contribution there is at least $c_0 n^{-4/3}T^{\delta h}$, using $\cosh z\ge e^z/2$. The remaining small-prime contributions have absolute sum at most $C n^{1/6}\sqrt m\,p_D^{1/2}=O(n^4)$ by $p_D=O(D\log D)$, because the path has length one. The unmarked optimum and centering are also $O(n^4)$. The chosen occurrence has probability at least $1/N(T)$. Therefore

$$\mathbb E Z_T\ge\frac{c_0 n^{-4/3}T^{\delta h}-C n^4}{N(T)}\longrightarrow+\infty.$$

**RH is equivalent to uniform integrability of $Z_T$ for all sufficiently large $T$, and also to boundedness of $\mathbb E Z_T$ along some unbounded sequence.** Here uniform integrability means $\lim_{A\to\infty}\sup_{T\ge T_0}\mathbb E[Z_T\mathbf 1_{Z_T>A}]=0$ for some $T_0$. If RH fails, $\mathbb E[(Z_T-A)_+]\ge\mathbb E Z_T-A\to+\infty$ for every fixed $A$. A cofinal first-moment upper bound for the actual modified array is the missing estimate.

## The mean of the reflected field itself

For every occurrence the path staying in row five avoids all replacements, so $F^P(0,0)\ge-Cn^4$. The favorable occurrence above consequently forces $\mathbb E F^P(0,0)\ge c_0 n^{-4/3}T^{\delta h}/N(T)-Cn^4\to+\infty$ if RH fails.

Under RH, $F^P=F^O$, and replacing four unmarked cells costs $O(n^{-4/3})$ deterministically. To pass to the original unmarked mean, test the [Fourier comparison](https://github.com/Cnoack3/RiemannResearch/blob/633032684dcd75ac00033c530ab75d8a2a7bb99d/RiemannResearch/RH/PrimePhasePassageAirySheet.md) with the centered field value at the origin. Its supremum over angles is $O(n^{5/3})$ by the unit path length. Each coordinate has Lipschitz constant $O(n^{-4/3})$. Product Fejér smoothing at degree $J=n^4$ costs $O(D n^{-4/3}\log(J)/J)=o(1)$. The nonconstant Fourier terms cost $O(n^{5/3}(2J+1)^D/L)=o(1)$ since $D\log(2J+1)=o(\log L)$. This controls the unbounded sequence of tests directly. [KMT, Theorem 1](https://www.renyi.hu/~major/articles/KMT2.pdf#page=1), with Brownian bridge interpolation, costs $O(n^{-1/3}\log n)$ in mean passage error. [Dauvergne–Ortmann–Virág, Theorem 1.3](https://arxiv.org/pdf/1812.00309#page=3), gives an exponentially integrable coupling error tending to zero in mean and identifies $\mathcal S(0,0)$ with the GUE Tracy–Widom law. Hence convergence of the reflected origin mean to the Tracy–Widom mean is also equivalent to RH for this modified array.
