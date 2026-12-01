# A single-limit Airy sheet from three calibrated prime blocks

Take one occurrence uniformly from $0<\gamma\le T$, with analytic multiplicity. Write $\rho=\tfrac12+d+i\gamma$ and $L=\log T$. Use the original schedule $n=\lfloor(\log L)^{1/5}\rfloor$, $m=n^3$, $J=n^4$. Give each of the GUE/Pareto, Compact Orbit and Ingham–Selberg blocks **its own $5nm$ primes and the same physical clock $[-1,4]$**. Each of its $n$ rows has $5m$ mesh steps of width $1/m$. Assign the first $15nm$ primes once each, in a fixed order. Use the three step maps from the [three-track note](../THEOREM_CATALOG_PRIME_PHASE_PASSAGE_20261201.md), with row increments divided by $\sqrt m$. The block order along a path is Pareto, orbit, then signed mark.

Let $P^i(a,b)$ denote the $n$-row last-passage value in block $i$, with all its rows defined on $[-1,4]$. For $a=2xn^{-1/3}$ and $b=3+2yn^{-1/3}$ put

$$
C_T(x,y)=\max_{a\le q_1\le q_2\le b}
  \{P^1(a,q_1)+P^2(q_1,q_2)+P^3(q_2,b)\},
\qquad
H_T(x,y)=n^{1/6}\{C_T(x,y)-6\sqrt n-2(y-x)n^{1/6}\}.
$$

**Analytic consequence.** For every fixed compact outer endpoint set, the field converges in law in its uniform topology:

$$
H_T(x,y)\ \Longrightarrow\ 3^{1/3} S(x/3^{2/3},y/3^{2/3}).
$$

Thus $3^{-1/3}H_T(3^{2/3}x,3^{2/3}y)$ tends to the unit-time parabolic Airy sheet. The maximum uses every admissible interface position at each finite height. With costs equal to negative rewards, this is precisely the minimum total cost over both interfaces.

**Proof.** On every fixed outer compact, $-1\le a<b\le4$ eventually. Every $3n$-row partition has switching times after rows $n$ and $2n$. Conversely concatenate the three block partitions at any admissible $q_1,q_2$. This gives the exact finite equality between $C_T$ and the passage through the concatenated $3n$ rows, including paths with coincident switches. Individual block centerings also telescope for $q_1=1+2un^{-1/3}, q_2=2+2vn^{-1/3}$: the linear endpoint terms sum to $2(y-x)n^{1/6}$ and the constants sum to $6\sqrt n$.

Write $H=\max_{p\le p_{15nm}}\log p$. By Bertrand's bound $H=O(nm)$. Selberg gives $L|d|=O_{\mathbb P}(1)$. Replacing all amplitudes by one perturbs each step by at most $\delta=\sqrt2(e^{H|d|}-1)$. On the common mesh the row slope difference is at most $\sqrt m\,\delta$. A path uses exactly $b-a\le5$ units of time. Hence the supremum field error is at most $5n^{1/6}\sqrt m\,\delta=o_{\mathbb P}(1)$, uniformly on the compact.

For the unmarked field, changing one angle changes any fixed path score by at most $\sqrt2/\sqrt m$ times the circle distance, since the path uses at most that entire cell. Taking the path maximum and the supremum norm leaves this bound valid, with the edge factor $n^{1/6}$. For a bounded 1-Lipschitz field test, product Fejér smoothing and the uniform prime character estimate thus cost

$$
O\left(M\,\frac{n^{1/6}}{\sqrt m}\frac{\log(2+J)}{J}
       +\frac{(2J+1)^M}{L}\right),\qquad M=15nm .
$$

The frequency budget $J\sum_{p\le p_M}\log p=O(JM^2)\le\sqrt L$ holds eventually. The smoothing term is $O(n^{-4/3}\log n)$, and $M\log(2J+1)=O(n^4\log n)=o(\log L)$. Both errors vanish. Product Haar supplies all $3n$ independent rows. The KMT plus bridge coupling on $5m$ steps per row has expected row sup error $O(\log(2+m)/\sqrt m)$. Comparing the two increments used in each row gives an expected edge-field error $O(n^{7/6}\log(2+m)/\sqrt m)=o(1)$. This argument compares the **already optimized field** on the entire clock.

Finally, rescale Brownian time by $3$ and use the $3n$-row version of the unit-time Brownian passage theorem. The endpoints become $2(x/3^{2/3})(3n)^{-1/3}$ and $1+2(y/3^{2/3})(3n)^{-1/3}$. Brownian scaling multiplies the raw passage by $\sqrt3$. Its leading center is $\sqrt3\,2\sqrt{3n}=6\sqrt n$ and its field scale satisfies $n^{1/6}\sqrt3/(3n)^{1/6}=3^{1/3}$. Compact-uniform convergence and the preceding comparisons prove the assertion. [Prime-phase arithmetic and KMT comparison](PrimePhasePassageAirySheet.md) · [Ford–Zaharescu, Lemmas 1 and 2](https://ford126.web.illinois.edu/wwwpapers/fz.pdf#page=7) · [Dauvergne–Ortmann–Virág, Theorem 1.3](https://arxiv.org/pdf/1812.00309#page=3)

The common time mesh is a choice in constructing this observable. For arbitrary separately calibrated native kernels, joint convergence and control of the optimizing interface still need proof. This single-limit result is a written argument. The deterministic increment-stability inequality used in it is a Lean theorem. [Finite passage source](../Analysis/PrimePhaseDirectedPassage.lean) · [Interactive atlas](https://prime-zero-airy-atlas.dreamymeter1.chatgpt.site/#composition)
