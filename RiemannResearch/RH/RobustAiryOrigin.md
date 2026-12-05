# An RH criterion at the origin of the original passage field

Keep the first primes, their row order and the slow clock unchanged. Give a vanishing fraction of the sampling mass to a summable weighting of the same zeros. The joint weak law still tends to three copies of one Airy sheet. For the reflected field at $(0,0)$, convergence in first Wasserstein distance to the GUE Tracy–Widom law under this perturbation is equivalent to RH. The required moment estimate remains open. This is an analytic argument.

## One sampling law for the three fields

Let $L=\log T$, $n=\lfloor(\log L)^{1/5}\rfloor$, $m=n^3$, $D=3nm$, $Q=p_D$, and take $n\ge2$. Write $\rho=\beta+i\gamma$, $d=\beta-1/2$ and $m_\rho$ for analytic multiplicity. On the distinct nontrivial zeros with $0<\gamma\le T$ use the laws

$$\mu_T(\rho)=\frac{m_\rho}{N(T)},\qquad
\nu_T(\rho)=\frac{m_\rho}{(1+\gamma^2)Z_T},\qquad
Z_T=\sum_{0<\gamma\le T}\frac{m_\rho}{1+\gamma^2}.$$

The [Riemann–von Mangoldt count](https://mathworld.wolfram.com/Riemann-vonMangoldtFormula.html) $N(t)=O(t\log(2+t))$ gives $0<Z_\infty<\infty$ by dyadic summation. Every fixed zero eventually has $\nu_T$-mass bounded below by a positive constant. Draw one zero under $\pi_T=(1-\varepsilon_n)\mu_T+\varepsilon_n\nu_T$, where $\varepsilon_n=(n^{5/3}\log n)^{-1}$. Since $\|\pi_T-\mu_T\|_{\mathrm{TV}}\le\varepsilon_n$ in the supremum-over-events convention, the joint law of all three fields changes by at most $\varepsilon_n$ in total variation. The [cumulative orbit limit](https://prime-zero-airy-atlas.dreamymeter1.chatgpt.site/orbit-limit.html) and [marked comparison](https://prime-zero-airy-atlas.dreamymeter1.chatgpt.site/ingham-selberg.html#mean-square) therefore still give the joint weak limit $(\mathcal S,\mathcal S,\mathcal S)$ on $C(K)^3$ for each fixed compact endpoint set $K$.

Use the first $D$ primes in increasing row-major order on $n$ rows of $3m$ cells covering $[-1,2]$. Each unmarked polygonal increment is $\sqrt{2/m}\cos(\gamma\log p)$. The reflected and signed increments multiply it by $\cosh(d\log p)$ and $p^d$, respectively. Let $X_T$ and $Y_T$ be the reflected and unmarked origin values. Each is the maximum sum of increments on $[0,1]$ along an ordered row path, less $2\sqrt n$, all multiplied by $n^{1/6}$. Equal switch times are allowed. The path length is one, so $|Y_T|\le b_n=\sqrt2\,n^{5/3}+2n^{2/3}$ for every label.

## How one zero produces an entire favorable row

Suppose there is a fixed zero with $\gamma>0$ and $\delta=|d|>0$. Let $q$ be the largest number of the form $e^{2\pi k/\gamma}$ with $q\le Q/2$. Then $q\ge e^{-2\pi/\gamma}Q/2$. Set $\eta=\min(\log 2,\pi/(3\gamma))$. Every prime in $[q,e^\eta q]$ belongs to the array and has $\cos(\gamma\log p)\ge1/2$. The [prime number theorem](https://dlmf.nist.gov/27.12) gives $(e^\eta-1+o(1))q/\log q\gg_\gamma D$ consecutive primes in this interval. Eventually this run contains at least $6m$ entries and hence a full aligned row of $3m$ cells.

A path can stay in that row throughout $[0,1]$ by making the other switches at the endpoints. All $m$ contributing cells have $\cosh(d\log p)\ge p^\delta/2\gg_\rho Q^\delta$. Thus $X_T(\rho)\ge c_\rho n^{5/3}Q^\delta-2n^{2/3}$. The same label has $\pi_T$-mass at least $\varepsilon_n m_\rho/[(1+\gamma^2)Z_\infty]$. With $f_n(x)=(x-b_n)_+$, this gives

$$\mathbb E_{\pi_T} f_n(X_T)\gg_\rho Q^\delta/\log n\longrightarrow\infty.$$

Indeed $Q\sim D\log D$ and $D=3n^4$. Since $f_n$ is 1-Lipschitz and $f_n(Y_T)=0$, this expectation is a lower bound on the first Wasserstein distance between the reflected and unmarked origin laws under $\pi_T$. Under RH these values agree for every label. Thus **RH is equivalent to cofinal boundedness of that distance**, or of the displayed expected positive excess. This paired criterion needs only the row argument and the two counting estimates.

## A single comparison with Tracy–Widom

Write $\tau_2$ for the GUE Tracy–Widom law. Under $\mu_T$ the unmarked origin law converges to $\tau_2$ in $W_1$. To see the moment control, take any 1-Lipschitz test $g$ with $g(0)=0$. As a function of the angles, $g(Y_T)$ has supremum at most $b_n$ and coordinate Lipschitz constants $O(n^{-4/3})$. In the [growing Fourier box](https://github.com/Cnoack3/RiemannResearch/blob/633032684dcd75ac00033c530ab75d8a2a7bb99d/RiemannResearch/RH/PrimePhasePassageAirySheet.md), product Fejér smoothing at $J=n^4$ costs $O(D n^{-4/3}\log(J)/J)=o(1)$. The uniform nonconstant mode error $O(1/L)$ costs $O(b_n(2J+1)^D/L)=o(1)$ since $D\log(2J+1)=o(\log L)$. These bounds are uniform in $g$. [KMT, Theorem 1](https://www.renyi.hu/~major/articles/KMT2.pdf#page=1), with bridge interpolation, gives a mean passage error $O(n^{-1/3}\log n)$ to Brownian rows. The origin error in [Dauvergne–Ortmann–Virág, Theorem 1.3 and Remark 1.1(6)](https://arxiv.org/pdf/1812.00309#page=3), vanishes in mean in their coupling to $\tau_2$. Taking the supremum over $g$ proves the claim by Wasserstein duality.

The perturbation changes the unmarked law by at most $2\varepsilon_n b_n=o(1)$ in $W_1$, coupling the labels identically on the common component. Under RH, $X_T=Y_T$. If RH fails, the paired distance diverges and the triangle inequality forces $W_1(\operatorname{Law}_{\pi_T} X_T,\tau_2)\to\infty$. Hence RH is equivalent to convergence of this distance to zero, or to boundedness of $\mathbb E_{\pi_T}|X_T|$ along some unbounded sequence. **Proving even a cofinal bound for the positive excess above $b_n$ under the perturbed law would settle RH.** Total variation controls bounded tests, leaving that unbounded test open.

## The growth exponent measures the furthest horizontal displacement

Set $d_* = \sup_{\rho}|\beta-1/2|$ over nontrivial zeros. In fact, for $H_T=W_1(\operatorname{Law}_{\pi_T}X_T,\tau_2)$,

$$\lim_{T\to\infty}\frac{\log(1+H_T)}{\log Q}=d_*.$$

For the lower bound, use the favorable row for each fixed off-line zero and subtract the vanishing unmarked distance to $\tau_2$. Taking the supremum over the fixed zeros gives the result even if the supremum is unattained. When $d_*=0$, nonnegativity gives the lower bound. For the upper bound, couple the two fields at the same label. On the uniform component the mean absolute difference is $o(1)$ by the mean-square comparison. On the weighted component the unit path length bounds it by $C n^{5/3}Q^{d_*}$ deterministically. Therefore $H_T\le o(1)+C Q^{d_*}/\log n$. The same exponent holds for the paired distance and for the expected positive excess. **A bound $1+H_T=Q^{o(1)}$ along an unbounded sequence would suffice for RH.**
