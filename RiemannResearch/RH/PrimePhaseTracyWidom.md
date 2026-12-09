# A Tracy–Widom law for prime-phase passage

**Sampling all rows at a single zeta-zero ordinate**

First manuscript draft · December 8, 2026

One uniformly sampled occurrence of a nontrivial zeta zero supplies a rectangular array of cosine rewards. We maximize the reward of a path passing through its prime blocks in decreasing row order. On an explicit slowly growing schedule, the centered, scaled passage value converges in distribution to the GUE Tracy–Widom law. The arithmetic argument compares Fourier characters with product Haar measure. The probabilistic argument uses a strong approximation, the finite Brownian last-passage identity and the Hermite soft edge. We give an exact two-row calculation and state which inputs the Lean proof takes from classical analysis.

## The observable and the one-point theorem

For $T$ large, choose one occurrence $\rho=\beta+i\gamma$ uniformly among $0<\gamma\le T$. Let $N(T)$ count these occurrences with analytic multiplicity. Set

$$
n=\big\lfloor(\log\log T)^{1/5}\big\rfloor,\qquad
 m=n^3,\qquad D=3nm.
$$

Assign the first $D$ primes in increasing row-major order to $p_{j,r}$, with $1\le j\le n$ and $1\le r\le3m$. Put $X_{j,r}=\sqrt2\cos(\gamma\log p_{j,r})$. Set $W_j(-1)=0$, add $X_{j,r}/\sqrt m$ on the $r$th mesh interval of length $1/m$ in $[-1,2]$, and interpolate linearly.

$$
P_n(w)=\max_{0=t_0\le\cdots\le t_n=1}
  \sum_{j=1}^{n}\left[w_{n+1-j}(t_j)-w_{n+1-j}(t_{j-1})\right],\tag{1}
$$

$$
H_T(\gamma)=n^{1/6}\big(P_n(W)-2\sqrt n\big),\qquad
 A_T(s)=\frac{1}{N(T)}\sum_{0<\gamma\le T}\mathbf 1_{\{H_T(\gamma)\le s\}}.\tag{2}
$$

The same $\gamma$ enters every cell of $W$. Continuity of the score on the compact simplex gives an attained maximum, including paths with simultaneous switches.

### Theorem 1 (One-ordinate soft edge).

For each $s\in\mathbb R$, $\displaystyle\lim_{T\to\infty} A_T(s)=F_2(s)$, where

$$
F_2(s)=\det{}_{L^2(s,\infty)}(I-K_{\rm Ai}),\qquad
 K_{\rm Ai}(x,y)=\int_0^\infty\operatorname{Ai}(x+t)\operatorname{Ai}(y+t)\,dt .
$$

The proof below uses the uniform prime-character estimate of the repository and three named classical inputs. The Lean statement accepts the model inputs as hypotheses. Changing the scores on $r$ occurrence labels changes $A_T(s)$ by at most $r/N(T)$ at every threshold, since each indicator changes by at most one. Lean proves this as `copyCDF_edit_bound`. A fixed exceptional zero has vanishing weight in this statistic. A conclusion about horizontal displacements would require an additional arithmetic estimate.

## The arithmetic and Brownian comparisons

Write $L=\log T$ and let $\nu_D$ be product Haar probability on the angular torus. Denote by $\mu_T$ the law of $(\gamma\log p)_{p\le p_D}$ modulo $2\pi$. The uniform character estimate used here is, for $J\sum_{j\le D}\log p_j\le\sqrt L$,

$$
\max_{0<\lVert k\rVert_\infty\le J}\left|\int e^{ik\cdot\theta}\,d\mu_T\right|
 \ll L^{-1}.\tag{3}
$$

The repository derives (3) from the uniform Landau formula and the zero-density estimate in Ford–Zaharescu \[1, 2\]. For a nonzero character, $v=|\sum k_j\log p_j|$ is positive by unique factorization. If $A=J\sum\log p_j$, the rational number $e^v$ has numerator and denominator at most $e^A$, giving $e^{-A}\le v\le A$. Reflection of zeros at a common height replaces the horizontal weight by $\cosh(v|\beta-1/2|)$. Integrating the density bound $O(e^{-Lz/4})$ for $|\beta-1/2|>z$ against $v\sinh(vz)$ costs $O(v^2/((L/4)^2-v^2))=O(L^{-1})$ eventually. This explains the uniformity needed in the growing Fourier box.

### Haar comparison.

For a scalar test $f$ bounded by one and of Lipschitz constant one, changing one angle through $\delta$ changes $f(H_T)$ by at most $\sqrt2\,n^{1/6}|\delta|/\sqrt m$. For each fixed path its coefficient on a cell is the fraction traversed divided by $\sqrt m$. Maximization preserves this coordinate bound. Tensor Fejér smoothing in a box of degree $J$ costs

$$
O\!\left(D\,n^{1/6}m^{-1/2}\frac{\log(2+J)}{J}\right)
 +O\!\left(\frac{(2J+1)^D}{L}\right).
$$

Indeed, the one-dimensional Fejér kernel has first absolute moment $O(\log(2+J)/J)$. The smoothed test has coefficients of modulus at most one. Haar cancels the constant term in the difference, and (3) applies to every remaining mode. Take $J=n^4$ and $D=3n^4$. Bertrand’s bound $p_D\le 2^D$ gives $A=O(n^{12})\le\sqrt L$ eventually. The smoothing term is $O(n^{-4/3}\log(2+n))$. In the second term the logarithm is at most $3n^4\log(2n^4+1)-n^5\to-\infty$.

### Strong row approximation.

Under $\nu_D$ the rewards are independent, centered, of variance one and bounded by $\sqrt2$. Apply the KMT theorem independently on each row \[3\]. Its exponential tail bounds the expected maximum partial-sum error through $3m$ by $C\log(2+m)$. Use independent Brownian bridges between the Gaussian mesh values. The bridge tail and a union bound give an expected maximum bridge fluctuation $O(\sqrt{\log(2+m)/m})$. Thus there are independent standard Brownian rows $B_j$ starting at $-1$ such that

$$
\mathbb E\lVert W_j-B_j\rVert_\infty\ll\frac{\log(2+m)}{\sqrt m}.
$$

Two evaluations per row bound the score difference for any partition. Taking both maxima yields $|P_n(W)-P_n(B)|\le 2\sum_j\lVert W_j-B_j\rVert_\infty$. The expected error after edge scaling is $O(n^{7/6}\log(2+m)/\sqrt m)=O(n^{-1/3}\log(2+n))$. In particular every fixed bounded Lipschitz test has vanishing actual-to-Brownian discrepancy.

## The finite Hermite law and its soft edge

Only increments on $[0,1]$ enter (1). They are independent standard Brownian motions after subtraction of $B_j(0)$. Reversing the labels preserves their joint law. Baryshnikov’s Brownian last-passage identity identifies $P_n(B)$ with the largest GUE eigenvalue in distribution \[4\]. We use the convention with eigenvalue weight $e^{-x^2/2}$, fixed already at $n=1$ by $P_1(B)\sim N(0,1)$. Let $\operatorname{He}_j$ be the monic probabilists’ Hermite polynomial and set

$$
\psi_j(x)=\frac{e^{-x^2/4}\operatorname{He}_j(x)}
 {(\sqrt{2\pi}\,j!)^{1/2}},\qquad
 G_n(z)=\det\left[\int_{-\infty}^z\psi_i(x)\psi_j(x)\,dx\right]_{0\le i,j<n}.
$$

The Gaussian ensemble of labelled points has density $|\det[\psi_{i-1}(x_j)]|^2/n!$. Andréief integration over $(-\infty,z]^n$ proves

$$
\mathbb P\{\max_j x_j\le z\}=G_n(z).\tag{4}
$$

Equivalently it is the zero-count probability on $(z,\infty)$. These complementary intervals fix the boundary convention. For the standard Hermite soft edge \[5, 6\],

$$
G_n(2\sqrt n+s\,n^{-1/6})\longrightarrow F_2(s)\qquad(s\in\mathbb R).\tag{5}
$$

The same $F_2$ is continuous and has the convergent Fredholm expansion

$$
F_2(s)=\sum_{k\ge0}\frac{(-1)^k}{k!}\int_{(s,\infty)^k}
             \det[K_{\rm Ai}(x_i,x_j)]_{i,j=1}^k\,d\boldsymbol{x}.
$$

For an explicit real integral in Lean we use the Airy contour on rays of angle $\pm\pi/3$. Parameterizing its conjugate halves gives \[7\]

$$
\operatorname{Ai}(x)=\frac{1}{\pi}\int_0^\infty
  e^{-r^3/3-xr/2}\sin\!\left(\frac\pi3-\frac{\sqrt3}{2}xr\right)dr .
$$

### Completion of the proof of Theorem 1.

Fix $h>0$. The put-spread test $r_{a,h}(x)=((a+h-x)_+-(a-x)_+)/h$ lies between $\mathbf 1_{\{x\le a\}}$ and $\mathbf 1_{\{x\le a+h\}}$ and is $1/h$-Lipschitz. Apply the comparison of the preceding section to $r_{s-h,h}$ and $r_{s,h}$. If $B_T(u)$ denotes the Brownian edge CDF, this gives

$$
B_T(s-h)-o_h(1)\le A_T(s)\le B_T(s+h)+o_h(1).
$$

By (4) and (5), $B_T(s\pm h)\to F_2(s\pm h)$ since $n(T)\to\infty$. First take $T\to\infty$ and then $h\downarrow0$. Continuity of $F_2$ proves the claim at every real threshold.

## Two exact checks and the formal statement

For $n=2$, $m=8$, the full array has 48 primes. Exactly sixteen lie in cells meeting the interior of $[0,1]$.

| Step  |   1 |   2 |   3 |   4 |   5 |   6 |   7 |   8 |
|:------|----:|----:|----:|----:|----:|----:|----:|----:|
| Row 2 | 137 | 139 | 149 | 151 | 157 | 163 | 167 | 173 |
| Row 1 |  23 |  29 |  31 |  37 |  41 |  43 |  47 |  53 |

For $0\le k\le8$, let $S_k$ use the first $k$ entries of row 2 and the last $8-k$ entries of row 1. Each scaled increment is $\tfrac12\cos(\gamma\log p)$. The score is affine between consecutive mesh ticks, hence

$$
P_2(W)=\frac12\max_{0\le k\le8}\sum_{p\in S_k}\cos(\gamma\log p).
$$

This evaluates the arithmetic passage for any fixed ordinate. The Brownian two-row probability has a separate exact computation. Let $\phi(z)=(2\pi)^{-1/2}e^{-z^2/2}$ and $\Phi(z)=\int_{-\infty}^z\phi$. The three independent entries of the Gram matrix are $\Phi(z)$, $-\phi(z)$ and $\Phi(z)-z\phi(z)$ by integration of $\phi'=-x\phi$. Thus

$$
G_2(z)=\Phi(z)[\Phi(z)-z\phi(z)]-\phi(z)^2,\qquad
 G_2(0)=\tfrac14-\tfrac{1}{2\pi}.
$$

### Lean proof boundary.

`prime_two_nine_switches` specializes the deterministic interpolation theorem to the displayed array. `all_le_probability` implements (4), and `gapCDF_two_zero` checks the rank-two value. The paper form, `occurrenceCDF_tendsto_airyFredholm_of_kmt`, uses the scalar KMT theorem for the cosine reward law. Lean checks its moment conditions, passes to independent row products and controls between-mesh Brownian fluctuations given the finite independent Brownian rows. The Brownian–GUE origin identity and the continuous Hermite-to-Airy limit with Fredholm summability remain explicit classical inputs. A second version, `occurrenceCDF_tendsto_airyFredholm`, accepts an already interpolated strong row coupling. Both apply on the singleton endpoint set containing the origin.

## References

1. K. Ford and A. Zaharescu. [On the distribution of imaginary parts of zeros of the Riemann zeta function](https://ford126.web.illinois.edu/wwwpapers/fz.pdf). J. Reine Angew. Math. 579 (2005), 145–158.
2. RiemannResearch. [Prime-phase passage construction and uniform character comparison](https://github.com/Cnoack3/RiemannResearch/blob/5d06a4575036e1ab1ab70b11f641c9e02e70428f/RiemannResearch/RH/PrimePhasePassageAirySheet.md).
3. J. Komlós, P. Major and G. Tusnády. [An approximation of partial sums of independent RV’s, and the sample DF, II](https://www.renyi.hu/~major/articles/KMT2.pdf). Z. Wahrscheinlichkeitstheorie verw. Gebiete 34 (1976), 33–58.
4. Yu. Baryshnikov. [GUEs and queues](https://doi.org/10.1007/PL00008760). Probab. Theory Relat. Fields 119 (2001), 256–274.
5. C. A. Tracy and H. Widom. [Level-spacing distributions and the Airy kernel](https://arxiv.org/abs/hep-th/9211141). Comm. Math. Phys. 159 (1994), 151–174.
6. C. A. Tracy and H. Widom. [The distribution of the largest eigenvalue in the Gaussian ensembles](https://arxiv.org/abs/solv-int/9707001). Calogero–Moser–Sutherland Models (2000), 461–472.
7. NIST Digital Library of Mathematical Functions. [Airy contour integral, Eq. 9.5.4](https://dlmf.nist.gov/9.5.E4).

[Typeset manuscript (PDF)](https://riemannresearch-proof-and-commit-review.dreamymeter1.chatgpt.site/tracy-widom/PrimePhaseTracyWidom.pdf) · [Editable LaTeX](https://riemannresearch-proof-and-commit-review.dreamymeter1.chatgpt.site/tracy-widom/PrimePhaseTracyWidom.tex)
