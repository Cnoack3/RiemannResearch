# Finite certificates for the strict Hankel test

**Status.** RH is enough for the reductions here. Simplicity is open. The theorems use the ordinary multiplicities of the actual Riemann zeta function. The working assumption is a hypothesis in Lean. The contour proof for the Möbius peak and the unmodulated formula below are paper arguments.

## What an RH argument would need to detect

The pole of a logarithmic derivative at an order-$m$ zero is still simple. Its residue is $m$. The twisted difference in [Rubinstein's outline of the Alpöge–Claude method](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf), Proposition 3.1 and Theorem 3.2, retains multiplicities but uses a half-plane strictly to the right of $1/2$. The dilation criterion in [the OpenAI Dedekind zeta proof](https://4unitmaths.com/erh-openai.pdf), Theorem 3.1, detects an off-line zero. Neither exclusion gives a unit residue at the boundary. We instead use $1/\zeta$, where a double zero gives a double pole. The finite arithmetic criterion below is derived here and is separate from those works.

## One scalar from the same moments

Continue the [Hankel count](THEOREM_CATALOG_HANKEL_COUNT_20261221.md). Write $y_\gamma=(9/4+\gamma^2)^{-1}$, $h=y_T$, $\mu_b=\sum_{\gamma>0}m_\gamma y_\gamma\delta_{y_\gamma}$, and $b_k=\int X^k\,d\mu_b$. In this section one can enumerate individual copies $y_i$ of every positive zero. The target is
$$
 P_N(x)=\int(1-(X-x)^2)^N\,d\mu_b(X)<2x\quad(h\le x\le1).
$$
Set $F_0(p,q)=b_p b_q$ and iterate
$$
 F_{r+1}(p,q)=F_r(p,q)-
 \tfrac14\{F_r(p+2,q)-2F_r(p+1,q+1)+F_r(p,q+2)\},
 \qquad E_r=F_r(0,0)-b_1.
$$
This uses $b_0,\ldots,b_{2r}$ and no locations. Equivalently, for $K(X,Y)=1-(X-Y)^2/4$,
$$
 E_r=\sum_{i\ne j}y_i y_j K(y_i,y_j)^r
 \ \downarrow\ \sum_{\gamma>0}m_\gamma(m_\gamma-1)y_\gamma^2.
$$
The subtraction removes one self-pair per copy. Two different copies at the same node survive. Domination by $b_0^2$ proves convergence. In Lean the outer sum runs over distinct zeros and the factor $m_\gamma$ is incorporated into the weights. Hence $E_r\to0$ exactly when all zeros are simple. A double node at height $T$ itself contributes $2h^2$ for every $r$.

### Sharp transfer at a specified finite order

For $n h^2\ge2$ one has
$$
 \boxed{E_{2n}<2h^2\quad\Longrightarrow\quad P_{2n}(x)<2x\quad(h\le x\le1).}
$$
In particular the input and output use the very same $4n+1$ moments. The earlier compactness argument produced an unspecified order.

Fix $x$. Let $a_i=(1-(y_i-x)^2)^n$, $v_i=y_i a_i$, $w_i=y_i a_i^2$, $V=\sum v_i$ and $S=\sum w_i=P_{2n}(x)$. The arithmetic mean of the two bases of $a_i,a_j$ is at most $K(y_i,y_j)$, so $a_i a_j\le K(y_i,y_j)^{2n}$. Thus
$$
 E_{2n}\ge\sum_{i\ne j}v_iv_j.
$$
Suppose $S\ge2x$. If every $v_i\le x$, the right side is at least $V(V-x)\ge 2x^2$. Otherwise choose $v_i>x$. Both directions of the pairs meeting this copy give a lower bound $2v_i(V-v_i)\ge2v_i(2x-w_i)$. This is at least $2x^2$ if $w_i\le x$.

For $w_i>x$ put $e=w_i-x$ and $d=y_i-x$. Bernoulli gives $a_i(1+nd^2)\le1$, whence $0<e\le d<1/(nx)\le x/2$. Therefore $n(x^2-e^2)\ge1$, and
$$
 v_i(2x-w_i)\ge(1+ne^2)(x^2-e^2)\ge x^2.
$$
All cases contradict the strict bound. The constant $2$ is forced by a double copy at the endpoint, and is attained for a measure with just two such copies. This is a sufficient scalar test at fixed height. Copies above $T$ also contribute to $E_{2n}$.

### The boundary alternative

On a bounded region whose closure misses the pole, put $D=1-A\zeta-B\zeta'$ for polynomials $A,B$. If a multiple zero lies in the closure, $\max_{\partial U}|D|\ge1$. This constant-comparison case of Rouché follows from the maximum modulus principle. In particular it suffices to cover the critical segment by such regions with strict boundary estimates. With approximations $f,g$ and respective error bounds $e,d$ on the frontier the test is
$$
 |1-Af-Bg|+|A|e+|B|d<1.
$$
Every term is needed for this transfer. A contour that merely counts the zeros of a nearby polynomial could count two roots that converge to one double zero.

On paper this criterion can use one closed rectangle in $0<\Re s<1$ containing the whole segment in its interior, taken sufficiently small around the segment to avoid other zeros. Under simplicity through $T$, interpolate $B(\rho)=1/\zeta'(\rho)$ at the enclosed zeros. The quotient $(1-B\zeta')/\zeta$ extends holomorphically across them. Approximate this quotient uniformly by a polynomial $A$ on the rectangle by Runge's theorem. The resulting residual can be made arbitrarily small. The difficulty is producing the polynomials with certified errors at unbounded heights.

## Reading the order of a pole from finite Möbius sums

Use the ordinary Möbius function $\mu(n)$. For $k\ge1$ an integer set $L=k^2$ and
$$
 a_{k,n}=\frac{\mu(n)}{k\sqrt n}e^{-8(\log n-L)^2/L}
 \mathbf1_{L/2<\log n\le3L/2},\qquad
 A_k(t)=\sum_n a_{k,n} n^{-it}.
$$
For a positive integer $H$ take the real signed sum over ordered pairs
$$
 C_H(k)=\sum_{j=0}^{Hk}\sum_{n\ne m}
 a_{k,n}a_{k,m}\cos\!\left(\frac jk(\log n-\log m)\right).
$$
The exact identity and a coarse uniform diagonal estimate are
$$
 \sum_{j=0}^{Hk}|A_k(j/k)|^2=(Hk+1)\sum_n a_{k,n}^2+C_H(k),\qquad
 \sum_n a_{k,n}^2\le \frac{1+3k^2/2}{k^2}\le3.
$$
The finite signed condition contains no zeros. Under RH,
$$
 \boxed{\text{every nontrivial zero is simple}\iff
  \forall H\in\mathbb N,\ \text{arbitrarily large }k\text{ satisfy }C_H(k)\le k^3.}
$$
This leaves a full power of $k$ between the requested upper bound and what one double zero would force.

### Proof of the analytic input (paper)

First extend the sum defining $A_k$ to all positive integers. Gaussian inversion and the absolutely convergent Euler series for $1/\zeta$ give
$$
 A_k(t)=\frac{\sqrt{2\pi}}4\frac1{2\pi i}
 \int_{\Re w=1}\frac{\exp(Lw+Lw^2/32)}{\zeta(1/2+it+w)}\,dw+O(e^{-L}).
$$
Indeed the inverse Gaussian weight is $4e^{-8u^2/L}/\sqrt{2\pi L}$. The omitted lower tail is $O(k^{-1}e^{-7L/4})$ by $\sum_{n\le Y}n^{-1/2}\le2\sqrt Y$. Above $u=\log n=3L/2$, the exponential weight is at most $e^{-2L-8(u-3L/2)}$, giving $O(k^{-1}e^{-5L/4})$.

For $0\le t\le H$ choose a fixed non-ordinate $D>H+8$ and truncate at $\Im(1/2+it+w)=\pm D$. Move the contour to $\Re w=-1/4$. The new vertical side contributes $O_H(e^{-127L/512})$. The horizontal edges have exponential rate at most $1+1/32-64/32=-31/32$. The infinite tails on the starting line also decay exponentially. All moved edges are fixed compact sets in the $s$-plane without poles of $1/\zeta$ under RH. The pole of $\zeta$ gives a zero of its reciprocal. Thus no bound on $1/\zeta$ close to arbitrarily high zeros is used.

Write $\rho=1/2+i\gamma$, $m=m_\gamma$, $\Delta=\gamma-t$, and $c_{-\ell}(\rho)$ for the Laurent coefficients of $1/\zeta$. Each crossed pole contributes, before the common factor $\sqrt{2\pi}/4$,
$$
 e^{iL\Delta-L\Delta^2/32}
 \sum_{\ell=1}^{m}c_{-\ell}(\rho)
 [u^{\ell-1}]\exp\!\left(L(1+i\Delta/16)u+Lu^2/32\right).
$$
Take $j=\lfloor k\gamma\rfloor$ for any fixed positive ordinate. Other poles in the fixed rectangle are exponentially suppressed. Since $c_{-m}=m!/\zeta^{(m)}(\rho)$, this gives
$$
 |A_k(j/k)|^2=
 \frac{\pi}{8}\left|\frac{m}{\zeta^{(m)}(\rho)}\right|^2
 k^{4(m-1)} e^{-\{k\gamma\}^2/16}
 (1+O_\rho(k^{-1})).
$$
The exponential is bounded below by $e^{-1/16}$. This proves the precise local lower bound required by the Lean hypothesis $\,\texttt{PeakLaw}$. For any multiple zero and $H\ge\gamma$, the nonnegative sum of squares grows at least as fast as a positive constant times $k^4$. Subtracting the diagonal cannot cancel that term. Conversely, under simplicity each pole contributes a constant times $e^{-(k\gamma-j)^2/32}$ in absolute value, so the sum of squares is $O_H(1)$ by the bounded lattice Gaussian sum. This proves the equivalence. No uniform spacing estimate was used.

## An unmodulated version (paper)

There is a complementary arithmetic criterion with a single real sum. For a fixed integer $j\ge1$, let $N$ tend to infinity through integers, $L=\log N$, $v=(\log L)/j$, and set
$$
 B_j(N)=\frac{1}{\sqrt{4\pi v}}
 \sum_{|\log n-L|\le2\sqrt{Lv}}\frac{\mu(n)}{\sqrt n}
 e^{-(\log n-L)^2/(4v)}.
$$
Under RH,
$$
 \limsup_{N\to\infty}\frac{\log |B_j(N)|}{\log\log N}
 =\max_{\gamma>0}\{m_\gamma-1-\gamma^2/j\},
$$
with $\log0=-\infty$. In particular, simplicity is equivalent to $B_j(N)\to0$ for every fixed $j$. One must control all sufficiently large $N$ for this version, since phases at positive and negative ordinates can cancel at individual samples.

Here are details of the extra tail estimate. Under RH, for $0<x\le a=3/2$ the paired Hadamard product gives
$$
 0\le \Re\frac{\xi'}{\xi}(1/2+x+it)
 \le \frac ax\Re\frac{\xi'}{\xi}(2+it)
 \ll \frac{\log(2+|t|)}x.
$$
The middle inequality holds termwise for $x/(x^2+(t-\gamma)^2)$ over both signs. Integrate from $x$ to $a$ and undo the gamma and rational factors using Stirling. Their ratio to the factors at $2+it$ is bounded for $1/L\le x\le a$, including bounded $t$. Thus
$|1/\zeta(1/2+x+it)|\le L^{C\log(2+|t|)}$ for large $L$. Counting the terms with $|t-\gamma|\le1$ at $x=a$ also gives $m_\gamma=O(\log(2+|\gamma|))$.

Use the same inverse Gaussian integral, now with numerator $\exp(Lw+vw^2)$, at frequency zero. Cutting the sum costs $O(e^{-L/2+o(L)})$ by the tangent bound for the two tails. Move the whole line from $1$ to $1/L$ using the preceding reciprocal estimate. Beyond a fixed large height $D$ the factor $L^{-t^2/j}$ beats $L^{C\log(2+|t|)}$ with any prescribed power saving. In the fixed rectangle shift to $-1/4$ as before, choosing $D$ off the ordinates. A pole contributes
$$
 e^{i\gamma L}L^{m_\gamma-1-\gamma^2/j}
 \left(\frac{m_\gamma}{\zeta^{(m_\gamma)}(\rho)}
 +O_{\rho,j}((\log L)/L)\right).
$$
The maximum exponent $p$ exists and has finitely many maximizers. Take the tail saving larger than $|p|+1$. After division by $L^p$ the leading sum is a nonzero finite trigonometric polynomial plus $o(1)$. Its squared integral over every unit interval has a uniform positive lower bound by positive definiteness of the Gram matrix for distinct frequencies. Its derivative is bounded and the mesh of $\log N$ tends to zero. Thus a subsequence of integer samples stays bounded away from zero after normalization. This proves the formula. A multiple zero at height $\gamma$ forces positive exponent for any integer $j>\gamma^2$.

## Verification scope and remaining question

All declarations below are in `RiemannResearch.Analysis.HankelWindow` or its `MobiusGrid` namespace.

* [HankelPairEnergy](Analysis/HankelPairEnergy.lean) proves the recurrence and sum representations, `energy_anti`, `energy_limit`, `multiple_floor`, `energy_test` and `energy_iff_simple`. The application `test_through_2583` transfers the pre-existing [three-bracket verification](Analysis/VerticalWindowWitness.lean) to the polynomial criterion at $T=25.83$. This does not extend the known zero verification height.
* [HankelEnergyTransfer](Analysis/HankelEnergyTransfer.lean) proves `strict_same_order`, including the case of an individual term exceeding $x$.
* [HankelBoundary](Analysis/HankelBoundary.lean) proves `frontier_obstruction`, `boundary_test` and `boundary_approx`. The interpolation converse using [Runge approximation](https://encyclopediaofmath.org/wiki/Runge_theorem) above is a paper argument.
* [HankelMobiusGrid](Analysis/HankelMobiusGrid.lean) proves `exact_mass`, `diag_bound`, `saving_test` and `saving_simple`. The latter two have the analytic input `PeakLaw` and an arithmetic saving as hypotheses. The Gaussian residue calculation and the unmodulated exponent formula are paper arguments. For the Dirichlet series and gamma estimates see [DLMF 27.4](https://dlmf.nist.gov/27.4) and [5.11](https://dlmf.nist.gov/5.11).

**Open**. Establish the signed estimate $C_H(k)\le k^3$ on an unbounded set of integers $k$ for each fixed $H$, or the decay of the unmodulated sums for every fixed $j$. Neither has been deduced here from RH, GRH or ERH. In the signed test the diagonal is already under control. Dropping the signs from the other pairs loses the necessary cancellation.
