# The Selberg diagonal and the quarter-slope count

Write \(L=\log T\), \(y=(\sigma-\tfrac12)L\), and let \(N_+(\sigma,T)\) count nontrivial zeta zeros with \(0<\Im\rho\le T\) and \(\Re\rho\ge\sigma\), with analytic multiplicity. For the mollifier take an integer length \(X\ge2\) and put \(s=2\sigma=1+\delta>1\).

## The optimal diagonal

Let \(a_1=1\) and \(a_d=0\) for \(d>X\). The arithmetic diagonal of the mollified series is
\[
\mathcal D(a)=\sum_{n\ge1}n^{-s}\left|\sum_{d\mid n}a_d\right|^2.
\]
Define \(J_s(r)=r^s\prod_{p\mid r}(1-p^{-s})\), \(G_s(X)=\sum_{r\le X}\mu(r)^2/J_s(r)\), and \(u_r=\sum_{r\mid d,\,d\le X}a_d/d^s\). Expanding the square first produces the factor \(\zeta(s)/[d,e]^s\) for each pair. The identity \((d,e)^s=\sum_{r\mid d,\,r\mid e}J_s(r)\) then diagonalizes the form. Möbius inversion gives \(\sum_{r\le X}\mu(r)u_r=1\). Completing the square yields
\[
\frac{\mathcal D(a)}{\zeta(s)}
=\frac1{G_s(X)}
+\sum_{r\le X}J_s(r)\left|u_r-\frac{\mu(r)}{J_s(r)G_s(X)}\right|^2 .
\]
Inverting the finite divisor coordinates attains equality. The optimal diagonal is \(D_X(s)=\zeta(s)/G_s(X)\). Simonič gives the optimizer and diagonal in §4.1. The repository formalizes the finite real-weight square completion and its optimizer. [Simonič, Lemmas 8–9](https://arxiv.org/pdf/1910.08274#page=29) · [Finite optimizer in Lean](../Analysis/SelbergRealJordanMollifier.lean)

## Exact cutoff and upper bound

Let \(\operatorname{rad}(n)\) be the product of the distinct primes dividing the positive integer \(n\), with \(\operatorname{rad}(1)=1\). If \(r\) is squarefree, the integers with radical \(r\) are \(rm\) with every prime of \(m\) dividing \(r\). Summing the geometric series gives \(r^{-s}\prod_{p\mid r}(1-p^{-s})^{-1}=1/J_s(r)\). Thus
\[
 G_s(X)=\sum_{\operatorname{rad}(n)\le X}n^{-s},\qquad
 \zeta(s)-G_s(X)=\sum_{\operatorname{rad}(n)>X}n^{-s}.
\]
The discarded sum is at most \(\sum_{n>X}n^{-s}\le X^{-\delta}/\delta\). Since \(\zeta(1+\delta)\ge\int_1^\infty t^{-1-\delta}\,dt=1/\delta\), the discarded fraction is at most \(X^{-\delta}\). For every \(X\ge2\) and every \(\delta>0\),
\[
               0\le D_X(1+\delta)-1\le\frac{1}{X^\delta-1}.
\]

## A uniform asymptotic for the diagonal

The complete tail has a leading Euler product and a square-root error, with an absolute implied constant for **all** \(X\ge2,\ s>1\):
\[
 \zeta(s)-G_s(X)=\frac{B(s)}{s-1}X^{1-s}+O(X^{1/2-s}),\qquad
 B(s)=\prod_p\left(1-\frac{1-p^{1-s}}{p^2(1-p^{-s})}\right).
\]

**Proof.** Put \(h_s(n)=\mu(n)^2\prod_{p\mid n}(1-p^{-s})^{-1}\), so \(G_s(X)=\sum_{n\le X} h_s(n)n^{-s}\). Write \(h_s=\mathbf 1*b_s\) for Dirichlet convolution. Then \(b_s\) is multiplicative with
\[
 b_s(p)=\frac{1}{p^s-1},\qquad b_s(p^2)=-\frac{1}{1-p^{-s}},\qquad b_s(p^j)=0\ (j\ge3).
\]
The bound \(\sum_{n\le x}|b_s(n)|\ll\sqrt x\) is uniform in \(s\ge1\). Indeed, each contributing \(n\) has a unique form \(mk^2\) with \(m,k\) squarefree and coprime. Its absolute weight is at most \(\prod_{p\mid m}(p-1)^{-1}\prod_{p\mid k}(1-p^{-1})^{-1}\). The sum of the second product for \(k\le Y\) is bounded by \(Y\prod_p(1+1/[p(p-1)])\), by expanding it over squarefree divisors. Summing over \(m\) introduces at most \(\prod_p(1+1/[\sqrt p(p-1)])\). Both products converge.

It follows by partial summation that \(\sum_{n>x}|b_s(n)|/n\ll x^{-1/2}\). Expanding the convolution with its integer part now gives
\[
 H_s(x)=\sum_{n\le x}h_s(n)
       =\sum_{d\le x}b_s(d)\lfloor x/d\rfloor
       =B(s)x+O(\sqrt x).
\]
Here \(B(s)=\sum_d b_s(d)/d\) has the displayed Euler product. A second partial summation gives the exact identity
\[
 \zeta(s)-G_s(X)=-X^{-s}H_s(X)+s\int_X^\infty H_s(t)t^{-s-1}\,dt .
\]
The error has size at most a constant times \([1+s/(s-\tfrac12)]X^{1/2-s}\), uniformly in \(s>1\).

In particular, put \(u=\delta\log X\). The bound \(0\le1-B(1+\delta)\ll\delta\) follows by summing \(1-p^{-\delta}\le\delta\log p\) over the product factors with their denominators. Also \(1\le\delta\zeta(1+\delta)\le1+\delta\) by integral comparison. Hence \(c=X^\delta(\zeta-G_s(X))/\zeta\) lies in \([0,1]\) and satisfies \(1-c\ll\delta\) for \(0<\delta\le1\). Substitution gives
\[
 0\le 1-(X^\delta-1)(D_X(1+\delta)-1)
      =\frac{1-c}{1-c e^{-u}}
      \ll \delta+\frac1{\log X}.
\]
The last inequality uses \((1-e^{-u})^{-1}\le1+1/u\). Thus \(D_X(1+\delta)-1\sim (X^\delta-1)^{-1}\) for **every** joint limit \(X\to\infty,\ \delta\downarrow0\), including \(u\to0\), \(u\to c_0>0\), and \(u\to\infty\). The square-root remainder and this relative asymptotic are proved here on paper.

## Quarter Selberg for actual zeros

The actual count obeys \(N_+(\sigma,T)\ll_a T\log T\,e^{-ay}\), uniformly for \(\tfrac12\le\sigma\le1\), for every fixed \(0<a<8/7\) and sufficiently large \(T\). In particular \(a=1/4\) works with one logarithm. Baluyot’s Theorem 1.2.1 gives the strict count with \(\theta=a/2<4/7\). For \(\sigma>\tfrac12\), take increasing cutoffs \(\sigma'<\sigma\) up to \(\sigma\). The finite count includes every copy at \(\beta=\sigma\), and the uniform majorant is continuous. At \(\sigma=\tfrac12\) use the total count \(N(T)\sim T\log T/(2\pi)\). This proof uses a published analytic theorem and assumes neither RH nor a spacing law. [Baluyot, Theorem 1.2.1](https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=183460&itemId=33320#page=25) · [Strict-to-inclusive transfer in Lean](../Analysis/ActualSelbergDensityConventions.lean)

For a numerical dyadic version, Simonič’s equation (5) and the same left-limit argument give, for \(H\ge10^{50}\) and \(\tfrac12<\sigma\le0.569\),
\[
 N_+(\sigma;H,2H)
 \le 5.357\,H\log H\,e^{-(\sigma-1/2)\log H/4}
      +1.11(\log H)^2.
\]
The window is \(H<\gamma\le2H\). The repository proves the global inclusive quarter count from this strict-count source using total counting on the line, Ingham away from the line, and dyadic summation. The source estimate is an explicit premise of the Lean theorem. [Simonič, equation (5)](https://arxiv.org/pdf/1910.08274#page=2) · [Quarter-slope implication](../Analysis/ActualSimonicSelbergQuarter.lean#L24)

## The best quarter coefficient at each height

For every sufficiently large \(T\), the inclusive quarter estimate has the **exact optimal prefactor** \(N_+(\tfrac12,T)\):
\[
 N_+(\sigma,T)\,e^{y/4}\le N_+(\tfrac12,T).
\]
Equality holds precisely at \(\sigma=\tfrac12\). In fact the tilted count for all \(\sigma>\tfrac12\) is strictly smaller than \(N(T)/2\), while reflection gives \(2N_+(\tfrac12,T)=N(T)+N_0(T)\).

**Proof.** Let \(p_T(y)=N_+(\tfrac12+y/L,T)/N(T)\). Reflection and the PRZZ lower critical-line proportion \(5/12\) give \(p_T(y)\le 71/240\) eventually, uniformly for \(y>0\), using slack \(1/240\). For \(0<y\le8/5\), convexity gives \(e^{2/5}\le5/3\), so \(p_T(y)e^{y/4}\le(71/240)(5/3)<1/2\). [Pratt, Robles, Zaharescu and Zeindler](https://doi.org/10.1007/s40687-019-0199-8)

For every fixed \(W\), Conrey’s shifted mollified moment, optimized over the polynomial, gives the compact estimate \(2p_T(y)e^{8y/7}\le15/4\) eventually on \(0<y\le W\). The factor two comes from reflection. In the repository’s derivation the stop-loss majorant is \((267/250)e^{-8v/7}\) at each fixed strike \(v\ge0\). Taking \(v=y-7/8\) for \(y\ge7/8\), then a finite grid on the compact interval, gives any constant exceeding \((8/7)(267/250)e<15/4\). For \(8/5\le y\le W\), use \(e^{(8/7-1/4)y}\ge e^{10/7}>15/4\) to obtain \(p_T(y)e^{y/4}<1/2\). [Conrey, §5](https://maths.dur.ac.uk/users/herbert.gangl/morethan2_5.PDF#page=11) · [Derivation of the stop-loss input](OptimizedHorizontalMoments20261119.md) · [Compact-interval transfer](../Analysis/ConreyHorizontalStopLoss.lean)

Finally, choose one published slope \(a>1/4\), for example \(a=1\). Baluyot’s bound and \(N(T)\asymp T\log T\) give \(p_T(y)e^{y/4}\le K e^{-(a-1/4)y}\) at all sufficiently large heights. Choose \(W\) once so that this is less than \(1/2\) for \(y\ge W\). The compact estimate is applied only after this choice. The proof requires no rate of convergence in Conrey’s fixed-strike theorem. [Baluyot, Theorem 1.2.1](https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=183460&itemId=33320#page=25)

A quantitative refinement applies to every fixed \(0<b<8/7\). Let \(\kappa\) be a lower limiting critical-line proportion, \(m=(1-\kappa)/2>0\), \(A=(4/7)(267/250)e\), and \(\lambda=7b/8\). On each compact interval the two upper bounds on the positive right tail are \(m+\varepsilon\) and \((A+\varepsilon)e^{-8y/7}\) for all large \(T\). Their minimum is at most their weighted geometric mean. Beyond that compact interval take a fixed Selberg slope strictly between \(b\) and \(8/7\), making the tilted tail arbitrarily small. Sending \(\varepsilon\) to zero gives
\[
 \limsup_{T\to\infty}\ \sup_{y>0}e^{by}p_T(y)
 \le m^{1-\lambda}A^\lambda .
\]
With \(\kappa=5/12\), the quarter coefficient on the strictly positive side is at most \((7/24)^{25/32}A^{7/32}<0.427\) in the limiting supremum. More generally the same boundary maximum holds for every fixed \(0<b<(8/7)\log((1-m)/m)/\log(A/m)\), since reflection gives an eventual lower bound \(1-m-\varepsilon\) at the boundary. For \(m=7/24\) this upper end is approximately \(0.58336\). PRZZ’s numerical choice gives the stronger \(\kappa=0.417293962\). It bounds the positive-side quarter coefficient by \(0.426251\) and places the boundary maximum at every fixed \(0<b\le0.58399\). These rounded values use the explicit expression above. [PRZZ, §8](https://doi.org/10.1007/s40687-019-0199-8)

Lamzouri’s independent Hilbert-space proof gives \(\liminf_{T\to\infty}N_0^s(T)/N(T)\ge C_0\), where \(C_0=\tfrac32-\tfrac{1}{\sqrt2}\cot(1/\sqrt2)>0.6725\). Every simple critical-line zero contributes to \(N_0(T)\), so one can take \(\kappa=269/400\), \(m=131/800\). The tilted quarter count is then **strictly less than \(0.271749\,N(T)\)** for every positive displacement at every sufficiently large height. With the same inputs the line uniquely maximizes every fixed tilt \(0<b\le0.80477\). The exact admissible condition is \(m(A/m)^{7b/8}<1-m\). [Lamzouri, Theorem 1.1, September 2026 preprint](https://arxiv.org/html/2609.02882v2#S1)

For rational checks, \(e<2.7182818286\) gives \(A<165893/100000=:U\). The inequalities \(m^{25}U^7<(271749/10^6)^{32}\) and \(m^{71}U^{169}<(1-m)^{240}\) certify the quarter coefficient and the boundary maximum at \(b=169/210\), respectively. The latter exponent is approximately \(0.804762\). The formula with \(\kappa=C_0\) also applies directly.

## Growing thresholds and slope two

For any moving cut with \(y\to\infty\) in the half-strip and any fixed \(b<8/7\), choose \(\max(0,b)<a<8/7\). Then
\[
 \frac{e^{by}N_+(\sigma,T)}{T\log T}\ll_a e^{-(a-b)y}\longrightarrow0 .
\]
In particular the actual quarter bound is little-\(o\) of its own majorant at every such cut. Equivalently the upper logarithmic decay rate along every diverging \(y\) is at most \(-8/7\), taking \(\log0=-\infty\). Each \(a\) is fixed before the height limit. A one-logarithm inequality with a single constant at \(a=8/7\) needs more input.

There is also a result from the repository’s unconditional curved Ingham estimate. Put \(q=3(1-\sigma)/(2-\sigma)\) and \(L=\log T\). Dividing \(T^q L^{2+q}\) by \(TL e^{-by}\) gives exactly \(e^{-g}\), with
\[
 g=(1-q)L-by-(1+q)\log L .
\]
Thus \(g\to\infty\) suffices for the tilted ratio to vanish, even if \(b=b(T)\). At \(b=1/4\), it suffices that \(13y/12-2\log L\to\infty\), since \(q\le1-\tfrac43(\sigma-\tfrac12)\) and \(q\le1\). [Chourasiya–Simonič](https://arxiv.org/abs/2507.15184) · [All-height Ingham bound](../Analysis/ActualInghamLittlewoodDensity.lean)

For \(X=\lfloor T^\theta\rfloor\) with fixed \(\theta>0\), the diagonal exponent is \(u=2\theta y+o(1)\) uniformly for \(1/2<\sigma\le1\). At \(\theta=1\) it reaches \(2y\). Proving a zero-count estimate of that strength throughout the growing near-line transition still requires control of the full arithmetic mean square, including its off-diagonal terms and boundary errors. The diagonal computation alone supplies only its same-index contribution.

## Formal verification

The repository contains four modules for this proof. `SelbergRadicalDiagonal` proves the radical-mass identity and the unit-coefficient diagonal bound. `ActualSelbergDiagonalCounts` proves the moving-cut deductions, including the unconditional Ingham surplus criterion. `SelbergQuarterAnchor` proves the exact maximizing abscissa from the stop-loss estimate, the \(5/12\) critical-line proportion, and one uniform slope greater than \(1/4\). The same module proves that any coefficient above \(m(A/m)^{7b/8}\) bounds the positive side eventually, and that the boundary uniquely maximizes the tilt whenever this coefficient is below \((1+\kappa)/2\). `SelbergLamzouriTilt` certifies the two rational inequalities and their consequences for the actual count under Lamzouri’s proportion input. The Euler-product square-root remainder and the relative diagonal asymptotic have written proofs above.

[Arithmetic diagonal](../Analysis/SelbergRadicalDiagonal.lean) · [Moving-threshold limits](../Analysis/ActualSelbergDiagonalCounts.lean) · [Quarter-slope maximum](../Analysis/SelbergQuarterAnchor.lean) · [Lamzouri specialization](../Analysis/SelbergLamzouriTilt.lean)
