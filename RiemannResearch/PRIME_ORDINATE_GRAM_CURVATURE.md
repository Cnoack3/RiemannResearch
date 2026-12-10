# Curvature and collisions of prime phase columns

For the weighted prime columns at two physical heights, let $D_T(g)$ be the real determinant at unfolded displacement $g$. For every $T>1$ and $g\ne0$,
$$
 \left|\frac{D_T(g)}{g^2}-\frac{\pi^2}{3}\right|
 \le \frac{14\pi^2}{3\log T}+\frac{\pi^4}{3}g^2. \tag{1}
$$
For a cluster of any fixed size, its squared Vandermonde divides the determinant. The quotient has a positive limit as $T\to\infty$ and the cluster diameter tends to zero, uniformly in all its internal spacings. We prove both assertions for arbitrary physical columns. Section 4 gives the exact additional comparison at zero-occurrence anchors that would imply arithmetic repulsion.

**Lean status.** [PrimeGramNonresonance.lean](Analysis/PrimeGramNonresonance.lean) proves strict pair positivity for all nonzero gaps at every cutoff containing 2, 3 and 5. [PrimeGramWindowFactorial.lean](Analysis/PrimeGramWindowFactorial.lean) proves the signed window factorial scan identity for every positive rank. [PrimeGramOccupiedSpans.lean](Analysis/PrimeGramOccupiedSpans.lean) proves the occupied-span test. [PrimeGramClusterIntegral.lean](Analysis/PrimeGramClusterIntegral.lean) proves the all-rank ordered integral and its explicit error (13). [PrimeGramClusterTransfer.lean](Analysis/PrimeGramClusterTransfer.lean) proves that matching the sharp asymptotic is equivalent to signed comparison at the same scales. [PrimeGramConsecutive.lean](Analysis/PrimeGramConsecutive.lean) bounds the nonconsecutive overcount by inclusive triples. [PrimeGramShape.lean](Analysis/PrimeGramShape.lean) formalizes the quadratic diameter bound (8), including the exact factorial normalization. [PrimeGramClusters.lean](Analysis/PrimeGramClusters.lean) proves the physical Gram factorization and the all-rank limit without a lower bound on node spacing. [PrimeGramContour.lean](Analysis/PrimeGramContour.lean) identifies the normalized contour residual and finite-scale count quantization. [PrimeGramStopLoss.lean](Analysis/PrimeGramStopLoss.lean) proves the inclusive secant for the zero-mode factorial scan. [PrimeGramFactorialScan.lean](Analysis/PrimeGramFactorialScan.lean) gives the finite label-subset comparison for every rank. The finite cosine identity, signed Taylor loss, finite-variance relative bound, Newton Gram change of basis, and raw dyadic surplus identity are formalized in [PrimeGramCurvature.lean](Analysis/PrimeGramCurvature.lean). The explicit Chebyshev–Mertens choice $B=10\log 4+42$ and the resulting relative estimate are formalized in [PrimeGramNumerical.lean](Analysis/PrimeGramNumerical.lean). The integrated cubic limit, the equivalence with the signed discrepancy, and an empty shrinking schedule for the actual dyadic sample are formalized in [PrimeGramSignedComparison.lean](Analysis/PrimeGramSignedComparison.lean). The unconditional shrinking-gap limit and the simultaneous moment rates are formalized in [PrimeGramMoments.lean](Analysis/PrimeGramMoments.lean). The shifted Hilbert determinant recursion and its strict positivity at every rank are formalized in [PrimeGramHilbert.lean](Analysis/PrimeGramHilbert.lean). The all-cutoff inequality (1) and its integral are formalized in [PrimeGramSharp.lean](Analysis/PrimeGramSharp.lean). In Lean, `rawDet_bound_of_variance` exposes its mass and variance hypotheses. For the actual zero ordinates, the signed comparison on shrinking widths with growing expected pair count remains open. Section 4 quantifies the obstruction at finite counting scales.

The all-gap and quartic estimates in Section 2 are proved in [PrimeGramSineProfile.lean](Analysis/PrimeGramSineProfile.lean) and [PrimeGramFourthMoment.lean](Analysis/PrimeGramFourthMoment.lean). The nonnegative sixth-order remainder is recorded in [PrimeGramSixthOrder.lean](Analysis/PrimeGramSixthOrder.lean). Section 3’s signed estimate uses the [finite-measure determinant inequality](Analysis/InterlacingGram.lean) and its [prime specialization](Analysis/PrimeGramInterlacing.lean). The [pair](Analysis/PrimeGramExplicitStrike.lean) and [all-rank](Analysis/PrimeGramClusterStrike.lean) single-strike theorems implement the corresponding implications in Section 4.

## 1. The physical columns and their frequency measure

Write $L=\log T/(2\pi)$, $x_p=\log p/\log T$, and $w_p=\log p/(p\log T)$ for primes $p\le T$. Put
$$
 \mu_T=\sum_{p\le T}w_p\delta_{x_p},\quad
 M=M_T=\mu_T([0,1]),\quad F(v)=\mu_T([0,v]),\quad
 A(x)=\sum_{p\le x}\frac{\log p}{p}.
$$
Thus $F(v)=A(T^v)/\log T$ for $0\le v\le1$. For $T\ge2$, $M>0$ and $\nu_T=\mu_T/M$ is the probability measure in the question. The raw measure also covers $1<T<2$, where there are no prime rows.

At physical heights $a,b$, $g=L(b-a)$ and the raw off-diagonal entry is $\int e^{2\pi igx}\,d\mu_T(x)$. Centering multiplies it by $e^{-\pi ig}$. The diagonals both equal $M$. Multiplication by the conjugate gives, exactly,
$$
 D_T(g)=M^2-\left|\int e^{2\pi igx}\,d\mu_T(x)\right|^2
       =\iint [1-\cos(2\pi g(x-y))]\,d\mu_T(x)d\mu_T(y). \tag{2}
$$
When $M>0$, the last integral is $M^2$ times the same integral against $\nu_T^{\otimes2}$. At a tie $D_T(0)=0$. In Lean, the complex value of `pairDet T a b` is the real embedding of (2). [Physical prime Gram and CDF](Analysis/PrimeOrdinatePhaseGram.lean)

We use two versions of the CDF estimate. The repository proves $|F(v)-v|\le B/\log T$ for an absolute, existential $B$. For numerical constants use
$$
             0\le v-F(v)\le\epsilon,\qquad \epsilon=2/\log T,\qquad M\le1. \tag{3}
$$
Indeed $0\le\log x-A(x)\le2$ for $x\ge1$. The upper bound for $A$ is Rosser–Schoenfeld (3.24). The lower bound follows from (3.21) and their constant $E>-7/4$ when $\log x\ge2$. When $0\le\log x\le2$ use $A(x)\ge0$. At $x=1$, $A(1)=\log 1=0$. An elementary proof of the lower bound, using only rational estimates, is given below. [Rosser and Schoenfeld, pp. 65, 70, equations (2.11), (3.21), (3.24)](https://doi.org/10.1215/ijm/1255631807)

For that elementary lower bound take $n=\lfloor x\rfloor\ge1$. Integration of $\log t$ on $[1,n]$ and $\log(1+1/n)\le1/n$ give $(\log n!)/n\ge\log x-1$. Counting prime powers in $n!$ gives
$$
 (\log n!)/n\le A(x)+\sum_p\frac{\log p}{p(p-1)}.
$$
The last series is less than one. Keep $p=2,3$, enlarge the remaining sum to all odd $m\ge5$, and use $1/[m(m-1)]\le5/(4m^2)$. The decreasing function $\log t/t^2$ bounds the terms after $m=5$ by half its integral from 5. This gives an upper bound of
$$
 \frac{\log2}{2}+\frac{\log3}{6}+\frac{\log5}{20}+\frac{\log5+1}{8}
 <\frac{3}{8}+\frac{3}{16}+\frac1{12}+\frac13=\frac{47}{48}.
$$
Here $\log2<3/4$, $\log3<9/8$, $\log5<5/3$ each follow by retaining terms through degree four in the exponential series. This also supplies a short route to the numerical lower CDF estimate in formalization.

There is also an elementary proof of the **upper** estimate $A(x)\le\log x$ in (3), using only the Chebyshev bound $\vartheta(n)\le n\log 4$ already in Mathlib. Put $n=\lfloor x\rfloor$ and $S=\{4,8,9,16,25,27\}$. In the exact factorial identity $\log n!=\sum_{d\le n}\Lambda(d)\lfloor n/d\rfloor$, keep the primes and the six proper powers in $S$. Since $\lfloor n/d\rfloor\ge n/d-1$, for $n\ge256$,
$$
 A(n)-\log n\le \log4-1-\sum_{d\in S}\frac{\Lambda(d)}d+
   \frac{1+\log n+\sum_{d\in S}\Lambda(d)}n.
$$
Here $\log n!\le n\log n-n+1+\log n$ follows by comparing the increasing logarithm with its integral. The two finite sums satisfy $\sum\Lambda(d)\le10\log2$ and $\sum\Lambda(d)/d\ge(7/16+4/27+2/25)\log2>(13/20)\log2$. Use $\log(n/256)\le n/256-1$ and $\log2<7/10$. The right-hand side is at most $(27/20)(7/10)-1+(1+18(7/10))/256=-3/1600$.

For $2^j\le n<2^{j+1}$ with $2\le j\le7$, set $b_p=\min\{b\in\mathbb N:p^8\le2^b\}$. The integer comparison implies $\log p\le b_p\log2/8$. The finite rational upper bounds for $\sum_{p<2^{j+1}} b_p/(8p)$, in increasing order of $j$, are $193/100,254/100,354/100,436/100,530/100,625/100$. Each is at most $j$. These six checks require only primality testing up to 255, integer powers, and rational addition. At $n=1,2,3$ the inequality follows directly from $A(1)=0$ and $1/2+1/3\le1$. This completes the elementary two-sided input (3) together with the preceding lower estimate.

A second lower-bound proof avoids an improper integral and gives a finite certificate. Legendre's bound $v_p(n!)\le n/(p-1)$ implies
$$
 (\log n!)/n\le A(n)+\sum_{p\le n}\frac{\log p}{p(p-1)} .
$$
For $p\le32$, let $e_p$ be the smallest integer with $p\le2^{e_p}$. Exact rational addition gives $\sum_{p\le32} e_p/[p(p-1)]=805348382513/687635966160<47/40$. For the remaining integers, put $H(m)=(\log m+2)/m$. For every integer $m\ge2$,
$$
 \frac{\log m}{m(m-1)}\le H(m-1)-H(m)
$$
because $m\log(m/(m-1))\le m/(m-1)\le2$. The remaining positive terms therefore have total at most $H(32)$. With $\log2<7/10$, the full prime sum is bounded above by $(47/40)(7/10)+(5(7/10)+2)/32<1$. This argument uses only finite sums and works for every cutoff.

## 2. Pair curvature with the signed remainder

Set $m_j=\int x^j\,d\mu_T(x)$ and $V=M m_2-m_1^2$. For $M>0$, $V=M^2\operatorname{Var}_{\nu_T}(X)$. For all $M$,
$$
 \iint (x-y)^2\,d\mu_T^{\otimes2}=2V,\qquad 0\le V\le M^2/4.
$$
For the upper bound use $m_2\le m_1$ and $m_1(M-m_1)\le M^2/4$. The exact CDF formula is
$$
 V=2\int_{0\le u\le v\le1}F(u)\,[M-F(v)]\,du\,dv. \tag{4}
$$
In the half of the double sum with $x<y$, write $(y-x)^2$ as twice the area of $x\le u\le v<y$. Swapping the two finite sums with the triangle integral proves (4), with the displayed choices of closed and open ends valid at atoms. Lebesgue measure on $[0,1]$ gives $V_0=1/12$.

Under (3), $|M-F(v)-(1-v)|\le\epsilon$ since both $M-1$ and $F(v)-v$ lie in $[-\epsilon,0]$. The difference of the integrands in (4) is exactly
$$
 F(u)\{M-F(v)-(1-v)\}+(F(u)-u)(1-v).
$$
It lies between $-\epsilon(u+1-v)$ and $\epsilon u$. Both $u$ and $1-v$ integrate to $1/6$ on the triangle. Hence
$$
             -2\epsilon/3\le V-1/12\le\epsilon/3. \tag{5}
$$

For real $z$ let $r(z)=z^2/2-(1-\cos z)$. The elementary cosine bound and Taylor's theorem give $0\le r(z)\le z^4/24$ globally. With $R=\iint r(2\pi g(x-y))\,d\mu_T^{\otimes2}$ the signed expansion is
$$
 D_T(g)=4\pi^2 Vg^2-R,\qquad
 0\le R\le\frac{4\pi^4}{3}Vg^4\le\frac{\pi^4 M^2}{3}g^4. \tag{6}
$$
Here $|x-y|^4\le|x-y|^2$ on the support. Equations (5) and (6) first give (1) with $16$ in place of $14$. They also give the upper bound $D_T(g)\le(\pi^2/3)(1+8/\log T)g^2$ without a quartic error. Whenever $T\to\infty$, $0<|g_T|\to0$, the quotient in (1) tends to $\pi^2/3$, with no lower restriction on $|g_T|$.

A sharper use of the sign in (3) improves both constants. Write $d(v)=v-F(v)$, $k=1-M$, $I=\int_0^1d(v)\,dv$, and $J=\int_0^1(2v-1)d(v)\,dv$. Then $0\le k\le\min(1,\epsilon)$, $0\le I\le\epsilon$ and $|J|\le\epsilon/4$. Indeed, subtract $\epsilon/2$ from $d$ in the integral for $J$ and use $\int_0^1 |2v-1|\,dv=1/2$. Finite summation by parts gives $m_1=M-1/2+I$ and $m_2=m_1-1/6+J$. Consequently
$$
 V-1/12=-k/3+(1-k)J+kI-I^2.
$$
The upper bound is $\epsilon/4$ because $kI-I^2\le k^2/4\le k/3$. For $\epsilon\le1/3$, use $kI-I^2\ge-\epsilon(\epsilon-k)$, which follows from $(\epsilon-I)(\epsilon+I-k)\ge0$. Then $-k/3-\epsilon(\epsilon-k)\ge-\epsilon/3$, and $(1-k)J\ge-\epsilon/4$. For $\epsilon>1/3$ the lower bound follows directly from $V\ge0$. Thus
$$
 -7\epsilon/12\le V-1/12\le\epsilon/4.
$$
Together with (6), this proves (1) with coefficient $14\pi^2/3$. The one-sided bound becomes $D_T(g)\le(\pi^2/3)(1+6/\log T)g^2$.

The two first-order constants are optimal for the one-sided CDF input alone. For $0<e<1/2$, let $F(v)=v-d(v)$ on the unit interval. For the upper extremum, take $d=0$ up to $1/2$, then $d(v)=\min(v-1/2,e)$ up to but excluding $1$, and set $d(1)=0$. This is a nondecreasing right-continuous $F$ with $k=0$, $I=e/2-e^2/2$, $J=e/4-e^3/3$. Hence $(V-1/12)/e\to1/4$. For the lower extremum, use $d(v)=\min(v,e)$ for $v<1/2$ and $d(v)=\max(0,v-1+e)$ for $v\ge1/2$. Now $k=e$, $I=e/2$ and $J=-e/4+e^2-2e^3/3$, giving $(V-1/12)/e\to-7/12$. Both constructions define positive finite measures and satisfy $0\le d\le e$. A smaller first-order absolute constant would require additional information about the prime frequencies.

The two-sided CDF theorem already in Lean suffices for the relative asymptotic. With $\eta=B/\log T$, repeat (4) using $F(u)\le u+\eta$, $|F(u)-u|\le\eta$ and $|M-F(v)-(1-v)|\le2\eta$. This gives $|V-1/12|\le\eta+2\eta^2$ and $M\le1+\eta$. Consequently, for every real $g$,
$$
 |D_T(g)-(\pi^2/3)g^2|
 \le 4\pi^2(\eta+2\eta^2)g^2+
                 (\pi^4/3)(1+\eta)^2g^4. \tag{7}
$$
Equation (7) also has a fully elementary numerical choice $B=3$. With $n=\lfloor x\rfloor$, the inequality $\lfloor n/p\rfloor\ge n/p-1$ gives $A(x)\le(\log n!+\vartheta(n))/n$, where $\vartheta(n)=\sum_{p\le n}\log p$. Every prime in $(2^{j-1},2^j]$ divides the central binomial coefficient $\binom{2^j}{2^{j-1}}\le 2^{2^j}$. Summing dyadic intervals up to the first power of two at least $n$ gives $\vartheta(n)\le4n\log2<3n$. Together with the elementary lower bound in Section 1 and $\log(n!)/n\le\log x$, this gives $|A(x)-\log x|\le3$. The sharper numerical statement (1) uses (3), for which Section 1 gives both the Rosser–Schoenfeld reference and an elementary proof.

For comparison, the fully formalized Chebyshev–Abel calculation gives $B_0=10\log 4+42$. For $\log T\ge B_0$ and every $g\ne0$ it yields
$$
 \left|D_T(g)/g^2-\pi^2/3\right|
 \le 40\pi^2B_0/\log T+(4/3)\pi^4g^2.
$$
Here the cutoff and both error constants are explicit. The estimate uses the two-sided prime discrepancy alone.

**Uniform comparison with the entire sine profile.** Let $U$ be Lebesgue probability measure on $[0,1]$, $a=2\pi g$, and $D_U(g)=1-\operatorname{sinc}(\pi g)^2$, where $\operatorname{sinc}(z)=\sin(z)/z$ with value one at zero. The one-sided CDF estimate gives, at every cutoff $T>1$ and every real $g$,
$$
 |D_T(g)-D_U(g)|\le \frac{12\pi^2}{\log T}\,g^2.
$$
Indeed, for a continuously differentiable $f$ the finite Stieltjes identity reads $\int f\,d(\mu_T-U)=-k f(1)+\int_0^1 f'(v)d(v)\,dv$, where $0\le k,d(v)\le\epsilon=2/\log T$. For $f_y(v)=1-\cos(a(v-y))$, use $|f_y(1)|\le a^2(1-y)^2/2$ and $|f'_y(v)|\le a^2|v-y|$. Consequently the one-variable error is at most $\epsilon a^2 b(y)$ with $b(y)=y^2/2+(1-y)^2$. Expand the product difference as $(\mu_T-U)\otimes\mu_T+U\otimes(\mu_T-U)$. Since $0\le b\le1$, $\mu_T([0,1])\le1$ and $\int b\,dU=1/2$, the resulting bound is $3\epsilon a^2/2$. The elementary Fourier integral of $U$ gives the stated profile. This comparison retains all powers of the displacement at once.

A two-term local expansion improves the error after subtracting the quartic coefficient:
$$
 \left|\frac{D_T(g)}{g^2}-\frac{\pi^2}{3}+\frac{2\pi^4}{45}g^2\right|
 \le \frac{14\pi^2}{3\log T}+\frac{28\pi^4}{15\log T}g^2+\frac{2\pi^6}{45}g^4\qquad(g\ne0).
$$
For $f_y(v)=(v-y)^4$ the Stieltjes identity and the opposite derivative signs on the two sides of $y$ bound the one-variable error by $\epsilon[y^4+(1-y)^4]$. The bracket is at most one and its $U$-integral is $2/5$. The quartic difference moment is therefore within $7\epsilon/5$ of $\iint (x-y)^4\,dU^2=1/15$. Taylor's sixth-order remainder is bounded by $|a|^6\iint|x-y|^6\,d\mu_T^2/720$, and the last integral is at most $2V_T\le1/2$. Combining these estimates with the signed variance bound proves the formula.

Integrating this two-term estimate gives the first correction to the raw pair mass. For every $q\ge0$ and $T>1$,
$$
 \left| I_T(q)-\frac{\pi^2}{9}q^3+\frac{2\pi^4}{225}q^5 \right|
 \le \frac{14\pi^2}{9\log T}q^3+\frac{28\pi^4}{75\log T}q^5+\frac{2\pi^6}{315}q^7,
 \qquad I_T(q)=\int_0^q D_T(u)\,du .
$$
[Integrated quartic curvature](Analysis/PrimeGramFourthMoment.lean)

**The normalized frequency CDF.** Write $F=F_T(v)$, $M=M_T>0$, and $\epsilon=2/\log T$. Normalization preserves the same absolute discrepancy: $|F/M-v|\le\epsilon$. Indeed $F/M\ge F\ge v-\epsilon$ and $F/M-F=(F/M)(1-M)\le1-M\le\epsilon$. For two independent raw frequency draws, $0\le uv-F_T(u)F_T(v)\le\epsilon(u+v)$ follows by telescoping the product. Both estimates are formalized in [PrimeGramJointCDF.lean](Analysis/PrimeGramJointCDF.lean).

At $T\ge5$ one also has $D_T(g)>0$ for **every** $g\ne0$. Indeed, vanishing in the nonnegative cosine sum forces both $g\log(3/2)/\log T$ and $g\log(5/2)/\log T$ to be integers. Taking their absolute values, write them as positive integers $m,n$. Then $(3/2)^n=(5/2)^m$. Clearing powers of two would make $3$ divide $5^m2^n$, a contradiction. The cutoff $5$ is sharp for positivity at all nonzero displacements: for $3\le T<5$ precisely two primes occur, and $g=\log T/\log(3/2)$ makes their phases agree. Below $3$ the prime row space has dimension at most one.

## 3. Fixed-size clusters, including arbitrarily close subclusters

Let $k\ge2$, $u_0,\ldots,u_{k-1}\in\mathbb R$, $h=\max u_i-\min u_i$ and $\Delta(u)=\prod_{i<j}(u_j-u_i)$. These are unfolded coordinates, so the physical columns are at $a+u_j/L$ with any common $a$. Write
$$
 G_{ij}=\int e^{2\pi i(u_j-u_i)x}\,d\mu_T(x),\quad
 d=k(k-1)/2,\quad
 A_k=\frac{(2\pi)^{2d}}{\prod_{r=0}^{k-1}(r!)^2},\quad
 C_k=(2\pi)^{2d}\prod_{r=0}^{k-1}\frac{(r!)^2}{(2r)!(2r+1)!}.
$$
The undivided determinant satisfies the bound
$$
 \boxed{\quad |\det G-C_k\Delta(u)^2|
 \le A_k\,k!\,\Delta(u)^2
        \left(\frac{2k}{\log T}+2\pi^2 k^2 h^2\right).\quad} \tag{8}
$$
In particular $C_2=\pi^2/3$ and $C_3=\pi^6/135$. At $0,a,a+b$ the triple leading term is $(\pi^6/135)a^2b^2(a+b)^2$. Its relative accuracy holds even when one spacing vanishes much faster than the other.

The estimate also gives a finite nonsingularity criterion. Whenever $k!(2k/\log T+2\pi^2 k^2h^2)<h_k$, the determinant is positive exactly when the nodes are pairwise distinct. This criterion depends only on the cutoff, rank and diameter. It follows from (8), $C_k=A_k h_k$ and the Vandermonde product.

**Exact factorization.** Put $c=2\pi$ and $f_x(u)=e^{icxu}$. For each $r$, let $B_r$ be the barycentric average of $u_0,\ldots,u_r$ with a uniform probability point of the $r$-simplex, including $B_0=u_0$. The prefix divided difference is
$$
 f_x[u_0,\ldots,u_r]=\frac{(ic)^r}{r!}\,b_r(x),\qquad
 b_r(x)=x^r\mathbb E\,e^{icx B_r}.
$$
This is the Hermite–Genocchi formula, applied to the real and imaginary parts. The factor $1/r!$ is the simplex volume. For distinct nodes, Newton interpolation expresses the original columns in the divided-difference columns by an upper triangular change of variables with diagonal $\prod_{i<j}(u_j-u_i)$ at column $j$. Taking the Gram determinant gives
$$
 \det G=A_k\Delta(u)^2\det H,\qquad H_{rs}=\int\overline{b_r(x)}b_s(x)\,d\mu_T(x). \tag{9}
$$
The right-hand side extends continuously to every node configuration through the simplex integrals. Repeated nodes give equal original columns and zero in (9). The continued quotient is $A_k\det H$ there. [Carl de Boor, *Divided differences*, equation (52)](https://pages.cs.wisc.edu/~deboor/sat/papers/2/2.pdf)

**Uniform shape error.** Let $H^0_{rs}=m_{r+s}$, the value of $H$ at complete coalescence. In each permutation term of $\det H$ use separate copies $x_r$ of the frequency variable and independent simplex variables for the two factors in each entry. The term is the integral of $\prod_r x_r^{r+\sigma(r)}$ times $e^{i\Phi_\sigma}$, with
$$
 \Phi_\sigma=c\sum_r x_r(B_{\sigma(r)}^{(r)}-\widetilde B_r^{(r)}),
 \qquad |\Phi_\sigma|\le c k h .
$$
The Gram determinant is real. Its difference from $\det H^0$ is exactly the signed permutation sum of these integrals with the exponential replaced by $\cos\Phi_\sigma-1$. Taking absolute values now gives
$$
 |\det H-\det H^0|\le\tfrac12 k! M^k(2\pi k h)^2 .
$$
Keeping the real part before taking absolute values produces the quadratic error in diameter.

**Frequency error and coefficient.** With $e(v)=F(v)-v$, integration by parts gives for $j\ge1$
$$
 m_j-\frac1{j+1}=e(1)-\int_0^1 jv^{j-1}e(v)\,dv.
$$
Both terms on the right before subtraction belong to $[-\epsilon,0]$. For $j=0$ the difference is $M-1$. Thus every moment error is at most $\epsilon$. Every raw and limiting moment is in $[0,1]$. Telescoping each product in the permutation formula gives $|\det H^0-h_k|\le k!k\epsilon$, where the Cauchy determinant gives
$$
 h_k=\det\left(\frac1{r+s+1}\right)_{r,s=0}^{k-1}
 =\frac{\prod_{i<j}(j-i)^2}{\prod_{r,s}(r+s+1)}
 =\prod_{r=0}^{k-1}\frac{(r!)^4}{(2r)!(2r+1)!}.
$$
Since $A_kh_k=C_k$, this proves (8). Cancelling the factorials in the Cauchy formula gives the equivalent coefficient $C_k=(2\pi)^{k(k-1)}/\prod_{r,s=0}^{k-1}(1+r+s)$. Using only the repository's two-sided CDF bound replaces $k\epsilon$ by $2k\eta(1+\eta)^{k-1}$ and $M^k$ by $(1+\eta)^k$ in the two errors. The estimates are for fixed $k$.

**An integral proof of the continued quotient.** For a finite list $U$ of nodes, an endpoint $b$, and $t\in[0,1]$, define
$$
 Q_{\varnothing}(b,t)=e^{icbt},\qquad
 Q_{a::U}(b,t)=\int_0^t e^{ica(t-s)}Q_U(b,s)\,ds .
$$
The fundamental theorem of calculus gives
$$
 Q_U(b,t)-Q_U(a,t)=ic(b-a)Q_{U\mathbin{+\!+}[a]}(b,t).
$$
For the empty list, integrate the derivative of $e^{ic(b-a)s}$ and multiply by $e^{icat}$. For a nonempty list, apply the identity inside the first integral. Iterating at $u_0,\dots,u_{j-1}$ gives the exact Newton expansion of $e^{icu_jt}$ with prefix coefficient $(ic)^r Q_{[u_0,\ldots,u_{r-1}]}(u_r,t)$. This proof uses no division and includes coincident nodes.

After translating the nodes to $|u_j|\le h$, the integral columns satisfy
$$
 |Q_U(b,t)|\le1,\qquad
 \left|Q_U(b,t)-\frac{t^{|U|}}{|U|!}\right|\le (|U|+1)|c|h
 \quad (0\le t\le1,\ |b|\le h).
$$
The first bound follows inductively from the unit modulus of the phase. For the second, subtract the integral of $s^{|U|}/|U|!$ at the next step. The integrand error is at most the preceding error plus $|e^{ica(t-s)}-1|\,s^{|U|}/|U|!\le |c|h$. The centered physical convention contributes a unit scalar to each column, which cancels from its Gram determinant. Thus the continued quotient converges at every fixed rank, uniformly over internal spacings, by entrywise convergence and determinant continuity. The real-part argument above supplies the sharper quadratic error in $h$.

The Volterra recursion also gives the quadratic estimate directly. For a complex number $z$ with comparison mass $m\ge0$ and phase bound $a\ge0$, use the three inequalities
$$
 |z|\le m,\qquad |\Im z|\le am,\qquad |\Re z-m|\le a^2m/2.
$$
They hold for $e^{i\theta}$ with $m=1$, $a=|\theta|$. For products, the masses multiply and the bounds $a$ add. The real-part estimate follows by writing $\Re(zw)-mn=(\Re z-m)\Re w+m(\Re w-n)-\Im z\Im w$ and using $a^2/2+b^2/2+ab=(a+b)^2/2$. Conjugation preserves all three inequalities. Positive integration at common $a$ integrates the mass as well. For $Q_U(b,t)$ use $m=t^{|U|}/|U|!$ and $a=|c|Rt$ when $|u_j|\le R$. In the recursion the two phases have bounds $|c|R(t-s)$ and $|c|Rs$, whose sum is independent of $s$. The masses integrate to $t^{|U|+1}/(|U|+1)!$. Translating to the midpoint gives $R=h/2$. Applied to one term of the Gram determinant, the product bound is at most $k|c|h$. The real-part estimate now recovers the shape error in (8) without invoking simplex integration or dividing by a node difference.

**A signed all-rank strengthening at finite cutoff.** Let $H^0=(m_{r+s})_{0\le r,s<k}$, let $h=\max u_j-\min u_j$, and let $k\ge2$. For arbitrary real nodes and nonnegative weights supported on $[0,1]$,
$$
 0\le A_k\Delta(u)^2\det H^0-\det G
 \le A_k\Delta(u)^2\det H^0\,
       \min\{1,\pi^2\lfloor k/2\rfloor^2h^2\}.
$$
The left inequality holds at every separation. The right inequality measures the shape loss relative to the **actual** coalescent moment determinant, even for a measure with very small mass or variance.

Here is an elementary proof. For increasing frequencies $x_1<\cdots<x_k$ and increasing nodes $u_1<\cdots<u_k$, put $E_k=\det(e^{icu_jx_i})$, $c=2\pi$. Factor $e^{icu_1x_i}$ from row $i$. Take successive row differences, keeping the original first row. The first column becomes $(1,0,\ldots,0)^t$. Integrate each of the other row differences over $[x_i,x_{i+1}]$. Multilinearity now yields
$$
 E_k(x,u)=e^{icu_1\sum x_i}(ic)^{k-1}\prod_{j=2}^k(u_j-u_1)
   \int_{x_1}^{x_2}\!\cdots\!\int_{x_{k-1}}^{x_k}
       E_{k-1}(y,(u_j-u_1)_{j=2}^k)\,dy.
$$
The integral of $\Delta(y)$ over the same box is $\Delta(x)/(k-1)!$. Indeed the integral of its monomial determinant is the determinant of the adjacent differences $(x_{i+1}^j-x_i^j)/j$ for $1\le j\le k-1$; adjoining the column of ones recovers the original Vandermonde. Thus $(k-1)!\Delta(y)/\Delta(x)$ is a probability density. Recursively use these probability kernels down to rank one. After division by $(ic)^{k(k-1)/2}\Delta(x)\Delta(u)/\prod_{j=0}^{k-1}j!$, the result is $\mathbb E e^{icS}$. Here $S=\sum_{j=1}^ku_js_j$, where $s_j$ is the sum of the entries of the current row minus the sum of the next interlacing row, ending with an empty row. Each $s_j\in[x_1,x_k]$, and $\sum s_j=\sum x_i$. Both assertions follow by telescoping and the coordinatewise interlacing inequalities.

For two possible values $s,s'$, the sum of the positive coordinates of $s-s'$ equals the sum of the absolute negative coordinates. Each coordinate difference is bounded by $x_k-x_1$. Consequently this positive sum is at most $\lfloor k/2\rfloor(x_k-x_1)$. It follows that the range of $S$ has length at most $h\lfloor k/2\rfloor(x_k-x_1)$. For an independent copy $S'$,
$$
 0\le1-|\mathbb E e^{icS}|^2
 =\mathbb E[1-\cos(c(S-S'))]
 \le c^2\operatorname{Var}(S)
 \le c^2h^2\lfloor k/2\rfloor^2(x_k-x_1)^2/4.
$$
The last inequality follows by centering $S$ at the midpoint of its range. The defect is also at most one. Square the modulus of the determinant formula and sum over increasing frequency subsets with their product weights. Cauchy–Binet identifies the two sums as $\det G$ and $A_k\Delta(u)^2\det H^0$. Frequencies may be combined at equal locations, permutations preserve both squared determinants, and a repeated node makes both sides vanish. This proves the claim for all finite atomic positive measures. For an arbitrary finite positive measure on $[0,1]$, approximate it weakly by atomic measures of the same mass. Every Gram and moment entry converges by continuity of its integrand, so the determinant inequality passes to the limit. The same argument retains the extra factor $(x_k-x_1)^2$ inside the frequency sum if desired.

The signed bound also survives integration on the ordered simplex. Write $p=k^2-1$, $J_{k-1}$ for the integral of the squared anchored Vandermonde over the ordered unit simplex, and $K_{k,T}^0=A_k\det H^0\,J_{k-1}$. For $q\ge0$,
$$
 0\le K_{k,T}^0 q^p-I_{k,T}(q)
 \le K_{k,T}^0 q^p\min\{1,\pi^2\lfloor k/2\rfloor^2q^2\}.
$$
The factor $q^{k-1}$ comes from the free nodes and $q^{k(k-1)}$ from the squared Vandermonde. Thus $K_{k,T}^0$ is an upper coefficient at the actual cutoff for every width, including zero. [Ordered signed interlacing](Analysis/PrimeGramInterlacingIntegral.lean)

## 4. The signed arithmetic comparison

**Dyadic conventions.** Let $n_T=N(2T)-N(T)>0$, let $\tau$ run over occupied heights in $(T,2T]$, and set $m_\tau=\texttt{jumpMoment}\;1\;\tau\;0\;0$. This is the full order at that ordinate. Every partner is in the same block. The strict forward statistic counts each positively oriented pair once, including its two factors of multiplicity:
$$
 P_T(q)=\frac1{n_T}\sum_{\tau<\sigma}m_\tau m_\sigma
                  \mathbf 1_{L(\sigma-\tau)\le q},\qquad q\ge0 .
$$
The zero-mode prefix difference from $\tau$ to $\min(2T,\tau+q/L)$ gives this count exactly. Put $C_T=\texttt{centeredForwardIncrement}$ and $B_T=\texttt{clippedWidthLoss}$, each evaluated at $(T,q)$. In particular $P_T(q)=q+C_T-B_T$. [Dyadic positive pair contour](Analysis/DyadicPositivePairContour.lean) · [Zero-mode jump and factorial scan](Analysis/SignedOccurrenceSlidingDetector.lean)

**Strict pairs.** Define $I_T(q)=\int_0^q D_T(u)\,du$ and, for $T\ge2$, $H_T(q)=\texttt{primeOnlyHole}\;T\;q=M^{-2}\int_0^q|K_T(u)|^2\,du$, where $K_T$ is the centered prime kernel. Thus $I_T=M^2(q-H_T)$ and
$$
 \begin{aligned}
 R_T(q)&:=P_T(q)-I_T(q)\\
 &=C_T+H_T-B_T+(1-M^2)(q-H_T).
 \end{aligned} \tag{10}
$$
The checked identity `forwardMean_sub_primePairMass` gives the first three terms against the diagonally normalized model. The last term converts it to the raw determinant. From (6) and $V\le M^2/4$, $0\le q-H_T\le\pi^2 q^3/3$. Hence the conversion costs at most $4\pi^2 q^3/(3\log T)$. [Prime pair mass and normalization](Analysis/PrimeOnlyPairMass.lean)

Integrating (1) gives the explicit error
$$
 \left|I_T(q)-\frac{\pi^2}{9}q^3\right|
 \le\frac{14\pi^2}{9\log T}q^3+\frac{\pi^4}{15}q^5. \tag{11}
$$
At any specified family of scales $T\to\infty$, $q=q_T>0$, $q_T\to0$, the following are equivalent comparisons at those same scales.

| Arithmetic conclusion | Required signed estimate |
|---|---|
| $P_T(q)=O(q^3)$ | $[R_T(q)]_+=O(q^3)$ |
| $\limsup P_T(q)/q^3\le\pi^2/9$ | $[R_T(q)]_+=o(q^3)$ |
| $P_T(q)/q^3\to\pi^2/9$ | $R_T(q)=o(q^3)$ |

Here $[z]_+=\max(z,0)$. By (10) the same three tests can use $C_T+H_T-B_T$. These are open signed estimates on actual anchors. The existing absolute horizontal replacement costs $O(q/L+q/T)$, which may exceed $q^3$ at shrinking scales. A fixed-width convergence theorem alone gives no such rate. For an iterated limit, impose the corresponding comparison after $\limsup_{T\to\infty}$ for each fixed $q$, then take $q\downarrow0$. For a single finite block the empirical counts change in steps of $1/n_T$. Choosing $q$ below its smallest positive separation makes $P_T(q)=0$, so a two-sided positive cubic asymptotic at every arbitrarily small moving width is impossible.

There is a necessary restriction even without knowing the block's minimum gap. The quantity $n_TP_T(q)$ is an integer. If $n_T q_T^3\to0$ and $P_T(q_T)=O(q_T^3)$, then $0\le n_TP_T(q_T)<1$ eventually, so the strict count is eventually zero. In particular no positive cubic coefficient is possible on such a schedule. This argument also applies to the integer $n_T P_{k,T}(q_T)$ with exponent $k^2-1$.

**Inclusive pairs and a single-strike detector test.** The unordered tie atom per occurrence is $b_T=(2n_T)^{-1}\sum_\tau m_\tau(m_\tau-1)$. Use $R_T+b_T$ for the inclusive count $P_T+b_T$. A separate bound on ties is essential if using only the strict test. There is also a direct test retaining ties. For $s>0$ put
$$
 S_T(s)=\frac{s}{2n_T}\,\texttt{factorialScan}(1,T,2T,s/L)
       =s b_T+\frac1{n_T}\sum_{\tau<\sigma}m_\tau m_\sigma(s-L(\sigma-\tau))_+ .
$$
The equality follows by integrating the overlap of the two translated windows over all starts. Let $J_T(s)=\int_0^s(s-u)D_T(u)\,du$. If $S_T(4q/3)\le J_T(4q/3)+e_T$, the right secant and $S_T(q)\ge0$ give
$$
 b_T+P_T(q)\le
 \frac{64\pi^2}{243}\left(1+\frac6{\log T}\right)q^3
                  +\frac{3e_T}{q}. \tag{12}
$$
Indeed $J_T(s)\le(\pi^2/36)(1+6/\log T)s^4$ by the one-sided estimate following (6), and each gap at or below $q$ contributes the full secant slope. The signed scan inequality with $e_T=O(q^4)$ suffices for cubic repulsion including ties. The single-strike upper bound yields the constant in (12). The sharp upper coefficient in (11) uses the direct surplus test in the table. [Related prefix stop-loss secants](Analysis/MicroscopicPairStopLoss.lean)

**Critical discrete scale.** Write $A_T=n_T P_T(q_T)\in\mathbb N$ for the strict occurrence-pair count. If $n_Tq_T^3\to s\in(0,\infty)$, then $P_T(q_T)/q_T^3\to c$ exactly when $cs$ is an integer and $A_T=cs$ eventually. Multiplying the two convergent quantities gives $A_T\to cs$. A convergent family of integers is eventually constant, since two integers in an interval of length less than one are equal. The converse follows by division by $n_Tq_T^3$. In particular the sharp cubic law is impossible whenever $s\pi^2/9$ is nonintegral. This identifies an obstruction even at a positive finite critical scale. At $n_Tq_T^3\to\infty$ the integrality argument alone places no restriction on the leading coefficient. A signed upper comparison there remains an arithmetic obligation for the actual dyadic zeros.

The endpoint term can also be removed on the scales at issue. The uniform, unconditional estimate $0\le B_T(q)\le Cq/T$ holds eventually for every $0\le q\le L_T$. Hence $B_T(q_T)/q_T^3\to0$ whenever $Tq_T^2\to\infty$. Since $n_T\sim T\log T/(2\pi)$, a positive eventual lower bound for $n_Tq_T^3$ already ensures this: $(Tq_T^2)^3\gg T/(\log T)^2\to\infty$. The sharp comparison on that range is precisely $(C_T+\mathrm{primeOnlyHole}_T(q_T))/q_T^3\to0$. This leaves the signed cancellation at the occurrence anchors as the outstanding estimate. [Dyadic contour endpoint rate](Analysis/DyadicPositivePairContour.lean)

For an explicit gap-independent example, take $q_T=(9/(2\pi^2 n_T))^{1/3}$ whenever $n_T>0$. This width tends to zero and $P_T(q_T)/q_T^3=(2\pi^2/9)A_T$. Its distance from $\pi^2/9$ is at least $\pi^2/9$ at every such height. Thus uniform sharp arithmetic comparison fails by a fixed amount even on a prescribed positive critical scale; the construction uses only the block mass. In fact the signed detector itself has the same asymptotic obstruction. Write $Z_T=(C_T+H_T)/q_T^3$. On any positive count floor, $P_T(q_T)/q_T^3-Z_T$ tends to $\pi^2/9$. Thus the half-pair schedule satisfies $\liminf |Z_T|\ge\pi^2/9$. More generally, at $n_Tq_T^3\to s>0$, one has $Z_T\to r$ exactly when $(r+\pi^2/9)s$ equals an integer $m\ge0$ and the strict occurrence count is eventually $m$. Even when the count oscillates, for every real $r$,
$$
 \liminf_{T\to\infty}|Z_T-r|
 \ \ge\ \frac{\operatorname{dist}((r+\pi^2/9)s,\mathbb N_0)}{s}.
$$
Indeed $X_T=(P_T/q_T^3-Z_T+r)n_Tq_T^3\to(r+\pi^2/9)s$. Its distance to the actual integer count is $n_Tq_T^3|Z_T-r|$. Continuity of distance to $\mathbb N_0$ gives the inequality. [Unclipped signed comparison](Analysis/PrimeGramUnclippedComparison.lean)

**Higher factorial counts.** For $k\ge2$ define the strict statistic directly from the contour jumps,
$$
 P_{k,T}(q)=\frac1{n_T}
 \sum_{\substack{\tau_0<\cdots<\tau_{k-1}\\L(\tau_{k-1}-\tau_0)\le q}}
     \prod_{i=0}^{k-1}m_{\tau_i},\qquad
 I_{k,T}(q)=\int_{0<u_1<\cdots<u_{k-1}\le q}
               \det G(0,u_1,\ldots,u_{k-1})\,d\mathbf u .
$$
Sorting the heights fixes the orientation and counts each strict cluster once. Set $n=k-1$, $p_k=k^2-1$ and
$$
 J_n=\int_{0<u_1<\cdots<u_n<1}\Delta(0,u_1,\ldots,u_n)^2\,d\mathbf u
    =\det\left(\frac1{i+j+3}\right)_{i,j=0}^{n-1}
    =\prod_{j=0}^{n-1}\frac{(j!)^2(j+2)!}{(n+j+2)!}.
$$
For the middle equality expand the two determinants of the monomials $x^{i+1}$, integrate over the cube, then divide by $n!$ for the ordered simplex. Rescaling $u_i=qv_i$ in (8) gives
$$
 \left|\frac{I_{k,T}(q)}{q^{p_k}}-C_k J_n\right|
 \le A_k k! J_n\left(\frac{2k}{\log T}+2\pi^2 k^2q^2\right). \tag{13}
$$
The exponent is $k(k-1)$ from $\Delta^2$ and $k-1$ from integrating the free displacements. The first two predictions per anchor are $(\pi^2/9)q^3$ and $(\pi^6/32400)q^8$.

The additional arithmetic comparison is $[P_{k,T}(q)-I_{k,T}(q)]_+\le e_{k,T}(q)$ for that same dyadic block and simplex. Taking $e_{k,T}=O(q^{p_k})$ gives the order bound, while $o(q^{p_k})$ gives its sharp upper coefficient. A two-sided $o(q^{p_k})$ discrepancy gives the leading asymptotic on scales compatible with the discrete counts. For ties, add the exact collision count to the surplus. Sum over distinct occupied heights $\sigma_1<\cdots<\sigma_d$ in the same span with $d<k$, and positive integers $a_j$ of sum $k$, weighted by $n_T^{-1}\prod_j\binom{m_{\sigma_j}}{a_j}$. This counts unordered subsets of distinct occurrence labels at repeated heights. The determinant assigns zero to those strata.

There is a single-strike signed test at every order. Let $n(t,s)$ be the block-restricted zero-mode count in the physical window $(t,t+s/L]$. Define
$$
 S_{k,T}(s)=\frac{L}{n_T}\int_{\mathbb R}\binom{n(t,s)}{k}\,dt,\qquad
 J_{k,T}(s)=\int_0^s I_{k,T}(r)\,dr .
$$
For each unordered $k$-subset of labels, the allowed window starts have length $(s/L-\operatorname{span})_+$. Thus $S_{k,T}(s)$ is exactly the sum per anchor of $(s-L\operatorname{span})_+$, including collision strata. Its right secant between $q$ and $\alpha q$ dominates the inclusive cluster count at $q$ for every $\alpha>1$. With $p=k^2-1$, $K=C_kJ_{k-1}$, and $E_T(s)$ the right side of (13), suppose the actual signed integral satisfies
$$
                  S_{k,T}(\alpha q)\le J_{k,T}(\alpha q)+e_{k,T}.
$$
Since $E_T$ is increasing in its width, integration of (13) and the nonnegativity of $S_{k,T}(q)$ give
$$
 P^{\rm incl}_{k,T}(q)\le
 (K+E_T(\alpha q))\frac{\alpha^{p+1}}{(p+1)(\alpha-1)}q^p
                 +\frac{e_{k,T}}{(\alpha-1)q}.
$$
The signed simplex estimate also permits the replacement of $K+E_T(\alpha q)$ by the finite moment coefficient $K_{k,T}^0$, under the same scan hypothesis. The factor multiplying $K+E_T(\alpha q)$ is smallest at $\alpha=1+1/p$, where it equals $\alpha^p$. An upper allowance of order $q^{k^2}$ at this one strike suffices for inclusive arithmetic repulsion of order $q^{k^2-1}$. At $k=2$ this signed integral is exactly $S_T$ above.

**Finite tests for a uniform upper bound.** Within one dyadic block, list the strict positive unfolded gaps (or the spans of strict k-clusters), with their occurrence multiplicities, as $s_1\le\cdots\le s_m$. For $p=k^2-1$ and a maximal width $Q$, the bound $P_{k,T}(q)\le Cq^p$ for every $0<q\le Q$ is equivalent to
$$
 j\le C n_T s_j^p\qquad(1\le j\le m,\ s_j\le Q).
$$
Necessity follows by setting $q=s_j$; a tied span can be tested at its final index. Conversely, if the count at $q$ is $j>0$, then $s_j\le q$ and the displayed inequality bounds that count. Equivalently the least admissible $C$ is $\max_{s_j\le Q}j/(n_Ts_j^p)$, with zero for an empty list. At a positive lower cutoff $q_0$, test the count at $q_0$ and all occupied spans in $(q_0,Q]$. A single arithmetic cancellation estimate at the endpoints of this finite list would provide a uniform repulsion bound on the entire interval. No bound on their sizes follows from the prime frequency CDF.

At a positive count floor one can test the two-sided signed cancellation on a multiplicative mesh. If $0<a_T\le q_T\le b_T$, $a_T\to0$, $b_T/a_T\to1$ and $n_Ta_T^3$ is eventually bounded below by a positive constant, cancellation at $a_T$ and $b_T$ implies cancellation at $q_T$. To see this, transfer the endpoint comparisons to the strict pair counts, bracket the intermediate count by monotonicity, divide by $a_T^3$, then use $q_T/a_T\to1$ and transfer back. Shrinking the mesh leaves the signed estimates at its endpoints as arithmetic hypotheses. On a positive count floor their cancellation forces a strictly positive unfolded gap below the prescribed width in every sufficiently high dyadic block. On a growing count scale it forces the number of such occurrence pairs to tend to infinity. [Signed mesh reduction](Analysis/PrimeGramSignedMesh.lean)

Strict consecutive gaps form a subset of the strict pairs. For frequencies per valid consecutive start multiply the per-anchor bound by $n_T/(n_T-1)$ when $n_T\ge2$. For a matching *lower* asymptotic one must control overcounting. Each nonconsecutive positive short pair of sorted labels $(i,j)$ injects into the short triple $(i,i+1,j)$ of the same span, possibly with a repeated height. An inclusive triple bound $o(q^3)$ suffices for that difference. The signed comparisons remain open. The kernel estimates and the transfer implications use neither RH nor GUE.

[Lean proof scripts and formalization details](PRIME_ORDINATE_GRAM_CURVATURE_LEAN.md) · [Pinned source commit](https://github.com/Cnoack3/RiemannResearch/commit/f5dd3094de048f1c063a50a28802d44692d25b5a)
