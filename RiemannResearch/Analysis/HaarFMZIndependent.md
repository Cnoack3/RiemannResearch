# 01. Haar–FMZ prime tests without tensor comparison

**Research question.** Can the positive prime energy in section 2 of the supplied note force the critical line by itself? The calculations below isolate what the Fourier modes give, and how much arithmetic remains when the comparison in section 3 is removed.

**Status.** The uniform energy transfer and the Gaussian equivalences are formal results. An independent proof of RH still needs an upper bound on the positive shortfalls at unbounded scales. The separate dyadic argument below reaches $10^{42}$ with a finite zero input. It does not assume an all-height zero theorem.

## Two tests with different kinds of evidence

For the first test, take the Fourier modes $Z_p(T)=T^{-1}\sum_{0<\gamma\le T}p^{\mathrm i\gamma}$ of the centered ordinate measure on the product of prime circles, counting multiplicities. The energy is a positive weighted sum of $|Z_p(T)|^2$. At each scale $k$, use one common finite height for the first $k$ Gaussian weights. Let $\mathcal D_k(Y)$ be the sum of their normalized positive shortfalls, as defined in section 2. The formal criterion is

$$
\mathrm{RH}\quad\Longleftrightarrow\quad
\mathcal D_k(\exp(2k^5))\le k^2\quad\text{for arbitrarily large integers }k.
$$

The proof uses the repository’s actual-ordinate estimate and Gaussian prime estimates. It retains the signed error before applying any absolute bounds.

For the second test, use the exact weight $w(p)=(p-1)\log p/p^2$ from the supplied note. The following is a paper criterion with a particularly short prime sum.

$$
B(M)=\sum_{k=M}^{2M-1}\sum_{k<p\le2k}w(p),\qquad
\mathrm{RH}\quad\Longleftrightarrow\quad B(M)\le M\log2\quad\text{eventually}.
$$

Only primes between $M$ and $4M$ enter. The square contribution gives the inequality room to hold despite the oscillations from critical zeros.

## What the finite evidence says

Using Platt and Trudgian’s rigorous verification through $H=3\cdot10^{12}$ \[2\], the paper estimates give

$$
B(M)<M\log 2-0.01\sqrt M\qquad (1\le M\le10^{42},\ M\in\mathbb N).
$$

The same input bounds the Gaussian *prime* reading for every order $m\ge1$ when $4\le k\le 2\cdot10^{12}$. The two finite ranges come from different filters. Neither licenses passage to arbitrarily large $k$ or $M$.

## How to read the evidence

Sections 2–3 give the formal tests. Sections 4–8 give the paper argument, with all uses of \[2\] identified. Section 9 gives a purely arithmetic expression for the remaining oscillation. The final section records reproducibility and provenance.

# 02. One observation height for every weight

Write $T(Y)=\exp(Y^{10})$ and $b_p=\log p/(2\pi\sqrt p)$. Centering by Haar measure leaves each nonconstant character unchanged. The prime-coordinate normalization agrees with Ford, Meng and Zaharescu \[1\]. For $1\le X\le Y$ and any $0\le f(p)\le1$, define

$$
\mathcal E(Y,X;f)=4\pi^2\sum_{p\le X}\frac{pf(p)}{\log p}|Z_p(T(Y))|^2.
$$

The original weight is recovered by setting $f(p)=(p-1)/p^2$. The advantage of allowing all weights is that we can choose $f$ after observing the ordinates.

## The error retains its sign

Put $W_p=4\pi^2pf(p)/\log p$ and $u_p=Z_p(T(Y))+b_p$. Then

$$
\mathcal E(Y,X;f)-\sum_{p\le X}f(p)\log p
=\sum_{p\le X} W_p|u_p|^2-2\sum_{p\le X}W_pb_p\Re u_p.
$$

The second term can have either sign. Energy positivity by itself yields no estimate of it at the scale of the prime fluctuation.

**Uniform transfer.** For all sufficiently large real $Y$, simultaneously in $X$ and $f$,

$$
\left|\mathcal E(Y,X;f)-\sum_{p\le X}f(p)\log p\right|
\le\frac{12\pi^2}{(\log 2)Y^2}.
$$

The threshold is qualitative. This statement gives no numerical starting height. The project estimate for rational ordinate sums gives $|u_p|\le Y^{-5}$ uniformly up to $Y$ at the chosen height. Now $b_p\le Y$, $W_p\le 4\pi^2 Y/\log 2$ and there are at most $Y$ summands. These bounds in the identity give the stated error.

## The normalized readings

For positive integers $k,m$, set $n=mk^4$, $a=mk^2$, $X_{k,m}=e^{2n}$ and

$$
f_{k,m}(p)=e^{-(\log p-n)^2/a},\qquad
R_{k,m}(Y)=
\frac{e^{n+a/4}-\mathcal E(Y,X_{k,m};f_{k,m})/\sqrt{\pi a}}{e^{n/2+a/16}}.
$$

Define $P_{k,m}$ by replacing $\mathcal E$ with $\sum_{p\le e^{2n}} f_{k,m}(p)\log p$. For all sufficiently large $k$, all $m\ge1$ and every $Y\ge X_{k,m}$, the formal bound is $|R_{k,m}(Y)-P_{k,m}|\le1$. Define

$$
\mathcal D_k(Y)=\sum_{m=1}^k[R_{k,m}(Y)]_+,\qquad [r]_+=\max(r,0).
$$

A large positive shortfall at a single order survives the sum. Large excesses at other orders cannot cancel it. Each mode uses every positive ordinate up to $T(Y)$ with its analytic multiplicity.

# 03. How much shortfall an off-line zero forces

Let $\delta$ denote the supremum of the absolute horizontal displacements of nontrivial zeros from the critical line, with zero included. For $0<b<1/2$, put

$$
\eta(b)=\frac{2b}{3/2-b},\qquad
A_b(k)=\exp\!\left(\frac b2(2k)^{\eta(b)} k^4\right).
$$

**Strip test.** If $\delta>b$, then for every sufficiently large integer $k$ and every $Y\ge\exp(2k^5)$,

$$
1+\mathcal D_k(Y)>A_b(k).
$$

Consequently RH is equivalent to having, for each such $b$, arbitrarily large $k$ with some admissible $Y$ at which $1+\mathcal D_k(Y)\le A_b(k)$. The choices may depend on $b$.

## Why the exponent increases

The input from `GaussianPrimeDeficit` is the following one-sided consequence of density estimates and a power sum argument. Write

$$
p_b=\frac{3(1/2-b)}{3/2-b}=1-\eta(b).
$$

If $\delta>b$, then at all sufficiently large $k$, *every* positive stride $d$ admits an integer $1\le j\le\lfloor(2k)^{p_b}/2\rfloor$ with $P_{k,dj}>\exp(bdj k^4)$. One can also obtain this by negating the cofinal strip equivalence in that module.

Take $d=\lfloor(2k)^{\eta(b)}\rfloor$. Then $dj\le k$, while $dj\ge d\ge(2k)^{\eta(b)}/2$. The same $Y$ works for this whole block. Thus

$$
1+\mathcal D_k(Y)\ \ge\ 1+R_{k,dj}(Y)\ \ge\ P_{k,dj}\ >\ A_b(k).
$$

In the other direction, RH gives $|P_{k,m}|\le1$ eventually uniformly in $m$ by the Gaussian block theorem. Hence $\mathcal D_k(Y)\le 2k$ eventually, giving both criteria. This last direction uses RH as a hypothesis.

## A concrete open target

It would suffice to find a sequence $k\to\infty$ and $Y\ge\exp(2k^5)$ along it such that

$$
\log(1+\mathcal D_k(Y))\le k^4\exp(\sqrt{\log k}).
$$

Every fixed positive power of $k$ dominates the extra exponential in this expression. Even this relaxed bound is open in this argument. For example, $b=1/6$ gives $\eta=1/4$. Meeting the cofinal bound $1+\mathcal D_k(Y)\le\exp(2^{1/4} k^{17/4}/12)$ alone would constrain every nontrivial zero to $1/3\le\Re\rho\le2/3$.

# 04. From dyadic windows to a Mellin transform

For $t>0$ define

$$
W(t)=\big[\min(2,t)-\max(1,t/2)\big]_+,\quad
K(t)=W(t)/t,\quad P(x)=\sum_p(\log p)K(p/x).
$$

This $P(x)$ is a dyadic prime sum, distinct from the Gaussian reading $P_{k,m}$. The number $h_M(p)$ of integer centers $M\le k<2M$ with $k<p\le2k$ is

$$
h_M(p)=\big[\min(2M,p)-\max(M,\lceil p/2\rceil)\big]_+
=MW(p/M)-\tfrac12\mathbf 1_{2M<p\le4M}(p\bmod 2).
$$

Thus the exact loss in replacing the discrete average by its continuous version is

$$
P(M)-B(M)=\sum_p\log p\left(\frac{h_M(p)}{p^2}
        +\frac{\mathbf 1_{2M<p\le4M}(p\bmod2)}{2p}\right).
$$

It is nonnegative and $O(1)$ by the Chebyshev bound. The Lean declarations `hits_parity` and `blockSum_eq` handle the integer counts and the interchange. The declaration `blockEnergy_bound` gives an $O(M^{-2})$ approximation to $B(M)$ at $Y=X=4M$ with $f(p)=h_M(p)(p-1)/p^2$.

## The Mellin multiplier

Because $W(t)=\int_1^2\mathbf 1_{u<t\le 2u}\,\mathrm{d}u$ up to null endpoints, its transform is

$$
\mathcal L(z)=\int_0^\infty W(t)t^{z-1}\,\mathrm{d}t
=\frac{(2^z-1)(2^{z+1}-1)}{z(z+1)},\qquad \mathcal L(0)=\log2.
$$

The singularities at $0,-1$ are removable. The multiplier $\mathcal L(s-1)$ has no zero for $0<\Re s<1$, since the two numerator factors can vanish only on the edges.

## Prime powers

Let $S_r(x)=\sum_{n\ge2}\Lambda(n)K(n^r/x)$, $r=1,2$, and $I(x)=S_1(x)-x\log 2$. Then

$$
Q(x)=S_1(x)-S_2(x)=
\sum_{p,\ j\ge1\ {\rm odd}}(\log p) K(p^j/x)\ \ge P(x).
$$

By partial summation and the prime number theorem, $S_2(x)\sim c\sqrt x$ with

$$
c=\int_0^\infty K(u^2)\,\mathrm{d}u
   =\tfrac12\mathcal L(-1/2)=3\sqrt2-4.
$$

Higher odd powers contribute $O(x^{1/3}\log x)$ by Chebyshev and the bound on the exponent. Therefore $P(x)-x\log2=I(x)-c\sqrt x+o(\sqrt x)$.

# 05. Why a one-sided test suffices

Suppose $B(M)\le M\log2$ eventually. Section 4 gives $I(M)\le C_0\sqrt M$ with a constant $C_0$. For $M\le x<M+1$, the change in $S_1$ is $O(1)$ because $K$ is Lipschitz, the active arguments have $n\asymp M$, and $\sum_{n\le4(M+1)}\Lambda(n)=O(M)$. Enlarge $C_0$ so that $F(x)=C_0\sqrt x-I(x)\ge0$ for all $x\ge1$.

## The obstruction to a right-hand zero

For $\Re s>1$, substitution $t=n/x$ yields

$$
\int_1^\infty I(x)x^{-s-1}\,\mathrm{d}x
=\mathcal L(s-1)\frac{-\zeta'}{\zeta}(s)-\frac{\log2}{s-1}+E(s).
$$

Here $E(s)=-\sum_{n=2,3}\Lambda(n)\int_0^1 K(n/x)x^{-s-1}\,\mathrm{d}x$ is entire. The pole at $1$ cancels. The Mellin transform of $F$ therefore continues meromorphically to $\Re s>1/2$, regularly at every real point there. Indeed, the alternating eta series excludes real zeros in $(0,1)$.

A nonnegative Mellin transform must be singular at a finite real abscissa of convergence. To see this, take a real center just to the right of a hypothetical regular abscissa and expand in the leftward displacement. The coefficients are integrals against nonnegative powers of $\log x$ divided by factorials. A radius extending across the abscissa would imply convergence there and to its left by monotone convergence. This is impossible.

Thus the integral for $F$ is holomorphic throughout $\Re s>1/2$. Any nontrivial zero there creates a genuine pole because $\mathcal L(\rho-1)\ne0$. Reflection proves RH.

## Reverse implication

By Mellin inversion and shifting past the pole and all zeros, for $x>1$,

$$
S_r(x)=\frac1r\left(x^{1/r}\mathcal L(1/r-1)
-\sum_\rho x^{\rho/r}\mathcal L(\rho/r-1)
-\sum_{j\ge1}x^{-2j/r}\mathcal L(-2j/r-1)\right).
$$

Both signs of the imaginary part and all multiplicities occur. The integrand in the variable $s$ is $(-\zeta'/\zeta)(s)x^{s/r}\mathcal L(s/r-1)/r$. On fixed strips choose horizontal edges with log derivative $O(\log^2 |t|)$, then send the left edge through negative odd integers. The functional equation gives logarithmic growth there. The multiplier decays quadratically, so no boundary term remains.

Under RH the bounds in section 6 give $I(x)\le0.191\sqrt x$. Since $c>0.2426$, $B(M)\le M\log2-0.05\sqrt M$ eventually. The finite-height energy has the same eventual sign criterion by its vanishing transfer error. The forward proof also works with any $O(\sqrt M)$ upward tolerance.

# 06. Averaging the dyadic test with a small shift

Let $\rho=\beta+\mathrm i\gamma$. The completed xi function’s Hadamard product gives

$$
C=\sum_\rho\Re\frac1{\rho(1-\rho)}
    =2+\gamma_E-\log(4\pi)<0.0462.
$$

Indeed, subtract its logarithmic derivatives at 0 and 1 and use the functional equation. All summands are positive. On the line they are $1/(\gamma^2+1/4)$. For the zeros with $|\gamma|\le H=3\cdot10^{12}$, use \[2\] from this point through section 8.

## Low and high zeros

For the low zeros the two sums of absolute coefficients in section 5, including the factor $1/r$, satisfy

$$
\sum_{\rm low}|\mathcal L(\rho-1)|\le(2+3/\sqrt2)C<0.191,\qquad
\tfrac12\sum_{\rm low}|\mathcal L(\rho/2-1)|
\le 2(1+2^{-3/4})(1+2^{1/4})C<0.326.
$$

This follows by the triangle inequality and $|(\rho/2-1)(\rho/2)|\ge(\gamma^2+1/4)/4$. Under RH the same estimates apply to all zeros without \[2\].

For $\sigma=H+1$ the real logarithmic derivative of xi gives

$$
\sum_\rho\frac{\sigma-\beta}{|\sigma-\rho|^2}
\le\frac1\sigma+\frac1{\sigma-1}+\frac12\log\frac{\sigma}{2\pi}<14.
$$

Use $\zeta'/\zeta(\sigma)<0$ and $\psi(u)\le\log u$ for the digamma function, by Jensen for a gamma variable. The high summands are at least $H/(3\gamma^2)$. Hence $\sum_{|\gamma|>H}\gamma^{-2}<42/H$. For $r=1,2$ we have $|\mathcal L(\rho/r-1)|/r\le6r/\gamma^2$.

## A compactly supported multiplicative average

Set $h=6\cdot10^{-13}$. Let $V$ be the sum of 55 independent uniforms on $[-h,h]$ and $Z=e^V/\mathbb Ee^V$. Put $\operatorname{sinhc}(u)=\sinh(u)/u$ with the value 1 at zero. Then

$$
\mathbb EZ=1,\quad |\log Z|\le110h<10^{-10},\quad
U(s)=\mathbb EZ^s=\left(\frac{\operatorname{sinhc}(hs)}{\operatorname{sinhc}(h)^s}\right)^{55}.
$$

Thus $|U(s)|\le1$ on $0\le\Re s\le1$, and $|U(\rho)|\le(\cosh(h)/1.8)^{55}$ above $H$ since $|\sinh(u+\mathrm iv)|\le\cosh u$. Also

$$
v=\operatorname{Var}Z=(h\coth h)^{55}-1\le(1+h^2/3)^{55}-1<6.61\cdot10^{-24}.
$$

The inequality follows by comparing power series in $(1+h^2/3)\sinh h-h\cosh h$.

# 07. Removing the averaging error

Let $10^4\le x\le10^{42}$ and write $Q(x)=S_1(x)-S_2(x)$. Average section 5 at $xZ$. After division by $\sqrt x$, the loss from all high zeros is bounded by

$$
6(42/H)10^{21}(1.00001/1.8)^{55}+12(42/H)<0.0008.
$$

The square main term saves $c\,\mathbb E\sqrt Z>0.2426$. The trivial zeros in $S_1$ help, and those in $S_2$ cost at most $2/x$ before normalization, by the geometric series and $Z>1/2$. Thus

$$
\frac{x\log 2-\mathbb EQ(xZ)}{\sqrt x}
\ge 0.2426-0.191-0.326x^{-1/4}-0.0008-0.000002 .
$$

## The only costly corner

Write the kernel as a piecewise linear function of $x$.

$$
K(n/x)=2[x/n-1/4]_+-3[x/n-1/2]_++[x/n-1]_+ .
$$

Jensen handles the two positive coefficients. For the middle function subtract its supporting line at $x$. The remainder is zero outside the interval between $2x$ and $2xZ$, and at most $(L-|n-2x|)/(2n)$ inside, where $L=2x|Z-1|$. Include the endpoints. Each such $n$ satisfies $2n\ge3.99x$, and $\Lambda(n)\le\log(4x)<99$.

For $x\le10^{36}$, the interval contains at most $L+1$ integers. Using the coarser bound $|Z-1|$ per term gives

$$
\frac{Q(x)-\mathbb EQ(xZ)}{\sqrt x}\le3\cdot99(2\sqrt x\,v+\sqrt{v/x})<0.004.
$$

For $x\ge10^{36}$, the sieve below bounds the number of odd prime powers in any initial segment of length $t$ from $2x$ by $0.0362t+1.001\cdot10^{24}$. Integrate this count from 0 to $L$ and divide by $3.99x$. The normalized loss is at most

$$
3\cdot99\cdot0.502\left(0.0362\sqrt x\,v+1.001\cdot10^{24}\sqrt{v/x}\right)<0.0361.
$$

The final margin exceeds $0.01$ in both ranges, using $x^{-1/4}\le10^{-9}$ in the second. Now $P(x)\le Q(x)$ and $B(M)\le P(M)$.

## Short interval sieve

For $z=10^{12}$ let $G=\sum_{a\le z}\mu^2(a)/\varphi(a)\ge\sum_{a\le z}1/a\ge\log z$ by grouping reciprocals by radical. Set $y_a=\mu(a)/(\varphi(a)G)$ and $\lambda_d=d\sum_{d\mid a,\ a\le z}\mu(a/d)y_a$. Then $\lambda_1=1$ and $|\lambda_d|\le1$. For squarefree $d$ retain the terms $ek$ of $G$ with $e\mid d$, $k\le z/d$, $(k,d)=1$, using $\sum_{e\mid d}1/\varphi(e)=d/\varphi(d)$. Other $d$ give zero.

Sum $(\sum_{d\mid n,\ d\le z}\lambda_d)^2$ over the segment. The main term is $t\sum_r\varphi(r)y_r^2=t/G$ by expanding the gcd and inverting. The integer endpoint errors cost at most $z^2$. This bounds integers with least prime factor above $z$. Add at most $z$ powers of smaller primes, since the endpoint ratio is below 2. This proves the count above.

# 08. All orders in a bounded range of widths

**Paper bound with \[2\].** For $4\le k\le 2\cdot 10^{12}$ and *every* integer $m\ge 1$,

$$
|P_{k,m}-1/2|<10^{-7}.
$$

This is a bound on the prime reading of section 2. Transferring it to the ordinate reading at a specified finite height requires a numerical threshold for the mode estimate.

With $n=mk^4$, $a=mk^2$ and $D=e^{n/2+a/16}$, write

$$
G_r=\frac{1}{\sqrt{\pi a}}\sum_{q\ge2}\Lambda(q)e^{-(r\log q-n)^2/a},\qquad r=1,2.
$$

Gaussian Mellin inversion gives an integral of $(-\zeta'/\zeta)(s)e^{ns/r+as^2/(4r^2)}$ on $\Re s=2$, with factor $1/(2\pi\mathrm ir)$. Shift to $\Re s=-1$, using the horizontal edges of section 5, to obtain

$$
G_r=\frac1r\left(e^{n/r+a/(4r^2)}-\sum_\rho e^{n\rho/r+a\rho^2/(4r^2)}\right)+E_r,
\qquad |E_r|\le10\,e^{-n/r+a/(4r^2)}.
$$

Indeed $|\zeta'/\zeta(-1+\mathrm it)|\le10(1+|t|)$ by the functional equation. The cotangent factor is bounded there, $|\psi(2-\mathrm it)-\psi(2)|\le |t|\sum_{j\ge2}j^{-2}$, and the log derivative at $2-\mathrm it$ is absolutely bounded by $\sum_{j\ge2}(\log j)/j^2<2$. Integrate against $e^{-at^2/(4r^2)}\le e^{-t^2}$.

## The zero terms

Divide by $D$. On the line each summand in either zero sum has magnitude at most $e^{-a\gamma^2/16}\le e^{-\gamma^2}$. Section 6 implies $\gamma^2\ge1/C-1/4>21$ for these zeros. Hence each low sum in absolute value is at most $21.25\,C e^{-21}<10^{-9}$.

For $|\gamma|>H$ the normalized exponent for $r=1$ is at most

$$
a(k^2/2+3/16-\gamma^2/4)\le -0.02a\gamma^2.
$$

For $r=2$ it is at most $-a\gamma^2/16$. In each case the summand is bounded by $\gamma^{-2}$ for $|\gamma|>H$, and the sum is below $42/H$.

## Recovering the prime sum

$G_1-G_2$ keeps precisely the odd powers. Completing the square with exponent $2/5$ bounds those of order at least 3, after normalization, by

$$
e^{-n/10}\sum_{p}\sum_{j\ge3}(\log p)p^{-2j/5}\le 150 e^{-n/10}.
$$

Use $(1-2^{-2/5})^{-1}<5$ and $\sum_{\ell\ge2}(\log\ell)\ell^{-6/5}<30$ by integral comparison. For $\log p>2n$ the weight is at most $p^{-k^2/2}$, so truncation costs under $2/D$. Since $n\ge256$, these bounds give the claimed tolerance. The secondary main term from $G_2$ is exactly $D/2$.

# 09. An exact arithmetic form of the open term

Can one use only the elementary factorial and harmonic identities? The following inversion removes zeros and prime powers from the expression to be bounded. It also shows where taking absolute values loses too much.

## Exact finite inversion

Take integer $M\ge1$, $N=4M$, and

$$
f(t)=-K'(t)=t^{-2}(-\mathbf 1_{(1,2)}(t)+2\mathbf 1_{(2,4)}(t)),\quad
c_N(y)=\sum_{k\le N}\mu(k) k f(ky).
$$

Values at corners do not affect any integral. For $u\ge1/M$, substitute $v=ky$ to get

$$
\int_0^\infty c_N(y)\lfloor y/u\rfloor\,\mathrm{d}y
=\int_1^4 f(v)\sum_{k\le N}\mu(k)\lfloor v/(ku)\rfloor\,\mathrm{d}v=K(u).
$$

The inner sum equals $\mathbf 1_{v\ge u}$ because $v/u\le4M$. This is ordinary Möbius inversion. Put $l=\lfloor v\rfloor$, $H_0=0$, $H_l=\sum_{j\le l}j^{-1}$ and

$$
R(v)=\log(l!)+(1+\gamma_E)l-vH_l .
$$

Now $\sum_j\Lambda(j)\lfloor v/j\rfloor=\log(l!)$ and $\int_1^\infty\lfloor v/x\rfloor\,\mathrm{d}x=vH_l-l$. Pair their difference at $v=My$ with $c_N(y)$. The added term $\gamma_E l$ integrates to $\gamma_E K(1/M)=0$. Since $\int_{1/M}^\infty K(t)\,\mathrm{d}t=\log2$,

$$
I(M)=\int_0^\infty c_N(y)R(My)\,\mathrm{d}y
=\sum_{k\le4M}\mu(k)\Phi(M/k),
\quad
\Phi(u)=u\left(2\int_{2u}^{4u}-\int_u^{2u}\right)\frac{R(v)}{v^2}\,\mathrm{d}v .
$$

## What already cancels

Stirling and the harmonic expansion give, with $\{v\}$ the fractional part,

$$
R(v)=\frac{\log(2\pi)-1-\gamma_E}2+
          (1/2-\{v\})(\log v+\gamma_E)+O(v^{-1}).
$$

The constant integrates to zero in $\Phi$. The sawtooth has a bounded primitive. Integration by parts gives $\Phi(u)\ll\log(2u)/u$ for $u\ge1$. Consequently the portion $k\le M^{3/4}/\log M$ is $O(\sqrt M/\log M)$ even in absolute value. **Open signed estimate.** With no global zero hypothesis, show eventually

$$
\sum_{M^{3/4}/\log M<k\le 4M}\mu(k)\Phi(M/k)\le 0.20\sqrt M .
$$

This suffices by section 5. Conversely RH gives it because $0.191<0.20$. Merely bounding the kernel leaves a long signed sum on $k\asymp M$.

# 10. Verification, dependencies and reproduction

## Repository results

The modules in [Cnoack3/RiemannResearch](https://github.com/Cnoack3/RiemannResearch) are in `RiemannResearch/Analysis/`.
Their namespace is `RiemannResearch.Analysis.HaarFMZEnergy`.

- `HaarFMZFiniteEnergy.lean` gives `energy_split` and the exact weights.

- `HaarFMZActualEnergy.lean` gives `mode_bound` and `energy_uniform`.

- `HaarFMZGaussian.lean` gives `reading_close`, `success_iff_RH` and `totalDeficit_iff_RH`. The first equivalence permits an arbitrary positive stride and $\lfloor k/\log(2k)^A\rfloor$ readings for any fixed real $A$.

- `HaarFMZDyadicEnergy.lean` gives
  `hits_eq`, `hits_parity`, `blockSum_eq` and `blockEnergy_bound`.

- `HaarFMZAllowance.lean` gives `stride_fit`, `strip_of_allowance`, `eventual_excess` and `allowance_iff_RH`.

The dependency checks in the Gaussian and allowance modules restrict the listed declarations to `propext`, `Classical.choice` and `Quot.sound`. The assumptions visible in theorem statements still matter. In particular, proving $P\leftrightarrow\mathrm{RH}$ supplies neither side alone. The dyadic analytic criterion, the smoothing and finite ranges, and the Möbius reduction are paper arguments.

## Exact arithmetic

The separate research archive includes `DyadicSignCertificate.py`. Run it with standard Python 3.9 or newer and assertions enabled. For every integer $M$ through $10^4$ the script bounds

$$
\sum_{M<p\le2M}\log p\,(1-M/p)
+\sum_{2M<p\le4M}\log p\,(2M/p-1/2)
$$

above by prefix sums using outward rounding. For $u\in[1,2]$ use $z=(u-1)/(u+1)$ and sum $2z^{2j+1}/(2j+1)$ for $0\le j<36$. The tail is at most $2z^{73}/(73(1-z^2))$. The file also checks constants with rational arithmetic, Machin’s identity, and $\gamma_E<H_n-\log n-1/(2n+2)$. It does not compute any zeros or check the analytic proof.

## Sources

\[1\] K. Ford, X. Meng and A. Zaharescu, [Simultaneous distribution of fractional parts of Riemann zeta zeros](https://arxiv.org/abs/1511.06814), especially the prime-power coefficients.

\[2\] D. Platt and T. Trudgian, [The Riemann hypothesis is true up to $3\cdot10^{12}$](https://arxiv.org/abs/2004.09765). Only the bounded-height conclusion is used, in sections 6–8.

\[3\] The supplied note *Haar–FMZ prime energy and the Riemann hypothesis*, p. 2, for the prime structure. No common-dilation comparison from p. 3 is used.

\[4\] T. M. Apostol, *Introduction to Analytic Number Theory*, chs. 2–3, for the elementary convolution and summation identities used in section 9.
