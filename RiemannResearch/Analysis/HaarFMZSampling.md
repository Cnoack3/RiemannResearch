# Sampling Haar–FMZ energies below the original height

Let $H=\log Y$, $L=\log T$, $Y\ge e$, and $1\le X\le Y$.
All positive ordinates up to $T$ are counted with analytic multiplicity.
Write $Z_p=T^{-1}\sum_{0<\gamma\le T}p^{i\gamma}$,
$b_p=(\log p)/(2\pi\sqrt p)$, $u_p=Z_p+b_p$ and
$w_p=4\pi^2 f(p)p/\log p$, with $0\le f(p)\le1$.
All sums below run over primes $p\le X$ unless otherwise indicated.
The weights can be selected after observing the zeros.

## The signed identity and the gain from prime counting

The exact energy error is

$$
\Delta=\sum w_p|Z_p|^2-\sum f(p)\log p
       =\sum w_p|u_p|^2-4\pi\sum f(p)\sqrt p\,\Re u_p.
$$

This uses $w_pb_p=2\pi f(p)\sqrt p$ and $w_pb_p^2=f(p)\log p$.
Consequently $|u_p|\le E$ gives

$$
|\Delta|\le4\pi E\sum_{p\le Y}\sqrt p+
4\pi^2 E^2\sum_{p\le Y}\frac p{\log p}.
$$

Counting integers already gives $O(EY^{3/2}+E^2Y^2)$.
For the sharper comparison apply partial summation to
$\sum_{p\le Y}g(p)=g(Y)\pi(Y)-\int_2^Y\pi(t)g'(t)\,dt$.
Using the [prime number theorem](https://dlmf.nist.gov/27.12), the
two sums are asymptotic to $2Y^{3/2}/(3H)$ and $Y^2/(2H^2)$.
Indeed, for $g(t)=t^r/(\log t)^s$, $r>0$ and $s=0,1$, division by
$Y^{r+1}/H^{s+1}$ gives limits $1$ for the boundary and $r/(r+1)$
for the integral, by comparison with the derivative of that denominator.
The fixed lower end contributes a bounded term.

The old log-log estimate at $L=Y^a$ gives $E\ll_a H^4/L$ for fixed $a>0$.
This proves the proposed strict thresholds $3/2$ and $7/2$.
Using the unconditional density input in `ActualSelbergOne` instead gives
$E\ll H^2/L$, so the pointwise argument gives
$O(Y^{3/2}H/L+Y^2 H^2/L^2)$. Prime counting leaves a factor of $H$
at either boundary in the linear term. It changes no power of $Y$.

## What the Lean energy bound proves

The formal proof uses Chebyshev's upper bound and avoids any PNT asymptotics.
For all sufficiently large $T$ and all $8\sqrt Y\,H\le L$ it gives

$$
\sum_{p\le X}|u_p|^2\ll H^4/L^2,\qquad
|\Delta|\ll YH^{3/2}/L .
$$

Here are the steps in [HaarFMZSampling.lean](HaarFMZSampling.lean).

1. For the prime phase vectors $(p^{i\gamma}/\sqrt T)_\gamma$ the
   diagonal Gram entry is $N(T)/T\ll L$. If $p>q$ are primes, $q\nmid p$.
   The rational Landau main term is zero. The unconditional rational
   ordinate estimate gives $O(H^2/L)$ off the diagonal, including the
   conjugate orientation. The absolute Gram row sum is therefore $O(L)$.
2. Write $\delta_\rho=|\Re\rho-1/2|$. The exponential mass
   $T^{-1}\sum_\rho e^{L\delta_\rho/2}$ is $O(L)$ by the project's
   slope-one density theorem. Use the reflected Bessel inequality
   with tilt $L/4$ and ratio $4H/L\le1/2$. The sum of squares of the
   normalized Landau-to-ordinate differences is $O((H/L)^4L^2)$.
   The normalized Landau contour error is $O(L^{-2})$ per prime.
   Its squared sum is $O(Y/L^4)$, absorbed at these heights.
3. Since $\log(Y/p)\le Y/p$ and $\log p\ge1/2$,
   $p/\log p\le3Y/H$. Thus $Q=\sum w_p|u_p|^2\ll YH^3/L^2$.
   Put $r=H^{3/2}/L\le1$. Young's inequality on the signed identity gives
   $|\Delta|\le r\sum f(p)\log p+(1+1/r)Q\ll Yr$.

The thresholds are qualitative. In particular, $L/(YH^{3/2})\to\infty$
suffices for vanishing error. At $L\gg Y^3H^{3/2}$ the error is
$O(Y^{-2})$. A diverging extra factor gives little-oh and hence any
prescribed positive constant, including $12\pi^2/\log 2$.
At $L\ge Y^a$ the error is uniformly $o(Y^{-s})$ whenever
$a>\max(1/2,1+s)$.

The remaining logarithm cannot be removed just by optimizing the PNT
calculation against the square-mass bound. As an abstract test on
$Y/2<p\le Y$, take $f=1$ and all $u_p$ negative real of modulus
$H^2/(L\sqrt n)$ for the $n$ primes in the interval, zero elsewhere.
The square mass is $H^4/L^2$ and the linear term has size
$\asymp YH^{3/2}/L$ by the PNT. This example concerns the information
in the norm bound alone. It makes no assertion about attainable zeta errors.

## What the Lean criteria prove

In [HaarFMZSamplingCriteria.lean](HaarFMZSamplingCriteria.lean) the definition
`sampleScale a Y` means $Y^{a/10}$. Substitution into the original height
function gives exactly $\exp(Y^a)$. Only the sampling argument changes,
so the bell, cutoff, variance and one-sided normalization are identical
to those in [the independent route](HaarFMZIndependent.md).

* The unconditional bound for $a>1$ implies an eventual error at most
  one for every normalized Gaussian reading with $e^{2mk^4}\le Y$.
* For **every fixed $a>0$**, both the sparse test and the total positive
  deficit give equivalences. Put $W_A=\lfloor k/\log(2k)^A\rfloor$.
  Eventually $W_{A+1}\le W_A$ and $10W_{A+1}\le a W_A$.
  Thus $Y\ge e^{2dW_Ak^4}$ implies $Y^{a/10}\ge e^{2dW_{A+1}k^4}$.
  A successful test already supplies the original successful test with
  exponent $A+1$, at exactly the same height and stride. In the total
  deficit take $A=0,d=1,Y=e^{2k^5}$. Nonnegativity prevents the rest
  of the readings from hiding a shortfall.
* For the reverse direction **assume RH**. All displacements vanish.
  Choose an integer $q>6/a$. The normalized Landau error is $O(L^{-q})$
  uniformly on the support since $H\le L/8$ eventually. This recovers
  $|u_p|\le Y^{-5}$ on the entire block, including its far end. The
  original finite transfer and the RH Gaussian block theorem then give
  total positive deficit at most $2k$ eventually.
* The same prefix argument preserves the exponential allowance. For
  $0<b<1/2$ put $\eta=2b/(3/2-b)$. Keep the stride
  $\lfloor(2k)^\eta\rfloor$ but divide the width $(2k)^{1-\eta}/2$
  by $\log(2k)$ before rounding down. The strip theorem allows this
  logarithmic loss at the same exponent. The lower bound on the stride
  is unchanged, so the allowance remains
  $\exp((b/2)(2k)^\eta k^4)$.
* For the dyadic test use $Y=X=4M$ and the exact integer window counts.
  The absolute transfer is $o(\sqrt M)$ for $a>1/2$. For any $c>0$ the
  following two prime-side hypotheses suffice to transport the sign test.
  Under RH suppose $B(M)\le M\log 2-c\sqrt M$ eventually. Conversely
  suppose $B(M)\le M\log 2+c\sqrt M$ eventually implies RH. Then the
  sampled energy is eventually at most $M\log 2$ if and only if RH.
  The transport is formal. The two hypotheses are paper arguments in
  sections 4–6 of the independent route, with $c=0.05$ for instance.

No implication here establishes cofinal small Gaussian deficit, or an
eventual upper bound for the dyadic sign, without a further arithmetic input.

## Further bounds on paper only

### A wider band by estimating the Gram operator

The same energy estimate extends to $L\ge100H^2$ for large $Y$.
Here is a direct proof of this extension, separate from the checked
absolute-row argument. We use the unconditional exponential mass above
and the rational contour estimate
`exists_uniform_rational_landau_rpow_bound` in
[ActualUniformRationalLandau](ActualUniformRationalLandau.lean).

Let $G$ be the Gram matrix on the central zeros
$\delta_\rho\le d=1/(10H)$ with entries
$T^{-1}\sum_{\rm central}e^{i\gamma(\log p-\log q)}$.
Let $F$ be the matrix with all zeros and the extra factor
$\cosh((\log p-\log q)\delta_\rho)$ in each summand. Reflection makes
$F$ the normalized Landau matrix. Its diagonal is $O(L)$ and each
off-diagonal entry is
$O((Y^{5/2}+Y^{3/2}L^2+YL)e^{-L})$ by the vanishing rational main
term and conjugation. Hence $\|F\|_{\rm op}\ll L$ by absolute rows.
Removing the noncentral summands costs at most
$O(Y^{3/2}L e^{-Ld/2})=o(L)$ in operator norm, since the exponential
mass bounds their number divided by $T$ by $O(L e^{-Ld/2})$ and the
cosh factor is at most $\sqrt Y$.

Put $D=\mathrm{diag}(\log p)$ and define $G_{2j}$ by inserting
$\delta_\rho^{2j}$ into $G$. Then $0\preceq G_{2j}\preceq d^{2j}G$.
The central part of $F$ equals

$$
G+\sum_{j\ge1}\sum_{r=0}^{2j}
\frac{(-1)^rD^{2j-r}G_{2j}D^r}{(2j-r)!\,r!}.
$$

The double sum has norm at most
$(\cosh(2Hd)-1)\|G\|_{\rm op}<\tfrac12\|G\|_{\rm op}$.
Absorption gives $\|G\|_{\rm op}\ll L$. Restoring the removed terms
to the unmarked Gram costs $O(YL e^{-Ld/2})$. Thus its full norm is
also $O(L)$.

For clarity, the operator bound implies the required reflected estimate
by a convergent series. For the full phase matrix
$V_{p\rho}=e^{i\gamma\log p}/\sqrt T$ we have $\|V\|\ll\sqrt L$.
The $2j$-th term, $j\ge1$, of the reflected difference vector is
$D^{2j}V(\delta_\rho^{2j}/\sqrt T)_\rho/(2j)!$.
The exponential mass gives
$T^{-1}\sum\delta_\rho^{4j}\ll L(4j)!(2/L)^{4j}$.
Using $\sqrt{(4j)!}/(2j)!\le4^j$ bounds the term's norm by
$O(L(4H/L)^{2j})$. Summation gives $O(H^2/L)$. The contour error
over at most $Y$ primes is negligible even in this norm, by the same
exponential contour bound. This proves the square-mass estimate.
Young's inequality applies as before since $H^{3/2}/L\le1$.

### A shell estimate for polynomial observation heights

For $L\ge100H$ one can retain both terms of the energy estimate,

$
|\Delta|\ll Y\left(H^{3/2}/L+H^3/L^2\right).
$

Divide the support into $j-1<\log p\le j$, $1\le j\le\lceil H\rceil$.
On each shell the same Landau row estimate applies. For the Gram comparison
center $D$ at $(j-1/2)I$, which preserves all differences and leaves
operator norm at most $1/2$. Use every zero, with $d=1/2$.
The factor for absorption is $\cosh(1/2)-1<1/2$.
For the single-mode Taylor expansion use the original uncentered $D$ with
norm at most $j$. The series still converges geometrically, giving
$\sum_{\rm shell}|u_p|^2\ll j^4/L^2$. The squared contour error is absorbed
uniformly even at $j=1$ since $Y\le e^{L/100}$.
Chebyshev gives $\sum_{\rm shell} f(p)\log p\ll e^j$ and
$\max_{\rm shell} w_p\ll e^j/j$, using $\log p\ge\log 2$ for $j=1$.
Thus the quadratic cost is $O(e^j j^3/L^2)$ and Cauchy–Schwarz bounds
the signed term by $O(e^j j^{3/2}/L)$. Summing the geometric majorant
proves the claim. In particular $L/H^{3/2}\to\infty$ gives $o(Y)$ error
even with weights chosen after sampling.

### Gaussian localization and the dyadic boundary

Let $n=mk^4$, $v=mk^2$, $X=e^{2n}$ and
$f(p)=e^{-(\log p-n)^2/v}$. At a common $L=Y^a$, $Y\ge X$, $a>0$,
apply the preceding square-mass bound using $\log X=2n$ in place of $H$.
Completing squares gives
$p f(p)\le e^{n+v/4}$ and
$p f(p)^2\le p^{-1}e^{2n+v/2}$.
Cauchy–Schwarz on the signed term and $\sum_{p\le X}1/p\le1+2n$
therefore bound the absolute normalized reading error by

$$
\ll v^{-1/2}e^{n/2+3v/16}
 \left(\sqrt{1+2n}\,\frac{n^2}{L}+\frac{n^4}{L^2}\right).
$$

As $v/n=1/k^2$ and $L\ge e^{2an}$, this tends to zero uniformly for
$m\ge1$ for every fixed $a>1/4$. This stronger full-support estimate
is unnecessary for the formal prefix argument.

For $a=1/2$, the wider band yields dyadic transfer
$O(\sqrt M(\log M)^{3/2})$. It does not give $o(\sqrt M)$.
For the sign-to-RH direction the Mellin argument in section 5 of the
independent route tolerates this loss. An eventual sampled upper sign
gives $I(x)\le C_\varepsilon x^{1/2+\varepsilon}$ for $x\ge1$ and
every $0<\varepsilon<1/2$, by the same prime-power and interpolation estimates.
Use $C_\varepsilon x^{1/2+\varepsilon}-I(x)\ge0$ in that argument.
Its added pole is on the boundary, so it excludes all zeros strictly
to the right of $1/2+\varepsilon$. Send $\varepsilon$ down to zero.
Conversely under RH the contour bound gives $o(1)$ absolute transfer
at this height, preserving the negative square-root margin. The dyadic
equivalence at this endpoint is a paper consequence only. In fact the
argument works whenever $\liminf\log L/\log Y\ge1/2$, since the
one-sided bound with every positive $\varepsilon$ still follows.

### A variable height for the total deficit

Even the fixed power in the total criterion can be relaxed on paper.
Suppose $\log\log T_k/k^{5-\varepsilon}\to\infty$ for every fixed
$\varepsilon>0$. For any $0<b<1/2$ put
$p=3(1/2-b)/(3/2-b)<1$. With stride one the strip test needs only
$\lfloor(2k)^p/2\rfloor$ orders. On this prefix $20mk^4=O(k^{4+p})$
is eventually below $\log\log T_k$. The old unconditional unit comparison
therefore applies at scale $(\log T_k)^{1/10}$. A cofinal total deficit
at most $k^2$ gives prime readings at most $k^2+1\le e^{bmk^4}$ there.
The strip test bounds the maximal displacement by every such $b$.
Under RH the exponential contour bound above at $X=e^{2k^5}$ is
$o(X^{-5})$ after normalization, since $\log T_k/\log X\to\infty$.
The same whole-block converse follows. For example one may take
$\log\log T_k=k^5\exp(-\sqrt{\log k})$.
