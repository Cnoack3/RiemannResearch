# A signed estimate for small additive gaps in the gcd-six sum

Use the notation of [the gcd-six criterion](MOBIUS_GCD_SIX.md), with $L=k^2$ and
$\Phi(u)=u^{-1/2}\exp(-8(\log u-L)^2/L)$.
Here is an estimate **independent of the residue calculation**. Let $Q(Y)$
keep exactly the pairs in $Q$ with $|n-m|\le Y$. Assume RH. Uniformly for
$Y\to\infty$, $Y\le L^2$, put $\lambda(Y)=\log\log Y/\log Y$. Then
$$
 |Q(Y)|\ll_H Y\lambda(Y)^2 . \tag{A}
$$
In particular take $Y=\lfloor L(\log L)^2/(\log\log L)^3\rfloor$ to get
$Q(Y)/k^2=O_H(1/\log\log L)=o_H(1)$. This goes beyond the absolute-value
estimate for $Y=o(L)$, and uses the original sharp boundary and both orders.
It leaves the long gaps $|n-m|>Y$ open.

## Exact inversion and localization

For large $k$ every support index exceeds 6, so $\gcd(n,m)=6$ rules out equality.
For unequal indices, $q=6j\mid n,m$ implies $q\le |n-m|$. Thus exactly
$$
 Q(Y)=\frac1k\sum_{6j\le Y}\mu(j)
 \sum_{\substack{n,m\in I_k,\ 6j\mid n,m\\0<|n-m|\le Y}}
 \mu(n)\mu(m)\Phi(n)\Phi(m)K_H(\log(n/m)).
$$
Nonsquarefree $q$ contribute zero. Otherwise put $n=qa,\ m=qb$,
$f_q(a)=\mu(a)\mathbf1_{(a,q)=1}$, $h=\lfloor Y/q\rfloor$.
Partition the original support into $(N,2N]\cap I_k$ for dyadic $N$.
Let $X=N/q$, $W_N=\sup_{u\in[N,2N]}\Phi(u)$ and
$u_a=f_q(a)\Phi(qa)$ when $qa$ is in that piece and zero elsewhere on $\mathbb Z$.

For each piece the replacement of $K_H$ by $H$ costs
$O_H((Y/N)X h W_N^2)$, since $|\log(n/m)|\ll Y/N$ and
$|\cos(tv)-1|\le t|v|$. Pairs crossing a dyadic boundary cost
$O_H((h+1)^2 W_N^2)$ by counting. Neighboring weights are comparable because
$|u\Phi'(u)|\ll\Phi(u)$ in the enlarged logarithmic window.
There are $O(L)$ pieces, $N\gg e^{L/2}$, $q,Y\le L^2$ and $W_N^2\le1/N$,
so both errors are exponentially small after summation. We are left with
$$
 Q(Y)=\frac Hk\sum_{\substack{q=6j\le Y\\q\ {\rm squarefree}}}\mu(j)\sum_N
 \left(\sum_{|a-b|\le h}u_au_b-\sum_a u_a^2\right)+O_H(e^{-cL}). \tag{B}
$$
The Gaussian gives $\sum_N N W_N^2\ll k$ by comparison with a Gaussian sum on the
mesh $\log 2$. Thus the diagonal subtraction costs $O_H(\log(2Y))$ and
$q>\sqrt Y$ costs $O_H(Y\sum_{q>\sqrt Y}q^{-2})=O_H(\sqrt Y)$.

## Squared saving for the sharp interval

For $q\le\sqrt Y$ put $l=\lfloor\sqrt h\rfloor$ and
$v_a=l^{-1}\sum_{i=1}^l u_{a+i}$. For any finitely supported real sequence,
$$
 \left|\sum_{|a-b|\le h}u_a u_b\right|
 \le (2h+1)\sum_a v_a^2+2l\sum_a u_a^2. \tag{C}
$$
In fact, expand the analogous form for $v$ and translate each pair by $i,j$.
The interval of allowed differences moves by $i-j$. Its symmetric difference
with the original has cardinality at most $2|i-j|$. Each shift correlation
has absolute value at most $\sum_a u_a^2$ by Cauchy–Schwarz.
The same argument bounds the form for $v$ by $(2h+1)\sum_a v_a^2$.
This is why an estimate for **mean square** short averages enters (A).

Apply [Matomäki and Radziwiłł, Theorem 1](https://arxiv.org/pdf/1501.04585)
to the real multiplicative function $f_q$ bounded by 1.
The theorem is uniform in the function. Its long mean on $[X,2X]$ is
$O(X^{-1/4})$ here for large $k$. Indeed, convolve $\mu$ with the
indicator of integers supported on primes dividing $q$, and use the RH
Mertens bound $\sum_{a\le x}\mu(a)\ll x^{5/8}$.
The additional factor $\prod_{p\mid q}(1-p^{-5/8})^{-1}\ll q^2$
is absorbed since $q\le L^2$ and $X\gg e^{L/2}/L^2$.
An integer rounding of $X$ costs at most a bounded number of endpoints.

Use $\delta=150\log\log l/\log l$ for sufficiently large $l$.
Their exceptional fraction is
$$
 \ll \frac{(\log l)^{1/3}}{\delta^2 l^{\delta/25}}+
 \frac1{\delta^2(\log X)^{1/50}}\ll\lambda(Y)^2 .
$$
Indeed $\log l\asymp\log Y$, $l^{\delta/25}=(\log l)^6$, and
$\log X\gg L$ while $Y\le L^2$. On the complement, the short mean is
$O(\lambda(Y))$, including the $O(1/l)$ endpoint adjustment.
In each short average wholly inside the piece, freezing the weight at its first
index costs $O(lW_N/X)$ by the derivative bound. At most $2l+2$ averages
straddle the endpoints, including a support cutoff. Hence
$$
 \sum_a v_a^2\ll W_N^2(X\lambda(Y)^2+l+l^2/X)
 \ll X W_N^2\lambda(Y)^2.
$$
In (C), $l\ll h\lambda(Y)^2$, so the contribution is
$O(h X W_N^2\lambda(Y)^2)$. Inserting into (B), summing the Gaussian
and using $\sum_{q\ge1}q^{-2}<\infty$ proves (A).

The estimate controls the total signed strip. Taking absolute values of the individual
shifts would lose this saving. Gaps comparable with the full Gaussian support remain outside its scope.

## A second localization, in the logarithmic ratio

For fixed regular $H$ the remaining test can also use a smooth cutoff in $\log(n/m)$.
Set $J=\lceil(\log L)^2\rceil$ for large $L$, and
$$
 g_J(v)=Z_J^{-1}\left(\frac{\sin v}{v}\right)^{2J},\qquad
 Z_J=\int_{\mathbb R}\left(\frac{\sin v}{v}\right)^{2J}dv,\qquad
 W_J(z)=\int_{\mathbb R}g_J(v)\cos(vz)\,dv .
$$
The sinc is continuously extended at zero. Thus $W_J(0)=1$ and $W_J$ vanishes for
$|z|\ge 2J$, by Fourier inversion of the $2J$-fold convolution of the uniform
density on $[-1,1]$. Let $\widetilde Q$ be $Q$ with the extra factor $W_J(\log(n/m))$.
Under RH, for every $A>0$,
$$
 \widetilde Q-Q=O_{H,A}(k^{-A}). \tag{D}
$$

Here are details to control frequencies outside any compact set. Define
$$
 P_k(t)=\sum_{(n,m)=6}a_na_m e^{it\log(m/n)}.
$$
It is even, real, and $Q=(k/2)\int_{-H}^H P_k(t)\,dt$.
The fixed-rectangle double contour in the gcd-six note, before integrating in $t$,
gives $|P_k(t)|\ll_H e^{-c_H L}$ on a fixed $\delta$-neighborhood of both endpoints:
neither neighborhood contains a zero ordinate, so every crossed pole carries an
exponentially small Gaussian. This uses no bound on the order of a zero outside the fixed rectangle.

Globally one has $|P_k(t)|\ll(2+|t|)^{C\log L}$.
For clarity, by [the Hadamard logarithmic derivative](https://people.math.harvard.edu/~elkies/M259.02/zeta2.pdf)
of the completed entire function $\xi$ and RH,
$$
 0\le \Re \frac{\xi'}{\xi}(1/2+x+it)
 =\sum_\gamma \frac{m_\gamma x}{x^2+(t-\gamma)^2}
 \le\frac{3}{2x}\Re\frac{\xi'}{\xi}(2+it)
 \ll \frac{\log(2+|t|)}{x}
$$
for $1/L\le x\le3/2$, with both signs included. The comparison is termwise.
The last estimate uses the absolutely convergent logarithmic derivative at 2 and
[Stirling's formula](https://dlmf.nist.gov/5.11). Integrating in $x$ and undoing the
rational and gamma factors gives $|1/\zeta(1/2+x+it)|\ll(2+|t|)^{C\log L}$,
including the removable value of the reciprocal at 1.

In the double integral for $P_k$, move both lines to real part $1/2+1/L$.
Here $|1/\zeta(s+w)|\le\zeta(1+2/L)\ll L$.
The remaining Euler factors after removing $1/(\zeta(s)\zeta(w)\zeta(s+w))$
are uniformly bounded there by the absolutely convergent degree-three product.
Indeed their local factors for $p\ge5$ are
$(1-X-Y)/((1-X)(1-Y)(1-XY))$ with $X=p^{-s},Y=p^{-w}$,
and $p=2,3$ have just the reciprocal denominator. The common power $6^{-s-w}$
is harmless. Absolute Gaussian decay allows the shift since the reciprocal bound holds
on the whole intervening strip. Each Gaussian integral of the extra factor
$(1+|v|)^{C\log L}$ is bounded using
$-Lv^2/32+C|v|\log L\le -Lv^2/64+O((\log L)^2/L)$.
This proves the asserted global bound. The weight truncation error is uniform in $t$.

By Fubini, $\widetilde Q$ averages the integral over $[-H+v,H+v]$ with density $g_J(v)$.
For $|v|\le\delta$ only the two endpoint neighborhoods contribute to the difference.
For $\delta\le|v|\le 2$ the absolute sinc has maximum strictly below 1,
and for $|v|>2$ use $|v|^{-2J}$ for its power.
Since $Z_J\gg J^{-1/2}$ by integration over $|v|\le J^{-1/2}$, both tail estimates
beat every power of $k$ even after the global bound above. This proves (D).

Finally $|1-W_J(z)|\ll\sqrt J |z|$ for $J\ge2$, by the first absolute moment.
On the small strip of (A), $|\log(n/m)|\le Y e^{-L/2}$. Its unsigned mass with
the bounded kernel is $O_H(Y+1)$ by $2|a_na_m|\le a_n^2+a_m^2$ and the bounded
diagonal. Thus the extra factor changes the strip by an exponentially small amount.
Combining (A) and (D), the open lower-limit test is unchanged if we retain only
$$
 |n-m|>\left\lfloor L(\log L)^2/(\log\log L)^3\right\rfloor,\qquad
 |\log(n/m)|<2\lceil(\log L)^2\rceil
$$
with the factor $W_J$ on the retained terms. No sharp cutoff in the logarithmic
ratio is asserted.

## Verification scope

The [Lean module](Analysis/HankelMobiusGCD.lean) proves the elementary
$O_H(Y+1)$ bound and the resulting deletion for $Y=o(k^2)$. Estimates (A) and
(D) are paper arguments. Neither establishes cancellation on the remaining pairs.
