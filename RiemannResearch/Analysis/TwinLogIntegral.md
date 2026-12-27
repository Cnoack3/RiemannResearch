# The three-halves integral and actual zeta ordinates

The question is whether the signed integral below has upper limit greater
than $1/2$ under RH and Dirichlet GRH. This document gives an exact
reduction. The cofinal lower bound remains open.

## The ordered pair filter

For real $X\ge16$ let $S_X$ be the primes in $(X,3X/2+2]$, set
$k=\lceil 3\log_2 X\rceil$ and use $\operatorname{sinc} v=\sin(v)/v$,
with value one at zero. Write
$$
P_X(v)=\sum_{p\in S_X}e^{-iv\log p},\qquad
W_k(u)=\frac54\operatorname{sinc}(5u/8)\operatorname{sinc}(u/(8k))^k.
$$
The Lean definition uses the sum of the two squares of the cosine and
sine sums for $|P_X|^2$. In particular
$$
J_X=\frac1{2\pi}\int_{-16k}^{16k}W_k(u)\cos(3u/2)|P_X(Xu)|^2\,du.
$$
Expanding the full square, with both orientations, is essential. Summing
the sines of all signed phase differences gives zero. The translated
cosine contribution at $(p,q)$ is thus evaluated at
$X(\log q-\log p)-3/2$.

Let $a=1/(8k)$. Average the indicator of $[-5/8,5/8]$ successively
$k$ times over translates by $[-a,a]$. This function has angular
Fourier transform $W_k$. It equals one on $(-1/2,1/2)$ and zero
outside $[-3/4,3/4]$. These are open regions of constancy, which
justify pointwise Fourier inversion. Mathlib uses cycles per unit,
so the proof changes variables by $2\pi$.

For $q>p$, the elementary logarithmic inequalities give
$$
X(q-p)/q\le X(\log q-\log p)\le X(q-p)/p.
$$
The gap two lies strictly between 1 and 2 after scaling. Any larger
positive gap is at least four and lies above $9/4$ since $q\le7X/4$.
Zero and negative gaps are outside the support as well. The untruncated
integral counts exactly those twin starts in $(X,3X/2]$.

The exterior tail satisfies
$$
\int_{|u|>16k}|W_k(u)|\,du\le
4(8k)^k\int_{16k}^\infty u^{-k-1}\,du
=\frac4{k2^k}.
$$
Since $|S_X|\le X$, the signed error has absolute value at most
$2X^2/(\pi k2^k)\le 1/X$. The full proof uses no density premise.

## Two recoveries

At fixed $X$ the repository's fixed rational frequency formula recovers
$\Lambda(n)/\log n$ from the actual positive ordinates, including
multiplicities. The coefficient is one at primes and at most one half
at every other label. A threshold of $3/4$ therefore recovers all of
$S_X$ simultaneously at every sufficiently large height depending on $X$.

There is a second route without this inner limit. Put $N=\lfloor X\rfloor$.
The compact Weil formula in [LocalizedTwins](LocalizedTwins.lean) gives
a uniform error at most $1/(8N)$ on $N<n\le2N+2$ for all sufficiently
large $N$. The kernel uses any smooth complex profile supported on
$[-1,1]$ with value one at zero. Under RH the finite sum can be written
with $s=1/2+i\gamma$ at every occurrence, $N^2<\gamma\le2N^2$.
Filtering the integer labels by the same threshold now gives exactly the
same $J_X$ for every sufficiently large real $X$.

The upper limit is taken in the extended reals to allow unbounded counts.
An occupied window contributes at least $1-1/X$ and an empty one has
absolute integral at most $1/X$. Every sufficiently large start $p$ is
in the window for $X=p-1$. Thus the upper limit exceeds $1/2$ exactly
when twin starts are unbounded. The smaller test $J_X>1/X$ is also exact, and even positivity of the
upper limit is equivalent. Neither the individual frequency
limits nor RH in the moving-window formula provides this last inequality.

## What analytic rigidity supplies

For a prime start $p$ the difference of the Mellin frequencies is
$d_p=\log(1+2/p)$. These positive numbers tend to zero. For infinitely
many starts, a real analytic transform on the real line vanishing at
all $d_p$ must vanish identically by the identity theorem. Conversely,
if there is a last start at most $M$, the polynomial
$\prod_{0\le j\le M}(x-d_j)$ vanishes at every such frequency and
is nonzero at $-1$. The Lean definition uses $d_0=0$.

Even a positive combination over each nonempty block suffices. If
$F$ is nonzero then locally $F(z)=z^n g(z)$ with $g(0)\ne0$.
For sufficiently small positive $z$, $g(0)F(z)>0$, excluding the
vanishing of any nonempty positive sum on that tail. This is the
content of `block_unique`. An accumulation of occupied blocks is a
hypothesis in this argument.

## Additional analytic calculation on paper only

This section isolates a signed sum over distinct zero occurrences.
It is separate from the Lean equivalences above. It uses the classical
[von Mangoldt explicit formula](https://www.math.kth.se/math/GRU/2008.2009/SF2724/primenumbers.pdf)
in its distributional form on $x>1$, the unit interval zero count
$O(\log(2+|t|))$ and the RH estimate
$\sum_{n\le x}\Lambda(n)=x+O(\sqrt{x}\log^2 x)$.

Let $L=\log X$ and let $\psi$ be the convolution from the first
section translated to center $3/2$. Choose $w$ smooth, between zero
and one, equal to one on $[\lfloor X\rfloor+1,\lfloor3X/2+2\rfloor]$,
tapering monotonically to zero within the two adjacent unit gaps.
Use the measures
$$
dP=w(x)\frac{dx}{\log x},\quad
dS=\sum_{n\ge2}\frac{w(n)\Lambda(n)}{\log n}\delta_n,\quad
dH=\frac{dP}{x(x^2-1)}.
$$
For finite signed measures on this interval define
$B(U,V)=\iint\psi(X\log(x/y))dU(x)dV(y)$.
Write $a(t)=w(e^t)e^{t/2}/t$ on its support and zero elsewhere.
For each occurrence of a nontrivial zero under RH set
$$
Z_j(u)=\int a(t)e^{i(\gamma_j+Xu)t}\,dt.
$$
Both signs are included and labels are repeated by multiplicity.
Applying the explicit formula to $w(x)x^{iXu}/\log x$ yields
$\sum_j Z_j(u)=\int x^{iXu}d(P-S-H)$.
At fixed $X$, repeated integration by parts and the zero count give
$\sum_j|Z_j(u)|\ll_X\log(2+|u|)$. Thus all the following integrals
against $\widehat\psi$ are absolutely convergent even after expanding
the square. Set
$$
Q_{\rm off}=\frac1{2\pi}\int\widehat\psi(u)
   \sum_{j\ne l} Z_j(u)\overline{Z_l(u)}\,du,\qquad
Q_{\rm diag}=\frac1{2\pi}\int\widehat\psi(u)\sum_j |Z_j(u)|^2\,du .
$$
Conjugating the summands and changing signs in $u$ and $\gamma$ shows
that these quantities are real. Fourier inversion gives the exact equality
$$
Q_{\rm off}+Q_{\rm diag}=B(P-S-H,P-S-H).
$$

Only $O(1)$ integer neighbors per label lie in the support of the
kernel. There are $O(\sqrt X)$ proper powers in this interval, giving
$B(S,S)=J_X+O(\sqrt X)$ by the truncation bound. All terms involving
$H$ are $O(1)$ by total mass. The two smoothed tests in the mixed terms
have the form
$$
y\mapsto X^{-1}\int\psi(z)
\left[\frac{xw(x)}{\log x}\right]_{x=y\exp(\pm z/X)}dz .
$$
Each has supremum and total variation $O(1/L)$ since the variation
of $xw(x)/\log x$ is $O(X/L)$. RH and partial summation give
$\sup_y|(S-P)((0,y])|\ll\sqrt X L$ after applying the monotone
tapers. Hence both mixed terms are $B(P,P)+O(\sqrt X)$.
In computing $B(P,P)$ the shifted endpoint strips have bounded width
and the relative change in the logarithms is $O(1/L)$. Since
$\int\psi=5/4$ and $\int_X^{3X/2}y\,dy=5X^2/8$, we obtain
$$
Q_{\rm off}+Q_{\rm diag}
= J_X-\frac{25}{32}\frac{X}{L^2}+O(X/L^3+\sqrt X).
$$

For the diagonal put $C(h)=\int a(t+h)a(t)\,dt$. Direct Fourier
inversion yields $\sum_j\int C(h)\psi(Xh)e^{i\gamma_jh}\,dh$.
Apply the explicit formula a second time with
$f(e^h)=e^{-h/2}C(h)\psi(Xh)$. This function is at least twice
continuously differentiable for the stated $k$ and has support in
$0<h<\log2$, so there are no prime terms. This gives exactly
$$
Q_{\rm diag}=\int C(h)\psi(Xh)
  \left(e^{h/2}-\frac{e^{-h/2}}{e^{2h}-1}\right)dh.
$$
The bracket is $-1/(2h)+O(1)$ there. On the support,
$C(h)=X/(2L^2)+O(X/L^3)$ by substituting $x=e^t$ and discarding
endpoint strips of bounded width. Finally the $k$ centered uniform
averages have combined variance $1/(192k)$, so $\psi$ converges in
$L^1$ to the indicator of $[7/8,17/8]$ by continuity of translations.
The support stays away from zero. Consequently
$$
J_X=\left(\frac{25}{32}-\frac14\log\frac{17}{7}+o(1)\right)
       \frac{X}{L^2}+Q_{\rm off}.
$$
The sign of the diagonal is allowed by the signed Fourier weight.
Writing $c_0=25/32-\log(17/7)/4$, this yields
$\liminf (L^2/X)Q_{\rm off}\ge-c_0$ from the count bound.
A strict improvement of the limsup above $-c_0$ would be sufficient
and would actually give a positive-order lower bound on a subsequence.
It is not necessary for sparse infinitude. The expansion's error can
exceed one pair, so it cannot certify the half-unit test by itself.
