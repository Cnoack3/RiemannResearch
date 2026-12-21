# Two Mellin windows for twins and simplicity

This note follows the [gcd-six energy](MOBIUS_GCD_SIX.md) and the user's
21 December 2026 question about applying it to primes separated by two.
The finite filter and the block argument are in
[MellinWindows.lean](Analysis/MellinWindows.lean).
The Fourier and contour arguments below are on paper. Neither of the two
one-sided arithmetic estimates is proved.

## 1. Why a different prime window is necessary

The condition $\gcd(n,m)=6$ excludes $m=n+2$. For twins $p,p+2$ with $p\ge5$
one can use $n=6p,m=6(p+2)$, but now the gap is 12. For fixed $H\ge0$
the sum over any subset of these lifted pairs in both orders has absolute
value at most $2Hk\sum_n a_n^2$ for the original weights $a_n$.
Indeed the kernel has modulus at most $H$, each row has at most two
neighbors and $2|a_na_m|\le a_n^2+a_m^2$. This is bounded by the sharp
diagonal limit. Even deleting every lifted twin changes $Q_{6,H}/k^2$
by $o(1)$. A proof using only that scale cannot distinguish these deletions.

## 2. A fourth-power filter for one prime gap

Let $X>2$, $0\le\eta\le1/4$, and let $P$ be any set of primes in
$[X,X(1+\eta)]$. Write $M=\sum_{p\in P}\log p$ and set

$$
R(u)=\operatorname{sinc}^4\!\left(\frac{\pi}{2}(u-2)\right),\qquad
E=\sum_{p,q\in P}\log p\log q\,R(X\log(q/p)),
\quad \operatorname{sinc}(v)=\frac{\sin v}{v},\quad \operatorname{sinc}(0)=1.
$$

Only the order $q=p+2$ is selected. With $T$ the part of $E$ at that
shift, the exact decomposition is $E=T+L$ where $L$ is the complementary
sum, including the zero diagonal. Unconditionally,

$$
0\le L\le B:=M^2(4\eta)^4. \tag{1}
$$

Indeed, putting $d=q-p$ and $u=X\log(q/p)$ gives $|u-d|\le\eta|d|$
by integrating $X/t$ between the primes. For $d\ne2$, $m=(d-2)/2$
is a nonzero integer and $|d|\le4|m|$. For $t=\pi(u-2)/2$ we have
$|t-m\pi|\le2\eta|m\pi|$, hence $|t|\ge |m\pi|/2$. Now
$|\sin t|\le |t-m\pi|$. Raising to the fourth power and summing proves (1).
For $d=2$ we have $|u-2|\le2\eta$, so $R(u)>1/2$ for all sufficiently
small $\eta$. Consequently when also $\log X\ge2$ and $B\le1$,

$$
E>B\quad\Longleftrightarrow\quad \exists\,p,p+2\in P.
\tag{2}
$$

Take **all** primes in $[X,X+Y]$, $Y=X^{3/5}$, $\eta=Y/X$.
The trivial count gives $M\le(Y+1)\log(X+Y)$, hence
$B=O(X^{-2/5}\log^2 X)=o(1)$. In fact

$$
E=\sum_{p,p+2\in P}\log p\log(p+2)+O(X^{-1/5}\log^2 X).
$$

The extra error follows from $1-R(2+v)=O(v^2)$ and the trivial
$O(Y+1)$ bound on the number of twins. Thus $E>1$ for unbounded $X$
is also equivalent to infinitely many twins, with no density assumption.
For the reverse direction one may set $X=p$. These conclusions through
(2) use no RH.

### The remaining signed integral under RH

Let $g=\pi^{-1}{\bf1}_{[-\pi/2,\pi/2]}$, $G=g*g*g*g$ on the real
line, $F(t)=\sum_{p\in P}\log p\,p^{it}$ and $D=\sum_{p\in P}\log^2p$.
The Fourier transform of $g$ is $\operatorname{sinc}(\pi u/2)$.
Thus $G$ is supported in $[-2\pi,2\pi]$,
$G(0)=\int(g*g)^2=2/(3\pi)$ and the following equality is exact.

$$
\frac{E}{Y}=\frac1{XY}\int_{|t|\le2\pi X}
G(t/X)\cos(2t/X)\big(|F(t)|^2-D\big)\,dt. \tag{3}
$$

The subtraction integrates to zero since $R(0)=0$. In particular a
lower bound obtained from the unsigned diagonal alone cannot suffice.

Split (3) at $U=(X/Y)\log^4 X$, and call the two contributions
$J_{\rm low}$ and $J_{\rm high}$. Under RH,
$\vartheta(x)=x+O(\sqrt{x}\log^2x)$ from the classical bound for $\psi$
and removal of higher prime powers. Integration by parts, with either
endpoint convention, gives uniformly on $[-U,U]$

$$
F(t)=I(t)+O(\sqrt X\log^6X),\qquad I(t)=\int_X^{X+Y} x^{it}\,dx.
$$

Indeed the cost of differentiating the phase on this interval is at most
$|t|Y/X$. The normalized squared error is $O(U\log^{12} X/Y)=o(1)$.
By Plancherel in $\log x$, $\int_{\mathbb R}|I|^2=2\pi(XY+Y^2/2)$.
The part beyond $U$ is $O(X^2/U)=o(XY)$ by explicit integration.
Cauchy–Schwarz controls the mixed term, and $UD/(XY)=o(1)$.
Continuity at zero now gives

$$
J_{\rm low}=\frac43+o(1),\qquad
\limsup_{X\to\infty} J_{\rm high}>-\frac43
\quad\Longrightarrow\quad \text{infinitely many twins}. \tag{4}
$$

The strict margin in (4) asks for positive normalized mass along a
subsequence. For arbitrarily sparse twins retain the exact threshold
$J_{\rm high}>B/Y-J_{\rm low}$ in (2) and (3). An $o(1)$ low-band
error cannot simply be dropped at that precision.

### Centering the remaining term

In (4) one may replace $|F|^2-D$ in the high band by $|F-I|^2$.
Indeed the normalized diagonal integral on that band is the negative
of its low-band integral, hence $o(1)$. Also

$$
\int_{|t|\le 2\pi X}|F(t)|^2\,dt
\ll X D\log(2Y)\ll XY\log^2 X .
$$

For the first bound expand the square. The diagonal costs $4\pi XD$,
and for $p\ne q$ the integral of the phase is bounded by
$2/|\log(p/q)|\ll X/|p-q|$. Distributing each product of weights
between their squares gives the harmonic sum. For the second bound use
$D\le\log(X+Y) M$ and $M\sim Y$ under RH. The normalized high-band
$I$-energy is $O(1/\log^4 X)$, so the mixed contribution is
$O(1/\log X)$. In particular the centered signed integral

$$
\mathcal R_X=\frac1{XY}\int_{U<|t|\le2\pi X}
G(t/X)\cos(2t/X)|F(t)-I(t)|^2\,dt
$$

satisfies $\liminf\mathcal R_X\ge-4/3$ by (3) and positivity of $E$.
The missing improvement is strictness along an unbounded subsequence.
This replacement is for the constant-scale criterion only.

**Obstruction.** The one-variable prime number theorem input alone does
not give the strict margin. For example put weight 6 at each positive
integer congruent to 1 modulo 6 and zero elsewhere. This measure has
summatory function $x+O(1)$, the same limit in the low band, and no
pairs at distance 2. The same leakage estimate applies to its odd support
and gives $J_{\rm high}\to-4/3$. This example only tests the use of
the summatory estimate. It does not model the full arithmetic of primes.

## 3. An arithmetic test for simplicity without a height parameter

Let $\Lambda_2=\mu*(\log^2)$ with Dirichlet convolution. Equivalently
$\Lambda_2(n)=\Lambda(n)\log n+(\Lambda*\Lambda)(n)$, obtained by
differentiating $\zeta'/\zeta$ for $\Re s>1$. It is supported on prime
powers and products of two distinct prime powers. Set
$a=\log(4/3)$, $b=\log4$, and define

$$
\phi(x)=\tfrac12(e^{2a-|x|}-e^{|x|}){\bf1}_{|x|\le a},
\qquad S_j=\sum_{n\ge1}\frac{\Lambda_2(n)}{\sqrt n}\phi(jb-\log n).
$$

The individual windows $[3\cdot4^j/4,4\cdot4^j/3]$ are disjoint.
Form the signed five-term statistic for $j\ge2$

$$
F_j=\frac{4S_{j-2}-20S_{j-1}+33S_j-20S_{j+1}+4S_{j+2}}{jb}.
\tag{5}
$$

Successive statistics reuse some samples. The operation removes every
sequence $2^j(Aj+B)$ exactly. There is no main-term constant to fit.

### Expansion under RH

For distinct positive ordinates $\gamma$ let $m_\gamma$ be the order
of $\zeta$ at $1/2+i\gamma$, and put

$$
c_\gamma=2m_\gamma(m_\gamma-1)
\frac{1/9+(8/3)(1-\cos(a\gamma))}{1+\gamma^2}
(5-4\cos(b\gamma))^2 .
$$

Under RH, as $j\to\infty$,

$$
F_j=\sum_{\gamma>0} c_\gamma\cos(jb\gamma)+o(1).
\tag{6}
$$

The series converges absolutely and uniformly. In particular every
multiple zero has a strictly positive coefficient, even at resonance.

**Proof.** The bump is the autocorrelation of
$e^x{\bf1}_{[0,a]}(x)$, so its bilateral Laplace transform is

$$
W(w)=\int_{\mathbb R}\phi(x)e^{-wx}\,dx
=\frac{(e^{(1+w)a}-1)(e^{(1-w)a}-1)}{1-w^2}.
$$

Use removable values. With $V(w)=W(w)(5-2(e^{bw}+e^{-bw}))^2$ and
$Y=jb$, Fourier inversion on $\Re w=1$ gives

$$
Y F_j=\frac1{2\pi i}\int_{(1)}
e^{Yw}V(w)\frac{\zeta''}{\zeta}(1/2+w)\,dw .
$$

Indeed $\zeta''/\zeta$ has coefficients $\Lambda_2$, and all interchanges
on that line are absolutely convergent. On bounded vertical strips
$V(w)=O((1+|\Im w|)^{-2})$. Its double zero at $w=1/2$ cancels the
pole of the quotient. Shift to $\Re w=1/Y$ for $Y>4$. RH places all
nontrivial poles to the left of this line. With $Y$ fixed the horizontal
integrals vanish by the local bounds below.

Here are details ensuring that no lower bound for the distance between
distinct ordinates enters the argument. Write $x=1/Y$, $s=1/2+x+it$,
$L=\zeta'/\zeta$ and $A_k=\log(3+|k|)$ for $k\in\mathbb Z$. Uniformly
on $[k,k+1]$ we can use the fixed list of zeros, repeated by multiplicity,
with ordinates in $[k-1,k+2]$. The local logarithmic derivative formula
and local zero count give

$$
L(s)=\sum_\rho\frac1{s-\rho}+O(A_k),\qquad
L'(s)=-\sum_\rho\frac1{(s-\rho)^2}+O(A_k).
$$

Indeed the list has $O(A_k)$ entries. On discs of radius $1/16$ about
these $s$ the difference from the fixed sum is holomorphic. Replacing
the local list of radius $1/8$ by the fixed list on each disc adds
$O(A_k)$, since the added terms have distance at least $1/8$.
The pole at $1$ is a fixed distance away. Cauchy's estimate then gives
the derivative formula for the remainder. At large heights the same
argument on $1/2+x\le\Re s\le3/2$ bounds the quotient pointwise by
$O_Y(A_k^2)$, as used in the shift.

Use $\zeta''/\zeta=L'+L^2$, Cauchy–Schwarz on the finite sum and
$\int_{\mathbb R}(x^2+u^2)^{-1}du=\pi/x$. We obtain

$$
\int_k^{k+1}\left|\frac{\zeta''}{\zeta}(1/2+x+it)\right|\,dt
\ll Y A_k^2.
$$

After division by $Y$, the tail of the integral is thus bounded uniformly
by a constant times the tail of $\sum_{k\in\mathbb Z} A_k^2/(1+k^2)$.
The same summable majorant works for the series in (6), since on each
unit interval $\sum m_\gamma^2\le(\sum m_\gamma)^2$.

Fix any regular height $T>0$. Shift only the part with $|t|\le T$
to $\Re w=-1/4$. The new vertical segment after normalization contributes
$O_T(e^{-Y/4}/Y)$, and the two bounded horizontal segments give $O_T(1/Y)$.
At an ordinate of multiplicity $m$ the double Laurent coefficient of
$\zeta''/\zeta$ is $m(m-1)$ by local factorization. The residue divided
by $Y$ is therefore $m(m-1)e^{iY\gamma}V(i\gamma)+O_T(1/Y)$ for the
fixed list. The other terms, including every simple-pole residue, disappear
in the limit. There is no real nontrivial zero, by the alternating eta
series on $(0,1)$. Pairing conjugates gives the coefficients in (6).
Taking $T$ large and then $j$ large proves (6), hence the precise
finite approximation `DyadicApprox selbergExcess`.

### What a single multiple zero would force

Write $C(s,N)=\sum_{s\le j<s+N}\max(F_j,0)$, and fix any positive
ordinate $\gamma$. For every $\varepsilon>0$ there are $J$ and $D$
such that for all $s\ge J$ and all $N$,

$$
C(s,N)\ \ge\ (c_\gamma/4-\varepsilon)N-D. \tag{7}
$$

To see this, approximate (6) to within $\varepsilon$ by a fixed finite
cutoff containing $\gamma$. Multiply by $1+\cos(jb\gamma)\in[0,2]$.
Every cosine has interval sum bounded below uniformly in $s,N$, by
the finite geometric sum at nonresonant frequencies and by $N$ at
resonance. Product to sum introduces only nonnegative coefficients.
The chosen frequency gives at least $c_\gamma N/2-O(1)$ from its own
zero difference. The error costs at most $2\varepsilon N$. Since the
weighted sum is at most $2C(s,N)$, this gives (7). No independence
or distinctness of the sampled phases is needed.

In particular let $\delta$ be the increasing limit as $J\to\infty$ of
$\inf_{s,N\ge J} C(s,N)/N$ for $J\ge1$. It is finite by (6).
Since the two trigonometric factors in $c_\gamma$ have lower bounds
$1/9$ and $1$ respectively, (7) gives the quantitative bound

$$
m_\gamma(m_\gamma-1)\le18(1+\gamma^2)\delta.
$$

Thus $\delta<1/(9(1+H^2))$ rules out every multiple zero through height
$H$, with no uniform error estimate in $H$ required. The bound uses the
asymptotic block cost and requires more than one finite sample.

Consequently under RH the following are equivalent.

1. All nontrivial zeros are simple.
2. For every $\varepsilon>0$ and integer $J$ there are $s,N\ge J$
   with $C(s,N)\le\varepsilon N$.
3. At arbitrarily large fixed regular $H$ one has
   $\liminf_{k\to\infty}Q_{6,H}(k)/k^2\le0$.

Indeed simplicity gives $F_j=o(1)$ by (6). Conversely a multiple zero
gives $c_\gamma>0$ in (7), contradicting item 2 for sufficiently small
$\varepsilon$ and sufficiently large $J$. The equivalence with item 3
uses the [gcd-six profile](MOBIUS_GCD_SIX.md). The trivial zeros are
simple from the simple sine factor in the zeta functional equation.

**Open estimate.** Prove item 2 directly for the arithmetic sequence (5).
Replacing $C$ by an unweighted signed sum allows cancellation of positive
excursions and would lose this implication. The analytic expansion alone
does not supply the saving.

### Verification and sources

* Lean proves (1), (2) with their finite hypotheses, the pole cancellation
  and the wave multiplier, the translated bound (7) under the stated
  approximation, and the conditional equivalences. The Fourier passage
  (3)–(4), the asymptotic choice of window and the contour proof of (6)
  are paper arguments. The Lean statement relating items 2 and 3 also
  takes the original divisor profile as a hypothesis.
* For the classical analytic inputs see Terence Tao,
  [254A, Notes 2](https://terrytao.wordpress.com/2014/12/09/254a-notes-2-complex-analytic-multiplicative-number-theory/),
  Propositions 16, 19 and 24. The calculation above uses the fixed-list
  form before differentiating, and only the RH consequence for $\psi$
  in the low band.
