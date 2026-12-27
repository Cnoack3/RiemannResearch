# Pareto prime quotients and a growing Fourier moment

The starting point is page 5 of *Pareto Prime Atoms and Fredholm Holes*
(26 December 2026, supplied by the author). The results below identify an
exact remaining inequality for the actual ordinates. The inequality is open
here, including under RH and Dirichlet GRH.

## 1. Which determinant can decay?

Write $g_d(k)=\{k/d\}$ in the real Hilbert space with weights $1/(k(k+1))$
for $k\ge1$. Write $V$ for the closed span of the prime atoms. For $i>1$,
Möbius inversion of the jumps gives continuous coordinates

$$
C_i(f)=-\sum_{d\mid i}\mu(i/d)\Delta f(d),\qquad C_i(g_p)=\mathbf 1_{i=p}.
$$

Take $f(0)=0$ in the jump convention. For finite $S$, let $V_{-S}$ be the
closed span of prime atoms with labels outside $S$. The map
$f\mapsto(C_p(f))_{p\in S\cap\mathbb P}$ on $V$ is onto, by taking finite
prime sums. Subtracting $\sum_{p\in S\cap\mathbb P} C_p(f)g_p$ is continuous
and sends every prime generator into $V_{-S}$. This proves the kernel
identity and hence

$$
\dim(V/V_{-S})=\#(S\cap\mathbb P).
$$

See [the general deletion proof](ParetoTwinQuotient.lean) and
[its specialization to the Pareto atoms](ParetoPrimePair.lean).
There is no density assumption on the prime span.

Let $v_i$ represent $C_i|_V$ by Riesz duality. For $n\ge2$ write
$G_n=\operatorname{Gram}(v_n,v_{n+2})$, $a_n=4\det G_n/(n(n+2))$.
Set $a_0=a_1=0$ and put

$$
D_N=\frac{1}{\det(I+\operatorname{diag}(a_0,\ldots,a_N))}
    =\prod_{n=0}^N(1+a_n)^{-1}.
$$

A composite label gives the zero functional on $V$, by continuity. Thus
$a_n=0$ off twin starts. At a twin start write $x=g_n,y=g_{n+2}$,
$v=v_n,w=v_{n+2}$. The dual pairing matrix is the identity.
Cauchy–Schwarz applied to $x,v$ and to
$y,\|v\|^2w-\langle v,w\rangle v$ gives
$1\le\det G_n\|x\|^2\|y\|^2$. The same proof with $v+w,w$ against
$x,y-x$ preserves the Gram determinant and replaces $\|y\|^2$ by
$\|y-x\|^2$. Combining [these bounds](ParetoDualGram.lean) with
[the atom estimates](ParetoTwinNorm.lean)

$$
\|g_n\|^2<\frac4{3n},\qquad
\|g_n-g_{n+2}\|^2\le\frac{4(\log(n+1)+3)}{n(n+1)}
$$

gives, at every twin start,

$$
a_n>\frac94,\qquad
a_n\ge\frac{3n(n+1)}{4(n+2)(\log(n+1)+3)}.
$$

In particular $D_n\le (4/13)D_{n-1}$ there, with the stronger bound
$3n(n+1)D_n\le4(n+2)(\log(n+1)+3)D_{n-1}$.
Every $D_N$ is positive. It is constant after the last twin start if
there are only finitely many. If there are infinitely many, repeated
contraction and monotonicity give $D_N\to0$. This proves the two
directions in [the determinant module](ParetoTwinDeterminant.lean).
This reciprocal diagonal determinant differs from a sine-kernel void
probability. The latter has no label-deletion identity in this argument.

## 2. A linear test with a uniform separation

For $m>1$ put $q_m=\Lambda(m)/\log m$, and set $q_0=q_1=0$.
At a prime this is one. At a proper prime power $p^r$ it is $1/r\le1/2$.
For $m\ge1$ put $b_m=q_m+q_{m+2}$, and set $b_0=0$. Define

$$
W_{nm}=\frac{1}{64(m-n)^2+(m/n)^2},\quad
P_n=\sum_{m=1}^{2n} b_m W_{nm},\quad
R_n=\sum_{m\ge1} b_m W_{nm}\quad(n\ge2).
$$

The diagonal has weight one. At distance $d=|m-n|\ge1$, a summand is
at most $2/(64d^2)\le(1/d-1/(d+1))/16$. Summing on both sides gives

$$
b_n\le P_n\le R_n\le b_n+1/8.
$$

Consequently both readings are at least $2$ on twin starts and at most
$13/8$ on all other labels. The sum is linear in the $q_m$. The
[Cauchy transform calculation](../Analysis/MellinPrimeResolvent.lean)
also identifies $R_n$ as the limit of

$$
\frac18\operatorname{Im}
\sum_{m=1}^L\frac{b_m/m^2}{1/m-z_n},
\qquad z_n=\frac1n+\frac{i}{8n^2},
\qquad L\to\infty.
$$

This resolution shrinks with the spacing of the reciprocal labels.
The equality for imaginary parts is termwise.

## 3. A criterion involving only the ordinates

For $m>1$ and $T>0$ define

$$
q_m(T)=-\frac{2\pi\sqrt m}{T\log m}
 \sum_{\rho:\,0<\operatorname{Im}\rho\le T}
     \operatorname{mult}(\rho)\cos((\operatorname{Im}\rho)\log m),
$$

where the sum is over distinct nontrivial zeta zeros. Set $q_0(T)=q_1(T)=0$.
Let $Z_n(T)$ be the finite expression $P_n$ with $q_m(T)$ replacing $q_m$.
The [fixed rational frequency theorem](../Analysis/FMZFixedRationalSynthesis.lean)
gives $q_m(T)\to q_m$ for each fixed $m$. Hence $Z_n(T)\to P_n$
for each fixed $n$. In particular $Z_n(T)>7/4$ for all sufficiently
large heights exactly when $n,n+2$ are prime. See
[the actual ordinate test](../Analysis/MellinTwinZeroTest.lean).

For $X\ge2$ put $k=\lfloor\log_2 X\rfloor+1$ and form the even moment

$$
M_X(T)=\sum_{n=X}^{2X-1}
 \left(\frac{(16 Z_n(T)-13)^2}{175}\right)^k,
\qquad M_X=\lim_{T\to\infty} M_X(T).
$$

The height limit exists by continuity of a finite polynomial.
On $[0,13/8]$ the squared numerator is at most $169$. On $[2,\infty)$
it is at least $361$. The denominator $175$ lies strictly between
$169$ and $361/2$. The [moment proof](../Analysis/MellinTwinMoment.lean)
therefore gives the following alternatives.

* With no twin **start** in $[X,2X)$,
  $M_X/X\le(169/175)^k\to0$ along such windows.
* With at least one such start, $M_X\ge(361/175)^k$. Since $X<2^k$,
  $M_X/X>(361/350)^k$, which grows without bound along such windows.

For each fixed $c>0$, the two bounds eventually lie strictly on opposite
sides of $c$. At each such $X$ the limit in height has a strict margin.
This proves the following equivalence without a uniform-in-$X$ limit.

$$
D_N\to0
\ \Longleftrightarrow\
\forall A\in\mathbb N\ \exists X\ge A\
\forall B\in\mathbb R\ \exists T\ge B:\ M_X(T)>cX.
$$

See `gap_iff_moment` in [ParetoTwinRigidity](ParetoTwinRigidity.lean).
The same module proves that for every cutoff function $m$ with
$m(X)\le X$ eventually, decay is equivalent to the existence of
arbitrarily large $X\equiv2\pmod3$ with
$\operatorname{rawDiff}(m,X)>1/2$, using the
[adjacent signed Mellin residual](../Analysis/MellinRawSignal.lean).

## 4. Where rigidity stops

The open input is the displayed moment crossing for even one constant
$c>0$. The formula uses actual ordinates only. All shifts are retained
inside the polynomial, whose degree $2k$ grows with the window. The
fixed-frequency identities determine its limiting value for each
window. They give no lower bound here for that polynomial on an
unbounded sequence of windows. There is no step exchanging the limits
in height and label, identifying a sine-process hole with $D_N$, or
assuming a lower bound for a shifted prime sum.

For background on the Fourier input see Ford and Zaharescu,
[*On the distribution of imaginary parts of zeros of the Riemann
zeta function*](https://arxiv.org/abs/math/0405459), equation (1.1)
for Landau's fixed-frequency formula, and Ford, Meng and Zaharescu,
[*Simultaneous distribution of fractional parts of Riemann zeta
zeros*](https://arxiv.org/abs/1511.06814), Lemmas 1 and 2.
The Lean dependency is the repository's proved fixed rational theorem.
