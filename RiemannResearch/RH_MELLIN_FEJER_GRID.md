# What RH gives for signed Mellin contours and Fejér grids

For each $T$ take distinct nontrivial zeros $\rho=\beta+i\gamma$ with
$0<\gamma\le T$. Give each its analytic order $k_\rho$, and enumerate the
resulting $N=N(T)$ occurrences by $i$. A sum over $\rho$ below uses the
weight $k_\rho$ explicitly. An occurrence sum already includes that weight.

**Under RH**, $\beta=1/2$ for each zero. Equivalently all zeros of
$\Xi(z)=\xi(1/2+iz)$ are real, since $z=\gamma-i(\beta-1/2)$.
We prove the following conclusions without assuming simplicity.

- The entire signed Mellin amplitude agrees with its decoded phase sum. The
  corrected truncated test succeeds at **every** sufficiently large regular
  height, with an explicit threshold.
- The analytic-subtracted Fejér value belongs to $[0,1)$ at **every**
  resolving radius and every $T>1$, including zeros at the upper endpoint.
- On the finite rational grid specified below the floor of the minimum
  analytic-subtracted value is zero.

The identities leading to these conclusions also hold without RH. The
finite-height argument in §4 needs no hypothesis on the other zeros.

## 1. The signed rectangle

Fix $a>0$ below the first positive ordinate and $T\ge a$ with no zero at
height $T$. For $u\in\mathbb R$ integrate
$e^{u(s-1/2)}\zeta'(s)/\zeta(s)$ around the positively oriented rectangle
with vertical sides at $-1,2$ and horizontal sides at heights $a,T$, dividing
by $2\pi i$. Denote the result by $P_a(T,u)$. No pole of $\zeta$ or
trivial zero lies in this rectangle. Residues give

$$
P_a(T,u)=\sum_\rho k_\rho e^{u(\rho-1/2)}.
$$

The [zero-frequency prefix](Analysis/ActualPrimeGapBlockCounts.lean) gives the count (with upper endpoints included
by the right limit). Its inverse labels give the phase sum
$Z_a(T,u)=\sum_\rho k_\rho e^{iu\gamma}$.
Reflection $\rho\mapsto1-\bar\rho$ preserves the order and height. Averaging
each summand with its reflection gives the exact signed correction

$$
P_a(T,u)-Z_a(T,u)=
\sum_\rho k_\rho e^{iu\gamma}
\left(\cosh(u(\beta-1/2))-1\right).
$$

Let $r_T(u)$ be its real part and put
$H(T)=\sum_\rho k_\rho(\beta-1/2)^2$. The sum is finite, so the quadratic
Taylor coefficient gives $\lim_{u\to0}2r_T(u)/u^2=H(T)$.
For $0\le uT\le1$ use $\cos(u\gamma)\ge1/2$ and
$\cosh x-1\ge x^2/2$ to obtain $r_T(u)\ge u^2 H(T)/4$.
In particular $T^2r_T(1/T)\ge H(T)/4$.

RH makes each correction zero at every frequency. More generally, at a
single regular height $H(T)=0$ already forces **complex** equality
$P_a(T,u)=Z_a(T,u)$ for every real $u$.

See [the signed detector](Analysis/LowFrequencyMellinPrimeDetector.lean),
[the curvature limit](Analysis/SignedMellinContourCurvature.lean) and
[pointwise cancellation](Analysis/ReciprocalMellinRH.lean).

## 2. Right-edge truncation and the strict test

For $T\ge2$ put $u=1/T$. Replace only the right edge of the rectangle
by its terms $n\le Q$, keeping the other three edges and the exact prefix.
Write $P_{a,Q}$ for the resulting amplitude and
$S_Q(T)=T^2\Re(P_{a,Q}(T,u)-Z_a(T,u))$. At a general integer cutoff $Q\ge2$,

$$
\begin{aligned}
T^2 r_T(u)-S_Q(T)
 &= T^2\Re(P_a(T,u)-P_{a,Q}(T,u))\\
 &=-\frac{T^2 e^{3u/2}}{2\pi}
 \Re\sum_{n>Q}\frac{\Lambda(n)}{n^2}
 \int_a^T e^{it(u-\log n)}\,dt .
\end{aligned}
$$

The integral has modulus at most $2/(\log n-u)\le4/\log n$ since
$n\ge3$. With $\psi(x)=\sum_{n\le x}\Lambda(n)\le Kx$ and
$K=4+\log 4$, partial summation gives

$$
\sum_{n>Q}\frac{\Lambda(n)}{n^2}
=2\int_Q^\infty\frac{\psi(x)-\psi(Q)}{x^3}\,dx
\le\frac{2K}{Q}.
$$

For completeness this Chebyshev estimate follows from an elementary
stronger bound. In the prime factorization of $\binom{n}{\lfloor n/2\rfloor}$,
each prime power in $(\lceil n/2\rceil,n]$ contributes one copy of its
prime by the factorial valuation formula. Thus
$\psi(n)-\psi(\lceil n/2\rceil)\le n\log2\le3\lfloor n/2\rfloor$
for $n\ge2$. Induction gives $\psi(n)\le3n$ and taking integer parts
extends the bound to every $x\ge1$.

Thus the absolute scaled error is at most $C_{\rm M}T^2/(Q\log Q)$,
where $C_{\rm M}=4(4+\log 4)e^{3/4}/\pi$.
Choose $Q=Q(T)=\lceil T^2/\sqrt{\log T}\rceil$.
Since $\sqrt{\log T}\le T$, we have $Q\ge T$ and
$Q\log Q\ge T^2\sqrt{\log T}$. Also $Q/T^2\to0$.
Writing $e_T=C_{\rm M}/\sqrt{\log T}$ gives

$$
|T^2r_T(1/T)-S_{Q(T)}(T)|\le e_T.
$$

Under RH the signed score is exactly minus the discarded scaled real part.
Consequently

$$
0\le S_{Q(T)}(T)+e_T\le 2e_T<\varepsilon
\quad\text{if}\quad
\log T>(2C_{\rm M}/\varepsilon)^2,\qquad \varepsilon>0.
$$

Regular heights are unbounded by local finiteness, so this proves the
strict test beyond every prescribed lower height. Conversely, an off-line
zero of positive height forces $S_{Q(T)}(T)+e_T\ge H(T)/4
\ge k_\rho(\beta-1/2)^2/4>0$ at every later regular height. Conjugation
handles negative heights, and there is no real zero in the open strip.
This proves the cofinal equivalence. Invoking RH in the forward direction
does not give an independent proof of RH.

See [the oscillatory series bound](Analysis/OscillatoryPrimeRectangleTail.lean)
and [the explicit cutoff and equivalence](Analysis/ReciprocalMellinCutoffs.lean).

## 3. The two diagonals and the resolving radius

Let $m_\tau=\sum_{\gamma=\tau} k_\rho$ and define

$$
C(T)=\sum_\tau m_\tau^2,\qquad
A(T)=\sum_\rho k_\rho^2,\qquad
X(T)=\sum_{\substack{\rho\ne\rho'\\\gamma=\gamma'}}k_\rho k_{\rho'}.
$$

Expansion gives $C=A+X$. Swapping the two distinct roots is a fixed-point-free
involution, so $X$ is even. A reflected off-line pair forces $X\ge2$.
Conversely, all on-line roots at the same height coincide. Thus

$$
X(T)=0\ \Longleftrightarrow\ H(T)=0
\ \Longleftrightarrow\ \text{every root in the cutoff is on the line}.
$$

For $T>1$ put $L=\log T$, $D=TL/(2\pi)$, $d_{ij}=\gamma_i-\gamma_j$,
$w(d)=4/(4+d^2)$ and $P_T(v)=\sum_{i,j} w(d_{ij})\cos(vd_{ij})$.
Write $\operatorname{sinc}(x)=\sin(x)/x$ with value one at zero. For $R>0$
the normalized Fourier transform of the triangle gives

$$
\begin{aligned}
DF(T,R)
 &=\frac1R\int_{-R}^R(1-|\alpha|/R)P_T(\alpha L)\,d\alpha\\
 &=\sum_{i,j} w(d_{ij})\operatorname{sinc}^2(RLd_{ij}/2)
 = A+X+G(T,R).
\end{aligned}
$$

Here $G$ is exactly the part with $d_{ij}\ne0$. The transform identity
follows by taking the squared modulus of the normalized Fourier integral
over $[0,R]$. In particular

$$
R^2G=\sum_{d_{ij}\ne0}
\frac{4w(d_{ij})}{(Ld_{ij})^2}\sin^2(RLd_{ij}/2),\qquad
B=\sum_{d_{ij}\ne0}\frac{4w(d_{ij})}{(Ld_{ij})^2}.
$$

At fixed $T$, $0\le G\le B/R^2$ tends to zero. If $R\ge R_*=\sqrt{B+1}$,
then $G\le B/(B+1)<1$. Hence

$$
X\le DF-A<X+1,\qquad \lfloor DF-A\rfloor=X.
$$

Under RH, $DF-A=G$ for every $R>0$ and $0\le DF-A<1$ for every
$R\ge R_*$. The radius uses actual nonzero gaps. For example, replacing
$A$ by $N$ changes the floor by exactly
$A-N=\sum_\rho k_\rho(k_\rho-1)$. A double root contributes two to this
difference even under RH.

See [the analytic diagonal](Analysis/ActualZeroAnalyticDiagonal.lean),
[the Fejér identity](Analysis/MontgomeryFejerCertificate.lean),
[the gap budget](Analysis/MontgomeryFejerResolution.lean) and
[the recovery theorems](Analysis/MontgomeryFejerRecovery.lean).

## 4. Why height eight works without RH

For $\xi(s)=s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)/2$, subtract the
logarithmic derivatives of the genus-one Hadamard product at 1 and 0.
The paired sum is absolutely convergent. The functional equation and
the Laurent expansion at 1 give, now summing over **both** signs,

$$
\sum_\rho\frac{k_\rho}{\rho(1-\rho)}
=2\frac{\xi'(1)}{\xi(1)}
=2+\gamma_E-\log(4\pi)=C_\zeta.
$$

Indeed $\Gamma'(1/2)/\Gamma(1/2)=-\gamma_E-2\log 2$.
For $b=\beta(1-\beta)$ and $y=\gamma^2$ the real part of one unweighted
summand is $(y+b)/((y+b)^2+y(1-4b))$. Comparison with $1/(1+y)$
leaves the positive numerator $b(3y+1-b)$. The repository proves
$C_\zeta<1/17$ using $\gamma_E\le5778/10000$,
$4\pi>25/2$, $2^{40}<(25/2)^{11}$ and $\log 2>0.693147180$.

An off-line positive zero and its reflected and conjugate companions
are four different points. They require $4/(1+\gamma^2)\le C_\zeta$.
This is impossible through height eight since $4/65>1/17$.
In fact these two inequalities alone give $\gamma^2>67$.
This excludes off-line zeros, which suffices for §3. For context,
[the first ordinate is tabulated as approximately 14.134725](https://mathworld.wolfram.com/RiemannZetaFunctionZeros.html).

A different finite calculation gives a stronger conclusion.
[The first-count certificate](Analysis/XiFirstOrdinateCertificate.lean)
proves $N(15)=1$. Thus through 15 the positive cutoff is either empty
or a singleton of order one. There are no different-height pairs and
$DF=A=N$ for **every** positive radius. With this count as input,
[the split height bound](Analysis/SplitXiPrimeHeightBudget.lean)
proves both simplicity and critical-line location through $451/25$.
Consequently $C=A=N$ and $0\le DF-N<1$ at every resolving radius
for $1<T\le451/25$. This step uses neither RH nor a numerical zero table.

See [the reciprocal sum](Analysis/ActualZeroReciprocalConstant.lean),
[the rational upper bound](Analysis/ActualZeroReciprocalNumerics.lean)
and [the quartet estimate](Analysis/ActualZeroReciprocalQuartet.lean).

## 5. A finite arithmetic grid

For an integer $M\ge1$ put $W=RL$, $h=W/M$ and define

$$
Y_M(T,R)=M^{-2}\sum_{|\ell|<M}(M-|\ell|)P_T(\ell h),\qquad
K_M(x)=\left|M^{-1}\sum_{j=0}^{M-1}e^{ijx/M}\right|^2.
$$

Counting ordered pairs of grid indices of difference $\ell$ gives
$Y_M=\sum_{i,j}w(d_{ij})K_M(Wd_{ij})$.
Partition the integral of $e^{ixt}$ over $[0,1]$ into $M$ equal cells.
Taking squared moduli yields the resonance-safe identity

$$
K_M(x)-\operatorname{sinc}^2(x/2)
=K_M(x)\left(1-\operatorname{sinc}^2(x/(2M))\right).
$$

Here $0\le K_M\le1$. For independent uniform $U,V$ on $[0,1]$,
$1-\operatorname{sinc}^2(z/2)=\mathbb E[1-\cos(z(U-V))]\le z^2/12$
since $\mathbb E[(U-V)^2]=1/6$. Using $d^2w(d)\le4$ and removing the
$N$ identical-index terms, we obtain

$$
0\le Y_M(T,R)-DF(T,R)\le N(N-1)h^2/3.
$$

At fixed $T,R$ the right side tends to zero. Hence for any strict threshold
$b$, $DF<b$ iff some $M\ge1$ has $Y_M<b$. This includes $b=A+2$.
Under RH one may take $b=A+1$ at a resolving radius.

See [the single-pair bounds](Analysis/FejerFrequencyGrid.lean) and
[the arithmetic grid](Analysis/MontgomeryFejerArithmeticGrid.lean).

## 6. Selecting the bandwidth

Here is a paper derivation of the two mesh orders. The repository's
[alias-cell argument](Analysis/FejerAliasCells.lean) and
[bandwidth integral](Analysis/FejerBandwidthAverage.lean) supply the Lean
bounds, with their own constants. Let $T\ge9$, $W\ge1$, and put
$\Delta(v,M)=Y_M(T,v/L)-DF(T,v/L)$.

By [the unit-interval zero count](Analysis/MontgomeryLocalMass.lean), each interval of length one contains
at most $J=K_1\log T$ occurrences for an absolute $K_1$. Indeed, two
adjacent integer cells suffice, and $\log(T+3)\le2\log T$.
For any $b\in\mathbb R$, unit shells on each side of $b$ give

$$
\sum_{i,j}w(d_{ij}-b)\le 2(1+\pi)NJ,\qquad
\sum_{|d_{ij}|\ge D_0}w(d_{ij})\le 10NJ/D_0\quad(D_0>0).
$$

Indeed $\int_0^\infty w=\pi$, $D_0w(D_0)\le1$, and
$\int_{D_0}^\infty w\le4/D_0$. These estimates count copies.

The geometric sum and the partial fraction expansion of $\csc^2$ give

$$
K_M(x)=\sum_{k\in\mathbb Z}\operatorname{sinc}^2((x-2\pi Mk)/2).
$$

For $x\notin2\pi M\mathbb Z$, factor out $\sin^2(x/2)$ and use
$\sum_{k\in\mathbb Z}(z-\pi k)^{-2}=\csc^2 z$ with $z=x/(2M)$.
At a resonance exactly one summand equals one and all others vanish.
The $k=0$ term is the continuous kernel. All other terms are nonnegative.

For $a_k=2\pi Mk\ne0$ and $b=a_k/W$, use

$$
\operatorname{sinc}^2((Wd-a_k)/2)\le 2w(d-b),\qquad
w(d)w(d-b)\le2w(b)\big(w(d)+w(d-b)\big).
$$

The first follows from $\operatorname{sinc}^2(y/2)\le\min(1,4/y^2)$
away from zero. The second follows from $b^2\le2d^2+2(d-b)^2$.
The fixed-bandwidth contribution of this alias is therefore bounded by
$64(1+\pi)NJ W^2/a_k^2$.

For the mean over $W\le v\le2W$ split at $D_0=|a_k|/(4W)$.
When $|d|<D_0$, $|vd-a_k|\ge |a_k|/2$, so the kernel is at most
$16/a_k^2$. For the remaining pairs, substituting $y=vd-a_k$ bounds
the kernel mean by $2\pi/(W|d|)\le8\pi/|a_k|$, using the integral
$\int_{\mathbb R}\operatorname{sinc}^2(y/2)\,dy=2\pi$.
The two shell estimates now bound the mean contribution by

$$
\frac{32(1+\pi)NJ}{a_k^2}+\frac{320\pi NJW}{a_k^2}.
$$

Summing with $\sum_{k\ne0}a_k^{-2}=1/(12M^2)$ proves, with absolute
constants $C_0,C_1>0$,

$$
\Delta(W,M)\le C_0 NLW^2/M^2,\qquad
\frac1W\int_W^{2W}\Delta(v,M)\,dv\le C_1 NLW/M^2.
$$

Continuity gives a point at most the mean. Thus tolerance $\varepsilon>0$
is attained at the prescribed $W$ if $M\ge W\sqrt{C_0NL/\varepsilon}$,
and at some $v\in[W,2W]$ if $M\ge\sqrt{C_1NLW/\varepsilon}$.

## 7. The finite minimum

Take $T\ge9$, $R\ge\sqrt{2(B+1)}$, $W=RL$ and positive integers
$M\ge\sqrt{4C_1NLW}$ and $q\ge8N^2$. Then $W\ge1$. Select $v$ with
$\Delta(v,M)\le1/4$. Round $qv$ down, clamping to $\lceil qW\rceil$
if necessary. Since $qW\ge1$, this gives

$$
k\in\mathcal K=[\lceil qW\rceil,\lfloor2qW\rfloor]\cap\mathbb Z,\qquad
|k/q-v|\le1/q .
$$

Both weighted kernels are averages of $w(d)\cos(vtd)$ for $|t|\le1$.
Since $w(d)|d|\le1$, each is 1-Lipschitz in $v$. Hence rounding changes
$\Delta$ by at most $2N^2/q\le1/4$. For $r_j=(j/q)/L$ every $j\in\mathcal K$
has $r_j\ge R$, so $0\le G(T,r_j)\le B/(2(B+1))<1/2$. The exact identity

$$
Y_M(T,r_j)-A=X+G(T,r_j)+\Delta(j/q,M)
$$

bounds every candidate below by $X$ and puts the candidate $k$ strictly
below $X+1$. Thus

$$
\boxed{\left\lfloor\min_{j\in\mathcal K}\big(Y_M(T,r_j)-A\big)
\right\rfloor=X(T).}
$$

This is unconditional and includes $N=0$. Under RH the answer is zero.
The search is finite over the rational bandwidths. Evaluating the input
real numbers with validated error bounds is a separate issue.

See [the mesh and selection theorems](Analysis/MontgomeryFejerAliasGrid.lean)
and [the minimum theorem](Analysis/MontgomeryFejerRationalMinimum.lean).

## 8. Linear denominators and the central frequency

The same $T,R,M$ hypotheses as in §7 suffice with **any positive integer**
$q$ satisfying $5q\ge3N$. The constant in the mesh bound is taken from the
mean estimate. This sharpening is unconditional. The minimum after subtracting
$A$ lies in $[X,X+215/216)$, so its floor is $X$. Under RH it lies in
$[0,215/216)$, even when a zero has order greater than one.

### 8.1. A common coefficient for both errors

We have already sampled the zero frequency. Define

$$
J=N^2-P_T(0)=\sum_{i,j}(1-w(d_{ij}))
=\sum_{i,j}\frac{d_{ij}^2}{4+d_{ij}^2}.
$$

In particular $0\le J\le N^2-C(T)\le N(N-1)$, where $C(T)$ counts
equal-height pairs. Since $w(d)d^2=4(1-w(d))$, keeping the weight in
§5 gives

$$
0\le Y_M(T,R)-DF(T,R)\le \frac{h^2}{3}J.
$$

The same $J$ controls interpolation. Write $Y(v)=Y_M(T,v/L)$ and
$Z=(J_1-J_2)/M$ for independent uniform integers $J_1,J_2$ in
$\{0,\ldots,M-1\}$. For $a,b\ge0$, $a+b=1$, convexity of
$t^2/2-\cos t$ gives

$$
a\cos x+b\cos y\le\cos(ax+by)+\frac{ab}{2}(x-y)^2 .
$$

Apply this to the two phases $xZd_{ij}, yZd_{ij}$ and average.
The exact second moment $\mathbb E Z^2=(M^2-1)/(6M^2)$ follows by
summing the squares of the integer differences. Hence

$$
aY(x)+bY(y)
\le Y(ax+by)+\frac{ab(x-y)^2}{3}(1-M^{-2})J
\le Y(ax+by)+\frac{ab(x-y)^2}{3}J.
$$

For adjacent grid points bracketing $v=ax+by$, the smaller endpoint value
is at most $Y(v)+J/(12q^2)$ by $ab\le1/4$. This argument interpolates the
discrete energy directly, including at a resonance.

See [the grid second moment and chord](Analysis/FejerGridInterpolation.lean),
[the central frequency and weighted mesh error](Analysis/MontgomeryFejerGapMass.lean)
and [the neighbor bound](Analysis/MontgomeryFejerNeighbor.lean).

### 8.2. Choosing a point with room on both sides

For any $[u,v]\subseteq[W,2W]$ with $u<v$, if the full interval mean
is at most $\varepsilon$, nonnegativity and continuity give some $s\in[u,v]$
with $\Delta(s,M)(v-u)\le\varepsilon W$.
Take $[u,v]=[6W/5,9W/5]$. The mesh in §7 bounds the mean by $1/4$, so
$\Delta(s,M)\le5/12$. As $s/L\ge6R/5$ and $R^2\ge2(B+1)$,

$$
G(T,s/L)\le\frac{25B}{36R^2}<\frac{25}{72}.
$$

Here $W\ge\sqrt2\log9>5/2$. If $N\ge2$, $5q\ge3N$ implies $q\ge2$.
Thus $1/q\le W/5$, and the two nodes $\lfloor qs\rfloor/q$ and
$(\lfloor qs\rfloor+1)/q$ stay inside $[W,2W]$. For $N\le1$ all errors
are zero and every admissible numerator works.

Writing $V=\min_{j\in\mathcal K}Y(j/q)-A$, we obtain

$$
0\le V-X<
\frac{25}{72}+\frac{5}{12}+\frac{J}{12q^2}
\le\frac{55}{72}+\frac{25}{108}
=\frac{215}{216}.
$$

The first inequality with the explicit $J$ term works as soon as $q\ge2$.
In particular $q\ge\max(1,N)$ gives the tighter upper bound $61/72$.

See [selection on a subinterval](Analysis/MontgomeryFejerSubinterval.lean)
and [the linear denominator theorem](Analysis/MontgomeryFejerLinearGrid.lean).

## 9. Using parity to lower the radius

As $n^2\equiv n\pmod2$, both $C$ and $A$ are congruent to $N$ modulo two.
Hence $X$ is even. For **any** real $v$ with $X\le v<X+2$,

$$
2\lfloor v/2\rfloor=X.
$$

With $v=DF-A$, the sufficient condition becomes $B<2R^2$.
For $v=Y_M-A$ it becomes $B/R^2+h^2 J/3<2$. Under RH the ordinary
one-unit bound $0\le DF-A<1$ already holds as soon as $R^2>B$.

For the rational minimum with $q\ge2$, the estimate in §8.2 gives two
tests using only the central sample in the denominator condition.

$$
\begin{aligned}
6J<17q^2&\quad\Longrightarrow\quad \lfloor V\rfloor=X,\\
6J<89q^2&\quad\Longrightarrow\quad 2\lfloor V/2\rfloor=X.
\end{aligned}
$$

Indeed $55/72+17/72=1$ and $55/72+89/72=2$. In particular, if
$q\ge2$ and $q>\sqrt{6/89}\,N$, then $J\le N^2$ gives the second test.
The two-unit formula does not guarantee that the ordinary floor equals $X$.

See [parity and the two-unit recovery formulas](Analysis/MontgomeryFejerParity.lean).

## 10. Ordinary floor recovery with a third of the occurrence count

With the mesh and radius of §7, every **positive integer** $q$ with $N\le3q$
satisfies

$$
 X\le V<X+1,\qquad \lfloor V\rfloor=X,\qquad
 V=\min_{j\in\mathcal K}\{Y(j/q)-A\}.
$$

The least such denominator is $\max(1,\lceil N/3\rceil)$. In this section
write $D_0=N(N-1)$, $t=qW$, $k=\lceil t\rceil$, $l=\lfloor2t\rfloor$,
$a=k/q$ and $b=l/q$. The mesh constant is the one giving
$\int_W^{2W}\Delta(v,M)\,dv\le W/4$. We use $J$ from §8.

**Empty cutoff.** If $N=0$, the energy and all counts vanish.

**One occurrence.** If $N=1$, the single zero has order one. The only gap
is zero, so $Y=A=C=1$ and $X=0$. In either case every nonempty grid returns
$V=0$ for any positive mesh size and radius.

### 10.1. Trimming one step at both ends

Put $Z=(J_1-J_2)/M$ as in §8. Finite differentiation gives

$$
 Y''(v)=-\sum_{i,j}w(d_{ij})d_{ij}^2
           \mathbb E[Z^2\cos(vZd_{ij})],\qquad
 |Y''(v)|\le \frac23(1-M^{-2})J\le\frac23D_0 .
$$

Indeed $w(d)d^2=4(1-w(d))$, and every equal-height pair contributes zero.
For adjacent nodes $x\le v\le y$ the smaller endpoint value is at most
$Y(v)+(v-x)(y-v)J/3\le Y(v)+J/(12q^2)$.

For $t>2$, the interval $[W+1/q,2W-1/q]$ has length $W(1-2/t)>0$.
Its points have bracketing nodes in the grid. Nonnegativity of the surplus
bounds its integral there by $W/4$, and $G(T,v/L)<1/2$. Selecting a point
no larger than the surplus mean on this interval gives

$$
 0\le V-X < E(D_0,t,q):=
 \frac12+\frac{1}{4(1-2/t)}+\frac{D_0}{12q^2}.
$$

The same strict bound holds with $J$ replacing $D_0$. Equality in the
numerical test $E\le1$ suffices. For $N\ge2$ the exact finite test is

$$
 D_0(t-2)\le3q^2(t-4).
$$

This forces $t>4$. For a given $W$ choose the first positive integer above
$4/W$ satisfying the test, equivalently the ceiling of the unique root on
$(4/W,\infty)$ of $3s^2(sW-4)/(sW-2)=D_0$. Both positive factors on
the left increase there.

In particular $t\ge8$ and $D_0\le2q^2$ suffice, so $q\ge N/\sqrt2$
works when $t\ge8$. A sharper uniform answer for this test using only $W>3$
comes from $t=3q$ by continuity and monotonicity. For $q\ge2$,

$$
 3q^2-D_0\ \ge\ \frac{6q^2}{3q-2}=2q+\frac{4q}{3q-2}
 \quad\Longleftrightarrow\quad D_0+2q+2\le3q^2.
$$

The last fraction is in $(1,2]$ and $q=1$ fails at $W=3$.
The least uniform integer for this test is therefore
$\lceil(1+\sqrt{3D_0+7})/3\rceil=N/\sqrt3+O(1)$.
Every fixed coefficient strictly larger than $1/\sqrt3$ works eventually.

### 10.2. Averaging complete cells

We can use the entire interval $[a,b]$ spanned by the grid. Write $U=V-X$
and $K=B L^2$. For each cell $[x,y]\subset[a,b]$, $y-x=1/q$, the minimum
is bounded by the chord of its two endpoint values. At $x\le v\le y$,

$$
 U\le G(T,v/L)+\Delta(v,M)+\tfrac J3(v-x)(y-v)
   \le K/v^2+\Delta(v,M)+\tfrac J3(v-x)(y-v).
$$

The cell integral of the parabola without its coefficient is $(y-x)^3/6$.
On summing cells, the reciprocal terms telescope. Dividing by $b-a$ gives

$$
 0\le U\le \frac{K}{ab}+\frac{W}{4(b-a)}+\frac{J}{18q^2}
 < H(J):=\frac{t^2}{2kl}+\frac{t}{4(l-k)}+\frac{J}{18q^2}.
$$

Strictness follows from $2B<R^2$. This also proves the estimate in §10.1,
since $k\ge t$, $l>t$ and $l-k>t-2$. Retaining the actual $K,J$ gives a
test for potentially smaller denominators.

Here $W>3$ from $T\ge9$ and $R\ge\sqrt2$. When $N\ge2$, the verified
$N(15)=1$ gives $T>15$, hence $W>7/2$. Thus $l\ge7q$.
Since $2k<l+3$, integrality gives $2k\le l+2$. Consequently $l-k\ge3q$
for $q\ge2$, and for $q=1$ the integer $l-k$ is at least $5/2$, hence at
least three. Also $2t\le2(l-k)+3$. Therefore

$$
 \frac{t^2}{2kl}\le\frac{t}{2l}\le\frac14+\frac1{28q},
 \qquad \frac{t}{4(l-k)}\le\frac14+\frac1{8q}.
$$

If $N\le3q$ then $D_0/(18q^2)\le1/2-1/(6q)$, giving

$$
 U < H(D_0)\le 1-\frac{1}{168q}<1.
$$

Conversely, the first two terms of $H$ total at least
$\frac t4(1/k+1/(l-k))\ge t/l\ge1/2$. If $N\ge3q+1$ then
$D_0>9q^2$ and $H(D_0)>1$. This proves optimality for the bound $H(D_0)$.
A particular grid can still succeed outside this range.

### 10.3. What the floor measures

These estimates are unconditional. Under RH, $X=0$, so $0\le V<1$.
The analytic diagonal still includes $A-N=\sum_\rho k_\rho(k_\rho-1)$.
A double zero contributes two to that excess and nothing to $X$.
Simplicity requires the excess to vanish at every cutoff. Under RH the
bound $A-N=o(N)$ would suffice for density-one simplicity, since each
occurrence at a multiple zero costs at least one in the excess. For
positive-gap pair correlation one would still need, for each fixed $u>0$,

$$
 \frac{1}{N}\#\{(i,j):0<(\gamma_i-\gamma_j)L/(2\pi)\le u\}
 \longrightarrow
 \int_0^u\left(1-\left(\frac{\sin\pi x}{\pi x}\right)^2\right)\,dx .
$$

The resolving radius depends on the actual nonzero gaps. Recovery at that
radius supplies neither the microscopic limit nor an independent estimate
of the analytic diagonal.

See [curvature](Analysis/MontgomeryFejerCurvature.lean),
[cell integrals](Analysis/FejerCellAverage.lean),
[denominator tests](Analysis/FejerDenominator.lean) and
[minimum and recovery](Analysis/MontgomeryFejerCellMinimum.lean).

## Verification

The two original Lean checkpoints passed the full Bazel target `//:RiemannResearch`
with BuildBuddy and were pushed to `main`. Times below are server build
durations. When the main branch advanced, the integrated source passed
a second full build before publication.

| Result | Checkpoint job | Candidate | Initial build | Integrated build | Published |
| --- | --- | --- | --- | --- | --- |
| Mellin | `job_jHb_-AEievyvF9MOuw6i9IEI3XbKPnJ0` | `0456f9fc07279b9da5f91c99b67749ede5eb74c0` | [382.108 s](https://app.buildbuddy.io/invocation/f12b5486-f834-40eb-97cc-509356f51a14) | [405.383 s](https://app.buildbuddy.io/invocation/98bcf2f4-6b3c-4d48-a4d4-4068cd1f8ad0) | [bcf1d8f9](https://github.com/Cnoack3/RiemannResearch/commit/bcf1d8f93f66e567761fea74a2c64bb342c1ac7c) |
| Fejér | `job_yDgQlyaT7KXH0ZUFI9K3pNApJNblvL7-` | [59a5d94b](https://github.com/Cnoack3/RiemannResearch/commit/59a5d94b75c34fdcbc6eb3d0610bbef3f061eb93) | [400.883 s](https://app.buildbuddy.io/invocation/def4e01b-6b49-438c-9dbb-28af47b81660) | Same source | [59a5d94b](https://github.com/Cnoack3/RiemannResearch/commit/59a5d94b75c34fdcbc6eb3d0610bbef3f061eb93) |

The original Lean floor theorem uses $q\ge8N^2$ with $q>0$. The Lean
proofs in §§8–10 give the stronger denominator and parity bounds. The
particular analytic derivation of the mesh orders in §6 is a paper proof.
The Lean mesh bounds use the linked alias-cell and bandwidth-integral estimates.
