# The signed determinant of the midpoint rows

The estimates below use RH. They require neither GRH, Hardy–Littlewood
nor GUE. The global sign estimate remains open. The determinant estimates
are formalized in [MidpointDeterminant.lean](MidpointDeterminant.lean).
The last two sections distinguish paper deductions from their Lean inputs.

## The arithmetic inputs

Fix a real center $t$ and put $b_j=1+1/(j+1)$. Start with

$$
P_0(a)=a\,\Re\left(L_{\rm fn}(s)-\sum_{k\ge 1}\Lambda(k)k^{-s}\right),
\qquad s=\tfrac12+a+it,
$$

where $L_{\rm fn}$ denotes the rational and gamma terms in the logarithmic
derivative of the completed zeta function used in
[PrimeMultiplicity](PrimeMultiplicity.lean). Set

$$
P_{j+1}(a)=\frac{b_{j+1}^2 P_j(a)-a^2 P_j(b_{j+1})}{b_{j+1}^2-a^2},
\qquad R_j=P_j(1).
$$

Only $a=1$ and the distinct larger widths needed by the recursion are used.
The series converge absolutely. In [MidpointDetector](MidpointDetector.lean),
`recover_coeff` and `readRow_coeff` identify these rows with
`samples coeff t` by inverting the Dirichlet exponential of the
midpoint Chebyshev samples, then undoing the half jumps.

Write

$$
\begin{aligned}
 A_n&=b_{n+2}^2(R_{n+1}-R_{n+2}),\\
 B_n&=b_{n+2}^2\left[b_{n+1}^2(R_n-R_{n+1})-A_n\right],\\
 \Delta_n&=A_n^2-(R_{n+2}-2)B_n .
\end{aligned}
$$

Under RH, index distinct nontrivial zeros by their ordinates $\gamma$ with
multiplicities $m_\gamma$. Put $x_\gamma=(t-\gamma)^2$ and

$$
 w_{\gamma,n}=\frac{m_\gamma}{1+x_\gamma}
 \prod_{j=1}^{n+2}\frac{b_j^2}{b_j^2+x_\gamma}.
$$

The three quantities $R_{n+2}, A_n, B_n$ are the sums of $w_{\gamma,n}$
times $1,x_\gamma,x_\gamma^2$, respectively. In particular, for all real $c$,

$$
 S_n(c)=R_{n+2}-2c A_n+c^2 B_n
       =\sum_\gamma w_{\gamma,n}(1-c x_\gamma)^2 .
$$

## A positive denominator and a quantitative decrease

Let $E_n=1157^{-(n+3)}$. Apply
[SixLineZeroWindow](SixLineZeroWindow.lean) at $|t|+18$ and $|t|+30$.
For negative centers reflect by $\rho\mapsto 1-\rho$. Two zeros then have
absolute distances in $(14,22)$ and $(26,34)$ from $t$. Each contributes
at least $E_n$ in weight since all widths are at least one. The first gives

$$
 B_n\ge 14^4 E_n=38416 E_n>0.
$$

If $c\le 1/576$ the first zero has $1-cx_\gamma\ge 1/8$.
Otherwise the second has $1-cx_\gamma\le-1/8$. At either zero the
next kernel factor is at most $1/2$. The exact difference

$$
 S_n(c)-S_{n+1}(c)=
 \sum_\gamma w_{\gamma,n}(1-cx_\gamma)^2
 \frac{x_\gamma}{b_{n+3}^2+x_\gamma}
$$

is therefore at least $E_n/128$. Define $c_n=A_n/B_n$ and
$Q_n=R_{n+2}-A_n^2/B_n$. Completing the square gives
$S_n(c)=Q_n+B_n(c-c_n)^2$. Taking $c=c_n$ yields

$$
 Q_n-Q_{n+1}
 =S_n(c_n)-S_{n+1}(c_n)+B_{n+1}(c_n-c_{n+1})^2
 \ \ge\ E_n/128 .
$$

By `sharpen_limit`, $Q_n$ decreases to the multiplicity $m(t)$,
with $m(t)=0$ off the zeros. Every finite $Q_n$ is strictly larger
than $m(t)$.

## A finite arithmetic criterion

The determinant factors as $\Delta_n=B_n(2-Q_n)$. In particular,

$$
 B_n(2-Q_{n+1})=\Delta_n+B_n(Q_n-Q_{n+1})
 \ge \Delta_n+\frac{38416}{128}E_n^2.
$$

Since $38416/128=300+1/8$, `pass_next` gives

$$
 \boxed{\Delta_n\ge-300E_n^2\ \Longrightarrow\ \Delta_{n+1}>0.}
$$

The use of $B_n$ on the left before taking the sign is intentional.
The next determinant itself uses $B_{n+1}$. Once the test passes, it
continues to pass. A multiple zero forces $\Delta_n<-300E_n^2$ for
**every** $n$, even in the case of exact multiplicity two.

The test passes eventually at every regular center. By the prime
residual estimates of [RunResidualWindow](RunResidualWindow.lean),
it also passes eventually throughout $|t|\le 22423/1000$.
The exceptional set is finite on each bounded interval under RH.
These conclusions still allow an isolated exceptional ordinate.

In `determinant_iff` and `tolerance_iff` the following are equivalent
under RH.

1. All nontrivial zeros are simple.
2. $\inf_{t\in\mathbb R}D(t)>e^{-2}$ for the midpoint detector.
3. For every real $t$, some $n$ has $B_n>0$ and $\Delta_n>0$.
4. For every $|t|>22423/1000$, some $n$ has $\Delta_n\ge-300E_n^2$.

An independent proof of item 4 for the actual von Mangoldt series is missing.
Strict decrease alone is compatible with $Q_n\downarrow 2$.

## Exact improvement from four arithmetic rows

The definitions give

$$
 (R_{n+2}-R_{n+3})B_{n+1}=A_{n+1}(A_n-A_{n+1}).
$$

Subtraction now gives the identity `gain_eq`,

$$
 Q_n-Q_{n+1}=A_n(c_{n+1}-c_n).
$$

Both $A_n$ and $c_{n+1}-c_n$ are strictly positive. In particular
`gain_threshold` expresses the desired strict sign as

$$
 \Delta_N>0\quad\Longleftrightarrow\quad
 \sum_{j=0}^{N-1} A_j(c_{j+1}-c_j)>Q_0-2 .
$$

This separates the gains into positive terms computed solely from
the arithmetic rows. Their total tends to $Q_0-m(t)$, so proving
a lower bound by substituting $m(t)\le 1$ would be circular.

## A finite prime certificate on paper

The following truncation argument is a paper application of `score_drop`.
It avoids dividing approximate moments. Choose $n$, a rational trial
coefficient $c$, and an integer $K\ge 3$. In $P_0$ keep only the prime
powers through $K$ and form $\widehat S_n(c)$ by the same linear operations.
For widths $a\ge1$ the omitted sum in absolute value, before multiplication
by $a$, is bounded by

$$
 H_K=\int_K^\infty\frac{\log u}{u^{3/2}}\,du
 =\frac{2(\log K+2)}{\sqrt K}.
$$

This follows from $\Lambda(k)\le\log k$ and monotonicity of the integrand
for $u\ge3$. Propagate that error by $C_0(a)=a$ and

$$
 C_{j+1}(a)=
 \frac{b_{j+1}^2 C_j(a)+a^2 C_j(b_{j+1})}{|b_{j+1}^2-a^2|}.
$$

For the input widths of each recursion the denominator is nonzero.
Write $U_j=C_j(1)$, $V=b_{n+2}^2(U_{n+1}+U_{n+2})$ and
$Z=b_{n+2}^2(b_{n+1}^2(U_n+U_{n+1})+V)$.
Induction and the triangle inequality give

$$
 |S_n(c)-\widehat S_n(c)|\le H_K(U_{n+2}+2|c|V+c^2Z).
$$

Thus a certificate using only finitely many von Mangoldt coefficients is

$$
 \widehat S_n(c)+H_K(U_{n+2}+2|c|V+c^2Z)<2+E_n/128 .
$$

Indeed $Q_{n+1}\le S_{n+1}(c)\le S_n(c)-E_n/128<2$.
Conversely, if $Q_n<2$, first choose a rational $c$ close enough
to $c_n$ that $S_n(c)<2$, then take $K$ sufficiently large.
Any numerical evaluation would also have to enclose the elementary
and gamma terms with certified errors. The propagation constants may be
large. This test gives no a priori cutoff uniform in $t$.

## A necessary growth rate for a successful order

**Lean result.** Assume there are two finite sets of zeros, each
of total multiplicity at least $M$, with $x_\gamma\le a$ on one
set and $b\le x_\gamma\le D$ on the other, where $0\le a<b\le D$.
Theorem `two_bands` gives

$$
 Q_n\ge M(1+D)^{-(n+3)}\left(\frac{b-a}{b+a}\right)^2.
$$

Indeed, for $c\le 2/(a+b)$ the first set has
$1-cx_\gamma\ge (b-a)/(b+a)$. For $c\ge 2/(a+b)$ the second has
$cx_\gamma-1\ge (b-a)/(b+a)$. All its kernel factors are bounded
below by $1/(1+D)$.

**Paper consequence under RH.** The following asymptotic argument is
outside the Lean file. For any sequence $T\to+\infty$ with
$\Delta_{n(T)}(T)>0$,

$$
 \liminf_{T\to+\infty}\frac{n(T)}{(\log\log T)^3}
 \ge \frac{4}{9\pi^2}.
$$

Put $L=\log\log T$, fix $\epsilon>0$ and set
$h=\pi/2+\epsilon$, $k=h+\epsilon$. Use the intervals

$$
 [T-h/L,T+h/L],\qquad [T+k/L,T+(k+2h)/L].
$$

By the zero-counting formula and the RH bound
$|S(u)|\le (1/4+o(1))\log u/\log\log u$ in
[Carneiro, Chandee and Milinovich, equation (1) and Theorem 2](https://arxiv.org/abs/1309.1526),
each contains at least

$$
 \left(\frac h\pi-\frac12+o(1)\right)\frac{\log T}{L}
$$

zeros with multiplicity. Half weights at endpoints only decrease the
count compared with the closed intervals. Thus for all sufficiently large
$T$ one can take $M=\epsilon\log T/(2\pi L)$ and

$$
 a=h^2/L^2,\qquad b=k^2/L^2,\qquad D=(k+2h)^2/L^2 .
$$

The ratio $(b-a)/(b+a)$ is positive and independent of $T$.
A successful order has $Q_n<2$, so taking logarithms gives

$$
 (n+3)\log(1+D)>L-\log L+O_\epsilon(1).
$$

Since $\log(1+D)\le D$, the lower limit is at least
$1/(k+2h)^2$. Sending $\epsilon$ down to zero gives the claim.
This bound rules out fixed orders at arbitrarily large heights.
It gives no upper bound on the first successful order and does
not establish existence.
