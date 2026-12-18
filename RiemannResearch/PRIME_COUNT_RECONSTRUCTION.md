# Recovering the zero count from prime powers

We count $0<\gamma\le T$ with multiplicity. There are two different data sets here.
For exact recovery the input consists of complex harmonics of the zero ordinates
(or their exact signed contour readings). The rounding estimate uses an ordinary
truncated prime-power series with no zero ordinates in the predictor.

## Exact recovery

For one prime $p$ write $Z(u)=\sum_c e^{iu\gamma_c}$. Form the $K$ by $K$ matrix
$B$ with zero diagonal and $B_{jk}=Z((j-k)\log p)$ off the diagonal. For
$V_{jc}=e^{ij\gamma_c\log p}$ the identity is

$$ B+N(T)I=VV^*. $$

Positivity gives $\lambda\ge -N(T)$ for every real eigenvalue. When $K>N(T)$
the kernel of $V^*$ contains a nonzero vector, so $-N(T)$ is attained.
Thus $-\lambda_{\min}(B)=N(T)$ eventually as $K$ increases. A bound on $N(T)$
suffices to select a finite $K$. For any fixed $\varepsilon>0$, the proof of
**eventually_reconstruction** uses $K=\lfloor(1+\varepsilon)T\log T/(2\pi)\rfloor+1$
for all sufficiently large $T$, independently of $N(T)$. Repeated or aliased phases are allowed.
The contour version requires RH and a positive lower cutoff with empty zero prefix.
No step substitutes an asymptotic formula for the exact readings.
See [PrimeCountSpectrum](Analysis/PrimeCountSpectrum.lean).

## Prime-power rounding

Write

$$
M(t)=\frac{t}{2\pi}\log\frac{t}{2\pi e}+\frac78,\qquad
A_X(t)=M(t)-\frac1\pi\sum_{2\le n\le X}
\frac{\Lambda(n)\sin(t\log n)}{\sqrt n\log n}.
$$

Put $D_T(b)=(2\pi^2/T)\int_0^T(N(t)-A_{T^b}(t))^2\,dt$ and
$D_T=D_T(1)$. Let $P_T$ denote the fraction of $(0,T]$ on which rounding
$A_T$ to the nearest integer gives $N(t)$. Every miss costs at least $1/4$
in squared error, including the possible half-integer ties. Consequently

$$ P_T\ge 1-2D_T/\pi^2 \quad(T>0). $$

For $H_T=T\log T/(2\pi)$, $d_{ij}=\gamma_i-\gamma_j$, and $w(d)=4/(4+d^2)$, set

$$
F_T(x)=H_T^{-1}\sum_{i,j}w(d_{ij})\cos(x\log T\,d_{ij}),\qquad
I_T=\int_1^\infty F_T(x)\frac{dx}{x^2}.
$$

Let $Q_T(a)=\int_{-1}^1(1-|x|)F_T(a+x)\,dx$ and
$R_T=\int_0^1 xF_T(x)\,dx$. The nonnegative Fourier transform of the tent gives
$Q_T(a)\le Q_T(0)$. Interpolating $x^{-2}$ linearly between consecutive integers,
retaining the left boundary term $R_T$, and summing gives, for $T\ge9$,

$$
I_T\le\frac{\pi^2}{6}Q_T(0)-R_T,\qquad
P_T\ge 1-\frac{2}{\pi^2}\left(D_T-I_T+\frac{\pi^2}{6}Q_T(0)-R_T\right).
$$

The Lean proofs in [CountingTail](Analysis/CountingTail.lean) and
[PrimeCountRounding](Analysis/PrimeCountRounding.lean) include the exact
interpolation remainder, the final partial tent at each finite truncation and
the signed discrepancy $D_T-I_T$.

## Analytic inputs in the Lean statements

The asymptotic rounding result takes RH and two analytic inputs from the literature as
hypotheses. The two inputs remain to be formalized in the project.

1. **ShortGoldston.** For each fixed $0<b<1$,
   $D_T(b)-I_T\to\log(1/b)$. This is the count version of
   [Goldston, Theorem 1, (1.9)](https://doi.org/10.1016/0022-314X%2887%2990059-X)
   under RH. Off the zero ordinates, replacing $S(t)$ by $N(t)-M(t)$ adds a
   function bounded near zero and $O(1/t)$ at infinity. Its mean square is
   $O(1/T)$. Cauchy–Schwarz and the bounded mean square of the short residual
   give a vanishing change in the normalized second moment. Values at zero
   ordinates do not affect the integrals.
2. **BGSTBPositiveCutoffEstimate.** This is the first line of
   [Baluyot, Goldston, Suriajaya and Turnage-Butterbaugh, (3.5)](https://arxiv.org/html/2501.14545v3#S3.E5).
   Under RH the complex and real energies agree. With $L=\log T$ the resulting
   model for $0\le x\le1$ is $L e^{-2Lx}+x$, with error
   $O(e^{-2Lx}+L^{-1/2})$. The spike contributes $1/2$ in the integral on
   $[0,1]$ and vanishes in the first moment. Thus $Q_T(0)\to4/3$ and $R_T\to1/3$.

[PrimeCountEndpoint](Analysis/PrimeCountEndpoint.lean) proves the passage to
$b=1$. The normalized mean square of $A_{T^b}-A_T$ is at most
$106(C_T(1)-C_T(b))/b$ with
$C_T(b)=(\log T)^{-1}\sum_{n\le T^b}\Lambda(n)/n\to b$.
Taking a fixed $b$ near one and then letting $T$ grow gives $D_T-I_T\to0$.
[PrimeCountUnitMoments](Analysis/PrimeCountUnitMoments.lean) proves the
moment transfer and combines these steps in **rounding_of_analytic_inputs**.

$$
\liminf_{T\to\infty}P_T\ \ge\
1-\frac{2}{\pi^2}\left(\frac43\frac{\pi^2}{6}-\frac13\right)
=\frac59+\frac{2}{3\pi^2}.
$$

## The remaining signed sum

[PrimeCountSignedTest](Analysis/PrimeCountSignedTest.lean) gives the exact identity

$$
K(v)=\int_1^\infty\frac{\cos(xv)}{x^2}\,dx,\qquad
I_T=\frac{N(T)}{H_T}+\frac1{H_T}\sum_{i\ne j} w(d_{ij})K(d_{ij}\log T).
$$

The indices are occurrences. A zero with multiplicity $m$ contributes
$m(m-1)$ to the second numerator from ties since $K(0)=1$.
By $N(T)/H_T\to1$, under the same analytic inputs **D_limit_iff_cancellation**
identifies $D_T\to1$ with the vanishing of the normalized signed sum.
Proving this cancellation for the zeta zeros remains open here. If it holds,
**rounding_of_D** gives $\liminf P_T\ge1-2/\pi^2$.

## Why the known interval and positivity leave room (paper argument)

Consider the alternative spacing model discussed by
[Lagarias and Rodgers](https://arxiv.org/abs/1905.12123). A useful comparison
measure on the frequency side is

$$
d\mu(x)=\operatorname{dist}(x,2\mathbb Z)\,dx+
  \sum_{k\in\mathbb Z}\delta_{2k}.
$$

It agrees with $\delta_0+|x|\,dx$ on $[-1,1]$. The triangle wave of period two
has constant coefficient $1/2$ and nonzero-frequency coefficients
$-2/(\pi^2 n^2)$ for odd $n$, zero for even $n$. Adding the Fourier transform
of the comb gives, for the $e^{-2\pi i xu}$ convention,

$$
\widehat\mu=\delta_0+\sum_{n\ne0}
  \left(\frac12-\frac{2\,\mathbf 1_{n\ {\rm odd}}}{\pi^2n^2}\right)\delta_{n/2}.
$$

Both measures are positive. Even the unit atom at the origin of the dual
measure is preserved. Yet integration by parts on the linear pieces and the
Wallis product give

$$
\begin{aligned}
\int_{(1,\infty)}\frac{d\mu(x)}{x^2}
&=1+\sum_{k\ge1}\log\frac{(2k-1)(2k+1)}{(2k)^2}
  +\sum_{k\ge1}\frac{1}{(2k)^2}\\
&=1-\log(\pi/2)+\frac{\pi^2}{24}=0.9596508114\ldots .
\end{aligned}
$$

Thus the restriction to $[-1,1]$ and positivity on both sides do not
determine this integral. The comparison concerns those pieces of information
only. It makes no claim that the model describes the actual zeta zeros.

### Two continuous families with the same unit interval

The tail can also move in either direction while the entire function on the
unit interval stays fixed. Here is a separate paper argument. Write
$\tau(x)=(1-|x|)_+$ and take $L=\log T\ge4$. Define

$$
h(x)=\tau(x-3)+\tau(x+3)-\tau(x-6)-\tau(x+6),\qquad
G_L^\pm(x)=1-\tau(x)+L e^{-2L|x|}\pm h(x)/1200 .
$$

Both functions are even and nonnegative. Both equal $|x|+L e^{-2L|x|}$ on
$[-1,1]$ and tend to one at infinity. They have nonnegative Fourier transforms
as measures. In fact, putting $y=\pi u$ and $s(y)=\sin(y)/y$ with $s(0)=1$,
each transform is a unit atom at zero plus the density

$$
\frac{L^2}{L^2+y^2}-s(y)^2
 \ \pm\ \frac{2}{1200}\big(\cos(6y)-\cos(12y)\big)s(y)^2 .
$$

For $0<y^2\le2$, the cosine series for $1-\cos(2y)$ gives
$s(y)^2\le1-y^2/3+2y^4/45$. The first two terms of the density are at least
$(1/3-1/16-4/45)y^2>y^2/6$. The perturbation has absolute value at most
$180y^2/1200$ by $|1-\cos v|\le v^2/2$. For $y^2\ge2$, the first two
terms are at least $16/(16+y^2)-1/y^2\ge7/(9y^2)$, and the perturbation is
bounded by $4/(1200y^2)$. At zero both densities vanish.

Since $\int_{a-1}^{a+1}\tau(x-a)x^{-2}\,dx=\log(a^2/(a^2-1))$ for $a>1$
by integration by parts, the two limits are

$$
\lim_{L\to\infty}\int_1^\infty G_L^\pm(x)\frac{dx}{x^2}
=1\pm\frac{\log(35/32)}{1200}.
$$

This pair preserves the uniform estimate, the unit atom of the dual and
every translated tent inequality. The unresolved input must use more
information about zeta than those properties.
