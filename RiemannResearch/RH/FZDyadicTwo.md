# Dyadic loss at radius two for the zeta ordinates

Assume RH. Write $L=\log T$, $D_T=TL/(2\pi)$ and
$v_{ij}=L(\gamma_i-\gamma_j)$. The indices include every occurrence
with $0<\gamma_i\le T$. With $\operatorname{sinc}(z)=\sin(z)/z$,
extended by $1$ at zero, put

$$
W_s(v)=s^2\operatorname{sinc}^2(sv/2),\qquad
H_T(s)=D_T^{-1}\sum_{i,j} W_s(v_{ij}),\qquad
Q_T=4H_T(1)-H_T(2).
$$

Every tie has zero weight in $Q_T$. The proof uses neither simplicity
nor GUE. The [earlier endpoint argument](FZDyadicEndpoint.md) gives
$H_T(s)\to s+s^3/3$ for $0\le s\le1$.

## Result

The [explicit theorem](../Analysis/FZDyadicTwo.lean) gives

$$
\liminf_{T\to\infty} Q_T\ge
C=\frac{1460832649893970652155013971221}{265420800000000000000000000000000}
=0.0055038363605\ldots
$$

This improves the earlier $27/1882384$ by a factor greater than 383.
The conjectured lower bound is $1$, which remains open. The exact
coefficient $C$ also replaces $27/1882384$ in the previous interpolation,

$$
\liminf_{T\to\infty}\big[4H_T(r/2)-H_T(r)\big]\ge
(2-r)^2(r+4)/6+(r-1)C,\qquad 1\le r\le2 .
$$

## Which frequency estimate is missing?

Write $F_T(x)=2D_T^{-1}|\sum_j e^{ixL\gamma_j}|^2$. The exact
triangular representation yields

$$
Q_T+\int_1^2(2-x)F_T(x)\,dx
=3H_T(1)-\int_0^1 F_T(x)\,dx.
$$

The last integral tends to $2$. Its upper limit follows from the
[sharp edge theorem](FZEdgeSpectrum.md). For the lower limit, use
$[H_T(1)-H_T(t)]/(1-t)$ for any fixed $0<t<1$ and take $t\uparrow1$
after the height limit. The limiting secants are
$1+(1+t+t^2)/3$. Thus the right side tends to $2$.
The [radius-two equivalence](../Analysis/FZDyadicTwoBand.lean)
identifies the exact open condition

$$
\limsup_{T\to\infty}\int_1^2(2-x)F_T(x)\,dx\le1 .
$$

The new estimate gives the upper bound $2-C$. Reaching $1$ would
settle this radius. The full dyadic criterion also requires other radii.

## An integer witness for a cosine inequality

For $n\ge1$ take $h=1/n$ and define the moments

$$
B_k=D_T^{-1}\sum_{i,j}W_h(v_{ij})\cos(khv_{ij}).
$$

The [shifted triangle identity](../Analysis/FZShiftBalance.lean) gives
$0\le B_k\le B_0$ for every $k$. For $k>0$ the exact second difference is

$$
2B_k=H_T((k+1)h)-2H_T(kh)+H_T((k-1)h).
$$

Here $B_0=H_T(h)$. Hence $3n^3B_0\to3n^2+1$ and
$3n^3B_k\to3k$ for $1\le k<n$. No limiting values are assigned at
higher frequencies.

Let $e_0=1$, $e_k=2$ for positive $k$. Summation of the second
differences recovers $H_T(sh)=\sum_{k=0}^{m-1}e_k(s-k)_+B_k$ for
integer $0\le s\le m$. This is proved in
[the moment calculation](../Analysis/FZDyadicMoments.lean).
For $m\ge2n$ the coefficients of $Q_T$ are therefore $e_k d_k$ with
$d_k=4(n-k)_+-(2n-k)_+$.

Choose any integer vector $u=(u_0,\ldots,u_{m-1})$ and integer $D>0$.
Define

$$
P(z)=\sum_{j=0}^{m-1}u_j z^j,\qquad
a_k=e_k\left(D^2 d_k-\sum_{j=0}^{m-k-1}u_ju_{j+k}\right).
$$

The [lag sum](../Analysis/CosineAutocorrelation.lean) evaluates the
[cosine expansion](../Analysis/FZShiftLags.lean) of
$|P(e^{ix})|^2$ and yields the complete [finite identity](../Analysis/FZDyadicCertificate.lean)

$$
D^2Q_T=
D_T^{-1}\sum_{i,j}W_h(v_{ij})|P(e^{ihv_{ij}})|^2
+\sum_{k=0}^{m-1}a_k B_k .
$$

The first term is nonnegative. A positive high coefficient can be
dropped. A negative one costs its full magnitude times $B_0$. It follows
that the lower bound on the limiting loss is $S/(3n^3 D^2)$, where the
[integer calculation](../Analysis/DyadicCosineScore.lean) uses

$$
S=(3n^2+1)\left(a_0+\sum_{k=n}^{m-1}\min(a_k,0)\right)
+\sum_{k=1}^{n-1}3k a_k.
$$

The [published vector](../Analysis/DyadicCosineVector.lean) has
$n=96$, $m=1680$ and $D=10^{13}$. It was found by searching for real coefficients
$b_k$ of a cosine polynomial minorizing

$$
\sum_{k=0}^{m-1} e_k d_k \cos(k\theta)
=4\sin^2(n\theta/2)\left|\sum_{j=0}^{n-1} e^{ij\theta}\right|^2 .
$$

The linear objective was $(3n^2+1)b_0+\sum_{k=1}^{n-1}3k b_k$ with
$b_k\ge0$ for $k\ge n$. Sampling $\theta\in[0,\pi]$ and refining the
sample near tight constraints supplied a candidate. Spectral factorization
of the difference, followed by scaling and rounding, gave the integer
vector. The proof uses the resulting vector alone. Lean evaluates its
score in six independent reductions of 280 lags each and proves the
square identity at every real phase. In particular it charges all 561 negative high coefficients.
There is no claim of optimality.

## Why the endpoint alone is insufficient

The [comparison profiles](../Analysis/FZPairProfile.lean) admit a
modulation centered at any $c\ge2$. Take $c=2$ and write
$S_0(u)=\operatorname{sinc}(\pi u)$. Keep the two unit atoms and use
continuous parts

$$
\begin{aligned}
g(u)&=1-S_0(u)^2+\cos(4\pi u)\left(S_0(u)^2-S_0(u/2)^2\right),\\
K(x)&=(1-|x|)_+-4(1/2-|x|)_+,\\
f(x)&=\min(|x|,1)+\tfrac12\left(K(x+2)+K(x-2)\right).
\end{aligned}
$$

Both densities are nonnegative and the corrections are Fourier dual.
The frequency correction vanishes on $[-1,1]$ and increases the model
density to $1+(x-1)/2$ on $[1,3/2]$. Yet the correction to the
radius-two loss is $-1/12$, giving $11/12$.
This demonstrates the limitation of these moment and positivity data.
Whether these densities come from a point process is a separate
question. The comparison leaves the conjecture for the actual zeros open.

The [dilation and harmonic examples](FZPairDilation.md) give smaller
losses of 8/9 and 7/8 in Lean, and an averaged example below 0.027 on
paper. The [prime correlation criterion](FZPairArithmetic.md) gives a
separate sufficient arithmetic estimate under RH. That input is open.
