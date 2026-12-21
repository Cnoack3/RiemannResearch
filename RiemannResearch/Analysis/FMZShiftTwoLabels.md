# Signed cancellation at shift two under RH

This note accompanies [FMZShiftTwoLabels.lean](FMZShiftTwoLabels.lean).
The notation comes from *FMZ Multi-Prime Limits*, §§25–26, and its research agenda.
The new analytic reduction below is a **paper argument**. The Lean file proves finite identities,
an iterated cancellation inequality and a conditional transfer of strict margins. The
explicit-formula estimates and strict lower bound are outside the Lean result.

## Result and scope

Assume RH. Write $X$ for a positive integer tending to infinity, $H=2X+3$, $T=H^2$,
$L=\log T$, and $I=(X,2X]\cap\mathbb Z$. Enumerate $0<\gamma_i\le T$ with analytic
multiplicity. Even at equal heights $i\ne j$ is a distinct pair. Write $\operatorname{sinc}v=\sin(v)/v$
with its continuous value at zero. Set

$$
\lambda_n=\log n+\frac{1-n/H}{H},\qquad
d_n(t)=\frac{2}{\sqrt n}\operatorname{sinc}^2(t/(2H))\cos(\lambda_n t),\qquad
O_X=\frac1X\sum_{n\in I}\sum_{i\ne j}d_n(\gamma_i)d_{n+2}(\gamma_j).
$$

Fix an even smooth $\beta$ with $0\le\beta\le1$, equal to 1 on $[-1,1]$ and supported in $[-2,2]$.
Put $K=X/L^4$ and

$$
m_n(t)=\mathbf1_{|t|\le\pi n}\left[1-\beta((\pi n-|t|)/K)\right].
$$

Let $\eta_X(x)$ be a smooth cutoff supported in $1<x<2$, between zero and one,
equal to one outside the two endpoint layers of width $2L^{-3}$ in this interval, with
derivatives of order $j$ bounded by $O_j(L^{3j})$. Define the short sum

$$
P_X=\frac2X\sum_{n\in I}\frac{\eta_X(n/X)}{\sqrt{n(n+2)}}
 \sum_{\substack{i\ne j\\|\gamma_i-\gamma_j|\le L^6}}
 m_n(\gamma_i)m_{n+2}(\gamma_j)
 \cos\big(\gamma_i\log n-\gamma_j\log(n+2)\big).
$$

Then the following reduction holds without any assumption about twin primes, simplicity or pair correlation.

$$
\boxed{O_X=1+C_*-J+P_X+O(L^{-1/2}),\quad
 J=\frac{\operatorname{Si}(2\pi)}{2\pi}=0.225705833395070\ldots.}
$$

Here $\operatorname{Si}(x)=\int_0^x\operatorname{sinc}(v)\,dv$ and
$C_*=\tfrac14\int_1^2\int_{-2}^2 f_4(y)/(1-ty/4)\,dy\,dt=0.264692569066876\ldots$,
where $f_d$ is the density of the sum of $d$ independent uniforms on $[-1/2,1/2]$.

The signed shift-two target becomes

$$
\limsup P_X>J-2=-1.774294166604929\ldots .
$$

This is a change of statistic with an evaluated additive correction. The gap has
not been closed by moving the threshold. All sum phases, nonzero sampling aliases and
distant difference phases drop out **after** recentering. Simply truncating the original
sinc detector at $\pi n$ would not give this conclusion. The parity correction contributes
the order-one term $+1$.

## 1. Inputs and independent one-point estimates

Use the Riemann–von Mangoldt count with $O(\log(2+t))$ remainder, and the RH prime
number theorem $\psi(x)=x+O(\sqrt x\log^2 x)$ for $\psi(x)=\sum_{k\le x}\Lambda(k)$.
For a compact real weight $W$ supported where $y=\log N+u>0$, take
$h(t)=\int W(u)\cos(ty)\,du$. With sufficient piecewise smoothness for decay
$O((1+|t|)^{-2})$ on fixed horizontal strips, the explicit formula reads

$$
2\sum_{\gamma>0}h(\gamma)=
\int W(u)\left(e^{y/2}-\frac{e^{-5y/2}}{1-e^{-2y}}\right)du
-\sum_{k\ge2}\frac{\Lambda(k)}{\sqrt k}W(\log(k/N)).
$$

This is the even compact-frequency form of [Guinand–Weil, Lemma 4 in Carneiro–Milinovich](https://arxiv.org/pdf/2403.17803#page=5).
The gamma integral follows from [DLMF 5.9.16](https://dlmf.nist.gov/5.9.E16).
Use angular Fourier frequencies. The two poles give $2\cosh(y/2)$ and the gamma term
subtracts $e^{-y/2}/(1-e^{-2y})$. In particular the positive-zero sum is multiplied by two.

Write $D_n=\sum_i d_n(\gamma_i)$. For $X<n\le 2X+2$, apply this identity with
$N=n$ and $W(u)=H f_2(Hu-(1-n/H))$.
Here $f_2(v)=(1-|v|)_+$. The coefficient at $n$ is exactly one after normalization
because $f_2(n/H-1)=n/H$. The nearest right neighbor is displaced by
$H/n+n/H-1+O(X^{-1})\ge1-O(X^{-1})$ and the left neighbor is farther.
The normalized contribution of all other integers is $O(L/X)$. The pole contributes
$1+O(X^{-1})$ and unit-interval counting bounds the omitted zero tail by $O(L/\sqrt X)$.
Consequently $D_n=1-\Lambda(n)+O(L/\sqrt X)$. This argument needs no pair estimate.

### Recenter the frequency window

Put $B_n=2n^{-1/2}\sum_i m_n(\gamma_i)\cos(\gamma_i\log n)$ and
$\sigma_n=(-1)^n$. For sequences indexed by this block, use the root mean square
$\|a\|_2=(X^{-1}\sum_{X<n\le2X+2}|a_n|^2)^{1/2}$. We claim

$$
\|B-(1-\sigma-\Lambda)\|_2\ll L^{-1},\qquad \|B\|_2+\|D\|_2\ll\sqrt L .
$$

Write $b(v)=(2\pi)^{-1}\int\beta(s)e^{isv}\,ds$ and $h_n=n/K\asymp L^4$.
Let $F_n(v)=(2\pi)^{-1}\int m_n(ns)e^{isv}\,ds$.
For an integer $j$ evaluate the two inward edge integrals by $s=\pm(\pi-t/h_n)$.
Since $\sin(\pi j)=0$, this gives exactly

$$
 F_n(j)=\mathbf1_{j=0}-(-1)^j b(j/h_n)/h_n .
$$

We only use this formula at integers. Away from the integers both sine and cosine
terms occur in the edge correction.
In the compact formula take $W(u)=nF_n(nu)\chi(nu/X^{1/10})$, with a fixed even
smooth cutoff $\chi$ equal to one on $[-1,1]$ and zero outside $[-2,2]$.
All discarded tails are negligible to any fixed power. Indeed integration by parts in
the inverse transform gives $|F_n^{(j)}(v)|\ll_{j,A} L^{O_A(1)}(1+|v|)^{-A}$,
since the original multiplier is smooth even at the edges. Integrating the cut-off
tail twice more against the zero phase supplies a factor $O((1+|t|/n)^{-2})$.
This justifies summing the approximation over all ordinates. The multiplier itself
vanishes well before $T$.

After division by $\sqrt n$ the smooth term is $1+O(X^{-3/4})$ since
$\int F_n=m_n(0)=1$ and the truncation has width $O(X^{-9/10})$ in $u$.
For $|j|\ll X^{1/10}$ replace $n\log(1+j/n)$ by $j$, using
$O(j^2/X)$ and $\sup|F_n'|\ll1$. Replacing the weight $\sqrt{n/(n+j)}$ by one
and shifting the cutoff cost at most the same order after summation. Thus

$$
B_n=1-\Lambda(n)+\sum_{j:n+j\ge2}(-1)^j\Lambda(n+j)b(j/h_n)/h_n+O(X^{-3/5}).
$$

All odd prime powers give $(-1)^j=-\sigma_n$. Within the truncated window there is
at most one power of two, whose contribution is $O(1/h_n)$. The rest is a rapidly
decaying tail. With $M_n=\sum_j\Lambda(n+j)b(j/h_n)/h_n$ this gives
$B_n=1-\Lambda(n)-\sigma_n M_n+O(L^{-4})$.

Apply the same compact identity with $W(u)=K b(Ku)\chi(nu/X^{1/10})$.
The same estimates, using $\int b=\beta(0)=1$, give

$$
M_n-1=-\frac{2}{\sqrt n}\sum_{0<\gamma_i\le2K}
 \beta(\gamma_i/K)\cos(\gamma_i\log n)+O(X^{-3/5}).
$$

For $g(x)=\sum\beta(\gamma_i/K)e^{i\gamma_i x}$ on any fixed-length interval,
$\int(|g|^2+K^{-2}|g'|^2)\ll KL^2$. To see this, smooth-majorize the interval,
expand, and sum the rapidly decaying transform in unit bins using
$O(L)$ ordinates per bin. The ordinates need not be separated. Apply the one-dimensional
Sobolev inequality on disjoint intervals of length $c/X$ around the separated points
$\log n$. This yields $\sum_n |g(\log n)|^2\ll XKL^2$.
It follows that $\|M-1\|_2\ll L\sqrt{K/X}=L^{-1}$. The second norm claim follows
from $\sum_{n\asymp X}\Lambda(n)^2\ll XL$.

Since $D_n=B_n+\sigma_n+O_{\rm rms}(L^{-1})$ and $\sigma_{n+2}=\sigma_n$, we have

$$
\frac1X\sum_{n\in I}D_nD_{n+2}
=1+\frac1X\sum_{n\in I}B_n B_{n+2}+O(L^{-1/2}).
$$

Indeed the linear terms $\sigma_n B_n$ and $\sigma_n B_{n+2}$ have mean
$O(L^{-1})$ by the one-point estimates, parity of all powers other than those of 2,
and the prime number theorem. Cauchy–Schwarz controls the errors. Neither product
has been estimated using positivity of the twin count.

## 2. Signed cancellation excluding nearby difference phases

In the $B$ product insert $\eta_X(n/X)$ at cost $O(L^{-1})$. The endpoint strips
have relative length $O(L^{-3})$, the one-point approximants are $O(L)$ and
the rms errors cost $O(L^{-1/2})$ or less globally.
More precisely on these strips the normalized squared norm of each $B$ is
$O(L^{-1}+L^{-2})$, which gives the asserted endpoint cost.

Expand by the cosine product formula. For ordinates $s,t$, one kernel after
Poisson summation in $n$ is a sum over $k\in\mathbb Z$ of integrals on $1<x<2$
with phase and amplitude

$$
\Phi_k(x)=s\log(Xx)\pm t\log(Xx+2)-2\pi kXx,\qquad
A(x)=\frac{2\eta_X(x)m_{Xx}(s)m_{Xx+2}(t)}{X\sqrt{x(x+2/X)}}.
$$

Only $s,t\ll X$ occur and $|A^{(j)}|\ll_j X^{-1}L^{4j}$. Both frequencies
on the support have a gap $K$ from the respective edges $\pi Xx,\pi(Xx+2)$.
For $k\ne0$ this gives $|\Phi_k'|\gg |k|X/L^4$ and all higher derivatives
are $O_j(X)$. Integration by parts $r$ times gives at most
$O_r(X^{-1}(L^8/(|k|X))^r)$ per integral. Thus the nonzero aliases contribute
$o(L^{-1})$ even after summing $O(X^2L^2)$ ordered pairs. This is where the
smooth gap at each edge matters.

For $k=0$, set $\theta=s\pm t$. Apart from a constant the phase is
$\theta\log x\pm t\log(1+2/(Xx))$. The second term and all its fixed derivatives
are $O_j(1)$. Thus the zero mode for $|\theta|>L^6$ is
$O_r(X^{-1}(L^4/|\theta|)^r)$. At most $O(XL^2)$ pairs occupy each unit
$\theta$-interval. Summing gives $O_r(L^{8-2r})$, so $r=6$ suffices.
For $s+t\le L^6$ there are only $O(L^{14})$ pairs, each of size $O(X^{-1})$.
All the sum-frequency contribution is therefore negligible. Restoring the
nonzero modes for the retained near pairs costs the same negligible error.

## 3. Diagonals and the sign

The same-index term of the surviving difference phase is
$-J+O(L^{-1})$. In fact replacing $m_n m_{n+2}$ by $\mathbf1_{\gamma\le\pi n}$
costs $O(KL/X)=O(L^{-3})$ per row by counting. Riemann–von Mangoldt and
partial summation then give, uniformly,

$$
\frac{2}{\sqrt{n(n+2)}}\sum_{0<\gamma_i\le\pi n}
 \cos\big(\gamma_i\log(1+2/n)\big)
=\frac1\pi\int_0^\pi\log(ns/(2\pi))\cos(2s)\,ds+O(L/X)
=-J+O(L/X).
$$

The constant-in-$s$ log term integrates to zero. The remaining integral is
evaluated by parts. Removing the endpoint taper on this bounded term costs
$O(L^{-3})$.

The original same-index diagonal is $-C_*+O(L/\sqrt X)$, as in §§25–26 of
the manuscript. Here are the details needed for that input. Its difference term has
$z_n=H\log(1+2/n)-2/H>2$. Riemann–von Mangoldt reduces the weighted zero
sum to the integral with kernel $\operatorname{sinc}^4(v/2)$ and density
$\log(Hv/(2\pi))/(2\pi)$. The leading multiple of $\log H$ vanishes by
$f_4(z_n)=0$. The cosine transform of $\log v$ on the positive half-line
is $-\pi/(2|\omega|)$ off zero, by exponential damping and differentiation of
the gamma integral. Thus the row is
$-H(2\sqrt{n(n+2)})^{-1}\int f_4(y)/(z_n-y)\,dy+O(L/X)$.
The integral is Lipschitz down to 2 by cubic vanishing of $f_4$. Riemann summation
gives $-C_*$.

For the sum phase, $Y_n=\exp(\lambda_n+\lambda_{n+2})\asymp X^2$ are separated
by $\gg X$. Apply the compact identity with $W(u)=H f_4(Hu)$ at $Y_n$.
The continuum integral with $dy$ instead of $d\psi(y)$ cancels the leading pole.
For $E(y)=\psi(y)-y$ set $G(Y)=\int H f_4(H\log(y/Y)) y^{-1/2}dE(y)$.
Differentiation and integration by parts give
$|G|+X|G'|\ll\int_{-2}^2 |E(Ye^{v/H})-E(Y)|\,dv$.
For bounded $v$ the integral of the squared increment over $Y\asymp X^2$ is
$O(X^3 L^2)$ by the classical explicit formula. Indeed after dividing by
$\sqrt Y$ the zero coefficients have modulus
$O(\min(H^{-1},(1+|\gamma|)^{-1}))$. In the variable $\log Y$ use a smooth
majorant and count unit bins as above, giving squared norm $O(L^2/H)$,
including the tails by convergence in mean square. Returning to $Y$ gives the bound.
Sobolev on disjoint intervals of length $cX$ yields
$\sum_n|G(Y_n)|^2\ll X^2 L^2$. The normalized sum phase therefore costs
$O(L/\sqrt X)$. Tails above $H^2$ in these two same-index sums cost
$O(L/H^3)$ by decay.

Combining the two diagonal evaluations with the signed cancellations gives
$O_X=1+C_*-J+P_X+O(L^{-1/2})$.

## 4. What remains

Only the signed short difference sum $P_X$ remains. Its pairs are close in **absolute**
height on a polylogarithmic scale, which contains many mean spacings. In particular
no simplicity or local-spacing hypothesis removed the unequal labels at equal heights.
A strict excess above $J-2$ is still open. The one-point calculation also gives
$P_X+2-J=X^{-1}\sum_{X<p\le2X,\ p+2\ {\rm prime}}\log p\log(p+2)+o(1)$.
This last line checks the normalization. Using it to assert a strict positive margin
would assume exactly the missing lower density.

The reduction error tends to zero, but is larger than the error in the original
sparse-success criterion. It transfers a fixed strict margin, not an arbitrarily
small excess. The constants do not refer to the minor-arc remainder of the
fourth-moment filter.

For the two original branches separately, see [Opposite logarithmic terms](FMZShiftTwoPhases.md).

## 5. A power-saving variant

One can trade a broader gap band for a polynomial error. Set $K=X^{4/5}$, take
endpoint layers of relative width $X^{-1/5}$, and keep $|\gamma_i-\gamma_j|\le X^{1/4}$.
Use a smooth cutoff on $|nu|\le 2X^{1/4}$ in the explicit formula. Then

$$
 O_X=1+C_*-J+P_X^{\rm wide}+O(X^{-1/10}L^{3/2}).
$$

Indeed, the support scale in the inverse transform is $h_n\asymp X^{1/5}$,
so repeated integrations still give arbitrary power decay beyond the new cutoff.
The Taylor and prime-weight errors are $O(X^{-1/4}L)$, and powers of two cost
$O(X^{-1/5})$. The rms estimate for $M-1$ becomes $O(LX^{-1/10})$.
The endpoint squared cost is $O(X^{-1/5}L^2)$. In the Poisson estimates each
nonzero-mode integration costs $O(X^{-3/5}/|k|)$, while the zero-mode tail costs
$O_r(L^2 X^{1/4-r/20})$, with $r=10$ sufficient. The small sum phases cost
$O(X^{-1/2}L^2)$ and the diagonal edge replacement costs $O(X^{-1/5}L)$.
This proves the stated error, with a different multiplier and gap set.
