# A prime correlation estimate sufficient for positive-gap PCC

This is a conditional paper argument under RH. Its arithmetic input (H)
below is **open**. All zero sums count occurrences, with no simplicity,
GUE or pair-correlation assumption. The [comparison profiles](FZPairDilation.md)
motivate the direction of the estimate.

## A test that distinguishes the profiles

Use $L=\log T$ and the normalized Selberg integral

$$
j_T(b)=\frac{T}{L^2}\int_1^{T^b}
  \left(\psi(x+x/T)-\psi(x)-x/T\right)^2\frac{dx}{x^2}.
$$

If Montgomery's Cauchy-weighted form factor has the full limiting measure
$\tfrac12\delta_0+f(x)\,dx$ on the positive half-line, with continuous
$f$ as in the comparison note, [Baluyot, Theorem 1.2(A),(C)](https://sieg-baluyot.github.io/alternativehyp.pdf)
gives $j_T(b)\to\int_0^b f(x)\,dx$ at each $b>0$. These measures
satisfy his tail integrability condition. To see that the normalization
matches the raw spectrum, let $U_T=|\sum_{0<\gamma\le T}e^{ixL\gamma}|^2/D_T$
where $D_T=TL/(2\pi)$. Termwise,

$$
F_T=(L e^{-2L|\cdot|})*U_T,\qquad
U_T=F_T-F_T''/(4L^2).
$$

Here $F_T$ uses $4/(4+(\gamma-\gamma')^2)$. Hence full vague convergence
of the raw even measures gives the same weighted limit by approximation
of the identity. For compact tests use local boundedness of the raw
masses and $U_T=O(TL)$ beyond distance two from the support. Conversely,
the second identity gives the raw limit first on smooth compact tests
by two integrations by parts and then on continuous compact tests by
positivity. The origin receives half the common atom on restriction by
even symmetry.

Already $\limsup j_T(3/2)\le1$ would exclude every displayed nontrivial
profile as a **full** limit. On $[1,3/2]$ the dilation correction is
$a(x-1)/2$, giving excess $a/16$ by
[the checked integral](../Analysis/FZPairDilation.lean) `Dilation.first_interval`.
The third-scale prediction is $17/16$ for $j_T(3/2)$, and the
three-harmonic prediction is $1+3/32$. The averaged profile has even
larger excess of more than $0.3927$ by its certificate. In contrast,
$\int_1^2 C(x)\,dx=0$ for the one-frequency dilations, since each of
the two constituent tents has the same weighted half-mass. Thus
$j_T(2)$ alone misses them. This use of the full-limit theorem does
not assume it applies along arbitrary subsequences. The next argument
addresses the actual height limit.

## Independent arithmetic input

Set $a_m=\Lambda(m)-1$ for $m\ge1$, with $\Lambda$ the von Mangoldt function. For every fixed $0<\eta<1$ suppose, uniformly
for integers $0\le r\le P\le M$ with $r\le M^{1-\eta}$, that

$$
\tag{H}
\sum_{d=1}^r\sum_{P<m\le M} a_m a_{m-d}
\ \le\ -\frac{M-P}{2}\log(r+1)+o_\eta(M\log M).
$$

This asks for an upper bound on a signed sum over ordinary shifts,
with a sharp negative term when $r$ grows polynomially. There are no
zeros, triangular weights or limits of gap measures in (H).
One estimate for each fixed shift gives no uniform control over the
growing sum. Independence here means a separate arithmetic target.
No assertion of logical independence from PCC is needed.

**Conditional conclusion.** Under RH, (H) implies positive-gap PCC at
every fixed width. It also gives the conjectured dyadic limit at every
fixed radius.

## From the shift sum to upper bounds on variance increments

Put $W(X,T)=\int_1^X(\psi(x+x/T)-\psi(x)-x/T)^2\,dx$. For $T\le X\le T^B$
with fixed $B>1$, take $N=\lfloor X\rfloor$ and $K=\lfloor N/T\rfloor$.
Expanding each square by its larger offset gives the exact identity

$$
\begin{aligned}
U&=\sum_{n=1}^N\left(\sum_{i=1}^{\lfloor n/T\rfloor}a_{n+i}\right)^2\\
 &=\sum_{j=1}^K\left(\sum_{P_j<m\le M_j}a_m^2+
       2\sum_{d=1}^{j-1}\sum_{P_j<m\le M_j}a_ma_{m-d}\right),\\
P_j&=\lceil jT\rceil+j-1,\qquad M_j=N+j .
\end{aligned}
$$

Indeed the new term with offset $j$ enters for $n\ge\lceil jT\rceil$
and $m=n+j$. Apply (H) with $\eta=1/(2B)$, since
$j\le N/T\le N^{1-1/B}$. The prime number theorem and partial summation
give $\sum_{m\le y}a_m^2=y\log y+o(y\log y)$. Taking differences gives
$(M_j-P_j)\log M_j+o(N\log N)$ uniformly, since
$P_j\log(M_j/P_j)=O(N)$. Thus

$$
U\le\sum_{j=1}^K (N-jT+O(1))\log((N+j)/j)+o_B(NK L).
$$

Replacing the logarithm by $L$ costs $O(NK)$, using
$\sum_{j\le K}\log(N/(jT))=O(K)$ and $j/N\le1/T$.
The coefficient sum is $NK-TK(K+1)/2+O(K)=N^2/(2T)+O(N)$.

On each cell $[n,n+1)$ the error between the real increment and the
discrete centered sum is bounded by
$2+\Lambda(n+\lfloor n/T\rfloor+1)+\Lambda(n+\lfloor n/T\rfloor+2)$.
Each index map is injective, so including the whole last cell yields
$\sqrt W\le\sqrt U+O(\sqrt{N\log N})$. It follows that

$$
W(X,T)\ll_B X^2 L/T,\qquad
W(X,T)\le(1/2+o_{B,\epsilon}(1))X^2 L/T
\quad (T^{1+\epsilon}\le X\le T^B)
$$

where the first estimate holds throughout $[T,T^B]$.
Integrate by parts, retaining
$[W(x,T)/x^2]_{T^a}^{T^b}+2\int_{T^a}^{T^b}W(x,T)x^{-3}\,dx$.
After multiplication by $T/L^2$ the endpoint contribution is
$O_B(1/L)$. Use the coarse bound on $[1,1+\epsilon]$ in the exponent
variable, then let $\epsilon\downarrow0$. This proves

$$
\tag{U}
\limsup_{T\to\infty}[j_T(b)-j_T(a)]\le b-a
\qquad(1\le a<b).
$$

## Why a one-sided upper bound suffices

We give the lower estimate used here to prevent a persistent deficit.
For fixed $B>1$, under RH,

$$
\tag{L}
\int_0^B(1-v/B)\,dj_T(v)\ge (B-1)/2+o_B(1).
$$

Put $h=\tfrac12\log(1+1/T)$, $A=B L$ and
$w(y)=(1-|y|/A)_+$. Sum over ordinates of both signs, with symmetric
cutoffs. Write

$$
C(t)=\sum_\gamma\frac{e^{i\gamma t}}{i\gamma},\quad
Z(y)=C(y+h)-C(y-h)=\sum_\gamma b_\gamma e^{i\gamma y},\quad
b_\gamma=2\sin(h\gamma)/\gamma.
$$

The first function is odd and the second even. By Fourier transformation
of the tent, with $\operatorname{sinc}(t)=\sin t/t$,

$$
\int_0^A w |Z|^2
=\frac A2\sum_{\gamma,\gamma'} b_\gamma b_{\gamma'}
\operatorname{sinc}^2\left(\frac A2(\gamma-\gamma')\right).
$$

For rigor, [Riemann–von Mangoldt](https://arxiv.org/abs/2107.06506)
gives $O(\log(2+|t|))$ occurrences per unit interval at $t$ and
$|b_\gamma|\ll h/(1+h|\gamma|)$. The double sum converges absolutely
by $2|bb'|\le b^2+(b')^2$ and the summable squared kernel.
This gives weighted $L^2$ convergence of the finite sums, identified
almost everywhere with the symmetric explicit formula.

The indexed diagonal has $\sum b_\gamma^2\sim2hL$. Indeed on the
positive side, changing variables to $z=h\gamma$ gives the leading
term $(2h/\pi)\log(1/h)\int_0^\infty\operatorname{sinc}^2 z\,dz$,
where the integral is $\pi/2$. The count asymptotic gives this first
on compact $z$ intervals, and the tail $z>R>1$ is
$O(h(\log(1/h)+\log R+1)/R)$ by dyadic summation.

To control opposite signs of the coefficients, write
$d=\gamma-\gamma'$, $v_\gamma=(1+h|\gamma|)^{-1}$.
Differentiation when $h|d|\le1$, and the size bound otherwise, give

$$
|b_\gamma-b_{\gamma'}|
\ll h\min(1,h|d|)(v_\gamma+v_{\gamma'}).
$$

Use $bb'\ge-(b-b')^2/2$ off the indexed diagonal.
For fixed $\gamma$, the sum over $\gamma'$ of
$\min(1,h^2d^2)\operatorname{sinc}^2(Ad/2)$ is
$O(h A^{-2}\log(2+|\gamma|+1/h))$. Up to $1/h$ each term is at most
$4h^2/A^2$, and beyond $1/h$ use $4/(A^2d^2)$ on dyadic shells.
The total possible negative contribution inside the double sum is at most

$$
O\left(\frac{h^3}{A^2}\sum_\gamma v_\gamma^2
   \log(2+|\gamma|+1/h)\right)=O_B(h^2)
$$

by the same unit counts. Thus $\int_0^A w|Z|^2\ge(B+o_B(1))hL^2$.

The endpoint near zero matters. For $t>0$ almost everywhere the
[symmetric explicit formula, equation (2.1)](https://arxiv.org/pdf/1410.7015)
gives

$$
\begin{aligned}
C(t)&=E(t)-\xi(t)+R(t),\\
E(t)&=-e^{-t/2}\left[\log(2\pi)+\tfrac12\log(1-e^{-2t})\right],\\
\xi(t)&=e^{-t/2}(\psi(e^t)-e^t),\\
R(t)&=\sum_\gamma e^{i\gamma t}\left((i\gamma)^{-1}-(1/2+i\gamma)^{-1}\right).
\end{aligned}
$$

The remainder is absolutely convergent and its increment over $2h$ is
$O(hL^2)$ by splitting at $1/h$. Since $C(t)=\tfrac12\log(1/t)+O(1)$
as $t\downarrow0$, oddness and $y=hv$ give
$\int_0^h w|Z|^2=hL^2+O(hL)$, using square integrability of
$\log(1-v^2)$ on $(0,1)$.

For $h<y<A$ let $t=y-h$ and $x=e^t$. Then $Z(y)$ differs from
$-x^{-1/2}(\psi(x+x/T)-\psi(x)-x/T)$ by

$$
E(t+2h)-E(t)+R(t+2h)-R(t)+(e^h-1)\xi(t+2h).
$$

The error's unweighted $L^2$ norm is $O_B(\sqrt h+hL^{5/2})=o(\sqrt h L)$.
For this use $|E'(t)|\ll1/t$ and
$\int_0^\infty\log^2(1+2h/t)\,dt=O(h)$, together with the usual RH
estimate $\xi(t)\ll(1+t)^2$. The reverse triangle inequality and
$w(t)\ge w(t+h)$ now give a lower bound $(B-1+o_B(1))hL^2$ for the
weighted arithmetic square integral on $0\le t\le A$.
Since $dt=dx/x$ and $Th\to1/2$, this proves (L).

## Recovering every fixed width

For $0\le v\le1$, $j_T(v)\to v^2/2$ by the Gallagher–Mueller estimate
recorded in [Carneiro et al., (1.2)](https://arxiv.org/pdf/2108.09258).
So (U) gives the upper profile $m(v)=v^2/2$ there and
$m(v)=v-1/2$ above one. If $j_T(b)\le m(b)-\delta$ along a subsequence
for some fixed $b>1$, then for every fixed $b\le v\le B$,
(U) gives $\limsup j_T(v)\le m(v)-\delta$ on that subsequence.
Since $j_T(B)=O_B(1)$ and $j_T$ is increasing, Fubini and reverse Fatou give

$$
\limsup \frac1B\int_0^B j_T(v)\,dv
\le \frac{B-1}{2}+\frac{1}{6B}-(1-b/B)\delta .
$$

The integral on the left is the tent in (L) before taking the limit.
Choosing $B>b+1/(6\delta)$ contradicts (L). Thus $j_T(b)\to b-1/2$
for all fixed $b>1$. Under RH, [Carneiro et al., §1.2, (III) and (I)](https://arxiv.org/pdf/2108.09258)
give positive-gap PCC. Their (II) and the subunit formula also yield
the full reference measure, hence convergence of the raw triangular
moments and all fixed dyadic losses by the normalization argument above.

**What remains.** (U) is a one-sided reformulation once the lower
argument and the external equivalences are used. The proposed separate
research task is (H), a uniform signed estimate for truncated shifted
prime correlations. The derivation supplies no proof of (H) under RH.
