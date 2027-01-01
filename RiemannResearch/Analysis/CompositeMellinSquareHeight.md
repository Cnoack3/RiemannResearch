# Recovering the width-zero count from actual zeta ordinates

**Paper proofs.** The original `screenedTrace X 0 T` recovers the dyadic twin count by nearest-integer rounding at $T=X^2$ for all sufficiently large $X$. A count-weighted average over $[X^2,2X^2]$ recovers it by taking the floor. Both results are unconditional. The analytic estimates here are separate from the Lean argument at `height X`.

## The packet and its spacing

Let $X\ge6$, $D=\#\operatorname{twinSites}(X)$, $A=\#\operatorname{screened}(X,0)$, and

$$
\mathcal P=\{p>3:p,\ p^2-2\text{ prime},\ X<p^2-2\le2X\},
\qquad K=\#\mathcal P=A-D.
$$

Every proper factor pair allowed at width zero has equal factors. A composite survivor is therefore a square with prime root, since a proper divisor of a composite root would yield an unequal pair. Conversely every prime square with root above three passes. Such squares are $1\bmod24$ and a screened start is $5\bmod6$, so only the right endpoint can be a square. The imbalance is $+1$ at each such start and zero elsewhere on the screen. All the error is confined to $23\bmod24$. Chebyshev's bound gives $K\log X\le2\vartheta(\sqrt{2X+2})\ll\sqrt X$.

Write $N(T)$ for `Ncount 0 T`. We count every positive ordinate $\gamma\le T$ with its multiplicity. For $N(T)>0$, put

$$
\lambda_p=\log\frac{p^2}{p^2-2},\quad
P(t)=\sum_{p\in\mathcal P}e^{it\lambda_p},\quad
M(T)=\frac{1}{N(T)}\sum_{0<\gamma\le T}|P(\gamma)|^2,\quad
H(T)=A-M(T).
$$

Here $H(T)$ is `screenedTrace X 0 T`. For $p<q$ the relevant frequency is exactly

$
\lambda_p-\lambda_q=
\log\left(1+\frac{2(q^2-p^2)}{(p^2-2)q^2}\right).
$

In particular the ratio is strictly between one and two, so no integer prime power supplies a Landau main term. Expanding the square gives the exact signed error

$
H(T)-D=-\frac{2}{N(T)}\sum_{\substack{p,q\in\mathcal P\\p<q}}
\sum_{0<\gamma\le T}\cos\big(\gamma(\lambda_p-\lambda_q)\big).
$

If $A_r,D_r$ denote the screen and twin counts of starts in class $r\bmod 24$, then $H_r(T)=A_r-\mathbf 1_{r=23}M(T)$. Thus $\sum_{r=0}^{23}H_r(T)=H(T)$ and $H_r(T)-D_r=\mathbf 1_{r=23}(H(T)-D)$. The only possible start classes are $5,11,17,23$. The last class can contain genuine twins too.

The frequencies obey $0<\lambda_p\le2/X$. Throughout the root interval the magnitude of the derivative of $\log(y^2/(y^2-2))$ is $4/(y(y^2-2))\ge X^{-3/2}$. Hence distinct frequencies are separated by at least $\delta=X^{-3/2}$. The cases $K=0,1$ give $H(T)=D$ exactly at every positive-count height.

At the repository height $X^5$, the existing `screened_error` theorem and $\vartheta(y)\le y\log 4$ give the explicit, unconditional estimate for all sufficiently large $X$

$
|H(X^5)-D|\le 3(K/X)^2\le
\frac{12(\log 4)^2(2X+2)}{X^2\log^2X}
\le\frac{36(\log 4)^2}{X\log^2X}.
$

## A uniform estimate for the original trace

For $T$ sufficiently large, uniformly in $X$,

$$
\boxed{\quad |H(T)-D|\ll_r K\left(\frac{X^{3/2}}{T}+X^{-r}\right).\quad}
\tag{1}
$$

One may take $r=2$ unconditionally, or any fixed integer $r\ge2$ under RH. Dirichlet GRH suffices via the zeta case. No estimates in growing conductors enter.

To prove (1), put $F=|P|^2-K$. The [Montgomery–Vaughan mean value estimate, Corollary 2, (1.8)](https://personal.science.psu.edu/rcv4/personal/Publications/s2-8-1-73.pdf) gives, for $U>0$,

$$
\left|\int_0^U F(t)\,dt\right|\ll K/\delta,\qquad
\int_0^U |P^{(j)}(t)|^2\,dt
\ll (U+\delta^{-1})K(2/X)^{2j}.
$$

Leibniz's rule and Cauchy–Schwarz give $\int_0^T |F^{(r)}|\ll_r (T+\delta^{-1})K X^{-r}$. Direct expansion gives $\|F^{(j)}\|_\infty\le K^2(2/X)^j$.

For $t\ge a=2\pi$ write $N(t)=L(t)+Q(t)$ with

$$
L(t)=\frac{t}{2\pi}\log\frac{t}{2\pi e}+\frac78,\qquad
Q(t)=O(\log t),\qquad Q(t)=S(t)+O(1/t)
$$

almost everywhere, where $S$ is the usual argument term. We use $Q=O(\log t)$ also at endpoints, with full multiplicities. The [Riemann–von Mangoldt bound](https://arxiv.org/abs/2107.06506) and [Brent–Platt–Trudgian, §2, Lemma 2 and (10)](https://arxiv.org/pdf/2009.13791) supply these estimates and a primitive $S_1$ of $S$ of size $O(\log t)$. Under RH, [Carneiro–Chirre](https://arxiv.org/abs/1702.04099) give successive normalized primitives $S_j'=S_{j-1}$, $S_0=S$, with $S_j=O_j(\log t)$ for fixed $j$. Their normalization matters when iterating.

Partial summation against $L'(t)=(2\pi)^{-1}\log(t/(2\pi))$ bounds $\int_a^T F\,dL$ by $O(K\delta^{-1}\log T)$. The remaining integral is

$$
\int_{(a,T]}F\,dQ
=[FQ]_a^T-\int_a^T F'(t)S(t)\,dt
+O\left(\int_a^T |F'(t)|\frac{dt}{t}\right).
$$

Integrate the middle term by parts $r-1$ times using the primitives above. The boundaries, the displayed error and the finitely many zeros up to $a$ together cost $O_r(K^2\log T)$. The final integral costs $O_r((T+\delta^{-1})K X^{-r}\log T)$. Divide by $N(T)\asymp T\log T$ and use $K\ll\delta^{-1}$ and $H-D=-\sum_{\gamma}F(\gamma)/N(T)$, where the sum runs over the cutoff. This proves (1).

| Height | Upper bound for the absolute error | Hypothesis |
| --- | --- | --- |
| $X^2$ | $O(1/\log X)$ | Unconditional |
| $X^3\log X$ | $O(1/(X\log^2 X))$ | Unconditional |
| $X^5$ | $O(1/(X^{3/2}\log X))$ | Unconditional |
| $X^5$ | $O(1/(X^3\log X))$ | RH with $r=4$ |

In particular $T\log X/X^2\to\infty$ suffices for nearest-integer recovery.

## A one-sided average and the sign of individual responses

The difference of squares enters through a **difference of logarithmic ratios**. For $u=|\lambda_p-\lambda_q|>0$ put $C_U(u)=\sum_{0<\gamma\le U}\cos(u\gamma)$. Applying the same integrations by parts to $\cos(ut)$ gives, for $0<u\le2/X$,

$$
C_U(u)=\frac{\log(U/(2\pi))\sin(Uu)-\operatorname{Si}(Uu)}{2\pi u}
+O_r((1+Uu^r)\log U).
\tag{2}
$$

The main term is the integral against $L'$ from $0$ to $U$, with the bounded lower interval absorbed in the error. Here $\operatorname{Si}(v)=\int_0^v(\sin t)/t\,dt$. In particular $C_{c/u}(u)/N(c/u)\to\sin(c)/c$ as $u\to0$ for fixed $c>0$. The choices $c=\pi/2,3\pi/2$ have opposite signs. Coefficients of one sign do not ensure a common sign for the off-diagonal sum at arbitrary heights.

Write $\langle f\rangle_T=T^{-1}\int_T^{2T} f(U)\,dU$. For $T=X^2$ and $r=2$, uniformly over $\delta\le u\le 2/X$,

$$
\langle C_\cdot(u)\rangle_T=-\frac{1+o(1)}{4u}.
$$

Indeed, averaging the sine endpoint by parts costs $O(\log T/(Tu^2))$, and [the sine integral](https://dlmf.nist.gov/6.12) equals $\pi/2+O(1/(Tu))$ on this interval. Relative to $1/u$, the errors in (2) and the averaging cost are $O_r(u(1+Tu^r)\log T+\log T/(Tu))=o(1)$. Under RH this also works at $T=X^5$ with $r=5$.

Every ordered off-diagonal pair has coefficient $+1$. Consequently

$$
\frac{\langle NH\rangle_T}{\langle N\rangle_T}
=D+\frac{1+o(1)}{4\langle N\rangle_T}
\sum_{\substack{p,q\in\mathcal P\\p\ne q}}\frac{1}{|\lambda_p-\lambda_q|}.
$$

The excess is positive for $K\ge2$, zero otherwise, and uniformly $o(1)$ by (1). Taking the floor gives $D$ for all sufficiently large $X$. The average can be formed by weighting each ordinate by the length of $[T,2T]\cap[\gamma,\infty)$, so this requires only ordinates up to $2T$.

**A lower bound from two windows.** Write $B(T)=\langle NH\rangle_T/\langle N\rangle_T$. The uniform estimates also apply at $2T$, and $\langle N\rangle_{2T}/\langle N\rangle_T\to2$. Thus

$$
3B(2T)-2B(T)
=D-\frac{1+o(1)}{8\langle N\rangle_T}
\sum_{\substack{p,q\in\mathcal P\\p\ne q}}\frac{1}{|\lambda_p-\lambda_q|}.
$$

At $T=X^2$, this signed combination lies in $(D-1,D]$ for all sufficiently large $X$, including the empty and singleton cases. Its ceiling equals $D$, and its strict positivity is equivalent to $D>0$. This uses ordinates only up to $4X^2$.

## A lower bound with nonnegative weights at smaller height

The spacing $\delta=X^{-3/2}$ permits a shorter observation range if we change the weights. The following proof uses only $Q(t)=O(\log t)$ from the zero count. Set

$
h=2/\delta,\qquad k=\lceil\log X/\log 2\rceil,\qquad
w(t)=\left(\frac{\mathbf 1_{[-h,h]}}{2h}\right)^{*k}(t-2kh).
$

This is a deterministic $k$-fold convolution. It is a probability density supported on $[kh,3kh]$. Its supremum is at most $1/(2h)$ and its total variation is at most $1/h$, since convolution with a probability density cannot increase either quantity. Put $a(t)=2\pi w(t)/\log(t/(2\pi))$ on that interval and zero elsewhere. The total weight and Fourier response over the actual ordinates follow from

$
\begin{aligned}
\sum_{\gamma>0}a(\gamma)e^{iu\gamma}
&=\int a(t)e^{iut}\,dL(t)+\int a(t)e^{iut}\,dQ(t)\\
&=e^{2ikhu}\left(\frac{\sin(hu)}{hu}\right)^k
   +O(h^{-1}+|u|).
\end{aligned}
$

At zero the sinc factor means one. Indeed the first integral is the Fourier transform of $w$. In the second, integrate by parts. The endpoint terms vanish, and the error is at most a constant times $\log(kh)$ times $\operatorname{Var}(a)+|u|\int a$. The decreasing multiplier on the support gives $\operatorname{Var}(a)\ll1/(h\log(kh))$ and $\int a\ll1/\log(kh)$. Thus $Z=\sum_\gamma a(\gamma)=1+O(1/h)>0$ for large $X$. For $\delta\le |u|\le 2/X$ the sinc power has modulus at most $2^{-k}\le1/X$, so the normalized real response is uniformly $O(1/X)$.

To fix its sign, mix in a small proportion of low ordinates. Define $\eta=(\log X)/X$ and

$
b_\gamma=(1-\eta)\frac{a(\gamma)}{Z}
 +\eta\frac{\mathbf 1_{\{0<\gamma\le X/4\}}}{N(X/4)},\qquad
J_X=A-\sum_{\gamma>0} b_\gamma |P(\gamma)|^2 .
$

For large $X$ the weights are nonnegative and sum to one. The second group has $\cos(u\gamma)\ge 1-1/8=7/8$ at every frequency difference. Thus on every off-diagonal pair the mixed real response is at least $7\eta/8-O(1/X)>0$ and at most $\eta+O(1/X)$. The one-sign packet gives

$
0\le D-J_X\ll K(K-1)\frac{\log X}{X}\ll\frac1{\log X}.
$

Consequently $\lceil J_X\rceil=D$ and $J_X>0\iff D>0$ for all sufficiently large blocks. This **weighted** lower bound uses only ordinates up to $3kh=O(X^{3/2}\log X)$, unconditionally. It gives no lower bound on the frequency of positive blocks.

## A different readout at low height

If $0<T\le\pi X/4$ and $N(T)>0$, every off-diagonal cosine is nonnegative. Thus $H(T)\le D$. Also $1-\cos v\le v^2/2$ gives

$$
0\le K^2-M(T)\le 2K^2T^2/X^2,\qquad
0\le K-\sqrt{M(T)}\le 2KT^2/X^2.
$$

The second bound follows by division by $K+\sqrt{M(T)}$ when $K>0$, and the empty packet is immediate. For any fixed positive-count height, or even $T=O(X^{3/4})$ with $N(T)>0$, it follows that $D=A-\lceil\sqrt{M(T)}\rceil$ eventually. This uses the square root of the mean power. The original low-height trace can severely underestimate $D$.

For a single real sample, $0\le K-\Re P(t)\le 2Kt^2/X^2$. Since $K\le X$, the simple sufficient condition $2T^2<X$ gives both ceiling formulas, including $D=A-\lceil\Re P(\gamma)\rceil$ for any one actual occurrence $0<\gamma\le T$. At zero, $P(0)=K$ identically. The observations still use the arithmetic imbalance weights.

All these identities determine an integer which may be zero. In particular, the positive bias of the averaged trace can occur in a block with no twins if $K\ge2$. Proving that the recovered count is positive for arbitrarily large $X$ remains the cofinal crossing problem.
