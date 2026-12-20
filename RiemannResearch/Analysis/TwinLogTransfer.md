# A two-sided logarithmic credit transfer at shift two

Source of the fifth-power proposal and simultaneous sieve idea — Christian Noack.
The starting modules are [TwinSieveGram](TwinSieveGram.lean) and
[TwinSignedRough](TwinSignedRough.lean). The new finite results are in
[TwinSurvivorSieve](TwinSurvivorSieve.lean) and [TwinLogTransfer](TwinLogTransfer.lean).
All Lean names below are in the OneOrdinate.MobiusScreen namespace.
The asymptotic deductions, optimality discussion, and the external sieve application
below are paper arguments. The distribution estimate in the last section is open.

## What the credit measures

Write $n=p+2$, with $p$ prime in $(x,2x]$, $x=(M-2)/2$.
Thus $M/2+1<n\le M$. Denote by $S$ the rows on which all prime
divisors of $n$ exceed $z$. Write $H_u(n)=\sum_{q\mid n,\,q\le u}\log(u/q)$,
where $q$ ranges over distinct primes. Take $0\le y_p\le1$ and put

$$
 V_p=1_S(p)\, y_p (1-H_u(n)/L)(1-\mu(n))/2,\qquad
 C=\sum_p V_p,\qquad T_y=\sum_{p:\,p+2\ {\rm prime}} y_p .
$$

Here and below $\log$ is natural. Assume

$$
 2\le z,\quad M\le z^5,\quad M\le z^2u,\quad
 L=3\log u-\log M>0,\quad \max(z,u)<n
$$

on the window. The last condition ensures that prime partners survive and pay no charge.
At the level of integer rounding, $M<(z+1)^5$ and $M\le(z+1)^2u$ also suffice
in this argument since all surviving factors are at least $z+1$.
The Lean statements use the two simpler inequalities displayed above.

Let $B$ be the composite rows of $S$ with $\mu(n)=-1$ and let $D_0$ be
the rows of $S$ with $\mu(n)=0$. The exact decomposition is

$$
 C=T_y-\frac1L\sum_{p\in B} y_p\log(M/n)
       +\frac12\sum_{p\in D_0}y_p(1-H_u(n)/L).
$$

Indeed there are at most four factors with multiplicity, hence precisely three
distinct prime factors on $B$. Each is at most $M/z^2\le u$. Thus
$H_u(n)=3\log u-\log n$, and the **whole vote** is $y_p\log(n/M)/L$.
There is no extra factor $1/2$ on these rows. The multiplier is in
$[-\log 2/L,0]$. This is the content of `survivor_neg_three`, `survivor_neg_charge` and `logVote_negative_exact`.
The rows with $\mu(n)=1$ vanish.

On $D_0$ each charge is at most $L/2$, since $2\log(u/z)\le L$.
Four distinct factors already give the sufficient bound $0\le H_u\le 2L$.
In fact $(M\le z^5)$ allows at most three distinct factors on $D_0$.
For $M\le z^4$ there are at most two and the entire last sum is nonnegative.
In the fifth-power proposal this gives the sharper one-sided pair of bounds

$$
 -\frac{\log 2}{L}\# B \le C-T_y \le \tfrac12\#D_0.
$$

The formally proved absolute bound works in both ranges. Each row in $D_0$
has a prime square divisor above the screen. The elementary union bound is
$\#D_0\le M\sum_{j>z}j^{-2}\le M/z$. The existing `square_tail`
improves this to $2M\log 4/(z\log z)$.

## A single population bound

For $2\le R\le z$ assume $R<p$ on the window. For odd squarefree $d\le R$ define

$$
 w_d(n)=\prod_{\ell\mid d}\left(\frac2\ell-
 1_{\{n\equiv 0,2\pmod\ell\}}\right), \quad
 G=\sum_{d\le R} w_d(\varnothing)
$$

with zero weight on other indices. Here the empty value uses no hits.
On $S$ the sum of weights equals $G$. The two forbidden classes are distinct
at every odd prime. At each such prime the centered factor has mean zero
and second moment $(2/\ell)(1-2/\ell)$. Thus the mean of $w_dw_e$ over
a period $de$ vanishes unless $d=e$, and the sum of diagonal means is at most $G$.
The empty values give $G\ge(\log R)^2/64$ by the divisor mass estimate.

The Lean implementation takes $Q=R!+1$. Every $k$ with $2\le k\le R$
divides $Q-1$. The forms $n,Q^2n-2$ therefore have the same hits as
$n,n-2$ on all rows under consideration. The existing complete-mean
proof only needs the absence of prime factors of $Q$ up to $R$.
The injection is $p\mapsto i=p+1$, hence $i+1=n$.
This construction avoids evaluating a factorial or enumerating residues.

Bound the incomplete part of each mean by $2de$ using $|w_dw_e|\le1$.
The square majorant summed up to $M$ yields

$$
 \#S\,G^2\le MG+2\left(\frac{R(R+1)}2\right)^2,\qquad
 \#S\le U(M,R)=\frac{64M}{\log^2R}+
              \frac{2048R^2(R+1)^2}{\log^4R}.
$$

Thus `survivorRows_log_bound` and `logVote_credit_transfer` give

$$
 |C-T_y|\le \frac{\log 2}{L} U(M,R)+\frac{M\log4}{z\log z}.
$$

These constants are deliberately elementary. The argument uses no
distribution estimate on the prime rows. For the initial range one can take
$R=\lfloor M^{1/4}\rfloor$ for an asymptotic leading constant $1024$ in
$U/(M/\log^2M)$. The suggested $R\asymp M^{1/8}$ also works.

## Normalization and the range of the method

Put $M=t^5$, $t$ an integer at least 2. Use $R=t$ and $L=c\log t$.
For $t\le z$, $M\le z^2u$, $2\max(z,u)\le M$ and the calibrated $L$,
`fifth_normalized_transfer` gives

$$
 \frac{|C-T_y|}{M/\log^2 M}
 \le \left(1600+\frac{51200(1+1/t)^2}{t\log^2 t}\right)
       \frac{\log 2}{c\log t}
       +\frac{25\log^2 t\log 4}{z\log z}.
$$

For $c$ bounded away from zero the right side tends uniformly to zero.
In particular the same normalized limits, liminf and limsup hold for both sums
for any varying weights and screens satisfying the hypotheses. This is an
additive statement. Relative error requires a lower bound on $T_y$.

| choice | $u$ | $L$ | smallest sufficient cutoff (round up) |
| --- | --- | --- | --- |
| proposed | $t^2$ | $\log t$ | $M^{3/10}$ |
| retuned | $t^3$ | $4\log t$ | $M^{1/5}$ |

For $u=M^\beta$ with $1/3<\beta<1$ fixed, the lower exponent is
$\max(1/5,(1-\beta)/2)$. Rounding $u$ upward uses $L=3\log u-\log M$.
Below the cube root this gives a genuine triple range, up to exponent $1/3$.
The formula continues to every fixed exponent below 1 provided the screen
stays below the prime partners. At or above the cube root $B$ is empty.
At or above the square root only twins survive and $C=T_y$ exactly.
For the original reading the normalized leading upper bound with $R=t$ is
$8000\log 2/\log M$ and for the retuned one it is $2000\log 2/\log M$.

**Why these thresholds arise.** For a squarefree partner with $k$ prime
factors the unweighted multiplier has the exact expansion

$$
 \frac{\log(n/M) -(k-3)\log u
    -\sum_{q\mid n,\,q>u}\log(q/u)}{L}.
$$

If $\alpha<(1-\beta)/2$ and $\alpha<1/3$, take two distinct factors near
$M^a$ with $\alpha<a<(1-\beta)/2$ and a third near $M^{1-2a}$.
The truncation loss divided by $L$ stays bounded away from zero.
If $\alpha<1/5$, five distinct factors near $M^{1/5}$ have a loss of
at least $2\log u/L$. These examples can be placed in the dyadic interval
using disjoint fixed relative subintervals and the prime number theorem.
They obstruct a uniform pointwise saving based just on factor sizes.
They make no assertion that the products minus two are prime or that such
rows have positive density. Going lower for the original aggregate would
need new information on those rows. The result does not assert an absolute
barrier for other statistics.

## Independent lower-bound test

A lower bound uniform over all weights in $[0,1]$ is false, since zero weights
are allowed. Take $y=1$ here. A positive normalized lower bound for $C$ along
unbounded windows implies a twin lower bound on precisely those windows.
The transfer theorem alone cannot supply it. Even strict positivity of the
unmasked credit without a margin can come from squares.

### A sufficient hypothesis in progressions

Set $a_n=1_{\{n-2\ {\rm prime\ in\ the\ window}\}}(1-\mu(n))\ge0$,
$X=\operatorname{Li}(2x)-\operatorname{Li}(x)$, and set

$$
 A_d=\sum_{d\mid n}a_n,\qquad r_d=A_d-X/\varphi(d)\quad(d\ {\rm odd}).
$$

The following is an **open sufficient input**, imposed just along the
windows of interest, with $\theta=6/11$.

$$
 \sum_{\substack{d\le M^\theta\\d\ {\rm odd,\ squarefree}}}|r_d|
    \ll X/(\log M)^{100}. \tag{H}
$$

This strong form matches the level convention of
[Matomäki and Zuniga–Alterman, Weighted sieves with switching](https://doi.org/10.1017/S0305004125000258),
Definition 2.4. It can be weakened as described below. Even moduli have
zero mass for large windows. The sieve density at odd primes is $1/(q-1)$.
In their notation $g(2)=0$ and $g(q)=q/(q-1)$ for odd primes.
The dimension-one product condition follows from Mertens' product and
$\prod_{q>2}(1-1/(q-1)^2)=C_2>0$, the twin prime constant.

Use a **second** reading with $a=15/110$, $b=54/110$, $w=M^a$, $v=M^b$,
$K=(3b-1)\log M$ and charge weight $h(s)=(b-s)/(3b-1)$
for $a\le s\le b$. Floors of the prime cutoffs give the same bands,
apart from the choice of endpoint. For natural $v$ take $\lceil M^b\rceil$
and recalibrate $K=3\log v-\log M$. This changes the normalized main term
by $o(1)$, since on the rough rows at most $1/a$ primes are charged.
A single prime at the lower cutoff contributes at most $O(M^{1-a})$.
This reading may have large negative votes. Only a lower bound is needed.

Apply the external linear sieve of the cited paper, Lemma 2.5 and the
weighted estimate (4.17), to $a_n$ with no switching. For the sieve
product $V(w)=\prod_{2<q\le w}(1-1/(q-1))$ we obtain

$$
 2C_{\rm aux}\ge X V(w)
 \left[f(\theta/a)-\int_a^b h(s) F((\theta-s)/a)\,\frac{ds}{s}+o(1)\right].
$$

The lower term sifts all rows. Each subtracted upper term sifts the
multiples of the charged prime $q$ at remaining level $M^\theta/q$.
The sign of the charge is essential here. We have $\theta/a=4$ and
$0<(\theta-b)/a\le(\theta-s)/a\le3$. Thus $f(4)=2e^\gamma\log(3)/4$
and $F(r)=2e^\gamma/r$ on the needed interval.
After factoring $2e^\gamma a/\theta$, the bracket has main coefficient

$$
 \Delta=\log 3-
 \frac{b\log(b/a)-(\theta-b)\log((\theta-a)/(\theta-b))}{3b-1}
 =\log 3-\frac{54\log(18/5)-6\log(15/2)}{52}
 =\frac5{26}\log\frac{15625}{15552}>0 .
$$

The integral follows by partial fractions using
$\theta(b-s)/(s(\theta-s))=b/s-(\theta-b)/(\theta-s)$.
The last identity and strict sign are `signed_sieve_margin`.
Since $X\sim M/(2\log M)$ and $V(w)\sim2C_2 e^{-\gamma}/(a\log M)$,
the conditional conclusion is

$$
 \liminf\frac{C_{\rm aux}}{M/\log^2 M}\ \ge\ \frac{C_2}{\theta}\Delta>0 .
$$

The existing `signed_log_error` gives $C_{\rm aux}\le T_1+M\log4/(w\log w)$
without the fifth-power restriction on $w$. Consequently the same conditional
lower bound holds for $T_1$ and for any of the two-sided credits above.
`logVote_aux_lower` is the finite bridge with an explicit transfer error.
The two screens have different roles. The auxiliary exponent $15/110$
does not extend the interval of two-sided accuracy.

### Optimizing the elementary linear-sieve range

This particular sufficient level can be sharpened. Vary $\theta,a,b$ with
$2<\theta/a\le4$ and $1/3<b<\theta<1$. Then $a<1/3$ in the
range relevant to lowering the level, and take $b>a$. Write
$r=(\theta-a)/a\in(1,3]$ and $\eta=b/\theta$. The same integral yields

$
 (3b-1)\Delta =
 \theta\left[\eta\log\frac{r^3}{(1+r)\eta}
 +(1-\eta)\log\frac{r}{(1+r)(1-\eta)}\right]-\log r.
$

By concavity of log this is at most
$\theta\log(r(r^2+1)/(r+1))-\log r$, with equality at
$\eta=r^2/(1+r^2)$. To optimize $r$, put $s=\log r$ and
$F_0(s)=s+\log(1+e^{2s})-\log(1+e^s)$. Then $F_0(0)=0$ and

$
 F_0''(s)=\frac{4r^2}{(1+r^2)^2}-\frac{r}{(1+r)^2}>0
 \quad(1\le r\le3),
$

because $(1+r^2)/(1+r)\le r<2\sqrt r$. Hence $F_0(s)/s$ increases.
The best threshold in this range is therefore

$
 \theta_*=\frac{\log 3}{\log(15/2)}\simeq0.54524326.
$

With $a=\theta/4$ and $b=9\theta/10$ the exact numerator is
$\theta\log(15/2)-\log 3$. Every $\theta>\theta_*$ sufficiently close
to $\theta_*$ gives a strict margin under the corresponding distribution
hypothesis. The rational choice $6/11$ is a convenient certificate.
Even granting analogous distribution up to $1/2$, this lower estimate
would have a nonpositive main term throughout the indicated parameter range.
This calculation only optimizes the displayed family with $\theta/a\le4$.

### Beyond the first linear sieve interval

A smaller sufficient level follows by allowing $\theta/a>4$. Assume (H)
with $\theta=27/50$ in place of $6/11$. Keep the same sequence and choose

$
 s=\theta/a=9/2,\quad r=s-1=7/2,\quad
 \eta=b/\theta=\frac{49}{53},\quad a=\frac3{25},\quad b=\frac{1323}{2650}.
$

In particular $3b>1$ and $b<\theta$. Use the preceding weighted lower
bound, including the same rounding convention, with these parameters.
Define $\Delta_s$ by dividing its bracket (without the error) by
$2e^\gamma/s$. To control the new part of the integral, write
$P(t)=tF(t)/(2e^\gamma)-1$. By the linear sieve differential system
in [Matomäki and Zuniga Alterman, equations (4)–(5) of the preprint](https://arxiv.org/pdf/2405.19063#page=5),
$P(t)=0$ for $0<t\le3$, and for $0\le h\le1/2$,

$
 0\le P(3+h)=\int_0^h\frac{\log(1+w)}{2+w}\,dw\le h^2/4.
$

The lower sieve term satisfies
$sf(s)/(2e^\gamma)=\int_1^{s-1}(1+P(t))\,dt/t\ge\log r$.
In the upper term put $v=(\log q/\log M)/\theta$ in the limiting
integral. After multiplication by $3b-1$ the extra deduction is

$
 D=\theta\int_{1/s}^{\eta}
   \frac{\eta-v}{v(1-v)}P(s(1-v))\,dv.
$

Only $1/s\le v\le1-3/s$ contributes. There
$(\eta-v)/(1-v)\le1$ and $1/v\le s$. Substitution of
$h=s(1-v)-3$ therefore gives $D\le\theta\int_0^{1/2}h^2\,dh/4=\theta/96$.
The term with $P=0$ uses the same partial fractions as above.
Since $r(r^2+1)/(r+1)=371/36$ and $\eta=r^2/(1+r^2)$,

$
 (3b-1)\Delta_s
 \ge \frac{27}{50}\log(371/36)-\log(7/2)-\frac{27}{50\cdot96}>0.
$

The final strict inequality is the Lean declaration `signed_sieve_margin_nine_halves`.
It uses $\log x\le x-1$ at $x=(7/2)^{50}/(371/36)^{27}<1-27/96$.
The differential system, integral estimates and application of the
weighted sieve are paper arguments. Thus (H) at $27/50$ would suffice
for the same positive lower bound with $\Delta_s$ replacing $\Delta$.
The required distribution estimate for $1-\mu(n)$ on the prime rows
remains open. This calculation makes no optimality claim beyond $s=4$.

### A weaker one-sided objective

Let $\lambda_d^-$ denote linear lower sieve coefficients for $S(a,w)$,
supported on odd squarefree $d\le M^\theta$ with primes $\le w$.
Use upper coefficients $\lambda^+_{d,q}$ with $d\le M^\theta/q$
and the same prime support. Form a single coefficient $g$ by putting

$$
 g_d=\lambda_d^-,\qquad
 g_{qd}=-h(\log q/\log M)\lambda^+_{d,q}\quad(w<q\le v)
$$

on these supports and zero elsewhere. The two families are disjoint
and $q$ is uniquely recoverable as the only prime above $w$.
For the finite version use the exact rounded charge $\log(v/q)/K$.
The pointwise minorant is obtained by using the lower sieve for the
constant part and upper sieves for the nonnegative charges. For any
reference masses $B_d$, `signed_progression_minorant` proves

$$
 2C_{\rm aux} \ge \sum_d g_d B_d + \sum_d g_d(A_d-B_d).
$$

Taking $B_d=X/\varphi(d)$ and the usual lower and upper weights with
the linear sieve main terms just used, it suffices that along unbounded windows

$$
 \liminf \frac{\log^2 M}{M} \sum_d g_d r_d
 > -\frac{2 C_2}{\theta}\Delta .
$$

This retains cancellation between the unsigned errors and the shifted
Möbius errors and does not require (H). For bounded linear sieve coefficients,
even $\sum|r_d|=o(M/\log^2 M)$ suffices by disjointness of supports.
The weights and their analytic main-term estimates are external to Lean.

### What RH supplies

For $d=1$ the [ordinary prime-counting error under RH](https://arxiv.org/abs/1410.7015) is smaller than
$M/\log^2 M$. The second part of $r_1$ is the shifted sum of $\mu(p+2)$.
[Lü, Wang and Wu, Theorem 1, version 2](https://arxiv.org/html/2610.20242v2)
states $o(\pi(x))$ for the unscreened sum, which by itself has insufficient
scale here. For odd $d$ the exact split is

$$
 r_d=\left(\pi(2x;d,-2)-\pi(x;d,-2)-X/\varphi(d)\right)
   -\sum_{\substack{x<p\le2x\\ p\equiv-2\pmod d}}\mu(p+2).
$$

The explicit formula for ordinary $\zeta$ does not estimate this combination
over the required moduli. Even summing hypothetical individual square-root
errors absolutely to $M^{6/11}$ would give an upper estimate of power
$1/2+6/11=23/22$ before logarithms. This diagnoses a loss in that route.
Whether RH can yield the required estimate by another argument remains open here. No independent RH-only positivity
or infinitude of twins has been proved.
