# The short Möbius divisor sum and the TP-06 threshold

This continues [paper 441](ShortDivisorCalibration.lean) using the
[uniform progression theorem](../NumberTheory/GRHProgressions/Progression.lean).
The question and factorization are from the user. All asymptotics in this
note are paper arguments. The last section specifies the formal scope.

Fix $\kappa=9/8$, $Y=\kappa X$, $X\ge 4$ and $1\le D\le X$. Use natural
logarithms and the convention $(X,Y]$. Write
$$
S_D=\sum_{X<p\le Y}\log p
 \sum_{\substack{d\mid p+2\\d\le D}}\mu(d)\log((p+2)/d).
$$
Here and below $p$ is prime. Define $L_D$ by the same formula with
$d>D$. Put $C_2=\prod_{\ell>2}(1-(\ell-1)^{-2})$ over primes.

**Claim under RH and Dirichlet GRH.** For $0<\delta<1/2$, $b=1/2-\delta$,
$$
S_D=2C_2(Y-X)+O_\delta\left(
 XD^{-b}(1+\log(X/D))+D\sqrt X\log^2 X(1+\log(X/D))\right). \tag{1}
$$
In particular $D=\lfloor X^{1/3}\rfloor$ gives
$S_D=C_2X/4+O_\varepsilon(X^{5/6+\varepsilon})$ for every $\varepsilon>0$.
No prime-pair estimate is used.

## 1. Progressions and the two endpoints

Set $a_d={\bf1}_{2\nmid d}\mu(d)/\varphi(d)$ and
$f_d(t)=\log((t+2)/d)$. All divisors of $p+2$ here are odd. For any
positive odd $d$, the class $-2\bmod d$ is reduced, including $d=1$.
For $X\le t\le Y$ define
$$
E_d(t)=\sum_{\substack{p\le t\\d\mid p+2}}\log p-\frac{t}{\varphi(d)}.
$$
The [committed theorem](https://github.com/Cnoack3/RiemannResearch/commit/17f2aecc5b6f806e1fef91084cca48a519fe015a) applies to $\psi$ at $N=\lfloor t\rfloor$.
Passing to $t$ costs at most $1/\varphi(d)$. The discarded terms in any
class are nonnegative and bounded by
$$
\psi(t)-\vartheta(t)=\sum_{2\le j\le\log_2 t}\vartheta(t^{1/j})
\ll \sqrt t+t^{1/3}\log t\ll\sqrt t
$$
by Chebyshev. Hence $E_d(t)\ll\sqrt X\log^2(2dX)$ uniformly.
After interchanging finite sums, Stieltjes partial summation gives exactly
$$
\begin{aligned}
S_D={}&\int_X^Y\sum_{d\le D}a_df_d(t)\,dt\\
&+\sum_{\substack{d\le D\\2\nmid d}}\mu(d)
\left[f_d(Y)E_d(Y)-f_d(X)E_d(X)-\int_X^Y\frac{E_d(t)}{t+2}\,dt\right].
\end{aligned} \tag{2}
$$
The left endpoint uses the cumulative count through $X$. Since $f_d$ is
increasing and nonnegative, the bracket costs at most
$2 f_d(Y)\sup|E_d|$. For integer $D$, $\sum_{d\le D}\log(D/d)\le D$
by integrating $\log(D/u)$ from $0$ to $D$. The same estimate holds for
real $D$ by monotonicity. This proves the second error in (1).

The Lean version subtracts $1/\varphi(d)$ at each integer. For integral
endpoints the difference between the sum and the integral of $f_d$ is
bounded by $f_d(Y)-f_d(X)$. Rounding either endpoint costs at most
$O(\log X)$ per modulus. Thus the discrete model also gives the claimed
$O(D\sqrt X\log^3 X)$ error.

## 2. The Euler product at the boundary

Absolute convergence for $\Re s>0$ justifies the factorization
$$
F(s)=\sum_d a_d d^{-s}=\prod_{\ell>2}\left(1-\frac{\ell^{-s}}{\ell-1}\right)
=\frac{H(s)}{\zeta(1+s)},\qquad
H(s)=\frac{1}{1-2^{-1-s}}\prod_{\ell>2}
\frac{1-\ell^{-s}/(\ell-1)}{1-\ell^{-1-s}} .
$$
Indeed, writing $H(s)=\sum h(r)r^{-s}$ multiplicatively, expansion of
each local geometric series gives, for $j\ge1$,
$$
h(2^j)=2^{-j},\qquad h(\ell^j)=-\frac{\ell^{-j}}{\ell-1}\quad(\ell>2).
$$
For every $0\le\alpha<1$, the odd local absolute tail with the weight
$r^\alpha$ is $\ell^{\alpha-1}/((\ell-1)(1-\ell^{\alpha-1}))\ll_\alpha
\ell^{-2+\alpha}$. The factor at two is geometric. Thus
$\sum |h(r)|r^\alpha<\infty$, with local uniform absolute convergence in
$\Re s>-1$. This assertion concerns $H$, and does not require that its
individual factors be nonzero throughout that half-plane.

At zero the odd factor is $\ell(\ell-2)/(\ell-1)^2$, and $H(0)=2C_2>0$.
The residue of $\zeta$ at one is one, so $F(s)=2C_2s+O(s^2)$ locally by
continuation. In particular the derivative has **positive** sign.
We next justify the ordinary cutoff at the boundary.

## 3. RH cancellation and the constant

Use the classical Littlewood consequence of RH,
$M(u)=\sum_{m\le u}\mu(m)\ll_\delta u^{1/2+\delta}$ (see
[Kirila, introduction](https://arxiv.org/pdf/1804.08826#page=4)).
Partial summation bounds the tail of $\sum\mu(m)/m$ past $u$ by
$|M(u)|/u+\int_u^\infty |M(v)|v^{-2}dv\ll_\delta u^{-b}$.
The series sums to zero by taking $s\downarrow0$ in $1/\zeta(1+s)$,
justified by the same uniform tail estimate for $0\le s\le1$.
With $U(u)=\sum_{m\le u}\mu(m)/m$ and $A(u)=\sum_{d\le u}a_d$,
Dirichlet convolution gives
$$
A(u)=\sum_{r\le u}h(r)U(u/r),\qquad
|A(u)|\ll_\delta u^{-b}\sum_{r\le u}|h(r)|r^b\ll_\delta u^{-b}. \tag{3}
$$
For real $s>0$, $F(s)/s=\int_1^\infty A(u)u^{-s-1}du$. Dominated
convergence by (3) now proves $\int_1^\infty A(u)\,du/u=2C_2$.
A second Abel identity, including $d=1$, gives
$$
\sum_{d\le D}a_df_d(t)
=2C_2+A(D)\log((t+2)/D)-\int_D^\infty A(u)\frac{du}{u}. \tag{4}
$$
In particular $\sum_{d\le D}a_d\log d=-2C_2+O_\delta(D^{-b}(1+\log D))$.
Equations (2) and (4) prove (1).

## 4. Choosing the cutoff

The coarser bound requested is
$O_\delta(X\log X\,D^{-b}+D\sqrt X\log^3 X)$.
For $D=X^\theta$ the limiting polynomial exponents as $\delta\downarrow0$
are $1-\theta/2$ and $1/2+\theta$. The maximum is minimized at
$\theta=1/3$. Taking $\delta$ sufficiently small in terms of $\varepsilon$
absorbs the logarithms. For a fixed $b$, the displayed two-term majorant
with unit coefficients has its minimum at
$$
D_*=(b\sqrt X/\log^2 X)^{1/(1+b)}.
$$
Rounding to a nearby integer costs a bounded factor. The formal limit
of the balance is $X^{1/3}(\log X)^{-4/3}$ up to constants. This
optimization concerns the bound only. RH supplies no $\delta=0$ estimate
in the argument, so one cannot claim a log-only loss at exponent $5/6$
on this basis.

## 5. An exact test for one pair

Define
$$
Q=\sum_{\substack{X<p\le Y\\ p+2=q^j,\ j\ge2\\q\ {\rm prime}}}\log p\log q,
\qquad
T=\sum_{\substack{X<p\le Y\\p+2\ {\rm prime}}}\log p\log(p+2).
$$
The prime base is unique, and $0\le Q\le \log Y\,(\psi(Y+2)-\vartheta(Y+2))
\ll\sqrt X\log X$. Applying the [committed sharp split](https://github.com/Cnoack3/RiemannResearch/commit/ab2ad1cdbadaecc02767c0809e5d774ed047d5a4) at each $p+2$ gives
$$
S_D+L_D=Q+T,\qquad T=0\quad\text{or}\quad T>\log^2X. \tag{5}
$$
Consequently TP-06 is equivalent to $L_D>Q-S_D$ on arbitrarily large
windows, for **any** prescribed cutoff function. For the reverse
implication from infinitely many pairs take $X=p-1$ for any large twin
start. On twin rows the large sum itself is zero for $1\le D\le X$.
Changing the cutoff yields $L_{D'}-L_D=S_D-S_{D'}$ identically.

For $D=\lfloor X^{1/3}\rfloor$, one sufficient test is
$$
L_D\ge -C_2X/4+X^{5/6+\eta}
\quad\text{cofinally for one fixed }0<\eta<1/6. \tag{6}
$$
Use (1) with $\varepsilon<\eta$ in (5). A fixed positive margin times
$X$ also suffices. These sufficient tests can miss sparse twins.
Nonnegativity alone gives $L_D\ge Q-S_D$, allowing equality throughout.
A bare strict crossing of $-C_2X/4$ does not absorb the errors.

## 6. How much cancellation can small cofactors cause?

Writing $m=(p+2)/d$ gives the exact correlation
$$
L_D=\sum_{\substack{3\le m\le(Y+2)/D\\m\ {\rm odd}}}\log m
\sum_{\substack{d>D,\ (X+2)/m<d\le(Y+2)/m\\md-2\ {\rm prime}}}
\mu(d)\log(md-2).
$$
The omitted $m=1$ term is zero. The single-progression estimate does
not remove the weight $\mu(d)$ from the switched prime sum. Fix $D=\lfloor X^{1/3}\rfloor$ and
$0<\theta\le1/3$. Separate the rows with $p+2=mr$ for $m\le X^\theta$
and $r$ prime. Then $m\le D<r$, and $r$ is unique. All small divisors
are the divisors of $m$. The small inner sum is
$\Lambda(m)+{\bf1}_{m=1}\log r$ by Möbius inversion. The large inner sum
is exactly $-\Lambda(m)$, including $m=1$. Let $R_\theta$ denote the
large-divisor sum from all other rows. Thus
$$
L_D=R_\theta-B_\theta,\quad
B_\theta=\sum_{m\le X^\theta}\Lambda(m)
 \sum_{\substack{X<p\le Y\\p+2=mr,\ r\ {\rm prime}}}\log p\ge0.
$$

**A GRH upper bound for this loss.** For fixed $\theta$ in the stated range,
$$
B_\theta\le \left(2\log\frac{1}{1-2\theta}+o(1)\right)2C_2(Y-X). \tag{7}
$$
Here is a derivation with the sieve weights included. Only odd $m=q^j$
with $q$ prime occur. Set $z=X^{1/4}m^{-1/2}\log^{-4}X$. Uniformly,
$z\to\infty$ and $r>z$. Use squarefree indices $d\le z$ coprime to
$2q$, with $f(d)=1/\varphi(d)$, $g(d)=\prod_{\ell\mid d}1/(\ell-2)$.
Put $G_m=\sum_d g(d)$ over these indices,
$y_k=\mu(k)g(k)/G_m$, and
$\lambda_d=f(d)^{-1}\sum_{d\mid k}\mu(k/d)y_k$ on the same set.
Then $\lambda_1=1$ and
$|\lambda_d|\le g(d)/f(d)\le 2^{\omega(d)}$.
The identity
$f([a,b])=f(a)f(b)\sum_{k\mid(a,b)}1/g(k)$ and finite inversion give
$$
\sum_{a,b}\lambda_a\lambda_b f([a,b])
=\sum_k \frac{(\sum_{k\mid a}\lambda_a f(a))^2}{g(k)}
=\sum_k y_k^2/g(k)=1/G_m.
$$
On the progression $m\mid p+2$, majorize primality of $(p+2)/m$ by
$(\sum_{d\mid(p+2)/m}\lambda_d)^2$ with the indicated support. This
square equals one on the primes being counted. On expansion the moduli
$m[a,b]$ are odd and $\le mz^2\le\sqrt X$. Apply the prime progression
bound in §1 and use
$\sum_{d\le z}2^{\omega(d)}\le\sum_{d\le z}\tau(d)\le z(1+\log z)$.
The inner weighted prime sum is at most
$$
\frac{Y-X}{\varphi(m)G_m}
 +O(\sqrt X\log^2 X\,z^2(1+\log z)^2)
=\frac{Y-X}{\varphi(m)G_m}+O\left(\frac X{m\log^4 X}\right).
$$
Write $G_1(z)$ for the same sum without the exclusion of $q$.
Separating multiples of $q$ gives $G_m\ge(q-2)G_1(z)/(q-1)$.
The Dirichlet series for $G_1$'s coefficients is $\zeta(1+s)J(s)$,
where
$$
J(s)=(1-2^{-1-s})\prod_{\ell>2}
 (1-\ell^{-1-s})(1+\ell^{-s}/(\ell-2)).
$$
The absolute sum of the nonconstant local coefficients at zero is
$O(\ell^{-2})$. Hence $J(0)=1/(2C_2)$ and convolution with $1/n$ gives
$G_1(z)\sim\log z/(2C_2)$ by dominated convergence after division by
$\log z$. The estimate is uniform here since the minimum $z$ tends to
infinity.

Since $1/\varphi(m)=q/(m(q-1))$, the remaining factor $q/(q-2)$
can be replaced by one at a total cost $O(X/\log X)$, by summability
of $\sum_{q,j\ge1}(\log q)/(q^j(q-2))$ over odd primes and powers.
Also $\log z=(1/4-(\log m)/(2\log X))\log X-4\log\log X$.
Using $\sum_{m\le t}\Lambda(m)/m=\log t+O(1)$ and partial summation,
the upper bound divided by $2C_2(Y-X)$ becomes
$$
\int_0^\theta \frac{du}{1/4-u/2}+o(1)
=2\log\frac1{1-2\theta}+o(1).
$$
The omitted powers of two cost $O(1/\log X)$ in this ratio.
The elementary estimate for $\sum\Lambda(m)/m$ follows by summing
$\log n=\sum_{m\mid n}\Lambda(m)$ through $t$ and using $\psi(t)=O(t)$.
This proves (7).

In particular, $\theta=1/6$ costs at most a fraction $2\log(3/2)+o(1)$
of the main term. One sufficient target is now
$$
\limsup_{X\to\infty}\frac{R_{1/6}}X>
 -\big(1-2\log(3/2)\big)\frac{C_2}{4}.
$$
This uses a linear margin. For the exact sparse test retain $B_\theta$
in $R_\theta>Q-S_D+B_\theta$. At $\theta=1/3$ the factor in (7) is
$2\log3>1$. The bound does not control the whole complement.

## 7. The Mellin high band at one-pair precision

This adapts the squared Mellin polynomial in
[Möbius Mellin windows, §2](../MOBIUS_MELLIN_WINDOWS.md) to the actual
$9/8$ window. It uses prime weights only. Write
$$
\mathcal P=\{p:X<p\le Y+2\},\quad
P(t)=\sum_{p\in\mathcal P}\log p\,p^{it},\quad
B=\sum_{p\in\mathcal P}\log^2p .
$$
Set $a=5/4$, $w_0=32C_2/17$, $|w-w_0|\le 1/32$, and
$H_w(u)=\tfrac12{\bf1}_{a\le |u|\le a+w}$. With
$\widehat H(v)=\int H(u)e^{-ivu}du$ we have
$$
\widehat H_w(v)=\frac{\sin((a+w)v)-\sin(av)}v,\qquad
\widehat H_w(0)=w .
$$
Since $\prod_{n\ge2}(1-n^{-2})=1/2\le C_2\le3/4$, the right endpoint
$a+w$ lies strictly between $2+1/8$ and $3-1/8$ throughout this range.
For sufficiently large $X$, by the mean value theorem,
$X|\log(p/q)|\in[3/2,2]$ at gap two and $X|\log(p/q)|\ge3$ at all
larger gaps (the primes are odd). The diagonal is zero in the spatial
kernel. The extra two units in the upper endpoint include precisely
the partners of admissible starts. Therefore
$$
\sum_{p\ne q\in\mathcal P}\log p\log q\,H_w(X\log(p/q))=T .
$$
Each unordered pair contributes twice with coefficient one half.

For $U=X^{1/4}$ and $V=64X\log X$, let $J_0(w),J_1(w)$ be respectively
the integrals over $|t|\le U$ and $U<|t|\le V$ with integrand
$$
\frac{1}{2\pi X^2}\widehat H_w(t/X)
 e^{-(t/X)^2/(1024\log X)}\big(|P(t)|^2-B\big).
$$
Uniformly in $w$,
$$
J_0(w)+J_1(w)=T/X+O(X^{-3}). \tag{8}
$$
Indeed the multiplier convolves $H_w$ with a centered Gaussian of
variance $1/(512\log X)$. Every sampled value is at distance at least
$1/8$ from a jump, so its change is at most
$\tfrac12\,2\exp(-4\log X)=X^{-4}$. Fourier inversion with $t=Xv$
and $\sum\log p\ll X$ gives the asserted normalized error. For the
truncation use $|\widehat H_w|\le w$ and
$\int_{64\log X}^\infty e^{-v^2/(1024\log X)}dv\le 8X^{-4}$
by comparison with the derivative. These bounds use no zero hypothesis.

Under RH one has, uniformly as above,
$$
J_0(w)=\frac{17}{128}w+O(X^{-1/4}\log^4 X). \tag{9}
$$
To see this let $I(t)=\int_X^{Y+2}x^{it}dx$. Partial summation of
$\vartheta(x)=x+O(\sqrt x\log^2x)$ gives
$P(t)-I(t)\ll\sqrt X(1+|t|)\log^2 X$. Also
$|I(t)|\ll X/(1+|t|)$. Dividing by $X^2$, the integrated mixed term
costs $O(U X^{-1/2}\log^2X)$, the square error
$O(U^3X^{-1}\log^4X)$ and the diagonal $O(UX^{-1}\log X)$.
Over the low band the Fourier weight including the Gaussian is
$w+O((U/X)^2)$. Plancherel in $\log x$ gives
$\int_{\mathbb R}|I|^2dt=\pi((Y+2)^2-X^2)$, with tail $O(X^2/U)$.
This proves (9), since $(\kappa^2-1)/2=17/128$.

**Comparison with the complementary sum.** At $w=w_0$ the low limit equals
$C_2/4$ by design. At $D=\lfloor X^{1/3}\rfloor$, equations (1), (5),
(8) and (9) give
$$
J_1(w_0)=L_D/X+O_\varepsilon(X^{-1/6+\varepsilon}).
$$
One can match the measured short sum to much greater precision.
Continuity in $w$ and (9) at $w_0\pm1/32$ bracket $(S_D-Q)/X$ for
all sufficiently large $X$. Thus there exists a width $w_X$ in this
interval, chosen using only $J_0$, $S_D$ and $Q$, such that
$$
J_0(w_X)=(S_D-Q)/X,\qquad J_1(w_X)=L_D/X+O(X^{-3}).
$$
No assertion of uniqueness is needed.

For any of these widths and all sufficiently large $X$, the window
contains a twin start if and only if
$$
J_1(w)>-J_0(w)+\frac{\log^2X}{2X}. \tag{10}
$$
Indeed (8) has smaller error than half the gap between the two cases
in (5). The strict inequality is **open** on unbounded windows. If a
window has no twins, (8) instead forces $J_1(w)=-J_0(w)+O(X^{-3})$
for every allowed width. Thus changing the kernel width or subtracting
two such tests eliminates the signal to this precision. The positive
low band is adjustable, and positivity of $|P|^2$ gives no sign for
this oscillating multiplier after diagonal subtraction.

[Primorial Parseval, §7](PrimorialParseval.md) explains why estimates
for individual character sums lose the relative signs. The comparison
in [Twin Mellin limsup, §5](TwinMellinLimsup.md) changes the prime
weights and therefore cannot decide what the true Euler products imply.
The calculation here identifies the signed correlation still needed
for the actual primes. It makes no claim that RH and GRH are logically
insufficient.

**Moving the boundary toward height $X$.** The same construction allows
a substantially larger low band. For $|t|\le X$, RH gives
$
P(t)-I(t)\ll\sqrt X\log^2 X. \tag{11}
$
Take a smooth weight $W$ between zero and one, one on $[X,Y+2]$ and
zero off $[X-1,Y+3]$, using fixed smooth transitions of length one.
The endpoint changes cost $O(\log X)$ in the Mangoldt sum and $O(1)$
in the integral. Apply the [smoothed explicit formula, Tao, Exercise
47](https://terrytao.wordpress.com/2014/12/15/254a-supplement-3-the-gamma-function-and-the-functional-equation-optional/)
to $W(x)x^{it}$. The trivial-zero integral is $O(X^{-2})$. Under RH the
term for $\rho=1/2+i\gamma$ has modulus
$
\left|\int W(x)x^{-1/2+i(t+\gamma)}dx\right|
\ll\sqrt X\min\left(1,\frac1{|t+\gamma|},\frac X{|t+\gamma|^2}\right).
$
Use the first bound at zero. The other two follow from one and two
integrations by parts, since both $\|W'\|_1$ and $\|W''\|_1$ are bounded.
By the Riemann–von Mangoldt counting formula each unit interval at
height $v$ contains $O(\log(2+|v|))$ zeros with multiplicity. Summing
up to $|t+\gamma|=X$ costs $O(\sqrt X\log^2 X)$ and the remaining
quadratic tail costs $O(\sqrt X\log X)$. Proper prime powers contribute
$O(\sqrt X)$ as in §1. This proves (11).

For $X^{1/4}\le U\le X$ the same Plancherel calculation now yields
$
J_0(w)=\frac{17}{128}w+
 O\left(\frac1U+\frac{\log^3 X}{\sqrt X}
             +\frac{U\log^4 X}{X}\right).
$
Indeed the cross term uses $\int_{-U}^U|I(t)|dt\ll X\log(2U)$.
The diagonal and the variation of the multiplier are absorbed in the
last term. Consequently the fixed-width comparison to $L_D/X$ retains
its $O_\varepsilon(X^{-1/6+\varepsilon})$ error all the way to
$U=X^{5/6}$. With width chosen by continuity as above, one may even use
$U=X/\log^5 X$ since the low-band error is then $o(1)$. This leaves
only $X/\log^5 X<|t|\le64X\log X$ in the high integral in (10). Its
signed lower bound still requires information beyond (11).

## 8. Scope of the Lean declarations

[ShortDivisorGRH.lean](ShortDivisorGRH.lean) applies
`progression_error` in the reduced class of $-2$ and proves
`theta_of_GRH`, the signed `abel` identity, `small_exchange`, and
`calibration_of_GRH` for integer endpoints $2\le X\le Y$, $D\le X$.
The last theorem bounds the difference from the discrete model by
$2D\log(Y+2)G\sqrt Y(1+\log^2(2DY))$. It also gives `powers_bound`,
`finite_error`, and `sufficient`. The exact `balance`, `hit_iff` and
`cofinal` use the committed sharp cutoff and require no zero hypothesis.

[ShortDivisorConvolution.lean](ShortDivisorConvolution.lean) defines
$h(r)=r^{-1}\sum_{d\mid r}d a_d$ by arithmetic-function multiplication.
This agrees with §2 by convolution, since $F(s)\zeta(1+s)=H(s)$.
It proves the signed identity `zeroth_convolution` and the quantitative
transfer `weighted_bound` using the project's
[Mertens power implication](../RH/MertensPowerReciprocal.lean).
For $Z(n)=A(n)\log n-\sum_{d\le n}a_d\log d$,
`centered_step` and `centered_tail` telescope the logarithmic error.
Given $(n+1)^b|A(n)|\le K$ and $Z(n)\to c$, the error in the discrete
main term is at most
$$
(Y-X)K D^{-b}\left(\log((Y+2)/D)+1/b\right).
$$
The combined `short_estimate` is a **conditional research reduction**.
In addition to Dirichlet GRH, its hypotheses are the Mertens power bound
with exponent $s=1-b$, a uniform bound on the partial sums of
$|h(r)|(2r)^b$, and $Z(n)\to c$. Sections 2–3 supply these on paper with
$s=1/2+\delta$ and $c=2C_2$. Those analytic inputs, passage to real
endpoints, optimization, sieve and Fourier estimates are outside the
verified declarations. TP-06 remains open.
