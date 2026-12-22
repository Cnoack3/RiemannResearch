# Distinct prime pairs and the sharp Cramér bound

**Status.** Paper derivation on RH. Two finite prime-side tests recover the exact
mean square and its excess, respectively. The required independent upper estimate
remains open. The Lean file checks the recurrence and the implications under
explicit analytic inputs. It does not certify the analytic inputs.

## The two prime sums

Let $C=2+\gamma_E-\log(4\pi)$, let
$\theta(x)=\sum_{p\le x}\log p$, and write

$$
 M=\lim_{X\to\infty}\frac1{\log X}\int_1^X
      (\theta(t)-t+\sqrt t)^2\,\frac{dt}{t^2}.
$$

Take $x=4^j$, $L=\log x$, $j\ge1$. Define the **nonnegative** weight

$$
 w_x(n)=\left(\frac1{\max(n,x)}-\frac1{x^2}\right)_+,
 \qquad B=\sum_p\frac{\log p}{p(p-1)}.
$$

Define two finite sums. The first uses only ordered pairs of distinct primes.
The second uses $\Lambda_2(n)=\Lambda(n)\log n+\sum_{d\mid n}\Lambda(d)\Lambda(n/d)$,
where $\Lambda$ is the von Mangoldt function.

$$
\begin{aligned}
 T_j&=\frac{\sqrt x}{L}\left[
   \sum_{p\ne q,\ pq\le x^2}\log p\log q\,w_x(pq)
   -\frac32 L^2+(1+2\gamma_E+2B)L\right],\\
 D_j&=\frac{\sqrt x}{L}\left[
   \sum_{n\le x^2}\Lambda_2(n)\,w_x(n)
   -3L^2+2(1+\gamma_E)L\right].
\end{aligned}
$$

The constant $B$ converges absolutely. Truncating it at primes up to $x$
costs $O(L/\sqrt x)$ in $T_j$, by comparison with all integers.
The second test has no prime-series constant. The exact conclusions are

$$
 \limsup_j T_j=M,\qquad \limsup_j D_j=M-C.
 \tag{1}
$$

They require no separation estimate for zeros, simplicity, or independence of
ordinates. In particular, the required one-sided Selberg inequality is
$\forall\epsilon>0,\ D_j\le\epsilon$ for **all sufficiently large** $j$.
Success on an arbitrary subsequence does not suffice.

## Normalization and the first-order term

Sum over distinct signed ordinates and put $\rho=1/2+i\gamma$,
$m_\gamma=\operatorname{ord}_\rho\zeta$. The Parseval identity of
[Akbary, Ng and Shahabi, Corollary 1.15(i)](https://arxiv.org/pdf/1306.1657#page=11)
applied to zeta gives the first identity below with $\psi$ in place of
$\theta+\sqrt{\cdot}$. The replacement preserves the limit because
$\psi(t)-\theta(t)-\sqrt t=O(t^{1/3}\log^2(2t))$ under RH, by applying the
[RH bound for theta](https://arxiv.org/abs/1410.7015) at $\sqrt t$
and bounding the higher powers. The normalized mean square of this error
tends to zero, so Cauchy–Schwarz suffices for the cross term.
The second identity follows by subtracting the logarithmic derivatives at
0 and 1 of the [Hadamard product for completed zeta](https://mathworld.wolfram.com/HadamardProduct.html)
and using the functional equation.

$$
 M=\sum_\gamma\frac{m_\gamma^2}{|\rho|^2},\qquad
 C=2\frac{\xi'(1)}{\xi(1)}=\sum_\gamma\frac{m_\gamma}{|\rho|^2}.
 \tag{2}
$$

The weights of $M-C$ are nonnegative, and vanish precisely at simple zeros.

## Why the diagonal has to be removed

For $\Re s>1$ put $A=-\zeta'/\zeta$, $a(s)=\sum_p(\log p)p^{-s}$.
Write $A=a+b$ with $b(s)=\sum_{k\ge2}a(ks)$ and $b(1)=B$.
The two Dirichlet series needed for the preceding finite sums are

$$
 H_T=a(s)^2+a'(2s),\qquad H_D=A(s)^2-A'(s)=\zeta''(s)/\zeta(s).
$$

Here $a'(2s)$ means evaluation of the derivative at $2s$.
Indeed $a'(2s)=-\sum_p(\log p)^2p^{-2s}$.
Near the closed critical half-plane use
$a(s)=A(s)-A(2s)+b(2s)-\sum_{k\ge3}a(ks)$.
The last two terms are absolutely convergent locally for $\Re s>1/3$.
Under RH, $a$ is regular on the nonreal critical line away from the zeta zeros.

* At $s=1/2$ the residue of $a$ is $-1/2$. The double coefficient $1/4$
  from its square cancels the coefficient $-1/4$ from $a'(2s)$.
  Omitting the diagonal subtraction would add exactly 1 to the first limsup.
* At every nonreal zero, $a$ and $A$ both have residue $-m_\gamma$.
  Thus the double coefficients $d_\gamma$ of $H_T,H_D$ are $m_\gamma^2$
  and $m_\gamma(m_\gamma-1)$ respectively.
* At $s=1$, write $H(s)=u/(s-1)^2+v/(s-1)+O(1)$. For $H_T$,
  $(u,v)=(1,-2(\gamma_E+B))$. For $H_D$, $(u,v)=(2,-2\gamma_E)$.

## Mellin inversion without an inverse-gap estimate

For either series $H(s)=\sum c_n n^{-s}$ write
$F_H(x)=\sum_{n\le x} c_n(1/n-1/x)$. Then
$F_H(x^2)-F_H(x)=\sum_n c_n w_x(n)$ exactly.
For $c>1$, Mellin inversion gives

$$
 F_H(x)=\frac1{2\pi i}\int_{(c)}
         K(s)x^{s-1}\,ds,\qquad K(s)=\frac{H(s)}{s(s-1)}.
$$

For each fixed $0<h<1/4$ move to $\Re s=1/2+h$.
Only $s=1$ is crossed. The residue is
$Q(L)=uL^2/2+(v-u)L+q_0$ with $q_0$ constant.
At the critical-line zeros the coefficient of $(s-\rho)^{-2}$ in $K$ is
$-r_\gamma=-d_\gamma/|\rho|^2$. We claim

$$
 h\int_{\mathbb R}\left|K(s)+\sum_\gamma
       \frac{r_\gamma}{(s-\rho)^2}\right|\,dt\ \longrightarrow\ 0,
 \qquad s=\tfrac12+h+it. \tag{3}
$$

On compact intervals the sum cancels all double poles and any remaining
simple poles cost $O(h\log(1/h))$. For the tails use the classical local
partial fraction estimate (e.g. Titchmarsh, *The Theory of the Riemann
Zeta-function*, second edition, §9.6). On a unit interval $J=[n,n+1]$
with $|n|\ge10$,

$$
 A(s)=-\sum_{|\gamma-n|\le 3}\frac{m_\gamma}{s-\rho}
          +O(\log(2+|n|)).
$$

The estimate holds in a fixed small neighborhood after pole removal, so
Cauchy's estimate also bounds the derivative of the remainder.
There are $O(\log(2+|n|))$ local zeros counted with multiplicity.
At $2s$ under RH the corresponding denominators are bounded away from
zero, so $A(2s),A'(2s)=O(\log(2+|n|))$ there. These same estimates bound
horizontal contour segments by $O_{x,h,c}(\log^2 |t|/t^2)$ for fixed $h$.
By Cauchy–Schwarz in the local zero sum and
$h\int_{\mathbb R}|s-\rho|^{-2}dt=\pi$ we have

$$
 h\int_J |K(s)|dt\ll\frac{\log^2(2+|n|)}{1+n^2}.
$$

The subtracted sum also has uniformly small tails. Each term has scaled
integral $\pi r_\gamma$, with $\sum r_\gamma<\infty$ by (2), and finitely
many terms have uniformly small tails. This proves (3). In particular
we never sum separate simple-pole residues with denominators involving
neighboring zero gaps.

Take $h=1/L$ for $L>4$. The inverse integral of
$x^{s-1}/(s-\rho)^2$ on the new line equals $L x^{\rho-1}$. Hence

$$
 F_H(x)=Q(L)-\frac{L}{\sqrt x}
    \left[\sum_\gamma r_\gamma e^{i\gamma L}+o(1)\right].
$$

Subtract the expressions at $x^2$ and $x$. The unknown $q_0$ cancels.
The scaled oscillatory contribution from $x^2$ is $O(1/\sqrt x)$.
Consequently $T_j,D_j$ each equal
$\sum_\gamma r_\gamma\cos(j\gamma\log4)+o(1)$ with their respective weights.
For any finite truncation, compactness of a finite torus gives arbitrarily
large positive integers $j$ with every retained phase as close to one as
desired. The absolute tail is uniformly small. This gives (1).

## A smaller family of prime inequalities suffices

For a real sequence $a$ let $\mathcal R(a,b)$ mean
$$
 \forall \epsilon>0\ \forall H,N\in\mathbb N\
 \exists k>N\ \forall\,1\le r\le H,\quad a_{kr}\le b+\epsilon.
$$

Under RH the following four assertions are equivalent:

1. $M\le C$.
2. Every nontrivial zero is simple.
3. $\mathcal R(T,C)$.
4. $\mathcal R(D,0)$.

Here is the key quantifier step. Given a finite set of phases and a tolerance,
some $H$ works for simultaneous return for **every** starting vector of phases.
Indeed the open sets of vectors returning within tolerance at step $r\ge1$
cover the finite torus, and a finite subcover gives $H$. Apply this to the
$k$th powers of the phases after choosing the stride $k$. Some $r\le H$
recovers the retained mass up to any prescribed error. The remaining mass
and the late approximation error are uniformly small. This proves the
converse implications from (3) and (4) without assuming rational independence.

A further sufficient condition is that the exceptional set
$\{j:D_j>\epsilon\}$ have lower natural density zero for each $\epsilon>0$.
Indeed for fixed $H$ and $k\le X/H$ at most $H$ times the number of exceptional
indices up to $X$ are lost. Along a subsequence with that number $o(X)$
there is an arbitrarily large surviving stride. This density statement is
about indices of prime sums. A zero-density exceptional set of *zeros*
would leave a strictly positive contribution to (2) if it were nonempty.

## Direct upper-bound attempt and where it stops

Write $f(y)=e^{-y/2}(\theta(e^y)-e^y+e^{y/2})$ on $y\ge0$. Use the
following transform built from the same prime counts:

$$
 J(y)=\int_0^\infty e^{-v/2} f(y+v)\,dv,\qquad g(y)=J(y)-f(y).
$$

The RH bound ensures convergence. Since $J'=J/2-f$ almost everywhere,
$g^2-f^2=(J^2)'$. In particular the following identity is purely arithmetic,
including its nonpositive square:

$$
 \frac1Y\int_0^Y f(Y-u)g(u)du
 =\frac1Y\int_0^Y f(u)^2du+
   \frac{J(Y)^2-J(0)^2}{2Y}
   -\frac1{2Y}\int_0^Y(f(Y-u)-g(u))^2du. \tag{4}
$$

The endpoint correction tends to zero. Indeed Cauchy–Schwarz bounds
$J(Y)^2$ by $2\int_0^\infty e^{-v/2}f(Y+v)^2dv$.
On every fixed unit interval in $v$ the integral of $f(Y+v)^2$ is $o(Y)$
by existence of its mean square, and the exponential tail permits
dominated convergence after division by $Y$.

The left side of (4) at $Y=j\log4$ equals $T_j+o(1)$.
To check it, use the Besicovitch mean-square approximation of $f$ by
finite sums with coefficients $-m_\gamma/\rho$, as in the explicit
formula and Theorem 1.14 of Akbary–Ng–Shahabi cited above.
The same transformation sends each such coefficient to
$(-m_\gamma/\rho)(1/(1-\rho)-1)=-m_\gamma/\bar\rho$.
The transformation preserves the limiting mean square of the approximation
error by the endpoint calculation applied to that error.
For finite sums the reflected integral retains exactly the equal frequencies
up to $o(1)$. Cauchy–Schwarz controls the approximation errors uniformly
in the limit, giving $\sum m_\gamma^2 e^{i\gamma Y}/|\rho|^2+o(1)$.

Dropping the square in (4) gives $T_j\le M+o(1)$. It cannot yield a
uniform saving: simultaneous return makes the square tend to zero after
normalization along arbitrarily late indices. In particular replacing $M$
by $C$ on the right would assume the desired conclusion.

### What character orthogonality under ERH supplies

Even allowing GRH for all Dirichlet characters, the principal component survives.
With $E_\chi(u)=\psi(u,\chi)-\mathbf1_{\chi=\chi_0}u$ and reduced residues
$a\bmod q$, the finite identity is

$$
 \varphi(q)\sum_a|\psi(u;q,a)-u/\varphi(q)|^2
  =|E_{\chi_0}(u)|^2+\sum_{\chi\ne\chi_0}|E_\chi(u)|^2.
$$

For fixed $q$ the omitted prime powers in the principal term cost only
$O_q(\log(2u))$ in the counting function. Its limiting normalized energy is
therefore still $M$. Taking $q>X$ before averaging in $1\le u\le X$
separates the integers into distinct classes, but also changes the
asymptotic regime. For prime $q>X$ the exact character average is

$$
 \frac1{(q-1)\log X}\sum_\chi\int_1^X |E_\chi(u)|^2\frac{du}{u^2}
 =\frac1{\log X}\sum_{n\le X}\Lambda(n)^2(1/n-1/X)
 -\frac{2\int_1^X\psi(u)\,du/u-(X-1)}{(q-1)\log X}.
$$

Indeed character orthogonality leaves just equal integers in the uncentered
square and the centering affects only the principal character.
Partial summation under RH makes this $\frac12\log X+O(1)$, so the
nonnegative total alone gives no sharp principal bound.

The remaining problem is independent arithmetic control of the positive
excursions of $D_j$ or of $T_j-C$. The phase identities recover their maxima
and do not supply this control.
