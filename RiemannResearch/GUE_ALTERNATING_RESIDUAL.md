# What remains after subtracting the Ramanujan approximation

This is a sequel to [the pair endpoint note](GUE_GRAM_PAIR_ENDPOINT.md). We assume RH and GRH for Dirichlet $L$-functions. The estimates below do not establish GUE. The open assertion is the boxed one-sided estimate in Section 1. The analytic argument is on paper. [The Lean module](Analysis/AlternatingPairResidual.lean) verifies finite identities and the quantitative binomial argument.

## 1. A single signed prime-power sum per integer

Write $\ell=\log T$, $L=\ell/(2\pi)$ and $\alpha_n=(\log n)/\ell$. Fix numbers

$$
 1<\kappa<b<3/2,\qquad b-1<r<1/2,\qquad 2r<a_0<1.
$$

For example take $\kappa=9/8,\ b=5/4,\ r=1/3,\ a_0=3/4$. Let $\chi$ be real smooth with compact support in $(a_0,b)$ and identically one on $[1,\kappa]$. Use the same cutoff for all widths. Set $R=\lfloor T^r\rfloor$ and

$$
 c_q(n)=\sum_{d\mid(q,n)}d\mu(q/d),\quad
 B_R(n)=\sum_{q\le R}\frac{\mu(q)}{\varphi(q)}c_q(n),\quad
 E_R(n)=\Lambda(n)-B_R(n).
$$

For integers $j\ge0$ use

$$
 a_{j,n}=\frac{\chi(\alpha_n)e^{-2\pi j(\alpha_n-1)}}{\ell\sqrt n} E_R(n),
 \qquad K(u)=\int_1^2\cos(su)\,ds=\frac{\sin(2u)-\sin u}{u},\quad K(0)=1 .
$$

The exact arithmetic quantity is finite. It includes both orders of every off-diagonal pair.

$$
 A_{T,j}=(-1)^j\sum_{m\ne n}a_{j,m}a_{j,n}K(T\log(m/n)).
$$

Put $\rho=e^{-4\pi(\kappa-1)}$. The estimate we still need is

$$
 \boxed{\displaystyle \limsup_{T\to\infty} A_{T,j}\le C\rho^j
      \quad\text{for every sufficiently large integer } j.} \tag{A}
$$

Here $C$ is independent of $j$. The limit in height comes first. Section 4 proves equivalence with the desired gain for this $\kappa$. In particular, the half-period shift can be replaced on the **arithmetic** side by a change of sign. This does not replace $\cos(\pi\xi)$ by $-1$ pointwise.

## 2. Dyadic arithmetic calculation

For real $g\in C_c^\infty((a_0,b))$ write

$$
 D_U(t)=\sum_n U(n)g(\alpha_n)n^{-1/2-it},\qquad
 Q_W(U,V)=\ell^{-2}\int W(s)\operatorname{Re}(D_U(Ts)\overline{D_V(Ts)})\,ds.
$$

First take real $W\in C_c^\infty((0,\infty))$. Then

$$
 Q_W(\Lambda,B_R)=Q_W(B_R,B_R)+o(1)
 =\left(\int W\right)\int g(\alpha)^2
       [r-(\alpha-1)_+]\,d\alpha+o(1). \tag{1}
$$

This is the truncated Ramanujan method of [Goldston, Gonek, Özlük and Snyder](https://doi.org/10.1112/S0024611500012211) (GGÖS). See also [Walker, Theorems 1.7 and 1.10](https://arxiv.org/abs/2101.04418). We give the localization argument because subtracting two lower bounds up to height $T$ does not prove a lower bound on a dyadic interval.

### The common main term

Use $\Phi(u)=\int W(s)\cos(su)\,ds$. Let $m$ carry the $\Lambda$ factor in the mixed sum and write the other index as $m+h$. On $m\asymp X$ put $H=X/T$, $Y=\max(1,H)$. We can replace the product of the two smooth weights including the phase by

$$
 \frac{g(\alpha_m)^2}{m}\Phi(Th/m).
$$

For $|h|\le m/2$ this follows from Taylor's formula for $\log(1+h/m)$ and rapid decay. The error per pair is
$O_N((mT)^{-1}(1+T|h|/m)^{-N})$ and zero at $h=0$. The portion $|h|>m/2$ is negligible by rapid decay, including upon extending the simplified sum to all integer $h$. We use $|B_R(n)|\ll_\epsilon T^\epsilon$ for nonzero $|n|\ll T^{O(1)}$ from the divisor expansion, and $B_R(0)=O(R)$ in the negligible tail. The total cost is $O_\epsilon(T^{b-2+\epsilon}+T^{-1+\epsilon})$ before normalization.

Write $B_R(n)=\sum_{d\mid n,\ d\le R}\lambda_d$, where
$\lambda_d=d\sum_{q\le R,\ d\mid q}\mu(q)\mu(q/d)/\varphi(q)\ll_\epsilon T^\epsilon$.
For fixed $h$ the main coefficient for both sums is

$$
 C_R(h)=\sum_{q\le R}\frac{\mu(q)^2}{\varphi(q)^2}c_q(h).
$$

For the self product this follows from orthogonality of the reduced fractions in the Ramanujan sums. Equivalently, the mean of the two divisibility indicators is $\mathbf1_{(d,e)\mid h}/[d,e]$ by the Chinese remainder theorem. The count differs from this mean times interval length by at most one. Partial summation and the Schwartz decay give error $\ll_\epsilon T^\epsilon R^2Y/X$ on each dyadic block. This tends to zero with a power saving since $2r<a_0$ and $2r<1$.

For the mixed product, averaging over reduced residues of $m$ gives $\mu(q)c_q(h)/\varphi(q)$ for $c_q(m+h)$, by the additive representation. Equivalently the main coefficient is $\sum_{d\le R,(d,h)=1}\lambda_d/\varphi(d)$. Nonunits $m$ with $\Lambda(m)\ne0$ have a prime base dividing $d$. There are $O(\log^2 T)$ of these per $d$ in the block. They cost $\ll_\epsilon T^\epsilon RY/X$.

We detail the character error, since estimating each shift separately can lose the desired range. For each $d$, the GRH bound for the partial sums of
$\Lambda(m)\eta(m)-\mathbf1_{\eta=\eta_0}$ is $O(X^{1/2}\log^2(2XT))$ for Dirichlet characters $\eta\bmod d$, uniformly for endpoints in this block. Orthogonality expands the progression $m\equiv-h\bmod d$ on units. Partial summation **after summing over shifts** gives a character average of weighted sums $\sum_h b_h\overline{\eta(-h)}$. Both the endpoint weights and the weights differentiated in $m$ after extracting factors $1/X$ and $1/X^2$ respectively satisfy $|b_h|\ll_N(1+|h|/Y)^{-N}$. Cauchy–Schwarz and orthogonality give

$$
 \frac1{\varphi(d)}\sum_{\eta\bmod d}\left|\sum_h b_h\overline{\eta(-h)}\right|
 \le\left(\sum_{u\bmod d}\left(\sum_{h\equiv u\bmod d}|b_h|\right)^2\right)^{1/2}
 \ll \sqrt Y+Y/\sqrt d.
$$

Indeed the total absolute mass is $O(Y)$ and the largest class has mass $O(1+Y/d)$. Thus the mixed error is
$\ll_\epsilon T^\epsilon X^{-1/2}(R\sqrt Y+\sqrt R\,Y)$.
Below $T$ use $r<a_0/2$. Above $T$ the two exponents are $r-1/2$ and $(r+b)/2-1$, both negative. Replacing the resulting smooth integer sums in $m$ by integrals costs $\ll_\epsilon T^\epsilon Y/X$ by the same derivative bounds and $|C_R(h)|\le C_R(0)\ll\log T$. These estimates absorb the logarithmically many blocks.

### Evaluation and the sharp window

In the main integral let $H=x/T$ vary with the real integration variable $x$. Poisson summation gives, for $q\ge1$,

$$
 \sum_{h\in\mathbb Z}c_q(h)\Phi(h/H)
  =2\pi H\sum_{\substack{j\in\mathbb Z\\(j,q)=1}}W(2\pi H j/q).
$$

There is no term at zero because $W$ vanishes there. Thus the right side vanishes for $q<c_W H$ and is $O_W(q)$ elsewhere, by counting the possible $j$. Möbius inversion for coprimality and bounded variation also give $\varphi(q)\int W+O_W(H\tau(q))$. Use the latter for $q\ge Z=\max(1,H\ell^6)$. Its weighted error is $O(1)$ by $\varphi(q)^{-1}\ll\log(2q)/q$ and $\sum_{q\le z}\tau(q)\ll z\log(2z)$. In the transition interval $c_WH\le q<Z$ the contribution is $O_W(1+\log\ell)$, using $\sum_{q\le z}(q/\varphi(q))^2\ll z$ and dyadic summation. The mean bound follows by expanding the product over primes dividing $q$, since the extra prime factor is $O(1/p)$ and divisibility costs $1/p$.

Finally $\sum_{q\le z}\mu^2(q)/\varphi(q)=\log z+O(1)$. For example, divide the corresponding Dirichlet series by $\zeta(1+s)$, obtaining local factors $(1+p^{-s}/(p-1))(1-p^{-1-s})$ with absolutely summable coefficients and logarithmic first moment at zero, and product one there. Since $b-1<r$, uniformly in the support we have $Z<R$ for all large $T$. Consequently the common main integral before normalization is

$$
 \int_0^\infty g(\alpha_x)^2\left[
  \big(\log R-\log_+(x/T)\big)\int W+O_W(1+\log\ell)\right]\frac{dx}{x}.
$$

This proves (1). The same calculation with $h=0$ alone gives the diagonal of both forms as $r\int W\int g^2+o(1)$, with $\Phi(0)=\int W$. The diagonal for $\Lambda$ itself is $\int W\int\alpha g(\alpha)^2\,d\alpha+o(1)$ by partial summation and the prime number theorem.

To pass to $W=\mathbf1_{[1,2]}$, first squeeze the nonnegative self term for $B_R$ by smooth upper and lower cutoffs, with the collar width fixed until after $T\to\infty$. For the mixed term use Cauchy–Schwarz on the collars. The normalized $B_R$ energy there is $O(\text{width})$ in the limit by (1), while the normalized $\Lambda$ energy on the entire enlarged interval stays bounded by the explicit formula and local count moments in Section 3. Even a bound independent of collar width suffices on the $\Lambda$ side. This gives (1) for the sharp dyadic window, which we denote by a subscript $I$.

## 3. Identification of the remaining term

Let $M$ be any subsequential ordinary pair spectrum in the [preceding note](GUE_GRAM_PAIR_ENDPOINT.md), accounting for all labels including the diagonal. For $\widehat f=g$ with Fourier convention $e^{-2\pi i x\xi}$, the explicit formula under RH gives

$$
 \sum_\gamma f(L(\gamma-t))=-D_\Lambda(t)/\ell+o(1)
$$

uniformly for $t\asymp T$. Indeed the negative-frequency sum is absent and $\int f=0$. The gamma integral is $o(1)$ by Stirling and Schwartz decay after removing its constant term. The pole evaluations are $O_N(T^{b/2}(1+T)^{-N}\ell^{O_N(1)})$ by integration by parts. The omitted distant zeros are negligible. Fujii's bound as in [Arias de Reyna and Rodgers, Corollary 35](https://arxiv.org/abs/2311.13441) controls the second moment across comparable intervals. Along the subsequence defining $M$, testing the raw pair limit on $f\otimes\bar f$ yields

$$
 Q_I(\Lambda,\Lambda)\ \longrightarrow\ \int g^2\,dM.
$$

The reflected argument of the spectral transform is immaterial since $M$ is even. In particular $Q_I(B_R,E_R)=o(1)$ follows from (1). Write $\operatorname{Off}_I$ for the terms with unequal indices in $Q_I$. Subtracting the diagonal gives

$$
\begin{aligned}
 \lim Q_I(E_R,E_R)&=\int g^2\,dM-\int g^2[r-(\alpha-1)_+]\,d\alpha,\\
 \lim \operatorname{Diag}_I(E_R,E_R)&=\int g^2(\alpha-r)\,d\alpha,\\
 \lim \operatorname{Off}_I(E_R,E_R)&=\int g^2\big[dM-\min(\alpha,1)d\alpha\big].
\end{aligned} \tag{2}
$$

All limits here refer to the same subsequence. The last equality uses exact cancellation of $r$ and retains the entire residual off the diagonal. In particular, $B_R$ is not assumed to be an exact finite orthogonal projection.

There is a further simplification of the arithmetic target. All proper prime powers can be removed from the $\Lambda$ part of $E_R$ without affecting (2). On $[X,2X]$ there are $O(\sqrt X\log X)$ such indices. Their squared coefficient mass with the $1/\sqrt n$ weight is $O(X^{-1/2}\log^3 T)$. The normalized mean square over the dyadic height interval before division by $\ell^2$ is at most a constant times $(1+X\log X/T)$ times this mass, by bounding $|K(T\log(m/n))|$ by $\min(1,CX/(T|m-n|))$ and using $2|uv|\le |u|^2+|v|^2$. Summing dyadic norms costs only logarithms. Both $a_0>0$ and $b<2$ give a power saving. Cauchy–Schwarz handles the cross terms and the diagonal separately. This removes only the prime powers in $\Lambda$, never the composite arguments of $B_R$.

### No fixed-gap input is needed

Deleting any fixed finite set of differences $|n-m|$ from $A_{T,j}$ does not change its limiting values. To see this take fixed $h\ge1$ and first consider the $\Lambda\Lambda$ product. For a fixed primorial $P$, outside prime powers of primes dividing $P$ both $m,m+h$ must be coprime to $P$. The exceptional terms are negligible by geometric summation over prime powers. Bound $\Lambda(m+h)\le\log(m+h)$ and $|K|\le1$, then use the prime number theorem in the remaining fixed progression classes for $\Lambda(m)$, with partial summation. The normalized limsup is at most

$$
 O_{j,\chi,b}(1)\prod_{p\mid P,\ p\nmid h}(1-1/(p-1)),
$$

which tends to zero as $P$ grows. For the other products, first restrict to $m\ge T/\ell^2$. Here the window with fixed $h$ costs at most logarithmic factors in partial summation, so the fixed-shift mixed and self calculations above apply with main coefficient $C_R(h)=O_h(1)$ by $|c_q(h)|\le\sum_{d\mid h}d$. Their main terms after normalization are $O_{j,h}(1/\ell)$. Below this cutoff $|K|\ll_h\ell^{-2}$, and Cauchy–Schwarz with the diagonal bounds controls absolute products (also with indices translated by fixed $h$, by slightly enlarging the cutoff). Thus even $h=2$ can be omitted. This statement does not extend to a polynomially increasing range of shifts by taking limits one at a time.

## 4. How the alternating bound forces spectral equality

Apply (2) with $g(\alpha)=\chi(\alpha)e^{-2\pi j(\alpha-1)}$ for each fixed $j$. The entire region below one cancels by Montgomery's theorem, including when the cutoff straddles one. Let $\sigma=(M-d\alpha)|_{[1,\infty)}$ and push $\chi^2\,d\sigma$ forward by $x=e^{-4\pi(\alpha-1)}$ to a finite signed measure $\nu$ supported on $[0,1]$. On the same subsequence for every $j$ we have

$$
 a_j:=\lim A_{T,j}=\int(-x)^j\,d\nu(x).
$$

In particular a possible atom at one has not been silently removed. Assume (A). Enlarge $C$ to cover finitely many initial terms, which are bounded by (2) and uniform local spectral bounds. Set $V=\|\nu\|_{\rm TV}$. Then

$$
 \sum_{j=0}^k \binom{k}{j}a_j=\int(1-x)^k\,d\nu(x)\ge -V.
$$

For $k=n+\lfloor n/\rho\rfloor$, the term $\binom{k}{n}\rho^n$ is a maximum among $\binom{k}{j}\rho^j$ by the ratio of consecutive terms. Positivity of all $C\rho^j-a_j$ gives

$$
 \binom{k}{n}(C\rho^n-a_n)\le C(1+\rho)^k+V,\qquad
 (1+\rho)^k\le(k+1)\binom{k}{n}\rho^n .
$$

Using the original upper bound when $a_n\ge0$, we obtain the explicit two-sided estimate

$$
 \boxed{\displaystyle |a_n|\le(C+V)(1+n+n/\rho)\rho^n.} \tag{3}
$$

In fact only the one-sided bounds through index $k$ are used for this particular $n$. This elementary step replaces the analytic multiplier argument for the modified arithmetic test. The following support inference is still an analytic step. The Laurent series at infinity of $\int(z-x)^{-1}\,d\nu(x)$ now converges for $|z|>\rho$. It agrees there in both half-planes with the original transform by analytic continuation and is real on the real axis to the right of $\rho$. Stieltjes inversion shows that $\nu$ vanishes on $(\rho,1]$. Injectivity of the change of variables and $\chi=1$ give $M=d\alpha$ on $[1,\kappa)$.

Conversely, this spectral equality for every limit implies (A) by (2) and the uniform variation bound on the fixed compact support. By the preceding note the equality is equivalent to $\mathcal E_2(a)\ll e^{-4\pi\kappa a}$ and also to the original shift $0,1/2$ upper tests. For the forward implication alone no tilted inversion is required. Integrate the remaining exponentially damped tail from $\kappa$ onward against translation bounded measures.

## 5. Better bounds for both of the original shifts

These bounds use RH and Dirichlet GRH alone in the preceding paper arguments. For every $1<\alpha<3/2$, the first identity in (2) and positivity imply the measure inequality

$$
 dM(\alpha)\ge(3/2-\alpha)\,d\alpha
$$

on that open interval. Indeed for any compact subinterval take $r$ tending up to $1/2$ and choose $a_0$ closer to one from below, with $b$ above the subinterval. Nonnegative continuous tests are limits of squares of smooth compactly supported functions there. Positivity includes any extra atom at one. This is a localized version of the GGÖS lower bound. We have used no additional progression hypothesis such as Walker's AP conjecture.

In the variable $x=\alpha-1\ge0$ put $B(x)=(1/2-x)_+$ and $dN(x)=dM(1+x)-B(x)\,dx\ge0$. For $q=4\pi n$, recall the limiting discrepancy

$$
 D_M(n,v)=2e^{-q}\int_0^\infty e^{-qx}\cos(2\pi v(1+x))
                [dN(x)-(1-B(x))\,dx].
$$

At $v=1/2$ the $N$ contribution is nonpositive up to $x=1/2$, leaving a uniformly exponentially small tail by translation boundedness. Thus

$$
\begin{aligned}
 D_M(n,1/2)
 &\le e^{-q}\operatorname{Re}\left(\frac1{q-i\pi}+\frac2{(q-i\pi)^2}\right)+O(e^{-3q/2})\\
 &=e^{-q}\left(\frac1q+\frac2{q^2}-\frac{\pi^2}{q^3}+O(q^{-4})\right).
\end{aligned}
$$

For $v=0$ take the cosine autocorrelation $A$ from “An endpoint bound under RH” in the preceding note, with support radius $b_*=3/4$. The same positivity comparison gives

$$
 \int A(x)dN(x)
 \le 1-\int_0^{b_*}(1-3x+B(x))A(x)\,dx
 \le 1-\frac{6b_*-4b_*^2}{\pi^2}
 =1-\frac9{4\pi^2}.
$$

Here $B(x)\ge1/2-x$ and the autocorrelation is nonnegative. The quadratic is optimized at $3/4$. As before $e^{-qx}\le A(x)$ on $[0,3/8]$ for large $q$. The exact baseline integral is $1/(2q)+(1-e^{-q/2})/q^2$. Hence

$$
 D_M(n,0)\le
 2e^{-q}\left(1-\frac9{4\pi^2}-\frac1{2q}-\frac1{q^2}+O(e^{-3q/8})\right).
$$

Taking absolute values for arbitrary $v$ instead yields
$\mathcal E_2(n)\le (2-9/(2\pi^2)+O(1/n))e^{-4\pi n}$.
All these estimates are uniform over the limiting spectra, so they pass to the original limsups. They also hold for large real widths. There is a further explicit improvement by keeping the full positive part of $B$ in the last comparison. Subtract from the mass bound the additional amount

$
 \int_{1/2}^{3/4}(x-1/2) A(x)\,dx
 =\frac{3(5\pi-9\sqrt3)}{32\pi^3}>0 .
$

Consequently the uniform leading coefficient for $\mathcal E_2$ can be taken to be $2+3(9\sqrt3-29\pi)/(16\pi^3)=1.54333200138\ldots$.

The missing positive improvement in the exponent would require (A) or an equivalent arithmetic estimate. Even that improvement addresses only a finite band at order two.

## 6. Verification boundary and literature

* The accompanying Lean development defines the actual Möbius and von Mangoldt weights, the finite dyadic kernel and the signed arithmetic test. It checks the finite Gram decomposition with its cross term, the integral binomial identity, the mode bound and (3) for measures written as an integrable real density against a positive measure. One can take this measure to be the total variation. The theorem `arithmetic_recovery` makes both the subsequential limit identification and the missing upper bound explicit hypotheses. The theorem `half_shift_sign` checks the sign on the first half unit, and `improved_mass` checks the coarser constant using the integral values as hypotheses.
* The GRH estimates, smoothing, explicit formula, support identification by inversion, the evaluations of the autocorrelation integrals, and the limits involving actual zeta ordinates are paper arguments. Wolfram Language was used to check the elementary transform of the dyadic window, the binomial sums, the optimized quadratic, its positive-part correction and the half-shift rational expression.
* [Carneiro, Chandee, Chirre and Milinovich](https://arxiv.org/abs/2108.09258) study the connection between form factors, variances and logarithmic derivatives. [Lagarias and Rodgers, Theorem 2.4](https://arxiv.org/abs/1905.12123) state the classical restricted-support input. [Matomäki, Radziwiłł and Tao, Theorem 1.3](https://arxiv.org/abs/1707.01315) give averaged correlations in a different range. Taking absolute errors in that result does not control (A) in the short ranges near $X=T$.
