# A common upper bound for the separated-window criterion

## Statement and status

For $T>2\pi$ large enough that the block contains zeros, take all actual zero occurrences in $(T,2T]$ and put

$$
 L=\frac{\log(T/(2\pi))}{2\pi},\qquad D=N(2T)-N(T),\qquad
 F_T(q)=\frac1D\sum_{i\ne j}(q-L|\gamma_j-\gamma_i|)_+.
$$

Labels are counted with analytic multiplicity. Distinct labels of equal height contribute $q$ each. The sine reference is

$$
 F_*(q)=2\int_0^q(q-u)(1-\operatorname{sinc}^2(\pi u))\,du,\qquad
 V_*(q)=F_*(q)+q-q^2,
$$

where $\operatorname{sinc}(x)=\sin(x)/x$ with value one at zero. Write $B_T=F_T-F_*$.

**Unconditional paper theorem.** There are absolute constants $K,B\ge0$ such that

* For each fixed real $q\ge1$, eventually $B_T(q)\le K\log(3+q)$.
* Eventually, simultaneously for $0\le q\le1$, $B_T(q)\le Bq$.

Consequently a single $A$ gives $B_T(q)\le A\sqrt q$ eventually at each fixed positive real $q$. This implies the rational statement `TriangleSqrtUpper`. No passage to a common height threshold over an unbounded family of radii is used.

**Lean status.** [DyadicFujiiTriangle](Analysis/DyadicFujiiTriangle.lean) proves the transfer from the statement of Fujii's second moment. The analytic estimate itself is an explicit premise. [DyadicFujiiCalibration](Analysis/DyadicFujiiCalibration.lean) gives a sharper alternative from the full prefix formula. Neither route assumes RH, PCC, GUE, simplicity or a separation bound. The two external estimates are alternatives.

## 1. From the continued argument to the observed variance

Use [Arias de Reyna and Rodgers, Theorem 34, p. 27](https://arxiv.org/pdf/2311.13441#page=27) at $k=1$. For $0<h\le1$ the estimate gives

$$
 J_T(h)=\frac1T\int_T^{2T}(S(t+h)-S(t))^2\,dt
 \le C\log(3+h\log T).
$$

The constant is independent of the choice of shift within this bound. Even a formulation with a threshold depending on the bounded function $h(T)$ gives the eventual uniform assertion here. Otherwise choose counterexamples at increasing $T_n\to\infty$ and use those shifts at $T_n$, filling in the remaining heights by $1$. This contradicts the estimate for the resulting bounded function. Only strictly positive shifts are needed.

Set $h=q/L$ for fixed $q>0$. Eventually $0<h\le1$, and
$h\log T=2\pi q\log T/\log(T/(2\pi))\to 2\pi q$.
For uniform $t$ on $[T,2T]$, let $n=N(t+h)-N(t)$, $m=\mathbb E n$ and $V=\operatorname{Var}n$. Use the exact gamma density $\mu$ of the repository. With $G(t,h)=\int_t^{t+h}\mu(u)\,du$ the increment $X=n-G$ agrees with $\Delta_h S$ almost everywhere. Indeed the continued contour argument agrees in increments at all good endpoint heights. The exceptional heights and their translates are null. Reflection $v=2T-t$ gives exactly the repository's mean and variance integrals, up to null endpoints.

Stirling gives $|\mu(u)-L|\le K_0$ for $T\le u\le 2T+1\le3T$ and $T$ large. Thus $e=K_0 h$ bounds $|G-q|$. The identities

$$
 (n-q)^2-X^2=(G-q)(2(n-q)-(G-q)),\qquad
 \mathbb E (n-q)^2=V+(m-q)^2
$$

give the finite estimate

$$
 |V+(m-q)^2-J_T(h)|\le 2e(m+q)+e^2 .
$$

Since $m\to q$, this proves $V-J_T(h)\to0$ without any second-moment hypothesis. In particular no factor of two is lost on the right side of Fujii's inequality.

## 2. The signed endpoint correction and the large radii

Put $\lambda_T=D/(TL)$. For clarity, extend $n(t)$ by zero outside $[T,2T]$ and let $b(t)$ count the labels in $(T,2T]\cap(t,t+h]$ for **all** real starts. The signed endpoint term in [the fixed-width identities](DYADIC_FIXED_WIDTH_VARIANCE.md) is

$$
 E_T=\frac1T\int_{\mathbb R}
 \{n(t)(n(t)-1)-b(t)(b(t)-1)\}\,dt.
$$

The integrand vanishes off $[T-h,T]\cup[2T-h,2T]$. Each count there is $O(\log T)$ by the unit-interval bound from Riemann–von Mangoldt. Thus $E_T=O(h\log^2 T/T)$. Likewise $\int b=hD$, so $m=hD/T+O(h\log T/T)=q\lambda_T+o(1)$. The same counting formula gives $D=TL+O(T)$ and $\lambda_T\to1$. This justifies the mean limit used above.

Every ordered pair of distinct block labels occurs together on a set of starts of length $(h-|\gamma_i-\gamma_j|)_+$. Consequently $T^{-1}\int b(b-1)=\lambda_T F_T(q)$, while $T^{-1}\int n(n-1)=V+m^2-m$. Subtraction gives the exact identity

$$
 \lambda_T F_T(q)-F_*(q)-(J_T(h)-V_*(q))
 =(V-J_T(h))+(m^2-q^2)-(m-q)-E_T.
$$

Since $D>0$ eventually, division is legitimate. Substitute the upper bound for $J_T$ **before** dividing by $\lambda_T$. The resulting majorant converges, so for every $\varepsilon>0$, eventually

$$
 B_T(q)\le C\log(3+2\pi q)-V_*(q)+\varepsilon. \tag{1}
$$

This order of operations avoids multiplying an uncontrolled second moment by a vanishing normalization error. The sine mass $M(u)=\int_0^u(1-\operatorname{sinc}^2(\pi x))\,dx$ is nonnegative and at least $u-1/2$ by the half-line sinc-square integral. Integration of $2M$ gives $F_*\ge0$ and $V_*\ge0$.

For $q\ge1$, $3+2\pi q\le(3+q)^2$ and $\log(3+q)\ge1$. Taking $\varepsilon=1$ yields $K=2C+1$. Also $\log(3+q)\le\log(4q)\le2\sqrt q$ by $\log x\le x-1$ applied to $2$ and $\sqrt q$.

## 3. Small radii and the common constant

For every $d\ge0$ and $0\le q\le1$, $(q-d)_+\le q(1-d)_+$. Summing over the same ordered labels gives $F_T(q)\le qF_T(1)$. Since $F_*(1)\le1$, one height threshold at radius one suffices for

$$
 B_T(q)\le q(1+K\log4)\qquad (0\le q\le1).
$$

Now take $A=\max\{1+K\log4,2K\}$ and use $q\le\sqrt q$ below one. This completes the paper proof.

## 4. A sharper alternative using the prefix main term

[Goldston, Lee, Schettler and Suriajaya, Proposition 2, (5.6)](https://arxiv.org/pdf/2503.15449#page=4) gives the unconditional prefix estimate used in `ActualZeroOrdinate.FujiiArgumentEstimate`. With $\ell_X=\log(2+h\log X/(2\pi))$, the normalized moment on $[0,X]$ is $\ell_X/\pi^2$ with error at most $a\sqrt{\ell_X}$. The discrepancy and the usual argument are bounded on each fixed initial compact interval, and above it the increments agree almost everywhere. The resulting $O(1/X)$ change in the normalized moment is absorbed by increasing $a$ since $\ell_X\ge\log 2$.

Take twice the prefix moment at $2T$ minus the prefix moment at $T$, using the **same** $h=q/L$ in both. Both logarithms tend to $\ell=\log(2+q)$. Thus (1) holds with $C\log(3+2\pi q)$ replaced by $\ell/\pi^2+3a\sqrt\ell$.

For $u\ge1$, integration by parts gives the [sinc-square tail estimate](Analysis/SineGapTail.lean). Indeed, replace $2\sin^2(\pi x)$ by $1-\cos(2\pi x)$. Integrating the cosine against $x^{-2}$ by parts bounds its integral from $u$ to infinity by $(u^{-2}+2\int_u^\infty x^{-3}dx)/(2\pi)=1/(\pi u^2)$ in absolute value. Hence

$$
 V_*'(u)=2\int_u^\infty\operatorname{sinc}^2(\pi x)\,dx
 \ge \frac1{\pi^2u}-\frac1{\pi^3u^2}
 \ge \frac1{\pi^2(2+u)} .
$$

The last inequality is equivalent to $2\pi u\ge u+2$. Since $V_*(1)\ge0$, this gives $V_*(q)\ge(\ell-\log3)/\pi^2$. Hence, eventually for each fixed $q\ge1$,

$$
 B_T(q)\le 3a\sqrt{\log(2+q)}+\frac{\log3}{\pi^2}+1 .
$$

This stronger comparison uses the main term in the published prefix theorem. Theorem 34 alone gives the first route.

## 5. What remains for PCC

Let $Cf(r)=f(3r)-2f(2r)+f(r)$. The sole remaining **research** hypothesis in the paper argument is

$$
 \liminf_{T\to\infty}CF_T(r)\ge CF_*(r)\quad\text{for every fixed }r\in\mathbb Q_{>0}.
$$

Apply [the separated-window theorem](Analysis/DyadicSeparatedWindows.lean) with the common square-root constant. This gives the rational variance law, strict positive-gap PCC, and density one of simple critical-line occurrences both cumulatively and on dyadic blocks. The dyadic triangle uses the actual number of labels $D$ throughout. A density-one conclusion alone cannot exclude individual exceptions.

In Lean, `pcc_and_density_one_of_separated_fujii` takes `FujiiDyadicSecondMoment` followed by `SeparatedWindowLower`. Alternatively, supply `(triangleLogUpper_of_prefix hf).sqrt_upper` to `pcc_and_density_one_of_separated` for `hf : ActualZeroOrdinate.FujiiArgumentEstimate`. Both analytic inputs have published proofs. Their formal proofs remain open. No domain-specific axiom is added.

### Which existing estimates are relevant?

* [GLSSZeroCounts](Analysis/GLSSZeroCounts.lean) defines `MontgomeryPositiveGap.FujiiArgumentIncrementUpper`. It bounds each fixed unfolded prefix width. The checked implication `fujiiArgumentIncrementUpper_of_prop_two` takes a uniform physical-shift estimate as a premise. A bound at fixed prefix widths cannot simply be applied to the two moving unfolded widths in Section 4.
* [ActualChronologicalHalfTurn](Analysis/ActualChronologicalHalfTurn.lean) defines the uniform physical-shift premise `FujiiArgumentEstimate` and deduces a clipped prefix count estimate. Section 4 uses the former directly to retain the main term.
* [DyadicGapVarianceDuality](Analysis/DyadicGapVarianceDuality.lean) and [DyadicFujiiEndpointEstimate](Analysis/DyadicFujiiEndpointEstimate.lean) contain `fujii_transfer` and `fujii_unfolded_pairs`. Both transfer a supplied variance limit. Neither supplies Theorem 34. The endpoint estimate itself is independent of that limit.
* [MovingOrdinateSelbergRemainder](Analysis/MovingOrdinateSelbergRemainder.lean) proves `contourArgument_sub`, the good-height identity used to change argument conventions. Its proof needs no moment input.
