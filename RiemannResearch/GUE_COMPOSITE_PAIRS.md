# A power-saving comparison for the alternating test at 9/8

**Scope.** Assume RH and GRH for Dirichlet $L$-functions. We bound specified parts of the actual off-diagonal sum for $\Lambda-B_R$. We also prove exponential decay for a binomial average. The individual estimate (A) stays open. No Hardy–Littlewood asymptotic or determinantal assumption is used.

## 1. Original test and the reduced sum

Use the definitions of [the Ramanujan residual](GUE_ALTERNATING_RESIDUAL.md). Put $\ell=\log T$, $\alpha_n=\log n/\ell$, $R=\lfloor T^{1/3}\rfloor$,
$c_q(n)=\sum_{d\mid(q,n)}d\mu(q/d)$ and

$$
 B_R(n)=\sum_{q\le R}\frac{\mu(q)c_q(n)}{\varphi(q)},\quad
 E(n)=\Lambda(n)-B_R(n),\quad
 f_j(\alpha)=\chi(\alpha)e^{-2\pi j(\alpha-1)} .
$$

Here $\chi$ is real smooth supported compactly in $(3/4,5/4)$ and one on $[1,9/8]$. Let $K(u)=\int_1^2\cos(su)\,ds$. Define, for any fixed amplitude $g$ and even kernel $J$,

$$
 {\cal C}_{g,J}(x,y)=\frac1{\ell^2}\sum_{m\ne n}
 \frac{g(\alpha_m)g(\alpha_n)}{\sqrt{mn}} J(T\log(m/n))x(m)y(n).
$$

The ordered sum includes both orientations. For $\rho=e^{-\pi/2}$, the problem is to establish, with a common $C$,

$$
 \limsup_{T\to\infty} A_{T,j}\le C\rho^j,\qquad
 A_{T,j}=(-1)^j{\cal C}_{f_j,K}(E,E) .\tag{A}
$$

The following reduction keeps the same upper-bound direction. For each fixed $j\ge32$ choose

$$
 t=\frac1{32j},\quad \beta=\frac98-32t,\quad
 u=\frac18,\quad v=\frac38-8t,\quad z=\frac18-16t,\quad
 U=\lfloor T^u\rfloor,\quad V=\lfloor T^v\rfloor,\quad H=\lfloor T^z\rfloor .
$$

Choose a smooth function $\theta_j:\mathbb R\to[0,1]$, equal to one up to $9/8-2/j$ and zero from $\beta$ onward. Put $g=f_j\theta_j$. Choose any fixed real smooth even $\eta$ supported in $[-2,2]$ and identically one on $[-1,1]$. Put $J(u')=K(u')\eta(u'/T^t)$. Now set

$$
 b_U(a)=-\sum_{d\mid a,\ d\le U}\mu(d)\quad(a>U),
 \qquad
 P(n)=\sum_{\substack{ap=n,\ a>U\\ p>V,\ p\ {\rm prime}}} b_U(a)\log p .
$$

Define $C_{T,j}$ by $(-1)^j{\cal C}_{g,J}(P,P)$ restricted to $(m,n)=1$ and $0<|m-n|\le H$. The paper comparison is

$$
 (-1)^j{\cal C}_{g,K}(E,E)
   =C_{T,j}+O_{j,\epsilon}(T^{-t+\epsilon}) , \qquad
 \limsup_T |A_{T,j}-C_{T,j}|\ll \rho^j. \tag{1}
$$

In the first formula one can take $\epsilon=t/2$. In the second the implied constant is independent of $j$. The first formula concerns the tapered sum. The second accounts for the original cutoff. Thus (A) is equivalent to the same bound for $C_{T,j}$.

Every retained product is composite. Each has at most two prime divisors exceeding $V$, even counted with multiplicity, since $3v>\beta$. Also $T^{\beta-1+t}=o(H)$ and $H<U<V$. Nonzero terms satisfy $|m-n|\le 2T^{\beta-1+t}$ by the mean value theorem for the logarithm. If $m=ap,n=bq$ then $p\ne q$, $a\ne b$, $p\nmid b$ and $q\nmid a$ already follow from the gap restriction. Coprimality eliminates all remaining common factors.

## 2. Tapering and the high-frequency cutoff

The preceding note identifies each common subsequential limit for fixed $f_j$ or $g$ as the integral of its square against $dM-\min(\alpha,1)d\alpha$ on the positive band, with the alternating sign. The measures have uniformly bounded mass there. The difference of the two squares is supported in $\alpha\ge9/8-2/j$ and bounded by $\|\chi\|_\infty^2 e^{8\pi}\rho^j$. This proves the taper error, including possible endpoint atoms. There is no uniform-in-$j$ claim about convergence as $T$ grows.

For the second cutoff, a useful separate estimate under RH is

$$
 D_E(y):=\sum_n g(\alpha_n) E(n)n^{-1/2-iy}
 \ll_{g,\epsilon} (T(2+|y|))^\epsilon .\tag{2}
$$

This includes small $y$. To see the pole cancellation, write

$$
 b_q(s)=\frac{\mu(q)}{\varphi(q)}\sum_{d\mid q} d^{1-s}\mu(q/d),\qquad
 L_R(s)=\sum_{q\le R}b_q(s).
$$

Then $L_R(1)=1$ exactly and the Dirichlet series of $E$ is $-\zeta'/\zeta(s)-\zeta(s)L_R(s)$. It is regular at one. The coefficient series initially on the right satisfies

$$
 \sum_{q\ge1}b_q(s)q^{-w}
 =\frac1{\zeta(s+w)}
 \prod_p\left(1+\frac{(1-p^{-s})p^{-w}}{(p-1)(1-p^{-s-w})}\right).
$$

The product converges absolutely and uniformly for $\Re s\ge1/2+\delta$, $\Re w\ge\delta>0$. For sharp integer $R$ use a smooth cutoff equal to one up to $R$ and zero at and after $R+1$, interpolating by a fixed smooth transition. Its Mellin transform at $\delta+i\tau$ is $O_\delta(R^\delta (1+|\tau|)^{-1}(1+|\tau|/R)^{-2})$ by integration by parts. Move the $w$ line from 2 to $\delta$. Under RH the reciprocal zeta factor has subpower growth on this strip. Hence $L_R(s)\ll_\delta R^{2\delta}\log(2R)(2+|\Im s|)^\delta$. For the bounds on zeta and its reciprocal see [Titchmarsh, Chapter XIV, (14.2.5)–(14.2.6)](https://sites.math.rutgers.edu/~zeilberg/EM18/TitchmarshZeta.pdf#page=173).

In the outer Mellin inversion for $g(\log x/\ell)$ shift to $\Re s=1/2+\delta$ for the Dirichlet series. The Mellin transform on the shifted line costs at most $O_{g,N}(T^{\beta\delta}\ell(1+|\Im s-y|)^{-N})$ by integration by parts. The logarithmic derivative on this line has subpower growth by the preceding bounds and Cauchy's estimates. Taking $\delta$ sufficiently small gives (2).

Multiplying the transform $K$ by $\eta(\cdot/T^t)$ convolves the symmetric half-weight indicator of $[1,2]\cup[-2,-1]$ with an approximate identity of mass one. Its weighted $L^1$ error, with weight $1+|s|$ in the height variable, is $O(T^{-t})$. Indeed translation of the indicator through distance $h$ costs $O(|h|+h^2)$ and the inverse transform is Schwartz. The diagonal is unchanged. Integrating $|D_E(Ts)|^2/\ell^2$ and using (2) proves the $O_{j,\epsilon}(T^{-t+\epsilon})$ kernel replacement in (1).

## 3. Vaughan decomposition and removal of the short part

Write $T^\epsilon$ for subpower losses, with $\epsilon$ arbitrarily small at each fixed $j$. Put $D=\max(UV,R)$, $d_0=u+v=1/2-8t$, and

$$
 L=\mu_{\le U}*\log-\mu_{\le U}*\Lambda_{\le V}*1,\qquad
 F=(\delta_1-\mu_{\le U}*1)*\Lambda_{>V},\qquad G=L-B_R .
$$

Here $*$ denotes Dirichlet convolution, $1$ the constant one sequence and $\delta_1$ the convolution identity. By [Vaughan's identity, Tao, Lemma 18](https://terrytao.wordpress.com/2015/01/10/254a-notes-3-the-large-sieve-and-the-bombieri-vinogradov-theorem/), $\Lambda=L+F$ above $V$. On our support $E=G+F$. With $\mathcal C=\mathcal C_{g,J}$ the exact identity is

$$
 \mathcal C(E,E)-\mathcal C(F,F)=
 \mathcal C(E,G)+\mathcal C(G,E)-\mathcal C(G,G). \tag{3}
$$

### Divisor and Ramanujan coefficients

A short row $A(n)=\sum_{d\mid n,\ d\le D}\lambda_d(n)$ has the finite expansion $A(n)=\sum_{q\le D}\widehat A_q(n)c_q(n)$ with $\widehat A_q(x)=\sum_{q\mid d,\ d\le D}\lambda_d(x)/d$. This follows by summing $c_q(n)$ over $q\mid d$. For $L$ the divisor coefficients are

$$
 \lambda_d(x)=\mathbf1_{d\le U}\mu(d)\log(x/d)
  -\sum_{\substack{kl=d\\k\le U,\ l\le V}}\mu(k)\Lambda(l).
$$

For $B_R$ they are $d\sum_{q\le R,\ d\mid q}\mu(q)\mu(q/d)/\varphi(q)$. All coefficients and their $x\partial_x$ derivatives are $O(T^\epsilon)$ on our blocks. The Ramanujan coefficients and derivatives are therefore $O(T^\epsilon/q)$.

For $q\le U$ we have

$$
 \widehat L_q(x)=\frac{\mu(q)}{\varphi(q)}
 +O_\epsilon\left(\frac{T^\epsilon}{\sqrt{qU}}\right). \tag{4}
$$

Indeed, in the first term one obtains $\mu(q)/q$ times
$\sum_{m\le U/q,(m,q)=1}\mu(m)m^{-1}\log(x/(qm))$.
The complete series $\zeta(s)^{-1}\prod_{p\mid q}(1-p^{-s})^{-1}$ at one is zero and its derivative is $q/\varphi(q)$. Under RH the summatory Möbius bound with coprimality is $O_\epsilon(y^{1/2+\epsilon}q^\epsilon)$, by convolving the unrestricted bound with the indicator of integers whose prime factors divide $q$. Partial summation bounds the tails in the value and derivative. In the second term fix $l$ and put $q'=q/(q,l)$. The inner $\sum_{k\le U,q'\mid k}\mu(k)/k$ is $O_\epsilon(T^\epsilon/\sqrt{q'U})$. Now $\sum_{l\le V}\Lambda(l)\sqrt{(q,l)}/l\ll T^\epsilon$ by divisor expansion. This proves (4). Hence $\widehat G_q$ satisfies the error bound through $\min(U,R)$.

### Dyadic error estimates

On $m\asymp X$ take $n=m+h$. The cutoff makes $0<|h|\ll Y=XT^{-1+t}$. The weight of a pair without $\ell^{-2}$ is $O_j(X^{-1})$ and its derivative in $m$ is $O_j(X^{-2})$. In fact $u'K'(u')=2\cos(2u')-\cos(u')-K(u')$ is bounded, and $m\partial_m(T\log(1+h/m))=O(|T\log(1+h/m)|)$. Smooth dyadic partitions preserve these bounds. We use the weaker derivative bound $O_j(T^t X^{-2})$. No linearization is needed.

For two short rows the mean at $h$ is
$\sum_q\widehat A_q(x)\widehat B_q(x+h)c_q(h)$ by orthogonality of reduced fractions, with coefficients frozen at the integration variable. Count congruences by the Chinese remainder theorem, with error at most one per pair of divisors on every interval, and apply partial summation. The error summed over shifts is

$$
 \ll T^\epsilon D^2YT^t/X\ll T^{2d_0-1+2t+\epsilon}.
$$

For $\Lambda$ against $G$ the mean is
$\sum_{q\le D}\mu(q)\widehat G_q(x+h)c_q(h)/\varphi(q)$ by averaging over reduced residues. The mixed error is

$$
 \ll T^{t+\epsilon}X^{-1/2}(D\sqrt{Y}+\sqrt D\,Y)
 \ll T^\epsilon\left(T^{d_0-1/2+3t/2}+T^{(d_0+\beta)/2-1+2t}\right).
$$

For each modulus $d$ open the unit progressions $m\equiv-h\bmod d$ by characters. Under Dirichlet GRH the centered partial sums of $\Lambda(m)\psi(m)$ are $O(\sqrt X\log^2(2dX))$ uniformly on the block. At each endpoint in partial summation, sum the shifts before taking absolute values over characters. The same estimate applies to the differentiated weight after normalization. For $|b_h|\le1$ supported on $|h|\ll Y$ the character average of $|\sum_{h\ne0}b_h\overline{\psi(-h)}|$ is at most $O(\sqrt Y+Y/\sqrt d)$ by Cauchy and orthogonality. The largest class mass is $O(1+Y/d)$ and the total is $O(Y)$. Nonunit exceptions, prime powers with base dividing $d$, cost at most $T^\epsilon DY/X$ in total, since there are $O(\log^2 T)$ such powers per $d$.

In $\mathcal C(E,G)$ the common means cancel for $q\le R$. The divisor formula gives $\sum_{0<|h|\ll Y}|c_q(h)|\ll Y\tau(q)$. Thus the remaining $q>R$ contribute $O(T^\epsilon Y/R)$ on a block. For $\mathcal C(G,G)$ use (4) up to $\min(U,R)$ and the trivial estimate above it. This costs $O(T^\epsilon Y/\min(U,R))$. Since $\beta-1+t-u=-31t$ and $d_0-1/2+3t/2=-13t/2$, the right side of (3), including logarithmic losses, is $O_{j,\epsilon}(T^{-t+\epsilon})$.

## 4. Deleting common factors and higher powers

We prove the stronger absolute estimate over common divisors for $F$,

$$
 \sum_{d>1}\big|\mathcal C(F\,\mathbf1_{d\mid\cdot},F\,\mathbf1_{d\mid\cdot})\big|
 \ll_{j,\epsilon} T^{-t+\epsilon}. \tag{5}
$$

Here the absolute values are outside each signed correlation. All nonempty terms have $d\le |h|\ll Y$. A prime index $m$ cannot occur in the $\Lambda$ piece for a common divisor $d>1$ since $m>|h|$. The number of proper prime powers per block is $O(\sqrt X\log X)$. All rows are pointwise $O_\epsilon(T^\epsilon)$ by divisor bounds, and summing over the common divisors costs at most another divisor function. Hence in (5) replacing both $F=\Lambda-L$ by $-L$ costs $O_\epsilon(T^\epsilon Y/\sqrt X)$ per block.

Set $m=da,\ n=d(a+k)$. The Ramanujan expansion of $L(da)$ as a function of $a$, with the real argument $x$ held fixed in the coefficients, has coefficients

$$
 \gamma_{q,d}(x)=\sum_{\substack{s\le D\\s/(s,d)=q}}
   \frac{\varphi(s)}{\varphi(q)}\widehat L_s(x).
$$

Indeed $c_s(da)=\varphi(s)c_{s/(s,d)}(a)/\varphi(s/(s,d))$ by reduction of units. Each $s$ in the sum equals $qe$ for some $e\mid d$, so $|\gamma_{q,d}|\ll T^\epsilon/q$. If $qd\le U$, all these indices are present and (4) applies. The ideal contribution is zero. For $(q,d)>1$ there are no squarefree $s$ in this fiber. For $(q,d)=1$ its squarefree terms give $\mu(q)\sum_{e\mid d}\mu(e)/\varphi(q)=0$ because $d>1$. Therefore

$$
 |\gamma_{q,d}|\ll T^\epsilon \sqrt{d/(qU)}\quad(q\le U/d).
$$

Apply the same divisor count to $a$ at nonzero shift $k$. Each original divisor condition $e\mid da$ is just $e/(e,d)\mid a$. There are at most $D^2$ pairs of divisors. The error is $\ll T^{t+\epsilon}D^2Y/(dX)$ because the weight remains $O(1/X)$ and there are $O(Y/d)$ shifts. The main integral now has a factor $1/d$ from scaling. Use $\sum_{0<|k|\ll Y/d}|c_q(k)|\ll(Y/d)\tau(q)$ and sum the squared bounds on $\gamma_{q,d}$, splitting at $U/d$. This gives

$$
 \ll \frac{T^\epsilon Y}{d^2}
   \left(\sum_{q\le U/d}\frac{d}{qU}+\sum_{q>U/d}q^{-2}\right)
 \ll \frac{T^\epsilon Y}{dU}.
$$

Summation over $d$ proves (5). The identity $\mathbf1_{(m,n)=1}=\sum_{d\mid(m,n)}\mu(d)$ deletes all noncoprime pairs within this error.

In $F$ the coefficient $\delta_1-\mu_{\le U}*1$ vanishes through $U$ and equals $b_U$ thereafter. Replacing $F$ by $P$ removes only terms with a prime power $p^k>V$, $k\ge2$, dividing the index. The count of such indices on the block is $O_\epsilon(XT^\epsilon/\sqrt V)$ since the sum of the reciprocals of such powers is $O_\epsilon(T^\epsilon/\sqrt V)$ by dyadic counting. With both orientations the cost is $O_\epsilon(T^\epsilon Y/\sqrt V)$. We have $\beta-1+t-v/2=-1/16-27t$. This proves the first formula in (1). This replacement can be made before or after the coprimality restriction because the bound is absolute at this step.

## 5. An alternative with no taper and no von Mangoldt weights

There is also a comparison on the **entire** original band $(3/4,5/4)$. Here take $g=f_j$, $\beta=5/4$, $t=1/48$, $U=\lfloor T^{7/16}\rfloor$, $V=1$, $D=U$ for large $T$. Use $J$ with this new $t$. Then

$$
 F(n)=\sum_{\substack{d\mid n\\d>U}}\mu(d)\log(n/d).
$$

In fact $\Lambda=\mu*\log$ and the second part of $L$ vanishes. Keep all of $F$, with no prime-power deletion at the end. The proof of (3)–(5) applies verbatim using $\min(U,R)=R$ in the self estimate. The exponents of the two character errors are $-1/32$ and $-11/96$; the CRT exponent is $-1/12$ and $Y/R\le T^{-1/16}$. Thus

$$
 A_{T,j}=\frac{(-1)^j}{\ell^2}
 \sum_{\substack{m\ne n\\(m,n)=1}}
 \frac{f_j(\alpha_m)f_j(\alpha_n)}{\sqrt{mn}} J(T\log(m/n))
 \sum_{\substack{d\mid m,\ e\mid n\\d,e>U}}
   \mu(d)\mu(e)\log(m/d)\log(n/e)
 + O_{j,\epsilon}(T^{-1/48+\epsilon}). \tag{6}
$$

Every contributing $d,e$ is squarefree and $[d,e]=de>T^{7/8}$. The complementary factors are at least two. This is a comparison with a new weighted sum. It does not assert absolute negligibility of every discarded summand individually. For a threshold closer to $T$, one may take $u=1/2-\lambda$, $t=\lambda/4$ with $0<\lambda<1/12$. The same inequalities give $[d,e]>T^{1-2\lambda}$ at the cost of replacing $1/48$ by $\lambda/4$ in the error exponent.

## 6. A proved exponential estimate for averages of widths

For the original $\chi$, on any common limiting subsequence the preceding note gives $a_j=\lim_T A_{T,j}=\int(-x)^j d\nu(x)$ on $[0,1]$. Here $\nu$ is the pushforward of $\chi^2(dM-d\alpha)$ above and including one, under $x=\exp(-4\pi(\alpha-1))$. Its variation is bounded by a constant $V_\chi$ uniform over all such limits. The binomial theorem gives

$$
 4^{-n}\sum_{i=0}^{2n}\binom{2n}{i}a_{n+i}
 =\int\left(\frac{-x(1-x)^2}{4}\right)^n d\nu(x).
$$

The exact factorization is

$$
 4/27-x(1-x)^2=(4-3x)(1-3x)^2/27 .
$$

Hence, choosing a subsequence for the whole finite average,

$$
 \limsup_T\left|4^{-n}\sum_{i=0}^{2n}\binom{2n}{i}A_{T,n+i}\right|
 \le V_\chi\,27^{-n}. \tag{7}
$$

At the center $2n$, the requested right side is $e^{-\pi n}$. The faster decay in (7) cannot be transferred to individual widths. For example, $\nu=\delta_1$ gives $a_j=(-1)^j$ but all these averages vanish for $n>0$. This is an example for the moment argument alone. It makes no assertion about actual zeta zeros.

## 7. Remaining obligation and checks

For (A) one still needs $\limsup_T C_{T,j}\le C e^{-\pi j/2}$ for every sufficiently large $j$, or the corresponding bound for the main sum in (6). The four error estimates in (1) are all made before taking a limit in $j$. Their power savings in $T$ do not estimate the signed correlation between the surviving coprime products. Even a proof of (A) would settle a finite band of pair correlation. Higher point comparisons are still needed for GUE.

The method uses the Ramanujan subtraction of [Goldston, Gonek, Özlük and Snyder](https://doi.org/10.1112/S0024611500012211). [Walker, Theorems 1.7 and 1.10](https://arxiv.org/abs/2101.04418) separates the GRH lower bound from a stronger progression hypothesis. The [averaged correlation theorem of Matomäki, Radziwiłł and Tao, Theorem 1.3](https://arxiv.org/abs/1707.01315) starts at $H\ge X^{8/33+\epsilon}$, whereas $X/T=X^{1/9}$ at $X=T^{9/8}$. That theorem does not supply the required precision in this range. No pointwise prime-pair asymptotic is invoked here.

Wolfram Language checked the local Euler-factor algebra in (2), the parameter slacks for Section 1, the cubic factorization in Section 6 and $e^\pi<27$.

- [CompositePairs.lean](Analysis/CompositePairs.lean) proves the finite split, support, Möbius and least-common-multiple identities. The finite comparison theorem displays each of the four bounds as a hypothesis. The analytic estimates in Sections 2–5 remain paper arguments.
- [AlternatingBlock.lean](Analysis/AlternatingBlock.lean) proves the integral identity and the geometric bound. Its arithmetic application assumes a common limiting representation of the actual tests. The existence and identification of those limits are the analytic input of the preceding note.
