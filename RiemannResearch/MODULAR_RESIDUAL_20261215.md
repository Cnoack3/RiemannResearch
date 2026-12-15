# Detecting failure of the modular residual by a width integral

15 December 2026

## Status and definitions

**Open.** The sine residual on the actual zeta ordinates is equivalent to positive-gap pair correlation. The estimate (2) below is still needed. The weighted test (1)–(2) is a paper argument. The unweighted criterion below is formalized in Lean down to sufficiently large fixed linear multiples of the scale.

Use all nontrivial zeros of positive ordinate at most $T$, with one label per unit of analytic multiplicity. Put $L=\log T/(2\pi)$, $D=TL$, $x_i=L\gamma_i$, $N=N(T)$ and $\nu=N/D$. Denote by $\langle f\rangle=D^{-1}\sum_i f_i$ the sum in the normalization of the conjecture. In particular $\langle1\rangle=\nu$, which tends to one.

For $q>0$ write
$$
K_i(q)=\#\{j:0<x_j-x_i\le q\},\qquad P(q)=\langle K(q)\rangle,\qquad
W(q)=\int_0^q(1-S(u)^2)\,du,\quad S(u)=\frac{\sin\pi u}{\pi u}.
$$
Take $S(0)=1$. The lower endpoint excludes every tie at the anchor. The upper endpoint retains every copy. Let $H_T(q)=\langle\sin(\theta_T K(q))/\theta_T\rangle$, where $\theta_T=2\pi/(N+1)^2$.

The signed residual error in the question is $H_T(q)-W(q)$. Set $e(q)=P(q)-W(q)$. To examine the two widths $q,2q$, form the integer
$$
Y_i(q)=2+4K_i(q)-K_i(2q),\quad B(q)=2+4W(q)-W(2q).
$$
For a fixed positive integer $m$ set $t=2\pi/m$ and
$$
g_t(y)=\frac{\sin(ty)+\cos(ty)-1}{t},\qquad G_m(q)=\langle g_t(Y(q))\rangle .
$$
Thus $G_m$ uses only $Y_i\bmod m$. Its dependence on $T$ is implicit. The added 2 ensures $B(q)\ge\max(1,2q)$, since $q-1/2\le W(q)\le q$ and $W(q)\ge0$ give both $B\ge 2q$ and $B\ge 2-2q$.

## One prescribed statistic at each period

Write $z_+=\max(z,0)$. Set $\ell=m^{-1/3}$, $U=\sqrt m$ and define
$$
J_m(T)=\int_\ell^U [G_m(q)-B(q)]_+\,\frac{dq}{q^3},
\qquad j_m=\limsup_{T\to\infty}J_m(T).
$$
For every fixed $Q>0$ and sufficiently large $m$ one has the unconditional bound
$$
\boxed{\quad
\limsup_{T\to\infty}\sup_{0<q\le Q}|H_T(q)-W(q)|
\ \ll_Q\ \sqrt{j_m+m^{-1/3}}+j_m+m^{-1/3}.
\quad} \tag{1}
$$
Consequently the requested residual follows from just
$$
\boxed{\liminf_{m\to\infty}j_m=0.} \tag{2}
$$
Conversely the requested residual implies that, for every sufficiently large fixed $m$, $J_m(T)=0$ for all sufficiently large $T$ depending on $m$. Thus the criterion allows arbitrarily sparse periods and small integrated violations. No prescribed exceptional set of widths has to be removed.

## Uniform moment estimates

For every fixed integer $p\ge1$, the inputs for actual zeros are $\nu\to1$ and [the microscopic Cauchy row theorem](Analysis/MicroscopicMomentConsequences.lean) `VerticalDisk.microscopic_rows`. In unfolded units they give
$$
R_i=\sum_j\frac{1}{1+4\pi^2(x_j-x_i)^2},\qquad \langle R^p\rangle\ll_p1.
$$
The constant and height threshold can depend on $p$. Partition the coordinates $2\pi x_i=\gamma_i\log T$ into unit bins and write $n_a$ for the population of bin $a$. For $i$ in bin $a$, $n_a\le 2R_i$. Hence
$$
\sum_a n_a^{p+1}\le 2^p\sum_i R_i^p\ll_p D .
$$
For $h=\lceil 2\pi q\rceil$, the open-left, closed-right window is covered by bins $a,\ldots,a+h$. This cover retains the upper endpoint even when it is a bin boundary. For each shift $s$, charge $n_a n_{a+s}^p$ to the larger population raised to $p+1$. Jensen's inequality then gives
$$
\begin{aligned}
\sum_i K_i(q)^p
&\le \sum_a n_a\Big(\sum_{s=0}^h n_{a+s}\Big)^p\\
&\le (h+1)^{p-1}\sum_{s=0}^h\sum_a n_a n_{a+s}^p\\
&\le 2(h+1)^p\sum_a n_a^{p+1}\ll_p D(1+q)^p.
\end{aligned}
$$
In particular $P(q)\ll1+q$ and $\langle |Y(q)|^p\rangle\ll_p(1+q)^p$. The bound holds simultaneously for every positive width, including widths depending on $T$. For $k\ge0$ one has $0\le k-\sin(tk)/t\le t^2 k^3/6$. It follows that
$$
0\le P(q)-H_T(q)\ll (1+q)^3(N+1)^{-4}. \tag{3}
$$

## Why the scale weight is $q^{-3}$

Define $R(q)=4e(q)-e(2q)$ and $A=\int_\ell^U R(q)_+\,dq/q^3$. There is an exact signed identity
$$
R(q)=G_m(q)-B(q)+\langle Y(q)-g_t(Y(q))\rangle-2(\nu-1). \tag{4}
$$
For every real $y$, $g_t(y)\ge y-t y^2$. Indeed $1-\cos x\le x^2/2$, while $x-\sin x\le x^2/2$ holds for positive $x$ by integrating $1-\cos s\le s$ and for negative $x$ by oddness. Using the second moment just proved gives
$$
\begin{aligned}
A &\le J_m(T)+Ct\int_\ell^U (1+q)^2\,\frac{dq}{q^3}
       +|\nu-1|\ell^{-2}\\
 &\le J_m(T)+O(m^{-1/3})+|\nu-1|m^{2/3}.
\end{aligned}
$$
Take the height limit with $m$ fixed. This order is essential for the intensity term.

For $e_- = (-e)_+$ define $M_\pm(x)=\int_x^{2x}e_\pm(q)\,dq/q^3$. For $\ell\le x\le U$ the two identities below have nonnegative remainders.
$$
\begin{aligned}
\int_x^U R_+(q)\frac{dq}{q^3}
&=4M_+(x)-4M_+(U)
+\int_x^U\big[R_+(q)-4e_+(q)+e_+(2q)\big]\frac{dq}{q^3},\\
\int_\ell^x R_+(q)\frac{dq}{q^3}
&=4M_-(x)-4M_-(\ell)
+\int_\ell^x\big[R_+(q)-e_-(2q)+4e_-(q)\big]\frac{dq}{q^3}.
\end{aligned}
$$
The signs follow from $a_+-b_+\le (a-b)_+$. The cancellations follow from $u=2q$, since $dq/q^3=4\,du/u^3$. The endpoint estimates are
$$
M_+(U)\ll U^{-1},\qquad M_-(\ell)\ll\ell .
$$
The first uses the linear bound on $P$. The second uses $P\ge0$ and $W(q)\le\pi^2q^3/9$, from $1-S(u)^2\le\pi^2u^2/3$. Consequently both $M_\pm(x)$ are bounded by $M=A/4+C_0(\ell+U^{-1})$ with an absolute $C_0$.

### Recovering the sharp value

Monotonicity of $P$ and the unit Lipschitz bound for $W$ imply
$e(q+s)\ge e(q)-s$ and $e(q-s)\le e(q)+s$ for $0\le s\le q$.
Fix $2\ell\le q\le Q\le U$.

* If $h=e_+(q)$, integrate $(h-s)_+$ for $0\le s\le q$. This gives
  $h\min(h,q)/2\le 8q^3 M_+(q)$.
* If $h=e_-(q)$, then $h\le q$. Integrating on $0\le s\le h/2$ gives
  $h^2/4\le q^3 M_-(q/2)$.

Thus $|e(q)|\le4q^{3/2}\sqrt M+16q^2M$. Smaller positive widths are covered by $|e(q)|\le |e(2\ell)|+W(2\ell)$, again by monotonicity. Taking the height limit, using (3), proves (1). All estimates included the original cutoff at $T$.

## Why a strict sign is necessary on the prescribed band

Suppose the requested rational residual holds. By (3), $P$ converges to $W$ at positive rational arguments. Monotonicity and continuity then give uniform convergence on each fixed compact interval including zero, with $P(0)=W(0)=0$.

For $0\le a\le1$ the unit circle gives
$\cos z+a\sin z\le \sqrt{1+a^2}\le1+a^2/2$.
The signed cubic error $|\sin z-z|\le |z|^3/6$ now yields
$$
G_m(q)\le(1-a)\langle Y(q)\rangle+\frac{\nu a^2}{2t}
          +\frac{t^2}{6}\langle|Y(q)|^3\rangle .
$$
For $0<q\le U$ take $a=tB(q)/4$. Since $B\le 2+4q$ and $t(1+U)\to0$, this lies in $[0,1]$ for all sufficiently large $m$. The middle term is at most $tB^2/16$ for $\nu\le2$. The last is at most $t B^2/16$ for sufficiently large $m$ by the third moment and $B\ge\max(1,2q)$. Therefore
$$
G_m(q)-B(q)\le(1-a)\big(\langle Y(q)\rangle-B(q)\big)-tB(q)^2/8.
$$
All estimates so far in this section after the convergence statement are independent of the conjecture. Now fix such an $m$. The assumed compact convergence and $\nu\to1$ give $|\langle Y\rangle-B|\le t/16$ simultaneously up to $U$ for all sufficiently large $T$. Hence $G_m(q)<B(q)$ throughout the band and the integral is zero. The same proof of necessity works with any upper endpoint $U=o(m)$.

**Arithmetic gap.** The estimates above control transfer errors and both ends of the width range. They do not bound $j_m$ by a quantity tending to zero. In particular the last use of compact convergence is only in the direction proving necessity.

## Prescribing the unweighted period

Write $\mathcal U(m)$ for the following assertion about a schedule of positive integer periods $m(n)$.

$$
\text{For arbitrarily large }n,\quad
\int_0^n [G_{m(n)}(q)-B(q)]_+\,dq\le 1/n
\quad\text{for all sufficiently large } T.
$$

The Lean predicate is `PeriodUpperAlong`. The height threshold may depend on $n$. For any schedule eventually satisfying $m(n)\ge n$, the assertion implies positive-gap PCC. Indeed, for each smaller scale $r$ one can choose an admissible $n\ge r$ with $m(n)\ge n$, restrict the integral by positivity, and use $1/n\le1/r$. This gives the existing averaged criterion. The converse is where the size of the period enters.

### An arbitrary fixed power above one

Let $p=k+1\ge3$ be an integer. For $b=K_i(2q)$, $y=2+4K_i(q)-b$ and $t>0$,
$$
g_t(y)\le y+t^k b^{k+1}.
$$
For $y\ge0$ use $\sin(ty)\le ty$ and $\cos(ty)\le1$. For $y\le0$ put $x=-ty\in[0,tb]$. On $[0,1]$,
$$
x-\sin x\le x^3/6,\qquad 1-\cos x\ge \sin^2 x/2\ge 25x^2/72.
$$
Hence $x-\sin x+\cos x-1\le0$ there. For $x\ge1$ this expression is at most $x^3/6\le x^p$. Divide by $t$ and average. The all-order moment estimate gives, simultaneously for all $0<q\le n$ and $m\ge1$ at large height,
$$
G_m(q)-\langle Y(q)\rangle \le C_k \frac{n^{k+1}}{m^k}.
$$
For $m\ge \lceil n^{1+\varepsilon}\rceil$ this becomes
$C_k n^{1-\varepsilon k}$. Choose $k\ge2$ with $\varepsilon k>3$. Even the integral of the positive part of this error is $O_k(n^{2-\varepsilon k})=o(1/n)$. If PCC holds, then at each fixed $n$ the exact identity
$$
\langle Y(q)\rangle-B(q)=2(\nu-1)+4e(q)-e(2q)
$$
tends to zero uniformly for $0<q\le n$. For all sufficiently large $n$, the readout and the linear mean can each be allotted $1/(2n^2)$ of pointwise upper error. This proves $\mathcal U(m)$, in fact at every sufficiently large scale.

### Diagonal moment orders

At stage $j\ge0$ use $\delta_j=1/(j+1)$ and $p_j=4j+5$, so $\delta_j(p_j-1)=4$. Require both $n^{\delta_j}\ge j$ and an eventual upper readout error at most $\delta_j/n^2$ for every $m\ge\lceil n^{1+\delta_j}\rceil$ and $0<q\le n$. Each fixed stage works at all sufficiently large scales. Take the largest $j\le n$ for which the stage works at every scale from $n$ onward, using zero if the set is empty. The selected stages are nondecreasing and tend to infinity.

Thus $\varepsilon_n=\delta_{j(n)}\downarrow0$ and $m(n)=\lceil n^{1+\varepsilon_n}\rceil$ satisfies $m(n)/n\to\infty$. The readout error contributes at most $\varepsilon_n/n$ after integration. This schedule is selected independently of PCC. Its construction supplies no explicit rate of growth for the moment constants.

### A fixed linear multiple suffices for the equivalence

The previous argument bounds the positive part of the readout error. For the comparison with $B(q)$ we can also use a negative term. Put $x=1+q$. For $0\le a\le1$, the circle inequality in the strict-sign argument and the one-sided sine bound give
$$
g_t(y)\le (1-a)y+\frac{a^2}{2t}+t^2 b^3.
$$
Consequently, for some $C\ge0$ supplied by the third moment and $\nu\le2$,
$$
G_m(q)\le (1-a)\langle Y(q)\rangle+\frac{a^2}{t}+Ct^2x^3.
$$
Take $a=tx/8$ and $D_0=64(C+1)$. If $txD_0\le1$ and $\langle Y(q)\rangle\le B(q)+t/64$, then $B(q)\ge x/2$ gives
$$
G_m(q)-B(q)
\le t/64-tx^2/16+tx^2/64+tx^2/64
\le -t/64.
$$
Only the proof uses $a$. The measured character is unchanged. Fix any integer $A>4\pi D_0$. For all $m\ge An$, $n\ge1$ and $0<q\le n$, we have $txD_0\le1$. Under PCC, for each fixed pair $(n,m)$ the bound on the linear mean follows eventually by compact convergence. The positive-excess integral then vanishes exactly.

Thus for every sufficiently large fixed integer $A$, positive-gap PCC is equivalent to $\mathcal U(n\mapsto An)$. The same equivalence holds for any schedule eventually above the common linear threshold. In particular, every schedule with $m(n)/n\to\infty$ works. One explicit near-linear example (`modularResidual_iff_logPeriod`) is $m(n)=n\lceil\log(n+1)\rceil$. The linear result supplies no numerical value of $A$ or conclusion for $A=1$. The signed arithmetic comparison remains **open** for the actual zeta ordinates.

## What the available moment bounds cannot prove

As a check, replace the unfolded ordinates by $x_i=i$ for $1\le i\le\lfloor D\rfloor$. The intensity still tends to one, all the Cauchy row moments remain bounded and there are no ties. Yet $P(q)=P(2q)=0$ for $0<q<1/2$. Since $W(2q)-4W(q)=4\pi^2 q^3/9+O(q^5)$ near zero, $G_{m(n)}(q)-B(q)$ stays positive on a fixed small interval as $T$ and then $n$ increase along any schedule with $m(n)\to\infty$. The integrated estimate fails. This illustrates why the argument for the real zeros must use arithmetic information beyond those bounds.


## Formal results and sources

* [MontgomeryModularMoments.lean](Analysis/MontgomeryModularMoments.lean) proves the arbitrary-angle bound and (3) on each fixed bounded interval of positive widths. `clippedOccurrenceCount_linear` proves the uniform bound $C_p(1+q)^p$ at every fixed positive integer order.
* [MontgomeryModularComparison.lean](Analysis/MontgomeryModularComparison.lean) proves periodicity, a strict margin on fixed compact ranges, and the equivalence with the one-sided comparison at arbitrarily large fixed periods for each positive rational width. The comparison is automatic for $m\le15$ or $q\ge m/30$ at large heights.
* [MontgomeryModularAverage.lean](Analysis/MontgomeryModularAverage.lean) proves a separate unweighted criterion. For each positive integer $n$, some fixed integer $m\ge n$ must satisfy $\int_0^n [G_m(q)-B(q)]_+\,dq\le 1/n$ eventually in $T$. Theorem `modularResidual_iff_prescribed` allows the specific choice $m=n^3$ on an unbounded subsequence. No rate in $T$ is required. `negative_angle_upper_pow` and `rotatedMean_upper_pow` handle arbitrary integer orders $p\ge3$.
* [MontgomeryModularPeriods.lean](Analysis/MontgomeryModularPeriods.lean) proves `modularResidual_iff_powerPeriod`, `exists_diagonal_period`, and `modularResidual_iff_linearPeriod`. The last result uses the signed margin and only the third count moment for its forward estimate.

The gap convention and conjecture are from [Goldston, Lee, Schettler and Suriajaya, Section 4](https://arxiv.org/html/2503.15449v4#S4). The Cauchy rows follow the terminology of [Lamzouri, Lemma 2.3](https://arxiv.org/abs/2611.14486). The two-sided dyadic argument builds on the project's [signed dyadic comparison](Analysis/SignedDyadicComparison.lean).
