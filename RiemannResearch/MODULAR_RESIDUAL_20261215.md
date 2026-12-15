# Detecting failure of the modular residual by a width integral

15 December 2026

## Status and definitions

**Open.** The sine residual on the actual zeta ordinates is equivalent to positive-gap pair correlation. The estimate (2) below is still needed. The quantitative implications here are paper proofs. The Lean files at the end have separate, more limited statements.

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

The inputs for actual zeros are $\nu\to1$ and the bounded third moment of the microscopic Cauchy rows from [MicroscopicMomentConsequences.lean](Analysis/MicroscopicMomentConsequences.lean), declaration `VerticalDisk.microscopic_rows`. In unfolded units this gives
$$
R_i=\sum_j\frac{1}{1+4\pi^2(x_j-x_i)^2},\qquad \langle R^3\rangle\ll1.
$$
Here and below constants in unqualified estimates are independent of $m,T,q$. The bound holds for all sufficiently large $T$. Partition the unfolded line into bins $[k,k+1)$, $k\in\mathbb Z$, of populations $n_k$. For $i$ in bin $k$, $n_k\le (1+4\pi^2)R_i$. Hence
$$
\sum_k n_k^4\le(1+4\pi^2)^3\sum_i R_i^3\ll D .
$$
For $h=\lceil q\rceil$ and each integer $1\le p\le3$, Jensen's inequality followed by Hölder gives
$$
\begin{aligned}
\sum_i K_i(q)^p
&\le \sum_k n_k\Big(\sum_{a=0}^h n_{k+a}\Big)^p\\
&\le (h+1)^{p-1}\sum_{a=0}^h\sum_k n_k n_{k+a}^p
\le (h+1)^p\sum_k n_k^{p+1}\ll D(1+q)^p.
\end{aligned}
$$
The last step uses integer populations. In particular
$$
P(q)\ll 1+q,\qquad \langle |Y(q)|^p\rangle\ll (1+q)^p.
$$
This argument covers every width simultaneously, even when $q$ depends on $T$. For $k\ge0$ one has $0\le k-\sin(tk)/t\le t^2 k^3/6$. It follows that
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
## A concrete unweighted test in Lean

The period in the unweighted integral can be fixed to $n^3$. For the proof put $b=K_i(2q)$, $y=2+4K_i(q)-b$, and let $t>0$. Then
$$
g_t(y)\le y+t^6 b^7.
$$
For $y\ge0$ use $\sin(ty)\le ty$ and $\cos(ty)\le1$. For $y\le0$ write $x=-ty\in[0,tb]$. On $[0,1]$,
$$
x-\sin x\le x^3/6,\qquad 1-\cos x\ge \sin^2 x/2\ge 25x^2/72.
$$
Thus $x-\sin x+\cos x-1\le0$ there. For $x\ge1$ the same expression is at most $x^3/6\le x^7$. Division by $t$ gives the claim.

The Lean estimate $\langle K(2q)^7\rangle\ll(1+q^2)^7$ follows directly from the Cauchy rows. For $m=n^3$, $t=2\pi/n^3$ and $0<q\le n$ it follows uniformly in $n$ and all large $T$ that
$$
G_{n^3}(q)\le \langle Y(q)\rangle + C n^{-4}.
$$
The desired convergence on a fixed compact interval then implies
$\int_0^n [G_{n^3}(q)-B(q)]_+\,dq\le 1/n$
eventually in height, for every sufficiently large integer $n$.

Conversely suppose this integral bound holds at arbitrarily large integers $n$. For fixed $r>0$, (4) and the lower bound for $g_t$ show that
$$
\limsup_{T\to\infty}\int_0^r R(q)\,dq\le 1/n+O_r(n^{-3})
$$
at each such $n\ge r$. Send $n$ to infinity. If $F(r)=r^{-1}\int_0^r e(q)\,dq$, this gives $4F(r)\le F(2r)+o_T(1)$ at fixed $r$. Iteration to larger scales uses $F(r)\ll 1+r$ to bound the positive part. Iteration to smaller scales uses $F(r)\ge -\pi^2r^3/36$ to bound the negative part. In both cases first take the height limit with finitely many scales and then let their number grow. Thus $F(r)\to0$. Taking averages on either side of $r$ and using monotonicity of $P$ proves the sharp limit. This is the unweighted argument formalized through the existing Cesàro comparison.

## What the available moment bounds cannot prove

As a check, replace the unfolded ordinates by $x_i=i$ for $1\le i\le\lfloor D\rfloor$. The intensity still tends to one, all the Cauchy row moments remain bounded and there are no ties. Yet $P(q)=P(2q)=0$ for $0<q<1/2$. Since $W(2q)-4W(q)=4\pi^2 q^3/9+O(q^5)$ near zero, $G_{n^3}(q)-B(q)$ stays positive on a fixed small interval as $T$ and then $n$ increase. The integrated estimate fails. This illustrates why the argument for the real zeros must use arithmetic information beyond those bounds.


## Formal results and sources

* [MontgomeryModularMoments.lean](Analysis/MontgomeryModularMoments.lean) proves the arbitrary-angle bound and (3) on each fixed bounded interval of positive widths. The uniform theorem gives growth $(1+q^2)^k$ for the moment of order $k$. The sharper growth $(1+q)^k$ for $k\le3$ above uses the additional bin argument.
* [MontgomeryModularComparison.lean](Analysis/MontgomeryModularComparison.lean) proves periodicity, a strict margin on fixed compact ranges, and the equivalence with the one-sided comparison at arbitrarily large fixed periods for each positive rational width. The comparison is automatic for $m\le15$ or $q\ge m/30$ at large heights.
* [MontgomeryModularAverage.lean](Analysis/MontgomeryModularAverage.lean) proves a separate unweighted criterion. For each positive integer $n$, some fixed integer $m\ge n$ must satisfy $\int_0^n [G_m(q)-B(q)]_+\,dq\le 1/n$ eventually in $T$. Theorem `modularResidual_iff_prescribed` allows the specific choice $m=n^3$ on an unbounded subsequence. No rate in $T$ is required.

The gap convention and conjecture are from [Goldston, Lee, Schettler and Suriajaya, Section 4](https://arxiv.org/html/2503.15449v4#S4). The Cauchy rows follow the terminology of [Lamzouri, Lemma 2.3](https://arxiv.org/abs/2611.14486). The two-sided dyadic argument builds on the project's [signed dyadic comparison](Analysis/SignedDyadicComparison.lean).
