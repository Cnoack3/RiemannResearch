# A signed Mellin test for sparse twin primes

**26 December 2026 · TP-06, with inputs from TP-01 and TP-02**

The question is whether there are arbitrarily large primes $p$ with $p+2$ prime. A pole-deficit argument aimed at divergence of $\sum_{p,p+2\ {\rm prime}}\log^2(p)/p$ would suffice. Infinitude alone does not force such divergence for an arbitrary sparse set. The criterion below works even for a set with just one pair in each of extremely widely separated windows. It requires no Hardy–Littlewood asymptotic, ratio conjecture, simplicity or GUE.

**Result.** A single inequality involving the centered von Mangoldt product in a finite interval is equivalent to infinitude when required at unbounded orders. The inequality at unbounded orders is open. In particular, no proof of twin primes under RH and GRH is claimed.

## 1. A finite test

For an integer $j\ge1$ let
$$
 I_j=\{n\in\mathbb N:j<n\le3^{10j}\},\qquad
 w_j(n)=\frac{(2\log n)^{2j}}{(2j)!\,n^2},\qquad
 M_j(f)=\sum_{n\in I_j} w_j(n)f(n).
$$
Use the natural logarithm. The von Mangoldt function $\Lambda$ is $\log p$ on $p^r$ for primes $p$ and $r\ge1$, and zero elsewhere. Write $P(n)=\Lambda(n)\mathbf1_{\{n\ \mathrm{not\ prime}\}}$ for its proper-power part. Define
$$
\begin{aligned}
 Q(n)&=P(n)\Lambda(n+2)+(\Lambda(n)-P(n))P(n+2),\\
 H(n)&=(\Lambda(n)-1)(\Lambda(n+2)-1)-Q(n),\\
 U(n)&=\Lambda(n)+\Lambda(n+2)-1,\\
 T(n)&=\mathbf1_{\{n,n+2\ \mathrm{prime}\}}\log n\log(n+2).
\end{aligned}
$$
The two contributions to $Q$ are disjoint. In particular if both entries are higher powers their product is removed just once. Multiplication gives the exact identity
$$
 H(n)+U(n)=(\Lambda(n)-P(n))(\Lambda(n+2)-P(n+2))=T(n).
$$
The following normalizations separate the finite theorem from the complex analysis:
$$
 S_j=4^j+M_j(H),\quad b_j=\frac1{2\cdot4^j},\quad
 d_j=M_j(U)-4^j+b_j,\quad m_j=\frac19\left(\frac29\right)^j.
$$
Thus
$$
 \boxed{S_j-b_j=M_j(T)-d_j.} \tag{1}
$$
Every term in $M_j(T)$ is nonnegative. This gives the unconditional finite lower bound $S_j\ge b_j-d_j$. Replacing it by $S_j\ge b_j$ requires a positive gain whenever $d_j>0$.

**Theorem.** The following assertions are equivalent.

1. There are infinitely many twin prime pairs.
2. For every $B$ there is an integer $j>B$ with $M_j(H)+M_j(U)\ge m_j$.
3. For every $B$ there is an integer $j>B$ with
$$
 \boxed{\displaystyle
 4^j+\sum_{j<n\le 3^{10j}}
 \frac{(2\log n)^{2j}}{(2j)!\,n^2}
 \left((\Lambda(n)-1)(\Lambda(n+2)-1)-Q(n)\right)
 \ge \frac1{2\cdot4^j}.} \tag{2}
$$

The equivalence of 1 and 2 uses only finite arithmetic and real inequalities. The transfer to 3 uses $0<d_j\le m_j$ eventually, proved on paper in §3. No average over $j$ is taken.

## 2. Proof of the finite equivalence

If $p,p+2$ are prime and $j=\lfloor\log p\rfloor\ge1$, then $j<p<e^{j+1}<3^{j+1}\le3^{10j}$. The first $j$ factors in $(2j)!$ are at most $j$, and the last $j$ at most $2j$. Consequently
$$
 2^j(2j)!\le(2j)^{2j},\qquad p^2\le9\cdot9^j.
$$
The single term at $p$ is at least
$$
 w_j(p)\log p\log(p+2)\ge\frac{2^j}{9\cdot9^j}=m_j.
$$
Arbitrarily large twin primes thus give arbitrarily large successful orders. Conversely, any positive $M_j(T)$ produces a pair with $p>j$. The proof works with any sequence of thresholds $a_j$ satisfying $0<a_j\le m_j$ eventually. Taking $a_j=d_j$ and using (1) gives the transfer to (2), including the non-strict inequality and a witness in $I_j$ at each sufficiently large successful index.

For the Pareto input let $g_d(k)=\{k/d\}$, $J_n(f)=f(1)-f(n)+f(n-1)$. Then $J_n(g_d)=\mathbf1_{d\mid n}$ for $d>1$. Thus for $N=3^{10j}+2$ both rows on $I_j$ are obtained from the same finite sum by
$$
 \Lambda(r)=-J_r\left(\sum_{d=1}^N\mu(d)\log d\,g_d\right),
 \qquad r=n,n+2.
$$
The factor at $d=1$ vanishes. This is the divisor identity in [ParetoFourierTwins](ParetoFourierTwins.lean). The arithmetic obstruction is in their product at distance two.

## 3. The linear term and its sign

The Mellin expansion is at the interior point $s=2$, in the variable $z$ with $s=2-2z$. For a row growing at most like $(1+\log n)^2$, the coefficient of $z^k$ in $\sum_{n\ge2} f(n)n^{-2+2z}$ is
$$
 \sum_{n\ge2} f(n)\frac{(2\log n)^k}{k!\,n^2},
$$
by normal convergence on compact subsets of $|z|<1/2$. Only the linear series is continued through this initial disk.

Write $A(s)=-\zeta'(s)/\zeta(s)$ and $A_4(s)=A(s)-(\log 2)2^{-s}-(\log 3)3^{-s}$. The identity $A(s)=\sum_{n\ge2}\Lambda(n)n^{-s}$ holds for $\Re s>1$. With $(s)_r=s(s+1)\cdots(s+r-1)$, shifting the second row by two gives
$$
 \mathcal U(s)=\sum_{n\ge2} U(n)n^{-s}
 =A(s)-\zeta(s)+1+A_4(s)
 +\sum_{r=1}^4\frac{2^r(s)_r}{r!} A_4(s+r)+R(s).
$$
Indeed for $m=n+2\ge4$ expand $(1-2/m)^{-s}$ through degree four. The Taylor remainder on compact sets in $s$ is $O_K(m^{-5})$ because $0\le2/m\le1/2$. Hence $R$ is holomorphic on $\Re s>-4$.

In $|s-2|\le11/2$ the only poles left are as follows.

| Pole | Residue | Origin |
|---|---:|---|
| $1$ | $1$ | The two logarithmic derivatives give $2$ and $-\zeta$ gives $-1$. |
| $-2$ | $-2$ | Both unshifted logarithmic derivatives have residue $-1$. |
| $-3$ | $6$ | The first shifted term is $2sA_4(s+1)$. |

In the shifted terms the poles at $1-r$ are canceled by the factors $(s)_r$. All further shifted trivial zeros lie outside this closed disk. This uses only the usual simple trivial zeros and the known absence of nontrivial zeros with $|\Im s|\le 11/2$ (see [DLMF §25.10](https://dlmf.nist.gov/25.10), [LMFDB zero data and provenance](https://www.lmfdb.org/zeros/zeta/Source) and [Platt, isolating zeta zeros](https://research-information.bris.ac.uk/ws/files/78836669/platt_zeta_submitted.pdf)). In particular the argument does not require a conjecture on high zeros.

Subtract $1/(s-1)-2/(s+2)+6/(s+3)$. The remainder is holomorphic in a neighborhood of the closed disk, so Cauchy's estimate on $|z|=11/4$ gives
$$
 [z^k]\mathcal U(2-2z)=2^k-\tfrac12\,2^{-k}
       +\tfrac65(2/5)^k+O((4/11)^k).
$$
For $k=2j$ the omitted terms with $n\le j$ cost $O((2\log j)^k/k!)$ since $\sum_{n\ge2}|U(n)|/n^2$ converges. This decays faster than any geometric sequence. For $n>3^{10j}$ set $a=5\log3>5$. Integral comparison on the decreasing tail gives a bound
$$
 \ll \frac{2^k}{k!}\int_{ak}^\infty e^{-t}t^{k+2}\,dt
 \ll k^2(2ae^{1-a})^k .
$$
Indeed the logarithmic derivative of the integrand is at most $-1/2$ there for large $k$, and $k!\ge(k/e)^k$. The base is smaller than $4/11$. Therefore
$$
 \boxed{d_j=\tfrac65(4/25)^j+O((16/121)^j).} \tag{3}
$$
The strict inequalities $16/121<4/25<2/9$ prove $0<d_j<m_j$ eventually. The positive sign of the term from $s=-3$ is essential. Omitting it would leave equality at the threshold unresolved.

## 4. What would close TP-06

In a twin-free window $S_j=b_j-d_j$ exactly. In particular finitely many twins imply
$$
 \frac{S_j-b_j}{(4/25)^j}\longrightarrow -6/5.
$$
Infinitely many twins imply that the same expression has limsup $+\infty$, by the single-witness lower bound and (3). Thus even a limsup strictly larger than $-6/5$ suffices. Proving that strict improvement independently for the actual centered coefficient is open. Neither a pole of the one-body series nor its computed Taylor coefficients provide it. There is no use here of a lower bound equivalent to Hardy–Littlewood at gap two.

For numerical use, subtracting two quantities of order $4^j$ to decide a sign on the scale $(4/25)^j$ would require certified absolute precision. The theorem is an exact symbolic criterion. No numerical tests were used to infer infinitude.

[Lean source](TwinMellinMargin.lean) proves the finite equivalence, the one-witness estimate, Pareto identification, signed identity and transfer from the displayed bound on $d_j$. The analytic continuation and coefficient bounds in §3 are paper arguments. See the [catalog entry](../THEOREM_CATALOG_TWIN_MELLIN_MARGIN.md).
