# Matching actual zeta ordinates a half-period apart

Let $\rho_j=\beta_j+i\gamma_j$ run through the nontrivial zeros with $0<\gamma_j\le T$, including multiplicities. Set $L=\log T$, $d_j=|\beta_j-\tfrac12|$ and
$$
Q_T(u)=\frac L T\sum_j d_j^2 e^{iu\gamma_j}.
$$
For $h=\pi/|u|\le1$ and $q=hL\ge2$, there are disjoint pairs of actual occurrences $(j,k)$ with $\gamma_j<\gamma_k$. Write $\delta_{jk}=\gamma_k-\gamma_j-h$, $P$ for the pairs, and $U$ for the unused occurrences. We construct the pairs using only ordinates. Uniformly in this range,
$$
\frac{|U|+\sum_{(j,k)\in P}|\delta_{jk}|/h}{TL}
  \ll b(q),\qquad b(q)=\frac{\sqrt{\log(2+q)}}q. \tag{1}
$$
In particular, if $q\to\infty$, then all but $o(N(T))$ occurrences have a partner at distance $h(1+o(1))$. If also $|u|\to\infty$, the physical distance itself tends to zero. These partners generally differ from the functional-equation partners, which have exactly the same positive ordinate.

## Exact identity and horizontal error

For this matching the following finite identity keeps all terms:
$$
\begin{aligned}
Q_T(u)
={}&\frac L T\sum_{(j,k)\in P}(d_j^2-d_k^2)e^{iu\gamma_j}\\
 &+\frac L T\sum_{(j,k)\in P}d_k^2(e^{iu\gamma_j}+e^{iu\gamma_k})
 +\frac L T\sum_{j\in U}d_j^2e^{iu\gamma_j}. \tag{2}
\end{aligned}
$$
The sum of the absolute errors from the second and third terms is
$$
\frac L T\left(\sum_{(j,k)\in P} d_k^2|e^{iu\gamma_j}+e^{iu\gamma_k}|
                +\sum_{j\in U}d_j^2\right)
 \ll \frac{\log^{5/2}(2+q)}q. \tag{3}
$$
Thus the first term of (2) and $Q_T(u)$ have the same limit whenever $q\to\infty$ and either limit exists.

## Proof of matching

Put $C(x,s)=N(x+s)-N(x)$ and $r_s=sL/(2\pi)$. Fujii's unconditional second moment for $S(x+s)-S(x)$ gives
$$
\int_0^{T+1}|C(x,s)-r_s|^2\,dx\ll T\log(2+sL),\qquad 0<s\le1. \tag{4}
$$
Indeed the Riemann–von Mangoldt formula for $x\ge2$ gives the smooth increment $(2\pi)^{-1}\int_x^{x+s}\log(y/(2\pi))\,dy$, plus the increment of $S$ and an error $O(1/x)$ almost everywhere. The smooth increment differs from $r_s$ by $O(s(1+|\log(x/T)|))$, of squared integral $O(Ts^2)$. On $[0,2]$ the squared integral is $O(1+L^2)$. The replacement of $T$ by $T+1$ in Fujii's formula preserves (4). Cauchy–Schwarz consequently gives, uniformly for $0<s\le h\le1$,
$$
\int_0^T |C(x,s)-C(x+h,s)|\,dx \ll T\sqrt{\log(2+sL)}. \tag{5}
$$

Choose an offset $\theta\in[0,2h)$. Retain the complete periods $(a,a+2h]\subset(0,T]$ with $a=\theta+2nh$, $n\ge0$. In each period list in increasing order the positions in $(a,a+h]$ relative to $a$ and the positions in $(a+h,a+2h]$ relative to $a+h$. Break ties arbitrarily. Pad the shorter list with dummy entries at $h$ until the lengths agree, and match entries of the same rank. Discard the pairs containing a dummy. Their number equals $|C(a,h)-C(a+h,h)|$.

For the two padded lists $(x_i)$ and $(y_i)$, the exact identity
$$
\sum_i |x_i-y_i|=\int_0^h |C(a,s)-C(a+h,s)|\,ds
$$
follows by counting entries up to $s$. In each ordered list these entries form an initial segment. The number of indices where the two indicators differ is the absolute difference of these initial-segment lengths. Integrating the indicator for a single index gives $|x_i-y_i|$. Dummy entries contribute only to the counts at $s=h$, a set of integration measure zero. The sum over real-real pairs is therefore at most this integral.

For any nonnegative function $F$ of the period origin, averaging its sum over complete periods in $\theta$ gives $(2h)^{-1}\int_0^{T-2h}F(a)\,da$. Use
$$
F(a)=|C(a,h)-C(a+h,h)|+
 h^{-1}\int_0^h|C(a,s)-C(a+h,s)|\,ds .
$$
By (5) this average is $O(T\sqrt{\log(2+q)}/h)$. Some offset attains this bound. The discarded portions at the two ends have lengths at most $2h$ and contain $O(L)$ occurrences by the unit-interval zero count. This proves (1). For $0<\epsilon\le1$ the proportion of occurrences unused or lying in pairs with $|\delta_{jk}|>\epsilon h$ is $O(b(q)/\epsilon)$ by (1) and $N(T)\asymp TL$. Taking $\epsilon=\sqrt{b(q)}$ proves the individual-gap assertion.

## Proof of the marked bound

Write $X_j=Ld_j$. Reflection $\rho\mapsto1-\overline{\rho}$ preserves the positive ordinate and its multiplicity. For $z\ge0$, Baluyot's uniform density theorem with any one fixed $0<a<8/7$ therefore gives
$$
\#\{j:X_j>z\}=2N(\tfrac12+z/L,T)\ll_a TL e^{-az}. \tag{6}
$$
The count vanishes for $z\ge L/2$. Selberg's $a=1/4$ already suffices. If $0\le m_j\le2$ and $\sum m_j\ll TL\,b$ with $0<b<1$, integration of the upper tail yields
$$
\frac1{TL}\sum_j m_jX_j^2
 \ll_a bR^2+\int_R^\infty 2z e^{-az}\,dz
 \ll_a b(1+\log^2(1/b)),\qquad R=a^{-1}\log(1/b). \tag{7}
$$
For each unmatched occurrence choose $m_j=1$. In each pair use $m_j=0$ on the lower occurrence and $m_k=|e^{iu\gamma_j}+e^{iu\gamma_k}|$ on the upper one. Because $e^{iuh}=-1$, we have $m_k=|1-e^{iu\delta_{jk}}|\le\min(2,\pi|\delta_{jk}|/h)$. Formula (1) permits $b=b(q)$ in (7), proving (3). Applying (7) to the indicators of the exceptional occurrences in the individual-gap assertion gives
$$
\frac L T\sum_{\mathrm{exceptional}\ j}d_j^2
 \ll_a \sqrt{b(q)}\big(1+\log^2(1/b(q))\big)=o(1).
$$
Thus the localized pairs alone can also be used for a limiting statement. Formula (3) gives the stronger error when all the constructed pairs are retained.

## A moving-frequency Haar law and the critical marked limit

With all weights equal to one, (1) bounds the finite exponential sum by
$$
\frac1{N(T)}\left|\sum_j e^{iu\gamma_j}\right|\ll b(q).
$$
For $q\to\infty$ the angles $u\gamma_j\bmod 2\pi$ consequently converge in distribution to Haar measure on the circle. Indeed each fixed nonzero integer harmonic uses the same bound with $q/|k|$ in place of $q$. More quantitatively, Erdős–Turán's inequality bounds the star discrepancy by
$$
D^*\ll K^{-1}+\sum_{k=1}^K\frac{b(q/k)}k
 \ll K^{-1}+\frac{K\sqrt{\log(2+q)}}q .
$$
Choose $K=\lfloor\sqrt q/\log^{1/4}(2+q)\rfloor$ for large $q$. This gives $D^*\ll\log^{1/4}(2+q)/\sqrt q$. The normalization is by occurrences with multiplicity.

Now prescribe $u(T)/\sqrt L\to c\ne0$. The error (3) is $O_c((\log L)^{5/2}/\sqrt L)$. Write $A_T$ for the first term of (2). The repository theorem [sqrtLog_horizontal_transfer_iff](../Analysis/ActualSquareRootHorizontalTransfer.lean) gives, for each $z\in\mathbb C$,
$$
\frac1T\sum_j\big(e^{u(\rho_j-1/2)}-e^{iu\gamma_j}\big)
       \longrightarrow \frac{c^2}{2}z
 \quad\Longleftrightarrow\quad A_T\longrightarrow z. \tag{8}
$$
Conjugacy and the functional equation enforce exact horizontal reflection at each positive ordinate. Fujii's estimate supplies a short vertical half-turn at almost every occurrence. The signed horizontal mark difference in (2) compares *two different* positive heights. Proving $A_T\to0$ for a prescribed critical frequency remains the analytic obligation. Small absolute total variation $(L/T)\sum_P |d_j^2-d_k^2|=o(1)$ would suffice. Haar convergence of the unweighted occurrences proves a statement about the phases and does not give that mark estimate.

The matching, (1)–(7), and the moving-frequency discrepancy bound are analytic deductions in this note. The existing Lean theorem supplies the transfer equivalence used in (8).

## Sources

- A. Fujii, *On the zeros of Dirichlet L-functions. I*, Trans. Amer. Math. Soc. 196 (1974), 225–235, and *II*, 267 (1981), 33–40. Goldston, Lee, Schettler and Suriajaya state the unconditional uniform increment second moment in [Proposition 2, equation (5.6)](https://arxiv.org/pdf/2503.15449#page=4).
- S. A. C. Baluyot, *On the Zeros of Riemann's Zeta-function*, University of Rochester, §1.2 and Chapter 3. [Theorem 1.2.1](https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=183460&itemId=33320#page=25) uses $a=2\theta$ in (6).
