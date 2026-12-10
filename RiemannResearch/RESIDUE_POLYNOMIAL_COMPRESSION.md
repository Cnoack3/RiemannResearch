---
title: "Polynomial compression of ordinary and reduced-Palm residue windows"
subtitle: "Spatial trace norm, Fredholm count laws, and the legal diagonal deficit"
date: "10 December 2026"
geometry: margin=1in
fontsize: 11pt
colorlinks: true
---

# Finite-stage estimates

Let $W\subset[-R,R]$ be Lebesgue measurable, $R\ge0$, $w=|W|$, and let $q=N+1$ be the period. Work on $H=L^2(W,dx)$ in the unfolded coordinate. Put $b=2\pi R$, $\ell=\log q$ and
\[
  \eta=C_{\rm ht}\frac{1+|c|+2\pi R}{\ell}.
\]
Here $C_{\rm ht}$ is the repository's critical-height constant. Assume $\ell\ge1$. Let $A$ be the ordinary auxiliary residue compression or its reduced-Palm compression at chart origin, and $B$ the corresponding limiting compression in the same phase convention. Use $\epsilon=\eta$ for ordinary and $\epsilon=8\eta$ for Palm. Palm requires $\eta\le1/2$, which also implies positive pivot since $|K_N(0,0)-1|\le\eta$. The uniform comparison is on a square containing $W$ and $0$.

For $m\ge1$ define
\[
 a_m=\frac{b^m}{m!},\quad h_m=\frac{a_m^2}{2m+1},\quad
 U_m=w\big[(1+2\sqrt m)\epsilon+2h_m\big].
\]
Then
\[
 \boxed{\|A-B\|_1\le\inf_{m\ge1}U_m.} \tag{1}
\]
Write $G_T(z)=\det(I+(z-1)T)$, $s=w|z-1|$ and $M=1+\eta$. For every complex $z$,
\[
 \boxed{|G_A(z)-G_B(z)|\le\epsilon s(1+Ms)e^{Ms}.} \tag{2}
\]
The finite determinant is the generating function of the actual auxiliary window count. Its value at $z=0$ is the hole probability. The limiting Gram kernel is unitarily gauge-equivalent to the usual sinc kernel, or its reduced-Palm kernel. Multiplying both operators by the same unitary conjugation preserves (1), and the phase cancels from every Fredholm minor. A null window has zero operators and generating function $1$.

# The two polynomial tails

Take the band synthesis operator $S:L^2(0,1)\to H$ with columns $f_t(x)=e^{-2\pi itx}$. The sign comes from conjugating the repository row $t\mapsto e^{2\pi itx}$. Then $B_{\rm o}=SS^*$ and $B_{\rm p}=SJS^*$, where $J=I-|1\rangle\langle1|$ projects away from the unit constant in frequency. Let $P=P_m$ project onto the span of the restricted monomials $1,x,\ldots,x^{m-1}$ in $H$, and put $Q=I-P$. Its rank is at most $m$.

For real $v$, Taylor's integral identity is
\[
 e^{iv}-\sum_{k<m}\frac{(iv)^k}{k!}
 =\frac{(iv)^m}{(m-1)!}\int_0^1(1-u)^{m-1}e^{iuv}\,du .
\]
Taking moduli gives $|v|^m/m!$. The truncated exponential belongs to the spatial polynomial span for each $t$. By least squares and integration,
\[
 \operatorname{tr}(QB_{\rm o}Q)
 =\|QS\|_2^2=\int_0^1\|Qf_t\|_{H}^{2}\,dt
 \le\frac{(2\pi)^{2m}}{(m!)^2(2m+1)}
          \int_W |x|^{2m}\,dx\le wh_m. \tag{3}
\]
Here $\|\cdot\|_2$ denotes the Hilbert–Schmidt norm. Palm has the exact correction
\[
 \operatorname{tr}(QB_{\rm p}Q)
 =\|QSJ\|_2^2=\|QS\|_2^2-\|QS\mathbf1\|_H^2\le wh_m. \tag{4}
\]
The same spatial polynomials work in (3) and (4); both imply the requested $w a_m^2$.

# Retained mass, discarded mass, and the signed estimate

Set $D=A-B$ and $t_T=\operatorname{tr}(QTQ)$. The Gram trace formula and the uniform kernel error give
\[
 \|D\|_2^2=\int_{W^2}|K_A-K_B|^2\le w^2\epsilon^2,\qquad
 |\operatorname{tr}D|=\left|\int_W(K_A-K_B)(x,x)\,dx\right|\le w\epsilon. \tag{5}
\]
The diagonal identity uses the actual continuous Gram representatives. An almost-everywhere bound on pairs alone would leave the diagonal undetermined.

Since $\operatorname{rank}(PDP)\le m$,
\[
 \|PDP\|_1\le\sqrt m\,w\epsilon,\qquad
 t_A=t_B+\operatorname{tr}D-\operatorname{tr}(PDP)
       \le t_B+(1+\sqrt m)w\epsilon. \tag{6}
\]
In particular $mw\epsilon$ and $t_B+(m+1)w\epsilon$ are valid. The positive-block inequality from the source commit gives a first complete bound. Put $t=wh_m$, $t'=t+(1+\sqrt m)w\epsilon$ and $\alpha=wM$. Then
\[
 \|D\|_1\le 2\sqrt{\alpha t'}+t'+\sqrt m\,w\epsilon+2\sqrt{wt}+t.
\]
Indeed the two mixed blocks of a positive $T$ factor through $T^{1/2}$, with squared Hilbert–Schmidt factors $p_T=\operatorname{tr}(PTP)$ and $t_T$. This bounds $\|T-PTP\|_1$ by $2\sqrt{p_Tt_T}+t_T$.

For (1), let $\mu_j$ be the decreasing magnitudes of the negative eigenvalues of $D$, padded with zeros. Exactly
\[
 \|D\|_1=\operatorname{tr}D+2\sum_{j\ge1}\mu_j .
\]
The first $m$ magnitudes sum to at most $\sqrt m\|D\|_2$. Since $B-A\le B$, the compact self-adjoint min–max principle gives $\mu_j\le\lambda_j(B)$ with positive eigenvalues padded by zeros. The variational principle for the sum of the $m$ largest eigenvalues gives
\[
 \sum_{j>m}\mu_j\le\sum_{j>m}\lambda_j(B)
 \le\operatorname{tr}B-\operatorname{tr}(PBP)=t_B .
\]
Combining these inequalities with (3)–(5) proves (1). This only uses positivity of $A$ and $B$ and works for noncommuting compressions in either relative order.

The same coefficient $2$ admits a finite-dimensional spectral proof for the actual operators. For any orthogonal projection $E$, let $F$ project onto $E(PH)$ and put $G=E-F$. The range of $F$ has dimension at most $m$. A vector $v$ in $GH$ satisfies $v=Ev$ and $v\perp E(PH)$, so $v\perp PH$. Hence $G\le Q$. Positivity of $A$, followed by Hilbert–Schmidt Cauchy–Schwarz and $G\le Q$, gives
\[
 -\operatorname{tr}(ED)\le |\operatorname{tr}(FD)|+\operatorname{tr}(GBG)
 \le \sqrt m\|D\|_2+t_B .
\]
Indeed $\operatorname{tr}(GBG)=\|GB^{1/2}\|_2^2\le\|QB^{1/2}\|_2^2$. Retain finitely many columns of a countable Gram expansion of $B$, giving $0\le B_j\le B$ with $r_j=\operatorname{tr}(B-B_j)\downarrow0$. The actual residue operator $A$ has finite rank in both cases. Take $E_j$ to be the negative spectral projection of $A-B_j$ on their joint finite-dimensional range. Since $A-B_j\ge D$,
\[
 \begin{aligned}
 \|D\|_1
 &\le \|A-B_j\|_1+r_j\\
 &=\operatorname{tr}D+2r_j-2\operatorname{tr}\big(E_j(A-B_j)\big)\\
 &\le \operatorname{tr}D+2r_j+2\sqrt m\|D\|_2+2t_B .
 \end{aligned}
\]
Letting $j\to\infty$ recovers (1). This version uses the finite-dimensional spectral theorem, the positive Gram trace identity, and sums of squared synthesis columns.

The constructive three-block proof uses the exact identity $D=DP+PDQ+QDQ$. The three terms have nuclear norms at most $\sqrt m\|D\|_2$, $\sqrt m\|D\|_2$ and $t_A+t_B$, respectively. This proves $w[(1+3\sqrt m)\epsilon+2h_m]$ and gives an elementary route to the same asymptotic rate.

# Optimizing the degree

For an exact finite-stage minimum, start with $h_1=b^2/3$ and iterate
\[
 h_{m+1}=h_m\frac{b^2(2m+1)}{(m+1)^2(2m+3)} .
\]
For $w\epsilon>0$, stop once $w(1+2\sqrt{m+1})\epsilon$ exceeds the best value of $U_k$ already seen. Every later degree has at least that lower bound and the rule terminates.

For $0<\epsilon<1$ and $b>0$, put $L=\log(1/\epsilon)$. An explicit degree, with $W_0$ the principal Lambert function, is
\[
 m_*=\max\!\left(1,\left\lceil
       \frac{L/2}{W_0(L/(2\mathrm e b))}\right\rceil\right),\qquad \mathrm e=\exp(1).
\]
Integrating $\log x$ from $1$ to $m$ gives $m!\ge(m/\mathrm e)^m$. The chosen degree satisfies $2m_*\log(m_*/(\mathrm e b))\ge L$, hence $a_{m_*}^2\le\epsilon$ and
\[
 \|A-B\|_1\le w\epsilon\left(1+2\sqrt{m_*}+\frac{2}{2m_*+1}\right). \tag{7}
\]
Equivalently take the first integer $m>\mathrm e b$ satisfying the logarithmic inequality. For fixed $b>0$, $m_*\sim L/(2\log L)$. For fixed $w,b>0$, the minimum in (1) is asymptotic to $w\epsilon\sqrt{2L/\log L}$. Indeed, fix $0<d<1$. If $m\le(1-d)L/(2\log L)$, the inequality $m!\le m^m$ gives $\log(1/h_m)\le2m\log(m/b)+\log(2m+1)\le(1-d/2)L$ uniformly for large $L$. The tail then exceeds $\epsilon\sqrt L$ by a diverging factor. For larger $m$ the error term alone is at least $w\epsilon\sqrt{2(1-d)L/\log L}$. Let $d$ tend to zero and apply (7). For the constructive three-block envelope the same proof gives $(3/\sqrt{2})w\epsilon\sqrt{L/\log L}$ as its asymptotic equivalent, since the growing term there is $3w\epsilon\sqrt m$. This is an optimization of the proved upper envelope; sharpness for the actual residue kernels remains undetermined. If $\epsilon=0$, (5) gives $A=B$. If $R=0$, the window is null.

# Generating functions

The ordinary model diagonal is $1$, the Palm model diagonal is $1-\operatorname{sinc}^2(\pi x)$ with $\operatorname{sinc}u=\sin(u)/u$, and the actual Palm diagonal is bounded by the actual ordinary diagonal. All four are bounded by $M=1+\eta$. For $x_1,\ldots,x_k\in W$ interpolate the two Gram matrices by $H_\theta=(1-\theta)H_0+\theta H_1$. Each is positive semidefinite and its diagonal entries are at most $M$. Each cofactor has modulus at most $M^{k-1}$. Indeed, its unsigned minor is the inner product of two exterior products of $k-1$ Gram vectors, and their squared norms are bounded by the products of their squared constituent norms. At $k=1$ the empty minor equals $1$. Jacobi's polynomial differentiation formula also holds on singular matrices, so
\[
 |\det H_1-\det H_0|\le k^2\epsilon M^{k-1}.
\]
Integrate over $W^k$, multiply by $|z-1|^k/k!$ and sum. The $k=0$ difference vanishes and Gram–Hadamard gives absolute convergence. The majorant sums to $\epsilon s(1+Ms)e^{Ms}$, proving (2) locally uniformly for all complex $z$. For $z_j\to z_*$ one may compare at $z_j$ and add $w|z_j-z_*|\exp(w\max\{|z_j-1|,|z_*-1|\})$ for the limiting determinant. This follows by differentiating its absolutely convergent series with principal minors bounded by $1$.

# Legal transfer

Let $L_{\rm leg}$ be the actual full-divisor legal window operator. Its feature subspace lies in the ordinary full class space at every height. For Palm require $\zeta(1/2+ic)=0$. The legal space then lies in the orthogonal complement of the origin row. In the applicable comparison,
\[
 \Delta=\int_W[K_A(x,x)-K_{\rm leg}(x,x)]\,dx
 =\operatorname{tr}(A-L_{\rm leg})=\|A-L_{\rm leg}\|_1\ge0. \tag{8}
\]
These are real diagonals in a common unfolded measure. The exact residual is the Gram operator of the component lost under the nested feature projections. The two triangle inequalities give
\[
 \boxed{\big|\|L_{\rm leg}-B\|_1-\Delta\big|\le \inf_{m\ge1}U_m.} \tag{9}
\]

For complex $u=z-1$, interpolate from $L_{\rm leg}$ to $A$ on their joint finite-dimensional spatial range. For $H$ on this segment, each product in the eigenbasis of $\operatorname{adj}(I+uH)$ has modulus at most $\exp(|u|\operatorname{tr}A)\le e^{Ms}$. Differentiating the determinant and using positivity of $A-L_{\rm leg}$ bounds the absolute derivative by $|u|\Delta e^{Ms}$, including at singular matrices. Thus
\[
 |G_{\rm leg}(z)-G_B(z)|
 \le |u|\Delta e^{Ms}+\epsilon s(1+Ms)e^{Ms}. \tag{10}
\]
For real $0\le z\le1$ the window operators are positive contractions and each eigenvalue product in the adjugate belongs to $[0,1]$. Therefore $0\le G_{\rm leg}(z)-G_A(z)\le(1-z)\Delta$. In particular the legal contribution to the hole bound is at most $\Delta$.

**Open arithmetic obligation.** Establish quantitative decay of (8) for the actual full-divisor spaces on a chosen sequence of periods and centers. Given any proved $\Delta_j\le d_j$, (9) and (10) accept $d_j$ directly. Divisor cofinality and growing feature rank alone give no bound tending to zero for this mass.

# Slowly moving centers and composite periods

For any periods $q_j=N_j+1\to\infty$ with $1+|c_j|=o(\log q_j)$, the Palm pivot condition eventually holds. At fixed window and radius, the trace rate is
\[
 O_R\!\left(w\epsilon_j\sqrt{
 \frac{\log(1/\epsilon_j)}{\log\log(1/\epsilon_j)}}\right);
\]
the generating functions have error $O_{W,R,Z}(\epsilon_j)$ uniformly on $|z-1|\le Z$. Use the finite bounds for stages where the iterated logarithms are small.

* At fixed $c$, the trace error is $O_{W,c,R}((\log q)^{-1}\sqrt{\log\log q/\log\log\log q})$ and the Fredholm error is $O_{W,c,R,Z}(1/\log q)$.
* For $|c_j|\le C(\log q_j)^{1-\delta}$, $0<\delta\le1$, replace $(\log q_j)^{-1}$ in these two bounds by $(\log q_j)^{-\delta}$, with constants allowed to depend on $C,\delta$.
* On the repository's factorial tower $q_j=(j+4)!$, at fixed center $\log q_j\asymp j\log j$. The trace error is $O_{W,c,R}(1/(j\sqrt{\log j\,\log\log j}))$ and the Fredholm error is $O_{W,c,R,Z}(1/(j\log j))$. The same bounds in terms of $\log q_j$ hold for $q_j=2^{j+2}$ and for the balanced product of the first $j$ primes to exponent $j$. In every case the Lean class-fiber index is $q_j-1$.

# References

1. *RiemannResearch*, [commit 76aaa090](https://github.com/Cnoack3/RiemannResearch/commit/76aaa090fc7baa154f9241c5f04be76709f3234f). Finite constants and phases in **ParetoResiduePalmUniform** and **ParetoResidueBandRows**; positive block estimate in **HilbertNuclearWeakLimit**; exact residual and count laws in **ParetoResidueSpatialTransfer** and **ParetoResidueWindowFredholm**.
2. B. Simon, *Trace Ideals and Their Applications*, second edition, American Mathematical Society, 2005, Chapters 1–3. Trace ideals and the compact-operator variational principles.
3. F. Bornemann, “On the numerical evaluation of Fredholm determinants”, *Mathematics of Computation* **79** (2010), 871–915, §3. [doi:10.1090/S0025-5718-09-02280-7](https://doi.org/10.1090/S0025-5718-09-02280-7). Fredholm series and determinant conventions.
