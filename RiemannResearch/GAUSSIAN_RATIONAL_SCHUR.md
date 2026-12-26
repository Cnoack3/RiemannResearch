# Gaussian Schur correction and the multiplicity that survives projection

**ZS-05 · December 26, 2026.** The finite rank hypothesis follows from polynomial division. For the actual design the correction tends to zero even if there are multiple zeros. The signed arithmetic lower bound in §7 remains open. All arguments below are symbolic.

The starting points are the [Schur identity](https://github.com/Cnoack3/RiemannResearch/commit/d74a025dfbf525784443d181cee8a060ae241ffd), the [complementary determinant](https://github.com/Cnoack3/RiemannResearch/commit/9617df35f071a80944516e312e18d09c7d65fad5), the user's division argument, and the Mixed Research Program ZS-05 notes 280, 364 and 424. The two cited Lean interfaces accept abstract matrices. The row specifications come from the program notes.

## 1. The row coordinate and the two weights

Work under RH for the zeta application. Keep one label for each analytic copy of each positive ordinate $x$, and write $m_x$ for its multiplicity. Put
$$
 y=x^2,\quad d=1+y,\quad V_x=d^{-1},\quad q=2n,\quad b=q-1,\quad
 t=\frac{q}{q+y},\quad s=\frac qb .
$$
For $n\ge3$ define the polynomial window
$$
 z(x)=\frac{1+\cos(2x/\sqrt q)}{1+\cosh 2},\qquad
 W_n(x)=\sum_{j=0}^{4n-1}\binom{8n}{j}z(x)^j(1-z(x))^{8n-j}.
$$
For real $x$, $0\le z\le 3/7$ since $\cosh 2\ge1+2+2/3$. Bounding each term of the upper binomial tail by its binomial coefficient times $[z(1-z)]^{4n}$ gives $1-(48/49)^{4n}\le W_n\le1$.

Both designs have $X_{xj}=a_x t^j$, $0\le j<n$. The **squared trace** (424) uses $a_x=d\sqrt{W_n t^n}$ with weight $V$. The **shift from 1 to 4** (364) uses $\widetilde a_x=\sqrt{d W_n t^n}$ with multiplier $3V$. Their projections generally differ. For fixed rows, switching from $V$ to $3V$ multiplies the Schur correction by nine.

All finite identities below hold for arbitrary real rows with the indicated Gram inverse. In the infinite design the columns are in labelled $\ell^2$ by zero counting and $n\ge3$. Infinitely many distinct nodes and nonzero amplitudes give a positive definite Gram matrix by polynomial uniqueness. One can pass to these fixed-$n$ matrices by increasing finite truncations, since all Gram entries converge and inversion is continuous at a nonsingular matrix.

## 2. Constructive division, including the ordinary ordinate basis

For $X_{ij}=a_i t_i^j$, suppose a diagonal multiplier $v$ obeys $v_i(t_i-s)=c+e t_i$. Put $u_i=v_i a_i$, $h_j=s^j$. Define the upper triangular matrix $J$ columnwise by
$$
 J_{\bullet 0}=0,\qquad J_{\bullet,j+1}=sJ_{\bullet j}+c\,e_j+e\,e_{j+1},
$$
where $e_j$ denotes a coordinate vector. Induction gives
$$
 vX=XJ+uh^\top,\qquad
 J_{\bullet j}=\sum_{k=0}^{j-1}s^{j-1-k}(c\,e_k+e\,e_{k+1}).
$$
The identity precedes any Gram assumption.

* For the proposed $t=y$ and $v=3/(1+y)$ choose $(s,c,e)=(-1,3,0)$. This gives $J_{kj}=3(-1)^{j-1-k}$ for $k<j$ and zero elsewhere.
* For the actual $t=q/(q+y)$ and $v=\kappa V=\kappa t/(q-bt)$ choose $(s,c,e)=(q/b,0,-\kappa/b)$. Then $J_{kj}=-(\kappa/b)s^{j-k}$ for $1\le k\le j$ and zero elsewhere. In particular the diagonal matters.
* With ordinary powers $X_{ij}=a_i x_i^j$ and $v_i=\kappa/(1+x_i^2)$ the recurrence is $vX_{j+2}=\kappa X_j-vX_j$ in column notation. Set $U=[u,xu]$ even if $n=1$. The rows of $H$ are $H_{2l}=((-1)^l,0)$ and $H_{2l+1}=(0,(-1)^l)$. Then $vX=XJ+UH^\top$ with $J_0=J_1=0$ when present and $J_{j+2}=\kappa e_j-J_j$.

Let $G=X^\top X$, $C=G^{-1}$, $P=XCX^\top$, $Q=I-P$, $Y=vX$, $A=X^\top Y$, $B=Y^\top Y$. Since $QX=0$, the residual is $QY=RH^\top$, $R=QU$, of rank at most the number of remainder columns. Thus
$$
 B-ACA=Y^\top QY=H(R^\top R)H^\top,\qquad
 \Delta=\operatorname{tr}(CB)-\operatorname{tr}((CA)^2)
 =\operatorname{tr}((R^\top R)(H^\top CH))=\|QvP\|_{\rm HS}^2 .
$$
For one column this is $\|Qu\|^2 h^\top Ch$. For two columns the trace includes $2\langle R_0,R_1\rangle H_0^\top C H_1$ where $H_0,H_1$ now denote columns. This term cannot generally be dropped. Repeated rows are allowed. The rank bounds are upper bounds, including for a square invertible design where $Q=0$.

## 3. Weighted polynomial approximation

Write $\mu=\sum_i a_i^2\delta_{t_i}$. For $n\ge1$ put
$$
 \lambda_j^\nu(s)=\min_{\deg p\le j,\ p(s)=1}\int p^2\,d\nu .
$$
The normal equations give the exact trial identity
$$
 \|u-Xz\|^2=\|Qu\|^2+\|X(CX^\top u-z)\|^2.
$$
Minimization of $z^\top Gz$ subject to $h^\top z=1$ gives $h^\top Ch=1/\lambda_{n-1}^\mu(s)$. For $v(t)=e+\alpha/(t-s)$ with $s$ outside the nodes, division of $1-p(t)$ by $t-s$ gives
$$
 \boxed{\displaystyle\Delta=
 \frac{\lambda_n^{\,\alpha^2(t-s)^{-2}\mu}(s)}
 {\lambda_{n-1}^\mu(s)}}.
$$
Indeed for $\alpha\ne0$ every admissible numerator polynomial is $1-(t-s)(f-e)/\alpha$ for a polynomial $f$ of degree $<n$. For $\alpha=0$ both sides vanish. This yields numerator measure $9(1+y)^{-2}\mu$ for the user's coordinate and $(\kappa s/(q-bt))^2\mu$ in the actual coordinate. The factor $s$ here cannot be replaced by $t$.

For $\alpha\ne0$, if $p_*$ minimizes the denominator, test the numerator with $[1+(e-c_0)(t-s)/\alpha]p_*$ and optimize over the constant $c_0$. With $\pi=p_*^2\mu/\lambda_{n-1}^{\mu}(s)$ this proves
$$
 0\le\Delta\le\operatorname{Var}_\pi(v)\le\tfrac14(\sup v-\inf v)^2.
$$
For rank at most $r$ the last bound times $r$ follows by centering $QvP$ at the midpoint and bounding its operator norm. A small raw polynomial error alone does not control the product if the inverse Gram factor grows.

## 4. What can be bounded without an arithmetic cancellation estimate

Return to design 424 with $v=V$. Let $S$ project onto vectors constant within each group of copies, $L=S-P$ and $D=I-S$. These are orthogonal projections with $Q=D+L$, and $S$ commutes with $V$. Put
$$
 M=\sum_x m_x V_x,\quad p_2=\sum_x m_x V_x^2,\quad
 D_2=\sum_x(m_x-1)V_x^2,\qquad R_2=p_2-\operatorname{tr}(CB).
$$
Sums indexed by $x$ here range over distinct positive ordinates. On a group of size $m_x$, $D$ has rank $m_x-1$. Orthogonally splitting $LV$ on its right into $P,L,D$ gives the exact identity
$$
 \boxed{\displaystyle R_2=D_2+\operatorname{tr}(LV^2)
       =D_2+\Delta+\|LVL\|_{\rm HS}^2.}
$$
In particular $0\le\Delta\le R_2-D_2$. The uncorrected squared compression deficit is $R_2+\Delta$.

### A constructive estimate at every fixed low height

Set $w_n(y)=(1+y/q)^{1-3n/2}$. The column space equals
$d\sqrt{W_n}\,w_n\,\mathcal P_{<n}(y)$, since factoring out $t^{n-1}$ leaves the reversed powers of $1+y/q$. Fix $H\ge2$ and take $T=c n/\log n$ for a sufficiently small fixed $c>0$, $K=T^2$. By the [Riemann–von Mangoldt count](https://www.math.nsysu.edu.tw/~pjwong/stuff/CountingRiemannZeros.pdf), $Z=\{x^2:x\le T\}$ has cardinality $N\le n$ for large $n$. No lower bound for a moving gap is used.

For $z_0=x_0^2$ with $x_0\le H$, take the trial vector
$$
 \frac{d(y)\sqrt{W_n(\sqrt y)}\,w_n(y)}
 {\sqrt{m_{x_0}}\,d(z_0)\sqrt{W_n(x_0)}\,w_n(z_0)}
 \prod_{z\in Z\setminus\{z_0\}}\frac{y-z}{z_0-z}.
$$
On $Z$ this equals the normalized group indicator $e_{x_0}$. Its scalar normalizer is bounded for fixed $H$. The product $\prod_{z\ne z_0}(1+z)/|z-z_0|$ over distinct nodes converges since $\sum_z(1+z)^{-1}<\infty$. Its bound may depend on the low nodes. Further,
$$
 \log\prod_{z\in Z}\frac{1+K}{1+z}
 =\int_0^K\frac{\#\{z\in Z:z\le r\}}{1+r}\,dr=O(n).
$$
For $y>K$, write $A_y=1+y/q$. Then $(1+y)/(1+K)\le 2A_y/A_K$ for large $n$. The interpolation product is bounded by $C_H\exp(O(n))(A_y/A_K)^{N-1}$. Squaring, using $d^3\le q^3 A_y^3$ and summing against $m_x/d$ shows
$$
 \|Qe_{x_0}\|^2\le C_H M q^3 \exp(O(n)) A_K^{-3n+5}.
$$
Indeed the remaining power of $A_y$ is $-3n+5+2(N-1)<0$ for large $n$. The tail over $x>H$ contributes $O(\log(2H)/H^3)$ by dyadic counting. Consequently
$$
 0\le\Delta_n\le R_2(n)-D_2\le
 C_H \exp\{-3n\log n+6n\log\log n+O(n)\}
       +O(\log(2H)/H^3).
$$
Take $n$ to infinity first and then $H$ to infinity. This proves $P_n\to S$ strongly (first on group indicators), $R_2(n)\to D_2$ and $\Delta_n\to0$. The constants in the low part preclude inferring a uniform moving-height rate from this estimate. The same interpolation works with $\sqrt d$ in place of $d$ for design 364.

## 5. A summable bound for the full correction, independent of low gaps

For design 424 the following stronger estimate concerns the correction alone.
$$
 \boxed{\displaystyle \sum_{n\ge3}\frac{\Delta_n}{\sqrt n}<\infty.}
$$
In particular $\sum_{N\le n\le 2N}\Delta_n=o(\sqrt N)$, and $\liminf\sqrt n\,\Delta_n=0$. This argument does not force $D_2=0$.

First omit $\sqrt{W_n}$, marking the resulting projection by $P_n^0$. Set $a_n=\operatorname{tr}(V^2P_n^0)$ and let $E_n$ project onto $w_n\mathcal P_{\le n}$. Both $\operatorname{ran} P_n^0$ and $V\operatorname{ran} P_n^0$ lie in $\operatorname{ran} E_n$. Hence
$$
 \Delta_n^0=\|(E_n-P_n^0)VP_n^0\|_{\rm HS}^2
 \le \operatorname{tr}(V^2 E_n)-a_n .
$$
Restoring $\sqrt{W_n}$ changes a projection in operator norm by $O((48/49)^{4n})$. Indeed a unit vector in the old space has distance at most $\|1-\sqrt{W_n}\|_\infty$ to the new space, and the reverse bound uses the reciprocal. Splitting the difference into the two cross terms proves the assertion. Since $V$ is Hilbert–Schmidt, the change of $\Delta_n$ has the same order.

**Monotone scaling lemma.** Let $\Pi$ project onto a finite-dimensional column space, and let nonnegative diagonal entries $f_i,d_i$ obey $(f_i-f_j)(d_i-d_j)\ge0$ for all $i,j$. Scaling the rows by $d_i$ increases $\operatorname{tr}(f\Pi)$ weakly, provided the final space retains full dimension. For infinite rows assume $f$ bounded and the scaled columns square summable. For a finite truncation use the path $d_i(u)=1-u+ud_i$, $0\le u<1$. Differentiating the Gram inverse gives
$\Pi'=(I-\Pi)g\Pi+\Pi g(I-\Pi)$ with $g_i=(d_i-1)/d_i(u)$. Then
$$
 \frac{d}{du}\operatorname{tr}(f\Pi)=
 \sum_{i,j}(f_i-f_j)(g_i-g_j)|\Pi_{ij}|^2\ge0 .
$$
Use continuity at $1$ and pass through finite truncations by Gram convergence. Diagonal signs commute with $f$ and do not affect this comparison.

For $m=n+k$, let $r=w_m/w_n$. Direct differentiation gives
$$
 -(\log r)'(y)=\frac{k(2+3y/2)}{(2m+y)(2n+y)} .
$$
Taking $m=n+1$ and $f=V^2$ in the lemma, then enlarging the polynomial space, shows that $a_n$ increases and is bounded by $p_2$.

We now compare $E_n$ with $P_m^0$ at cost $k=O(\sqrt n)$. Put $H_0=20n$, $L_0=8H_0$, $\ell=\lceil\sqrt{2L_0}\rceil$, $k=4\ell$, $m=n+k\le2n$ for large $n$. For the Chebyshev polynomial $T_\ell$, set
$$
 J(y)=\frac{1-T_\ell(1-2y/L_0)}{2\ell^2 y/L_0},\qquad
 D_*(y)=\int_{-1}^{y}-uJ(u)^4\,du .
$$
Here $J(0)=1$ by continuity. The squared sine quotient gives $0\le J\le\min(1,L_0/(\ell^2y))$ on $[0,L_0]$ and the hyperbolic sine quotient gives $J\ge1$ on $[-1,0]$. Thus $D_*(-1)=0$, $\deg D_*\le k$, $D_*(0)\ge1/2$ and $D_*$ decreases on $[0,L_0]$ by at most
$$
 \int_0^\infty u\min(1,L_0/(\ell^2u))^4\,du=(L_0/\ell^2)^2\le1/4.
$$
For $y>L_0$, $|D_*(y)|\le D_*(0)(4y/L_0)^k$. Indeed a polynomial bounded by one on $[-1,1]$ is bounded in absolute value by $T_k(z)$ for $z>1$ if its degree is at most $k$. A violation would give a difference with a multiple of $T_k$ vanishing at $z$ and changing sign between each pair of its $k+1$ alternating extrema. Rescale the interval and use $T_k(z)\le (2z)^k$.

For $y\ge H_0$ the logarithmic derivative above gives $-y(\log r)'\ge k$, so $r(y)\le r(H_0)(H_0/y)^k$. Above $L_0$, $|D_*|r\le 2^{-k}D_*(0)r(H_0)\le D_*(H_0)r(H_0)$. On $[0,L_0]$ the multiplier $D_*r$ is positive and decreasing. Therefore $|D_*|r$ is ordered with $f=V^2\mathbf1_{y\le H_0}$. Multiplying the space of $E_n$ by $D_*r$ gives a subspace of $\operatorname{ran}P_m^0$, since $1+y$ divides $D_*$ and the remaining degree is at most $n+k-1$. Multiplication retains dimension on infinite distinct support. The lemma yields
$$
 \operatorname{tr}(V^2 E_n)\le a_m+\frac{n+1}{(1+H_0)^2},
 \qquad \Delta_n\le a_m-a_n+O(1/n).
$$
In $\sum_n(a_{m(n)}-a_n)/\sqrt n$ each nonnegative increment $a_{j+1}-a_j$ occurs for $O(\sqrt j)$ indices with $n\asymp j$, so its total coefficient is bounded. Summability follows.

## 6. Complementary determinants, with the copies retained

For any nonnegative diagonal trace-class weight $U$ constant within copies, use the same projection as the Gram matrix in the numerator. Write $T=U(I+U)^{-1}$. The complementary identity gives
$$
 \mathcal L_P(U)=\log\det(I+U)-\log\frac{\det(G+X^\top U X)}{\det G}
 =-\log\det(I-T^{1/2}QT^{1/2}).
$$
The first and last determinants on labelled space are Fredholm determinants. This follows by truncation, or by the finite-rank determinant identity with $\det(I+U)$ defined by its convergent product. The operator $T^{1/2}QT^{1/2}$ is positive with norm at most $\|T\|<1$. Splitting off $D$ yields
$$
 \mathcal L_P(U)=\sum_x(m_x-1)\log(1+U_x)
 -\log\det(I-T^{1/2}LT^{1/2}).
$$
For $J=Q$ or $L$ one has
$$
 \operatorname{tr}(JT)\le -\log\det(I-T^{1/2}JT^{1/2})
 \le\operatorname{tr}(J\log(I+U))\le\operatorname{tr}(JU).
$$
Use the common nonzero spectrum with $JTJ$ on $\operatorname{ran}J$. The first inequality is $-\log(1-t)\ge t$. For the second apply scalar Jensen to the spectral measure of $T$ in each eigenvector of the compression, using convexity of $-\log(1-t)$, and sum.

For design 424, $U=\tau V^2$, $\tau>0$, gives a determinant test directly comparable to the target,
$$
 \frac{\tau}{1+\tau\|V\|^2}R_2\le \mathcal L_P(\tau V^2)\le \tau R_2 .
$$
The same two constants compare the loss after subtracting the copy term to $R_2-D_2$. As a check on which trace the Schur correction affects, for $l(z)=\mathcal L_P(zV)$ one has $l'(0)=\operatorname{tr}(QV)$ and $-l''(0)=R_2+\Delta$.

For design 364 take $\widetilde P$ and $U=3V$. Define $F(z)=\xi(1/2+\sqrt z)$ and $G_{364}(z)_{ij}=q a_{k-1}+(z-q)a_k$ with moments as in §7. Pairing zeros in the [Hadamard product](https://www.numdam.org/article/AIF_2003__53_3_665_0.pdf) gives
$$
 \mathcal L_{\widetilde P}(3V)=\log\frac{F(4)}{F(1)}
 -\log\frac{\det G_{364}(4)}{\det G_{364}(1)}
 \ \longrightarrow\ \sum_x(m_x-1)\log(1+3V_x).
$$
The convergence follows from §4 and the trace majorant. Strict loss below $\log(1+3/(1+H^2))$ excludes every repeat through $H$. A numerical pass is neither used nor asserted.

## 7. The independent arithmetic estimate

Take $k=n+i+j$ and $a_j=\sum_{x>0}m_x W_n(x)t(x)^j$ (moment indices are independent of the row amplitudes). For design 424 with $V=1/d$,
$$
 G_{ij}=q^2a_{k-2}-2qb\,a_{k-1}+b^2a_k,\quad
 A_{ij}=qa_{k-1}-b a_k,\quad B_{ij}=a_k,\qquad
 p_2=-(\log F)''(1).
$$
These follow from $d=q/t-b$. All moments have indices between $1$ and $3n-2$.

To specify the arithmetic data exactly, put $f_j(u)=W_n(u)t(u)^j$ and $\widehat f(\alpha)=\int f(u)e^{-2\pi i u\alpha}\,du$. The [Guinand–Weil formula in Carneiro–Chirre, Lemma 4](https://arxiv.org/pdf/1702.04099#page=9) under RH gives
$$
\begin{aligned}
2a_j={}&f_j(i/2)+f_j(-i/2)
+\frac{1}{2\pi}\int_{\mathbb R}f_j(u)
 \left[\Re\psi(1/4+iu/2)-\log\pi\right]du\\
&-\frac{1}{2\pi}\sum_{2\le d,\ \log d\le8\sqrt q}
 \frac{\Lambda(d)}{\sqrt d}
 \left[\widehat f_j\left(\frac{\log d}{2\pi}\right)
       +\widehat f_j\left(-\frac{\log d}{2\pi}\right)\right].
\end{aligned}
$$
Both poles, both Fourier signs and all prime powers are retained. At $\pm i\sqrt q$ the factor $1-z$ vanishes and each window summand contains at least $4n+1$ such factors. This cancels the apparent poles. The tests are even, decay at least quadratically in fixed horizontal strips and have exponential type at most $16n/\sqrt q=8\sqrt q$. Fourier support follows by the Paley–Wiener theorem, or by shifting the integration line beyond the former poles and letting its imaginary part tend to infinity for frequencies outside the band.

The remaining task is to prove **from these signed arithmetic moments**, along some $n_j\to\infty$,
$$
 \boxed{\displaystyle \operatorname{tr}(G^{-1}B)\ge p_2-o(1).}
$$
Equivalently use $\operatorname{tr}((CA)^2)+\|Qu\|^2h^\top Ch$ on the left, or $\mathcal L_P(\tau V^2)=o(1)$ for one fixed $\tau>0$. By §4 the limiting deficit equals $D_2$. This makes the required estimate equivalent to simplicity under RH. No implication from GRH to this cancellation is used.

For the exact heat normalization of GaussianZeroExcess, $m_x\le M d$ and $d^3e^{-y}\le27e^{-2}$ imply, uniformly in $H$,
$$
 \operatorname{heatSquare}(1,H)-\operatorname{heatPeak}(2,H)
 =2\sum_{0<x\le H}m_x(m_x-1)e^{-x^2}
 \le54Me^{-2}D_2\le54Me^{-2}R_2(n).
$$
Thus the proposed arithmetic input gives zero excess for every cutoff. One fixed multiple ordinate would instead contribute a strictly positive constant to $D_2$. Dividing by a growing counting function or proving decay of the Schur correction cannot eliminate this obstruction.

## Formal scope

The finite Lean development uses arbitrary amplitudes and a right inverse of the finite Gram matrix. It constructs both quotients, proves the residual and Schur identities and the least-squares trial comparison, and splits a finite projection deficit under the two nested projection hypotheses. The Christoffel formula, infinite-row estimates, determinant inequalities and arithmetic reduction above are paper arguments. They carry no claim of an arithmetic proof of simplicity.
