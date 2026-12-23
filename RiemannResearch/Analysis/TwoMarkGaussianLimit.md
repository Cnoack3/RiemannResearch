# Two prime marks at one zeta ordinate

**A compact-window limit, a passage calculation and a separate Brownian construction**
December 22, 2026 · Mathematical proof on paper

**Main findings.** The translated fields converge with all derivatives on compact intervals. Their limit is constant at the unfolded zero scale and, for a window away from zero, sinusoidal at the prime scale. Ordering the same terms by cumulative variance instead produces Brownian paths. Section 7 proves an Airy-sheet limit for a specified segmentation of those paths. Section 8 shows why these limits cannot determine twin-prime counts.

## 1. Statement

Use the two families from the [two-mark catalog](https://github.com/Cnoack3/RiemannResearch/blob/main/RiemannResearch/THEOREM_CATALOG_TWO_MARK_GIBBS_COUPLING_20261222.md). Write $P$ for primes $p>3$ congruent to $2\bmod 3$, and $Q$ for primes $p>3$ congruent to $1\bmod 3$. Sample **one** occurrence $\gamma$ uniformly among all zeta-zero occurrences in $(T,2T]$, counting analytic multiplicity. Denote this law by $\mu_T$. We may assume RH, GRH and simplicity as requested. Only the character estimate below, the zero counting asymptotic and the fixed-modulus prime number theorem enter the proof. No further use of simplicity or GRH is necessary.

Put $L=\log T$, $\ell=\log X$, and suppose
$$
X=X(T)\longrightarrow\infty,\qquad \ell=o(\log L).
$$
Growth of $X$ is essential. A fixed nonzero finite sum can have a bounded non-Gaussian Haar limit. Take a fixed real smooth compactly supported $W$, nonzero on the positive axis, supported there in $(0,b]$ with $b\ge1$. Allow a smooth extension to zero. A window in $C_c^\infty((0,\infty))$ has $W(0)=0$ after extension.

For $A=P,Q$ and a physical displacement $d$, set
$$
a_{pk}=\frac{\log p}{p^{k/2}}W(p^k/X),\quad
F_A(d)=\sum_{p\in A,\ k\ge1}a_{pk}\cos((\gamma+d)k\log p),
\quad V_A=\frac12\sum_{p\in A,k\ge1} a_{pk}^2 .
$$
Use the actual mean $m_A(d)=\mathbb E_{\mu_T} F_A(d)$, actual variance $s_A(d)^2=\operatorname{Var}_{\mu_T}F_A(d)$ and
$$
Z_A^{(H)}(u)=\frac{F_A(2\pi u/H)-m_A(2\pi u/H)}{s_A(2\pi u/H)} .
$$
The denominator is eventually positive uniformly in $u$. The catalog uses $H=L$. For the prime-frequency scale use $H=\ell$.

**Theorem.** Suppose $\ell/H\to c\in[0,\infty)$. The pair $(Z_P^{(H)},Z_Q^{(H)})$ converges in law in $C^\infty_{\rm loc}(\mathbb R)^2$, with every fixed mixed moment of finitely many evaluations and derivatives converging. The limits are independent copies of a centered stationary real Gaussian process with covariance
$$
K_c(u-v)=\int_{[0,1]}\cos(2\pi c(u-v)t)\,d\nu(t),\qquad
\nu=\begin{cases}
\delta_1 & W(0)=0,\\
2t\,dt\big|_{[0,1]} & W(0)\ne0 .
\end{cases} \tag{1}
$$
In particular $H=L$ gives two independent constant standard normals. For $H=\ell$ and $W(0)=0$ we obtain
$$
G_A(u)=U_A\cos(2\pi u)+B_A\sin(2\pi u),
$$
where the four real coefficients are independent standard normals. If the physical displacement is $u/H$ instead, delete $2\pi$ in all phases. With the same sampled $\gamma$, the two scales converge **jointly** to $(G_A(0),G_A(\cdot))_{A=P,Q}$. The two scales within one family share their value at zero.

## 2. Transfer from product Haar

The input is [equation (3) of the prime-phase manuscript](https://github.com/Cnoack3/RiemannResearch/blob/main/RiemannResearch/RH/PrimePhaseTracyWidom.md). Write $N(R)$ for the number of occurrences in $(0,R]$. For all primes up to $bX$, write $\theta_p=\gamma\log p\bmod 2\pi$. For $R=T,2T$ the cumulative character average $M_R(h)$ satisfies
$$
|M_R(h)|\ll1/\log R\quad
(0<\|h\|_\infty\le J,\quad J\sum_{p\le bX}\log p\le\sqrt{\log R}).
$$
The exact bulk coefficient is
$$
\widehat\mu_T(h)=
\frac{N(2T) M_{2T}(h)-N(T) M_T(h)}{N(2T)-N(T)} .
$$
The ratio $(N(2T)+N(T))/(N(2T)-N(T))$ tends to $3$ by Riemann–von Mangoldt. Hence the same $O(1/L)$ bound holds in the bulk. For any fixed degree $r$, take $J=r\lceil\log(bX)/\log 2\rceil$. Even the trivial bound $J bX \log(bX)=L^{o(1)}$ suffices. Both heights use the same primes and the same displacements.

Let $\lambda$ be independent angular Haar probability, one angle **per prime**, shared by every power of that prime. Expand each test $f_i=\sum_j c_{ij} e^{i h_j\cdot\theta}$ with $h_j=\pm k e_p$, absorbing displacement, sign, derivative and amplitude into $c_{ij}$. Use zero coefficients to allow different supports. Then
$$
(\mathbb E_{\mu_T}-\mathbb E_\lambda)\prod_{i=1}^r f_i
=\sum_{j_1,\ldots,j_r}\Big(\prod_i c_{i j_i}\Big)
\big[\widehat\mu_T(\sum_i h_{j_i})-\mathbf1_{\{\sum_i h_{j_i}=0\}}\big]. \tag{2}
$$
Exact cancellations, including those between different powers, cost zero. The absolute error is at most
$$
\frac{C}{L}\prod_{i=1}^r\sum_j |c_{ij}|. \tag{3}
$$
There is no factor for the size of the full frequency box. The unscaled coefficient sum is at most
$\|W\|_\infty\sum_{n\le bX}\log(n)/\sqrt n=O_W(\sqrt X\log(2X))$ by uniqueness of a prime-power representation. In fact it is $O_W(\sqrt X)$ by partial summation with $\psi(x)\ll x$. For derivatives of order $j$ in $u$ the extra multiplier is bounded by $(2\pi\log(bX)/H)^j=O_j(1)$. Thus each fixed product has error $L^{-1+o(1)}$, even before normalization, uniformly in all evaluation points. The same argument applies to subcollections and to sine quadratures.

## 3. Spectrum, powers and centering

Orthogonality gives the exact formula
$$
\mathbb E_\lambda F_A(d) F_D(e)
=\frac{\mathbf1_{A=D}}2\sum_{p\in A,k\ge1}a_{pk}^2
             \cos((d-e)k\log p). \tag{4}
$$
Different harmonics are orthogonal without being independent. In particular the powers $k\ge2$ have total variance bounded by
$$
\frac{\|W\|_\infty^2}{2}\sum_p\frac{(\log p)^2}{p(p-1)}<\infty .
$$
If $W(0)=0$ this tends to zero by dominated convergence. If the support is in $[a,b]$ with $a>0$, the bound improves to $O_W(X^{-1/2}\log X)$. Indeed each squared weight costs $O_W(\log^2 p/X)$, squares contribute $O(\sqrt X\log X)$ before division by $X$ by Chebyshev, and the remaining $O(\log X)$ exponents contribute $O(X^{1/3}\log^2 X)$ in total before division.

Define $t_{pk}=k\log p/\ell$ and the probability $\nu_A=(2V_A)^{-1}\sum a_{pk}^2\delta_{t_{pk}}$. For $W(0)=0$, put $I_W=\int_0^\infty W(y)^2\,dy/y$. Then
$$
V_A\sim \tfrac14 I_W\ell,\qquad \nu_A\Rightarrow\delta_1 . \tag{5}
$$
For $p/X\in[\eta,b]$, integrate $(\log x)/x\,W(x/X)^2$ against $\vartheta_A(x)=\sum_{p\le x,p\in A}\log p\sim x/2$ by the fixed-modulus prime number theorem. After division by $\ell$, the result tends to $\frac12\int_\eta^b W(y)^2dy/y$, and $t_{p1}\to1$ uniformly there. The discarded prime mass before division is $O(\eta^2\ell)$ since $W(y)=O(y)$ and $\vartheta_A(x)\ll x$. Pass to $\eta\downarrow0$ and include the factor $1/2$ in (4).

If $W(0)\ne0$, replacing $W(p/X)^2$ by $W(0)^2\mathbf1_{p\le X}$ costs $O_W(\ell)$ in the squared sum by smoothness, Chebyshev and partial summation. For $0<t\le1$,
$$
\sum_{p\in A,p\le X^t}\frac{\log^2 p}{p}\sim\frac{t^2\ell^2}{4}.
$$
This follows by partial summation against $\vartheta_A$. Consequently
$$
V_A\sim W(0)^2\ell^2/8,\qquad \nu_A\Rightarrow2t\,dt\big|_{[0,1]}. \tag{6}
$$
The normalized powers vanish in both regimes. For all fixed orders of differentiation in $u$, (2)–(4) yield
$$
m_A(2\pi u/H)=O(L^{-1+o(1)}),\qquad
s_A(2\pi u/H)^2=V_A+O(L^{-1+o(1)})
$$
with the same bounds on derivatives of the errors, uniformly on the real line. Thus the change from $F_A/\sqrt{V_A}$ to the specified studentization consists of a deterministic factor tending to one and a deterministic shift tending to zero, with all derivatives of their deviations tending uniformly to zero.

## 4. Gaussian moments and compact tightness

Take any fixed real linear combination of evaluations and derivatives of $F_A/\sqrt{V_A}$. Under Haar, group it as $\sum_p Y_p$ by base prime. The $Y_p$ are independent and centered. Their total variance converges by (4)–(6) and differentiation of (4), since $0\le t_{pk}\le1+\log b/\ell$. Also
$$
\max_p\|Y_p\|_\infty
\ll\frac{1}{\sqrt{\min_A V_A}}\sup_{p\ge5}\frac{\log p}{\sqrt p-1}=o(1).
$$
For each fixed $j\ge3$ the sum of absolute $j$th cumulants is at most
$C_j(\max_p\|Y_p\|_\infty)^{j-2}\sum_p\mathbb E Y_p^2=o(1)$.
Indeed in each moment product defining a cumulant, singleton factors vanish, one block supplies a second moment and all remaining powers are bounded by sup norms. By moment–cumulant inversion all moments converge to the Gaussian moments, including when the limiting variance is zero. Polarization gives the mixed version, and (3) gives it under $\mu_T$. Equivalently each even limiting moment is the sum over pairings of the products of the differentiated covariances (1) with zero cross-family contractions. Odd moments vanish. Gaussian moment determinacy and Cramér–Wold give the joint finite-dimensional laws. This argument also handles the power-only remainder, whose limiting variance is zero.

For $Y_A(u)=F_A(2\pi u/H)/\sqrt{V_A}$ we have
$$
\sup_u\mathbb E_{\mu_T}|\partial_u^j Y_A(u)|^2
\le (2\pi\log(bX)/H)^{2j}+o(1)
$$
for every fixed $j$. For each compact interval $I$ and integer $q\ge0$ these bounds control $\mathbb E\|Y_A\|_{H^{q+1}(I)}^2$. The embedding into $C^q(I)$ is compact in dimension one, by the fundamental theorem of calculus, Cauchy–Schwarz and Arzelà–Ascoli. Markov's inequality gives tightness. A countable exhaustion by intervals and orders, allocating failure probabilities $\varepsilon 2^{-n}$, gives tightness in $C^\infty_{\rm loc}$. Finite-dimensional identification and the deterministic centering correction finish the theorem. The same estimates with vanishing variances give convergence of the power remainder to zero in mean square in every compact $C^q$ norm. Finally $Z_A^{(L)}(u)=Z_A^{(\ell)}((\ell/L)u)$ exactly. This proves the assertion on the two scales jointly.

**What remains visible on the finer scale.** For $R<\infty$,
$$
\mathbb E\sup_{|u|\le R}|Z_A^{(L)}(u)-Z_A^{(L)}(0)|^2
\ll_R(\ell/L)^2
$$
by the exact rescaling and the bound on the derivative supremum on a fixed interval. The tangent field
$$
\frac L\ell\{Z_A^{(L)}(u)-Z_A^{(L)}(0)\}\Rightarrow uG_A'(0)
$$
converges on compacts by integration of the derivative, where $G_A$ denotes the $c=1$ limit. Its random slope has variance $4\pi^2\int t^2\,d\nu(t)$. Thus even amplification to the first nonzero order produces a random line.

## 5. Spatial passage and the Gibbs interaction

For two continuous rows use the increment convention
$$
\mathcal L(f,g)=\max_{0\le t\le1}\{f(t)-f(0)+g(1)-g(t)\}.
$$
This map is $2$-Lipschitz for the sum of uniform norms. The catalog scale gives passage converging to zero. For $W(0)=0$ on the $H=\ell$ scale the limit can be calculated exactly. Let $D=U_P-U_Q$ and $E=B_P-B_Q$, independent $N(0,2)$ variables. The second row completes one full period, so
$$
\mathcal L(Z_P^{(\ell)},Z_Q^{(\ell)})\Rightarrow\sqrt{D^2+E^2}-D. \tag{7}
$$
In particular the answer is nonnegative and differs from two-row Brownian passage. For either window class the spatial limit has smooth paths and zero quadratic variation. Neither physical scale supplies nondegenerate Brownian rows or space-time white noise. This does not exclude other rescalings or different paths.

For fixed finite deterministic path data and continuous score maps, convergence in distribution passes to each partition sum and to the signed mixed Gibbs numerator by continuity. Fixed moment transfer of the **linear fields** alone gives no uniform integrability for their exponentials. Nor does independence of the limit coordinates enforce a pathwise sign. For example take two states, zero base energy, and mark scores given by evaluation at $0,1/4$ in the sinusoidal limit. At any nonzero inverse temperature the numerator has the sign of $(U_P-B_P)(U_Q-B_Q)$, equally likely positive and negative. For a growing mesh one needs control of the path maps, the base field jointly if random, and the errors at the desired fluctuation scale. No such estimate follows just from (1).

## 6. A distinct passage result from the same terms

A useful extra coordinate is the cumulative variance of the ordered prime powers. This changes the observable. It does not reinterpret physical displacement as Brownian time.

For each family, order the nonzero terms by increasing $p^k$ at displacement zero. Give term $j=(p,k)$ a time interval of length $b_j=a_{pk}^2/(2V_A)$. Run a polygonal path $S_A$ starting from zero with increment $a_{pk}\cos(k\theta_p)/\sqrt{V_A}$ across that interval. Then $S_A(1)=F_A(0)/\sqrt{V_A}$. Use the **same** ordinate for both paths.
$$
(S_P,S_Q)\Rightarrow(W_P,W_Q)\quad\text{in } C[0,1]^2, \tag{8}
$$
where the right side consists of independent standard Brownian motions.

To see this, first use only $k=1$ and its own total variance. The largest time step tends to zero by the prime bound in Section 4. At grid endpoints the Haar covariance is $\min(s,t)$, and interpolation changes this by at most the largest step. Section 4 proves the finite-dimensional convergence. For a path increment of duration $h$ let $r_j$ be the fraction of each step traversed. Then $\sum b_jr_j=h$ and $v=\sum b_j r_j^2\le h$. A standardized cosine has fourth moment $3/2$. Independence over primes gives
$$
\mathbb E_\lambda(\Delta S_A)^4=3v^2-\tfrac32\sum_j b_j^2r_j^4\le 3h^2 .
$$
For $D$ terms the Fourier coefficient one-norm is bounded by $\sum_j\sqrt{2b_j}r_j\le\sqrt{2Dh}$. Thus (3) costs $O(D^2h^2/L)=o(h^2)$ **uniformly down to arbitrarily short intervals**. This supplies Kolmogorov tightness under the ordinate law. It applies also after centering by the actual mean, which is uniformly $o(1)$.

To restore all powers, the time spent on $k\ge2$ is $o(1)$ by Section 3. Deleting that time and renormalizing changes the clock uniformly by $o(1)$ and the prime amplitude by a factor tending to one. Tightness controls this time change. For the power part, group by exponent (not by treating different exponents as independent). At each fixed $k$, Haar partial sums are martingales in the ordered primes. One may instead use the following argument directly under the ordinate law. Let
$$
V_{A,k}=\tfrac12\sum_{p\in A}a_{pk}^2 .
$$
On each nonempty exponent layer, form its own unit-variance clock. Distinct primes give exactly the same fourth-increment bound just proved, with a constant uniform in $k$, since the character budget already includes every $k\le\log(bX)/\log 2$. The expected fourth power of the supremum is uniformly bounded. Indeed the $L^4$ norm of the maximum of adjacent level-$n$ dyadic increments is $O(2^{-n/4})$ by summation of fourth moments. Sum over levels by Minkowski and use continuity. Each layer contributes at most its supremum times $\sqrt{V_{A,k}/V_A}$ in the full path. Since $p\ge5$,
$$
V_{A,k}\le C_W\,5^{-(k-2)}\sum_{p\ge5}\log^2(p)/p^2\quad(k\ge2).
$$
The full power contribution is therefore $O_W(V_A^{-1/2})$ in $L^4$ of the uniform norm by Minkowski. This proves (8) while retaining the shared phase at different powers. Centering the full path by its true mean has vanishing uniform cost by (3). Dividing by the true endpoint standard deviation instead of $\sqrt{V_A}$ is also harmless.

**Passage consequences for this clock.** At fixed row count, the increment construction from (8) gives the Brownian passage law by continuity. For any even $n$, divide each clock into $n/2$ equal intervals, subtract each left endpoint and rescale each segment by $\sqrt{n/2}$ to form $n$ rows on $[0,1]$. For fixed $n$ the limit consists of independent Brownian rows by independent increments. Write $P_n$ for the maximum sum of row increments along all ordered partitions of $[0,1]$. It is $2$-Lipschitz in the sum of row sup norms. Baryshnikov's identity and the classical GUE edge limit give
$$
\lim_{\substack{n\to\infty\\n\ {\rm even}}}\lim_{T\to\infty}
\Pr\{n^{1/6}(P_n-2\sqrt n)\le x\}=F_2(x). \tag{9}
$$
It follows that there exists a sufficiently slow deterministic diagonal schedule. For each even $n$ choose increasing thresholds tending to infinity beyond which the bounded-Lipschitz distance to the corresponding scaled Brownian law is below $1/n$, and use that $n$ until the next threshold. This supplies no explicit joint rate. For a prescribed growing schedule a sufficient coupling error is $o_{\Pr}(n^{-1/6})$ in the sum of row sup norms. Section 7 supplies the extra estimates and endpoint scaling for a sheet limit.


## 7. An explicit schedule for an Airy sheet on the variance clocks

One can go beyond the diagonal argument for these particular paths. The following deliberately slow schedule keeps the Fourier truncation uniform. Let
$$
m=\left\lfloor\min\{\ell^{1/8},(\log L/\ell)^{1/7}\}\right\rfloor,\qquad
n=2\lfloor m^{1/8}\rfloor .
$$
Both tend to infinity. Use the maximum uniform norm on the pair of paths and let $d_{\rm BL}$ test functions bounded by one with Lipschitz constant at most one. We first prove
$$
d_{\rm BL}\big(\operatorname{Law}_{\mu_T}(S_P,S_Q),\operatorname{Law}(W_P,W_Q)\big)
\ll_W m^{-1/4}. \tag{10}
$$

**Interpolation.** First work with prime-only paths on their own clocks. For the arithmetic, Haar and Brownian paths the fourth-moment bound of Section 6 gives expected uniform error $O(m^{-1/4})$ on replacing a path by its interpolation at $j/m$, $0\le j\le m$. Indeed on successively bisected meshes the expected maximum adjacent increment is $O((m2^a)^{-1/4})$ at level $a$. Sum the geometric series of bounds on differences of successive interpolants. The same proof bounds the expected modulus of continuity on intervals of length $1/m$ by $O(m^{-1/4})$.

**Actual grid to Haar grid.** Omit the deterministic initial zeros. Write $Y$ for the grid vector of dimension $d=2m$ and $\phi$ for its characteristic function under either law. For Euclidean $\|\xi\|_2\le m^2$, the projection $U=\xi\cdot Y$ has Fourier coefficient one-norm at most $C m^{5/2}\sqrt X$ by Cauchy–Schwarz on the prime coefficients for each evaluation. Put $r=m^6$. In (2)–(3) all degrees $1\le j\le2r$ are now permitted simultaneously. Indeed
$$
2r\,bX\log(bX)\le\sqrt L,\qquad
2r\log(Cm^{5/2}\sqrt X)=O(m^6\ell)=o(\log L).
$$
The uniform constant in the character estimate is independent of this box. The discrepancy of **each** such raw moment of $U$ is bounded by $L^{-1+o(1)}$. There is no growing combinatorial constant here since (2) is a direct expansion with total mass bounded by a power of the coefficient one-norm.

Under Haar $U$ is a sum of independent cosines with real coefficients $d_p$ satisfying $\sum_p d_p^2=2\operatorname{Var}_\lambda U\le2\|\xi\|_1^2\le4m^5$. The power series for the angular average of $e^{t d_p\cos\theta}$ is $\sum_{j\ge0}(td_p/2)^{2j}/(j!)^2$, bounded by $e^{t^2d_p^2/4}$. The resulting two-sided Gaussian tail gives
$\mathbb E_\lambda|U|^{2r}\le 2(Cm^5)^r r!$ by integration. Taylor-expand $e^{iU}$ through degree $2r-1$ with remainder at most $|U|^{2r}/(2r)!$. The actual even moment is controlled by the Haar one plus its discrepancy. Hence, uniformly on the ball,
$$
|\phi_{\mu_T}(\xi)-\phi_\lambda(\xi)|
\le L^{-1+o(1)}+4(C/m)^r. \tag{11}
$$

Add independent $N(0,m^{-2}I_d)$ noise to either grid. Its expected Euclidean norm is $O(m^{-1/2})$. By Fourier inversion with the Gaussian multiplier, the supremum of the smoothed density difference is at most
$$
(Cm)^d\left[L^{-1+o(1)}+4(C/m)^r+2e^{-c m^2}\right].
$$
For the exterior of the ball, use the bound $2$ and $\Pr(\|\mathcal N(0,I_d)\|_2>m)\le 2^{d/2}e^{-m^2/4}$. Multiply the density bound by $(2m)^d$ on $[-m,m]^d$. The result is $o(m^{-1})$ because $d=2m$ and $\log L\ge m^7\ell$. Outside the cube both smoothed measures have mass $O(d/m^2)=O(m^{-1})$ by the coordinate second moments. Thus actual and Haar grids differ by $O(m^{-1/2})$ against bounded one-Lipschitz tests. Piecewise linear interpolation is a contraction from the Euclidean grid norm to the uniform path norm.

**Haar grid to Brownian grid.** Each prime contributes an independent vector $v_p\sqrt2\cos\theta_p$, with $\|v_p\|_2\le\sqrt{m b_p}$ using the prime-only time lengths. Replace each standardized cosine by an independent standard normal. Smooth a bounded one-Lipschitz grid test by the same Gaussian as above. Its third directional derivative in a unit direction is $O(m^2)$ independently of dimension. To see this, condition on the orthogonal Gaussian coordinates and differentiate the one-dimensional Gaussian density three times, subtracting the test value at the center and using its Lipschitz bound. Taylor replacement through order two cancels the first two moments. The summed remainder is at most
$$
C m^2\sum_p\|v_p\|_2^3
\ll_W m^{7/2}\sqrt{\max_p b_p}\ll_W m^{7/2}\ell^{-1/2}\le C_W m^{-1/2}
$$
since the two clocks have total length two and $\max b_p\ll_W1/\ell$. Unsmoothing costs $O(m^{-1/2})$. The Gaussian replacement gives exactly the grid values of Brownian motions interpolated at the prime-clock knots. Their expected uniform discrepancy from Brownian motion is $O_W(\ell^{-1/4})$ by the modulus estimate above with mesh comparable to $1/\ell$.

**Restoring powers.** The clock change and relative amplitude correction from Section 6 are $O_W(1/\ell)$. The prime-only modulus bound and its bounded expected supremum cost $O_W(\ell^{-1/4})$. The power part costs $O_W(\ell^{-1/2})$ in expected uniform norm. This proves (10), including the original powers. Centering at the actual mean and normalizing at the actual endpoint variance change the bound by $L^{-1+o(1)}$ using Section 3 and the expected supremum bound.

**Endpoint field.** Write $q=n/2$. From each path $S_A$ make $q$ rows on $[-1,2]$ by
$$
R_{A,j}(t)=\sqrt{3q}\,[S_A((j+(t+1)/3)/q)-S_A(j/q)],
\qquad 0\le j<q .
$$
Alternate the two families in a fixed order. Brownian inputs give exactly $n$ independent standard Brownian rows starting at $-1$. Let $P_n(a,b)$ maximize the sum of row increments along partitions from $a$ to $b$, traversing row $n$ down to row $1$. For each fixed compact $K\subset\mathbb R^2$, eventually $-1\le a=2x n^{-1/3}\le b=1+2y n^{-1/3}\le2$ throughout $K$. Define
$$
\mathcal A_T(x,y)=n^{1/6}\left[P_n(a,b)-2\sqrt n-2(y-x)n^{1/6}\right]. \tag{12}
$$
This is continuous in the endpoints by parametrizing each partition by the same compact simplex. The map from the two paths to (12) has Lipschitz constant at most $4\sqrt{3q}\,n^{7/6}$ in uniform norms, independently of $K$. Indeed each row costs at most $2\sqrt{3q}$ times the input error and each increment evaluates a row twice. Consequently (10) bounds the distance to the corresponding Brownian field on $C(K)$ by
$$
O_W(n^{5/3}m^{-1/4})=O_W(m^{-1/24})=o(1).
$$
By [Dauvergne–Ortmann–Virág, Theorem 1.3](https://arxiv.org/pdf/1812.00309), with exactly the endpoints and centering of (12), the Brownian field converges to the Airy sheet $\mathcal S$ on $K$. Starting the rows at $-1$ has no effect on increments. Hence $\mathcal A_T\Rightarrow\mathcal S$ on each compact endpoint window. The convention retains the parabola, so $\mathcal S(x,y)+(x-y)^2$ is stationary. The error rate just obtained compares the arithmetic and finite Brownian laws. It is not a rate of convergence to the Airy sheet.

This conclusion uses a specified reordering and segmentation of the **variance paths**. It gives neither a positive-temperature limit of the original Gibbs interaction nor an Airy sheet for the two fields translated in physical space. It requires no assumption of independent actual prime phases.

## 8. Removing every twin start

Let $D=\{p\in P:p+2\text{ is prime}\}$. We show that deleting $D$ and all its powers leaves (1) unchanged under the **same** ordinate sampling. For fixed $y\ge5$, primes $p>y$ in $D$ avoid $-2\bmod r$ for every prime $5\le r\le y$. By CRT and the prime number theorem for the fixed modulus $3\prod_{5\le r\le y}r$, the upper relative density in $P$ is at most
$$
\prod_{5\le r\le y,\ r\ {\rm prime}}\left(1-\frac1{r-1}\right).
$$
This tends to zero by divergence of the prime reciprocal sum. In particular $\vartheta_D(x)=o(x)$. Repeating the partial summation in Section 3 with this estimate gives $\sum_{p\in D} a_{p1}^2=o(V_P)$ in both window classes. The powers are already negligible. Equations (2) and (4) and the compact Sobolev argument show that the deleted normalized field tends to zero in mean square in every compact $C^q$ norm. Recentering and renormalizing the surviving field produces the same limit. The variance-clock proof works for the surviving family as well.

The surviving pair of supports has **zero** $P$-to-$Q$ pairs at shift two. This is a stability test on a modified support. It asserts nothing about how many twin primes occur among the actual primes. An unbounded sequence of positive dyadic counts, or a quantitative signed estimate implying it, still needs independent arithmetic input.

## References and formalization boundary

- [Two-mark Gibbs catalog](https://github.com/Cnoack3/RiemannResearch/blob/main/RiemannResearch/THEOREM_CATALOG_TWO_MARK_GIBBS_COUPLING_20261222.md) for the shared sampling law, mark definitions and finite interaction.
- [PrimePhaseTracyWidom, equation (3)](https://github.com/Cnoack3/RiemannResearch/blob/main/RiemannResearch/RH/PrimePhaseTracyWidom.md) for the growing character box. The proof takes this estimate as an input.
- [K. Ford, lecture notes](https://ford126.web.illinois.edu/Anatomy_lectnotes.pdf), background on the prime number theorem in arithmetic progressions.
- [Y. Baryshnikov, GUEs and queues](https://doi.org/10.1007/PL00008760) and [C. Tracy and H. Widom, The distribution of the largest eigenvalue in the Gaussian ensembles](https://arxiv.org/abs/solv-int/9707001) for the two classical inputs in (9).
- [D. Dauvergne, J. Ortmann and B. Virág, The directed landscape](https://arxiv.org/abs/1812.00309) for Theorem 1.3, the Brownian input to (12).

The companion Lean source targets the finite expansion and discrepancy bound (2)–(3), bulk subtraction, the frequency defect, variance-clock interpolation and fourth-moment arithmetic. It does not formalize the analytic character estimate, prime asymptotics, cumulant argument, tightness, weak limits, or the external passage theorems.
