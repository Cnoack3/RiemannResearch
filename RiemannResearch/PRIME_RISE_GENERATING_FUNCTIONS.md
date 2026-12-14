# Taylor radii of sampled prime first differences

**Abstract.** Fix a Gaussian slope $j\ge4$. On a prescribed valuation progression the signed first difference has an ordinary generating function with an explicit meromorphic continuation. A pole survives exactly when the two parity classes of its alias group carry unequal total multiplicity. For $b>0$ the joint strict radius test is equivalent to the term test and to strict inequalities on the mode rates. At $b=1/j$, either strict radii or open unit disks on cofinally many slopes characterize RH. A dyadic argument reduces the number of progressions to $\lceil\log_2 j\rceil$. A separate Poisson summation recovers the Taylor germ from the finite prime readings without a zero expansion. A single prescribed progression per slope suffices if the number of successful signed estimates up to $J$ exceeds $2\sqrt J\log(2\sqrt J)$ by an unbounded amount. Squaring gives one real interval to test. The bound for unbounded slopes remains open.

## 1. The schedule and the comparison

For $t>0$ put $A_j=\tfrac12+\tfrac1{16j}$, $\Phi_j(s)=s+s^2/(4j)$ and
$$
K_j(t,u)=\sqrt{\frac{j}{\pi t}}\exp\!\left(-\frac{j(u-t)^2}{t}\right),\qquad
P_j(t)=\sum_{p\le e^{2t}}\log p\,K_j(t,\log p).
$$
Here $p$ runs over primes. In the repository, `runReading` is
$$
Y_j(t)=e^{-A_jt}\big(e^{t\Phi_j(1)}-P_j(t)\big).
$$
Thus $A_j=\Phi_j(1/2)$. The difference between $P_j$ and a full von Mangoldt sum matters for the constant term. For $n\ge1$ set
$$
v=\nu_2(n),\quad j_n=4+\nu_2(v+1),\quad H_n=n\left(1+\frac{\sqrt2}{v+2}\right),
\qquad Y_n=Y_{j_n}(H_n).
$$
For $v>0$ with $4+\nu_2(v+1)=j$ and $r\ge0$, write
$$
n_r=2^v(2r+1),\quad h=h_v=2^{v+1}\!\left(1+\frac{\sqrt2}{v+2}\right),
\qquad t_r=H_{n_r}=h(r+\tfrac12).
$$
The next index is odd and has slope four. Our object is the Taylor germ
$$
G_{v,b}(z)=\sum_{r\ge0}a_{v,b}(r)z^r,\qquad
a_{v,b}(r)=e^{-bt_r}\Delta_r,\qquad \Delta_r=Y_{n_r+1}-Y_{n_r}.
$$
Denote its radius by $R_{v,b}$. We keep $j,v$ fixed in every coefficient limit.

For a distinct nontrivial zero $\rho=\sigma+i\gamma$ with $0<\gamma\le2j$, let $m_\rho$ be its order. Set
$$
d_\rho=\sigma-\tfrac12+\frac{\sigma^2-\gamma^2-1/4}{4j},
\qquad x_\rho=\gamma\left(1+\frac{\sigma}{2j}\right).
$$
The input `rise_trace_limit` in [1] is
$$
\Delta_r=-\sum_{\rho}2m_\rho e^{d_\rho t_r}\cos(x_\rho t_r)+\epsilon_r,
\qquad \epsilon_r\longrightarrow0. \tag{1}
$$
Both readings contain the square term $1/2$. The two constants subtract exactly. In particular the sign in (1) is negative.

## 2. Geometric terms and the complete cancellation rule

**Theorem 1 (continuation and principal parts).** Index the two copies of each zero by $i=(\rho,\pm)$ and put $y_i=\pm x_\rho$, $d_i=d_\rho$,
$$
\lambda_i=d_i-b+\mathrm{i} y_i,\qquad
q_i=e^{h\lambda_i},\qquad c_i=-m_\rho e^{h\lambda_i/2},
$$
where $\mathrm{i}=\sqrt{-1}$. For $b>0$, on $|z|<L=e^{bh}$ the germ continues meromorphically as
$$
G_{v,b}(z)=E(z)+\sum_i\frac{c_i}{1-q_i z},\qquad
E(z)=\sum_{r\ge0}e^{-bt_r}\epsilon_r z^r. \tag{2}
$$
At $p$ in this disk set $C(p)=\sum_{q_i p=1}c_i$. The principal part is
$$
\frac{-p\,C(p)}{z-p}.
$$
Thus the singularity is removable exactly when $C(p)=0$. Every surviving pole is simple, regardless of the orders of the zeros.

*Proof.* Equation (1) gives the exact coefficients $a_{v,b}(r)=e^{-bt_r}\epsilon_r+\sum_i c_i q_i^r$. On every closed disk of radius $s<L$ the error series is dominated by $\sup_r|\epsilon_r|e^{-bh/2}\sum_r(s/L)^r$. Its sum is holomorphic. The finite geometric sums agree with the series near zero. For $p\ne0$ every term with $q_i p=1$ is $-p c_i/(z-p)$. The remaining terms are analytic near $p$, and zero itself is regular. This proves (2) and the principal part. $\square$

**Parity rule.** Two terms coincide in ratio precisely when their rates agree and $h(y_i-y_\ell)\in2\pi\mathbb Z$. In one group choose $y_0$ and write $y_i=y_0+2\pi n_i/h$. Then
$$
C(p)=-e^{h(d-b+\mathrm{i} y_0)/2}\sum_{i:\,q_i p=1}(-1)^{n_i}m_{\rho_i}. \tag{3}
$$
Hence cancellation means equality of the even and odd multiplicity sums. Both frequency signs must be retained. For a single conjugate pair, $hx\in\pi(2\mathbb Z+1)$ cancels the pair, while $hx\in2\pi\mathbb Z$ reinforces it.

**Radius formula.** With $\inf\varnothing=+\infty$,
$$
\min(R_{v,b},L)=\min\!\left(L,\inf_{|p|<L,\ C(p)\ne0}|p|\right). \tag{4}
$$
Indeed a holomorphic disk about zero gives Taylor convergence throughout that disk. A larger Taylor disk across a surviving pole contradicts uniqueness of continuation. A candidate at rate $d$ has modulus $e^{h(b-d)}$, so only $d>0$ is inside (2). At $d=b$ the pole is on the unit circle. Formula (1) alone gives no decision at $|z|=L$. In particular $R_{v,b}>1$ iff every alias group of rate $d\ge b$ cancels.

## 3. Strict and non-strict radius tests

Take the prescribed list $v_k=2^{j-4}(2k+3)-1$ for $0\le k\le j$. It contains $j+1$ distinct positive valuations of slope $j$. Write $S(j,b)$ for the assertion that on each progression there are arbitrarily long blocks with $\Delta_r\le e^{bt_r}$. Blocks may start at different places.

**Theorem 2 (fixed slope).** For $j\ge4$ and $b>0$, the following assertions are equivalent.

1. Every mode has $d_\rho<b$.
2. For every prescribed $v$, $R_{v,b}>1$.
3. For every prescribed $v$, $\sum_r |a_{v,b}(r)|<\infty$.
4. For every prescribed $v$, $a_{v,b}(r)\to0$.
5. $S(j,b)$ holds.

*Proof.* Under 1, finiteness gives a common $0\le c<b$ strictly above all rates, with $c=0$ allowed for an empty family. Then $e^{-ct_r}\Delta_r\to0$ by (1). Since
$$
a_{v,b}(r)e^{h(b-c)r}=e^{-h(b-c)/2}e^{-ct_r}\Delta_r,
$$
we have $R_{v,b}\ge e^{h(b-c)}>1$. This proves 2. Absolute convergence at one gives 3, which gives 4. Eventual $a_{v,b}(r)<1$ implies 5. For the last implication, `rise_gaps_of_mode` [1] gives a set of at most $j$ exceptional valuations if any $d_\rho\ge b$. On each remaining eligible progression the strict events $a_{v,b}(r)>1$ have bounded gaps. At least one prescribed valuation remains, contradicting 5. This includes equality $d_\rho=b$. $\square$

Even convergence at a single point of the unit circle, possibly different for each progression, implies 4 by the term test. For ordinary ordered series this uses no absolute convergence assumption. The joint quantifier is essential in this proof.

**Corollary 3 (cofinal slopes).** With $b_j=1/j$,
$$
\begin{aligned}
\mathrm{RH}
&\iff \text{for arbitrarily large }j,\quad \min_{0\le k\le j}R_{v_k,b_j}>1\\
&\iff \text{for arbitrarily large }j,\quad \min_{0\le k\le j}R_{v_k,b_j}\ge1.
\end{aligned}
$$

*Proof.* The strict version follows from Theorem 2 and `sparse_rises_iff_RH` [1]. For the weaker version, $R_{v,b}\ge1$ gives convergence at $e^{-hb}$. Multiplying the terms by $e^{-hb/2}$ gives $a_{v,2b}(r)\to0$. Thus all $d_\rho<2/j$ on those slopes. A fixed right-hand zero enters all sufficiently large cutoffs and has limiting rate $\sigma-1/2>0$, a contradiction. Reflection handles left-hand zeros. $\square$

**Verified range.** For $4\le j\le204$ the repository inequality $2j+3/4\le(1007/50)^2+4$ gives the strict test unconditionally. For $4\le j\le202$ one may take $c=0$ above, giving $R_{v,1/j}\ge e^{h/j}$. The budget first fails at $205$ and makes no prediction of an actual pole there.

## 4. How many progressions can hide the leaders?

**Theorem 4 (logarithmic test family).** Suppose $j\ge5$ and the maximal rate $d$ satisfies $d\ge b>0$. Let $M$ be the number of distinct positive-ordinate leaders. Among any $m$ distinct eligible valuations on which all the leading poles cancel,
$$
2^m\le 2M.
$$
Consequently any $\lceil\log_2 j\rceil$ distinct prescribed progressions suffice for the strict radius condition in Theorem 2. In particular one can always take the initial segment of this length. The conclusion also holds for $j=4$ by the verified range.

*Proof.* Let $X$ be the set of signed leading frequencies divided by $2\pi$. These are distinct. Indeed $\Phi_j$ is injective on $\Re s>0$ since equality at distinct arguments would give $s+t=-4j$. Each frequency carries positive multiplicity. By (3), for each bad valuation $v$ and every $\xi\in X$ there is a partner $\xi'\in X$ with
$$
\xi'-\xi=\frac{u}{h_v},\qquad u\in2\mathbb Z+1.
$$
Fix one such choice per pair $(v,\xi)$. Since $j\ge5$, $v$ is odd. In $\mathbb Q(\sqrt2)$ the rational coefficient of
$$
\frac1{h_v}=2^{-v-1}\frac{(v+2)^2-(v+2)\sqrt2}{(v+2)^2-2}
$$
has $2$-adic valuation $-v-1$. Multiplication by $u$ leaves this unchanged.

Starting at one frequency, visit the $m$ valuations in decreasing order. At each visit either stay or move to the chosen partner. If two binary paths first differ at $v$, the rational coefficient of their difference at that step has valuation $-v-1$. Every later change to this difference has rational coefficient of strictly larger valuation. The original difference cannot be canceled. Only differences of frequencies are taken in the quadratic field. No algebraicity of ordinates is assumed. The $2^m$ endpoints are distinct, proving the claim.

The repository bound `leading_test_budget` [2] gives $5M+2\le j$. Thus $2M<j$, while $2^{\lceil\log_2 j\rceil}\ge j$. On at least one tested progression a leading pole survives, so (4) gives $R_{v,b}=e^{h(b-d)}\le1$. Conversely, if all rates are below $b$, the radius bound of Theorem 2 holds for every eligible valuation. $\square$

**Consequence.** For the shortened list, convergence at one and the term test are still equivalent to the strict radius test. Indeed, if the terms tend to zero on a progression with a surviving leading group of rate $d\ge b$, multiply by $e^{-h(d-b)r}$. What remains is a finite sum $\sum_\alpha C_\alpha \alpha^r+o(1)$ with distinct unit phases. Multiplication by $\overline\alpha^r$ and Cesàro averaging extracts $C_\alpha$ by the finite geometric identity. All such coefficients would vanish, a contradiction.

## 5. Direct summation of the arithmetic readings

We now derive a second formula without using (1). This separates meromorphic continuation from the question of regularity on an entire disk.

**Theorem 5 (Poisson formula).** For $0<a<1$, $h,\beta>0$, let $t_r=h(r+a)$ and define
$$
F_{j,h,a,\beta}(z)=\sum_{r\ge0} e^{-\beta t_r}Y_j(t_r)z^r,\qquad
D(s)=\sum_p\frac{\log p}{p^s}\quad(\Re s>1).
$$
Write $B_j=\Phi_j(1)-A_j$. On a local logarithm branch put
$$
w=\beta-\frac{\log z}{h},\quad w_\ell=w+\frac{2\pi\mathrm{i}\ell}{h},
\qquad S_j(u)=2j\left(\sqrt{1+(A_j+u)/j}-1\right).
$$
Use the principal square root, so $\Phi_j(S_j(u))=A_j+u$. On $0<|z|<e^{h\beta}$ the germ continues meromorphically by
$$
\begin{aligned}
F_{j,h,a,\beta}(z)
&=\frac{\exp(ha(B_j-\beta))}{1-z\exp(h(B_j-\beta))}+T(z)\\
&\quad-\frac{z^{-a}}{h}\sum_{\ell\in\mathbb Z}
 e^{2\pi\mathrm{i}\ell a}\,S'_j(w_\ell)D(S_j(w_\ell)), \\
T(z)&=\sum_{r\ge0}z^r e^{-(A_j+\beta)t_r}
 \sum_{p>e^{2t_r}}\log p\,K_j(t_r,\log p).
\end{aligned}\tag{5}
$$
The positive sign of $T$ restores the finite cutoff. Under a change of log branch the sum reindexes and its phase cancels the change of $z^{-a}$.

*Proof.* First, for $u>2t$, $(u-t)^2/t\ge t+2(u-2t)$. Comparing to the integral of $(\log x)x^{-2j}$ over the tail of the integers shows that the inner tail is $O_j(\sqrt{t}\,e^{(2-j)t})$ for $t\ge1$. Thus $T$ is holomorphic throughout the claimed disk and beyond.

For $L=\log p>0$ extend $f_L(t)=e^{-(A_j+w)t}K_j(t,L)$ by zero for $t\le0$. It is Schwartz for $\Re w>0$ because of $e^{-jL^2/t}$ at zero and exponential decay at infinity. The transform needed for Poisson summation [3] is
$$
\int_0^\infty e^{-(A_j+u)t}K_j(t,L)\,dt
=S'_j(u)e^{-LS_j(u)},\qquad \Re u>0. \tag{6}
$$
Indeed, with $C=j+A_j+u$, the exponent is $-Ct+2jL-jL^2/t$. The integral of $t^{-1/2}e^{-Ct-jL^2/t}$ is $\sqrt{\pi/C}\,e^{-2L\sqrt{jC}}$ [4], first for positive real $C$ and then by holomorphy for $\Re C>0$. The factor $\sqrt{j/C}$ equals $S'_j(u)$.

**Elementary scalar proof of (6).** Set
$$
 I(A,B)=\int_0^\infty t^{-1/2}\exp(-At-B/t)\,dt.
$$
Start with $A>0$ and write $B=b^2$ with $b>0$. Define
$$
J_A(b)=\int_0^\infty e^{-Ax^2-(b/x)^2}\,dx.
$$
The substitution $t=x^2$ gives $I(A,B)=2J_A(b)$. For every $y>b/2$ the absolute value of the differentiated integrand is
$$
\frac2y (y/x)^2 e^{-(y/x)^2} e^{-Ax^2}
\le \frac4b e^{-Ax^2}.
$$
Thus differentiation under the integral is justified. In the derivative put $x=b/(\sqrt A\,s)$. This interchanges $Ax^2$ and $(b/x)^2$ and gives
$$
J'_A(b)=-2\sqrt A\,J_A(b),\qquad
\partial_B I(A,B)=-\sqrt{A/B}\,I(A,B).
$$
Consequently $e^{2\sqrt A b}J_A(b)$ is constant on $(0,\infty)$. Domination by $e^{-Ax^2}$ gives continuity at zero, where the half-Gaussian integral is $\sqrt{\pi/A}/2$. For complex $A$ near $A_0$ with $\Re A_0>0$, one may differentiate in $A$ under the integral with majorant $x^2e^{-(\Re A_0)x^2/2}$. The identity theorem on the connected right half-plane yields
$$
 I(A,B)=\frac{\sqrt\pi}{\sqrt A}\exp(-2\sqrt A\sqrt B).
$$
For the heat kernel take $A=C=j+A_j+u$ and $b=\sqrt j L$. Both $2\sqrt j\sqrt C$ and $S_j(u)+2j$ square to $4jC$ and have positive real part, so they agree. Differentiating their squared identity gives $S'_j(u)=\sqrt j/\sqrt C$. The constant $e^{2jL}$ in the completed exponent then gives (6). The substitution is the reciprocal map $t\mapsto B/(At)$ in the original variable.

**An alternative Fourier proof of (6).** The scalar identity also follows without a special-function integral. Put $\lambda=\sqrt{4jC}$ with $\Re\lambda>0$. The heat inversion at vertical line zero in `heat_vertical_integral`, with center zero and bandwidth $t/j$, gives
$$
e^{-(A_j+u)t}K_j(t,L)=
\frac{e^{2jL}}{2\pi}\int_{\mathbb R}e^{-\mathrm i vL}\,
       e^{-t(C+v^2/(4j))}\,dv.
$$
The integral of the absolute value of the double integrand, before the constant, is
$\int_{\mathbb R}(\Re C+v^2/(4j))^{-1}\,dv<\infty$.
Integrate in $t$ first. With $\widehat g(v)=\int_{\mathbb R}g(x)e^{-\mathrm i vx}\,dx$, integration on the two half-lines gives
$$
g(x)=e^{-\lambda |x|},\qquad
\widehat g(v)=\frac1{\lambda+\mathrm i v}+\frac1{\lambda-\mathrm i v}
=\frac{2\lambda}{\lambda^2+v^2}.
$$
Both functions are integrable. Fourier inversion at $-L$ now evaluates the resulting integral as $(2j/\lambda)\exp(-(\lambda-2j)L)$. This is (6), since $S_j=\lambda-2j$ and $S'_j=2j/\lambda$. In Mathlib's frequency convention use $v=2\pi\xi$. This argument is a paper proof. It separates the two elementary half-line integrations, absolute Fubini and Fourier inversion from the subsequent lattice and prime sums.

## 6. The domain of the transform and the obstruction

**Shifted summation and absolute convergence.** Use $g(x)=f_L(hx)$, zero for $x\le0$. The estimate $e^{-jL^2/t}\le t/(jL^2)$ gives $g(x)=O(\sqrt{x})$ at $0^+$. For $x\ge1$, the Gaussian weight is bounded and the remaining exponential gives $g(x)=O(x^{-2})$. Substitution in the Fourier integral with Mathlib's convention gives
$$
 \widehat g(\ell)=\frac1h S'_j(w_\ell)e^{-LS_j(w_\ell)}.
$$
For $s_\ell=S_j(w_\ell)$ and $\sigma_\ell=\Re s_\ell$, the branch estimate implies
$$
  (j\,2\pi/h)^2\ell^2\le16(\sigma_\ell-2)^4
$$
for sufficiently large $|\ell|$ on each compact subset of $\Re w>0$. Indeed, $2j|\Im w_\ell|\le(\sigma_\ell+2j)^2$ and eventually $2|\Im w_\ell|\ge (2\pi/h)|\ell|$ and $\sigma_\ell>2j+4$. In particular $\sigma_\ell\gg_{j,h}\sqrt{|\ell|}$ and $|S'_j(w_\ell)|\le2j/(\sigma_\ell+2j)\ll_{j,h}|\ell|^{-1/2}$. The global bound $|S'_j(w_\ell)|\le1$ suffices here. For fixed $L>0$, $e^{-L\sigma}(\sigma-2)^4\le24/L^4$ for $\sigma\ge2$. Thus the Fourier samples are summable throughout $\Re w>0$. The continuous-function form of Poisson summation applies. Since $0<a<1$, only nonnegative integer translates remain on the sample side.
$$
 \sum_{r\ge0} f_L(h(r+a))=
 \frac1h\sum_{\ell\in\mathbb Z}e^{2\pi i\ell a} S'_j(w_\ell)e^{-L S_j(w_\ell)}.
$$

To sum over primes take $\Re w>B_j$. Then every $\sigma_\ell>1$. The same fourth-power bound applies to $\sum_p(\log p)p^{-\sigma}$ since it is at most $2^{2-\sigma}D(2)$ for $\sigma\ge2$. This bounds the **sum of the norms** over both indices. On the sample side the norm at $w$ equals the nonnegative summand at $\Re w$. Apply the single-prime identity there, then sum using absolute convergence on the harmonic side. Both interchanges follow. For $z\ne0$ the identity
$$
 e^{-a\log z}e^{-(A_j+w)t_r}=z^r e^{-(A_j+\beta)t_r}
$$
now recovers the full prime term. Splitting the primes at $\log p\le2t_r$ yields the positive correction $T$. Thus (5) agrees with the actual Taylor series whenever $0<|z|<\exp(h(\beta-B_j))$. Its extension at zero has value $e^{-\beta ha}Y_j(ha)$. This last value is supplied by the constant coefficient, independently of any convention for $\log 0$.

Throughout $\Re w>0$ we have $\Re S_j(w_\ell)>1/2$. The Euler product gives the meromorphic extension
$$
D(s)=-\frac{\zeta'}{\zeta}(s)-\sum_p\sum_{m\ge2}\frac{\log p}{p^{ms}}
\qquad(\Re s>1/2). \tag{7}
$$
The double sum converges locally normally there. The fourth-power estimate gives locally normal convergence of the large harmonics in (5), since it supplies a summable multiple of $|\ell|^{-2}$. Only finitely many harmonics on each compact set can introduce poles. This finishes the continuation proof. $\square$

**The exact first difference.** In (5) let $h=h_v$ and set
$$
h'=2^{v+1}(1+\sqrt2/2),\quad a'=\tfrac12+2^{-v-1},\quad \beta'=bh/h'.
$$
Since $H_{n_r+1}=h'(r+a')$, the two readings give exactly
$$
G_{v,b}(z)=e^{bh(a'-1/2)}F_{4,h',a',\beta'}(z)-F_{j,h,1/2,b}(z). \tag{8}
$$
In both terms the continuation disk has radius $e^{bh}$. The slope-four term is holomorphic there by its established finite limit [2]. Alternatively the checked height bound excludes any slope-four zero with positive rate in (5).

**What cancels.** At $S_j(w_\ell)=1$, the residue of $D$ is $+1$. The derivative factor in (5) gives residue $+1$ in the variable $w$ before the exterior factors. Here $w=B_j-2\pi\mathrm{i}\ell/h$, so $z^{-a}e^{2\pi\mathrm{i}\ell a}=e^{ha(B_j-\beta)}$. The explicit main term has the opposite residue after the subtraction in (5). At $S_j(w_\ell)=\rho$ the residue of $D$ is $-m_\rho$. Since $dw/dz=-1/(hz)$, the contribution to the residue of $F$ at $p$ is $-p m_\rho e^{ha(\Phi_j(\rho)-A_j-\beta)}$. In (8) the slope-$j$ term changes sign, giving exactly (3). Any such pole in the disk requires $d_\rho>0$, hence $\gamma^2<2j+3/4<(2j)^2$. This also explains the finite cutoff without a zero expansion.

## 7. A signed estimate involving primes alone

Here is a real-variable way to state what is missing. Let $\theta(x)=\sum_{p\le x}\log p$, put $U(u)=\theta(e^u)-e^u$ on the entire real line, and define
$$
I_j(t)=\int_{-\infty}^{2t}U(u)\,\partial_u K_j(t,u)\,du.
$$
The exact identity at the finite cutoff is
$$
e^{t\Phi_j(1)}-P_j(t)=
 I_j(t)-K_j(t,2t)U(2t)+\int_{2t}^\infty e^uK_j(t,u)\,du. \tag{9}
$$
Indeed the Gaussian integral over the line against $e^u$ is $e^{t\Phi_j(1)}$. Integrate $K_j$ against $dU$ up to and including $2t$, taking the right-continuous value of $U(2t)$. The lower endpoint vanishes. The last two terms in (9) are $O_j(\sqrt t\,e^{(2-j)t})$ for $t\ge1$ by $\theta(x)\le x\log x$ for $x\ge1$ and the tail estimate in Theorem 5.

**Exact arithmetic target.** At $b>0$ the slope-four successor is bounded [2]. Hence $a_{v,b}(r)\to0$ is equivalent to
$$
I_j(t_r)=o\!\left(e^{(A_j+b)t_r}\right). \tag{10}
$$
It suffices, and is necessary for RH, to obtain (10) at $b=1/j$ for arbitrarily large $j$ on the first $\lceil\log_2 j\rceil$ progressions. Reflection around $t$ gives the explicit pairing
$$
I_j(t)=\frac{2j}{t}\int_0^t uK_j(t,t+u)\,[U(t-u)-U(t+u)]\,du
 +\frac{2j}{t}\int_t^\infty uK_j(t,t+u)U(t-u)\,du.
$$
The last integral keeps the unmatched lower tail. A bound for unsigned errors discards the main cancellation available here.

**A scale check.** Suppose $|U(u)|\ll(1+u)^C e^{\alpha u}$ for $u\ge0$, $1/2\le\alpha\le1$, $C\ge0$. Completing the square gives $|I_j(t)|\ll_{j,\alpha,C}(1+t)^{C+1}e^{t\Phi_j(\alpha)}$ for $t\ge1$. Indeed the tilted Gaussian is centered at $t(1+\alpha/(2j))$, its variance is $t/(2j)$, and the part $u<0$ has $U(u)=-e^u$. Thus $\Phi_j(\alpha)<A_j+1/j$ suffices. Equivalently,
$$
(\alpha-\tfrac12)\!\left(1+\frac{\alpha+1/2}{4j}\right)<\frac1j.
$$
This absolute estimate would require exponents tending to $1/2$. At the trivial exponent one, even a subexponential saving on the main exponential scale leaves a positive rate gap $\Phi_j(1)-A_j-1/j=1/2-13/(16j)$. Neither (5) nor (9) bounds the signed integral at the required scale. **The cofinal estimate and RH remain open.**

### A full-line identity for the truncated reading

Freeze the prime counting function after the last allowed prime. More precisely, set
$$
\Theta_t(u)=\sum_{\substack{p\le e^{2t}\\\log p<u}}\log p,\qquad
\mathcal I_j(t)=\int_{\mathbb R}(\Theta_t(u)-e^u)\,\partial_u K_j(t,u)\,du.
$$
Then $\mathcal I_j(t)=e^{t\Phi_j(1)}-P_j(t)$ exactly. For the finite sum, integrate each indicator on $(\log p,\infty)$. Its derivative-kernel integral is $-K_j(t,\log p)$. For the exponential term, integration by parts gives $-\int e^u K_j(t,u)\,du=-e^{t\Phi_j(1)}$. The relevant integrability follows by translating the Gaussian to $t+t/(2j)$ and integrating a Gaussian and a linear factor times a Gaussian. Splitting at $2t$ recovers (9), with the inclusive mass at the endpoint even though $\Theta_t$ uses strict inequalities at jump points. No error estimate is needed to use the full-line integral.

In particular the exact alternative to (10) is
$$
\frac{\mathcal I_j(t_r)}{\exp((A_j+b)t_r)}\longrightarrow 0.
$$
The equivalence to the rise term test uses only the fact that the slope-four successor contributes $o(1)$ after normalization. The integral identity itself uses no estimate for zeros.

## 8. A single real interval for an arithmetic series

Continuation along the positive axis of each signed $G_{v,b}$ can miss a complex pole. There is a way to use only a real interval. Let $V$ be a nonempty finite set of eligible valuations. Form the scalar series
$$
Q_{j,b}(w)=\sum_{r\ge0} B_r w^r,\qquad
B_r=\sum_{v\in V} e^{-2bH_{n_{v,r}}}
          \big(Y_{n_{v,r}+1}-Y_{n_{v,r}}\big)^2,\qquad
n_{v,r}=2^v(2r+1).
$$
Every $B_r$ is a finite arithmetic expression. The series has positive radius directly from the trivial bound on the prime sum, since both centers grow linearly with $r$ for each $v$.

**Theorem 6 (real interval test).** For any such $V$, all $R_{v,b}>1$ iff the germ $Q_{j,b}$ continues holomorphically along the entire interval $[0,1]$, including its endpoint. All $R_{v,b}\ge1$ iff it continues along $[0,1)$. These equivalences use no zero expansion.

*Proof.* By the maximum and sum bounds for finitely many nonnegative numbers and the root test,
$$
\operatorname{rad}(Q_{j,b})=\min_{v\in V}R_{v,b}^2.
$$
For completeness, a finite positive radius $s$ of a nonnegative series forces a singularity at the positive point $s$. Otherwise continue through $s$ on a disk of radius $\delta>0$ matching the original sum to its left. Choose $0<u<\min(s,\delta/3)$ and expand at $x=s-u$. The Taylor series converges at $x+2u$. Termwise differentiation inside the original disk and nonnegative summation give
$$
\sum_{k\ge0}\frac{Q^{(k)}(x)}{k!}(2u)^k
=\sum_{r\ge0} B_r\sum_{k=0}^r\binom rk x^{r-k}(2u)^k
=\sum_{r\ge0}B_r(s+u)^r<\infty,
$$
contradicting the radius. This is the positive-coefficient theorem of Pringsheim [6]. $\square$

**Link with (5).** For $|w|<s^2$ and $s<\min_v R_{v,b}$, termwise integration gives
$$
Q_{j,b}(w)=\frac{1}{2\pi\mathrm{i}}\sum_{v\in V}
\oint_{|z|=s}G_{v,b}(z)\,G_{v,b}(w/z)\,\frac{dz}{z}.
$$
The two Taylor series converge absolutely and uniformly on the circle. The integral retains exactly the matching powers. Moving this contour farther requires control of the poles of both factors.

**Nature of the obstruction.** With (1) we can say more. If some $R_{v,b}\le1$, let $M\ge1$ be the largest modulus of a surviving ratio, over all progressions. For each $v$ let $C_{v,q}$ denote the grouped amplitude at ratio $q$. Finiteness and (1) give
$$
a_{v,b}(r)=\sum_{|q|=M}C_{v,q}q^r+O(\eta^r),\qquad 0<\eta<M.
$$
Choose $\eta$ above all smaller moduli and all $e^{-bh_v}$. Squaring in absolute value leaves an error $O((M\eta)^r)$. Among leading products $q\overline{q'}$ only $q=q'$ gives $M^2$. Thus near $w=M^{-2}$,
$$
Q_{j,b}(w)=\frac{\sum_v\sum_{|q|=M}|C_{v,q}|^2}{1-M^2w}
           +\text{a holomorphic function}.
$$
This positive numerator cannot cancel. For the logarithmic family, proving regularity along $[0,1)$ at cofinally many slopes suffices for RH by the same rescaling as in Corollary 3. No such regularity estimate is supplied by termwise continuation of (5).

## 9. One progression if many slopes are available

**Theorem 7 (density alternative).** Choose one prescribed valuation $v(j)$ at each slope, in any manner. Under RH, $R_{v(j),1/j}>1$ at every slope. If RH fails, then
$$
\#\{4\le j\le J:R_{v(j),1/j}\ge1\}=O_\rho(\sqrt J\log(2J))
$$
for a fixed right-hand zero $\rho$. In particular, a positive upper density of successes, even for the non-strict test, suffices for RH. This does not replace the logarithmic family when only arbitrary cofinality is available.

*Proof.* Fix $\rho=\sigma+\mathrm{i}\gamma$ with $\sigma>1/2$ and $\gamma>0$. For all large $j$ it is included and $d_j(\rho)>1/j$. Its pole must cancel on every successful slope. By (3) the positive frequency needs an opposite-parity partner at exactly the same rate.

If the partner comes from another positive-ordinate zero $\rho'$ with either choice of sign, then $d_j(\rho)=d_j(\rho')$. These are affine functions of $1/j$. They cannot be identical, since matching both coefficients would give the same real part and the same positive ordinate. Thus each such $\rho'$ accounts for at most one $j$. Positivity of the rate gives $(\Im\rho')^2<2J+3/4$. The classical zero count [5] bounds the number of such partners by $O(\sqrt J\log(2J))$.

The only remaining possibility is the other sign of $\rho$ itself. This requires
$$
\frac{\gamma}{\pi}+\frac{\gamma\sigma}{2\pi j}=\frac{u_j}{h_{v(j)}},
\qquad u_j\ \text{odd}.
$$
If there are two different solutions, solving those two linear equations puts both constant coefficients on the left in $\mathbb Q(\sqrt2)$. The rational part on the left is then $A+B/j$ for fixed rationals $A,B$. When nonzero its $2$-adic valuation is at least $-C-\log_2 j$ by clearing fixed denominators. The rational part on the right is nonzero and has valuation $-v(j)-1\le-3\cdot2^{j-4}$ for $j\ge5$. This is impossible for large $j$. With at most one solution there is nothing to prove. The finite exceptional set can be made uniform in the choices of $v(j)$ by considering all possible prescribed solutions at once. $\square$

**Interpretation.** This argument follows a single fixed zero, even when it is not a leader. The exact principal part in (2) prevents faster modes from removing its pole. A zero counted with multiplicity contributes its full mass to one parity class and cannot cancel itself with the same sign.

**A sparse arithmetic test.** Fix any function $k:\mathbb N\to\mathbb N$. Let $H_k(J)$ count $4\le j\le J$ for which the actual frozen signed integral satisfies
$$
  \mathcal I_j(t_r)=o\!\left(\exp\big((1/2+17/(16j))\,t_r\big)\right)
  \quad (r\to\infty),\qquad v=2^{j-4}(2k(j)+3)-1 .
$$
Take the little-oh limit at each fixed $j$. The equivalent count criterion is
$$
\mathrm{RH}\quad\Longleftrightarrow\quad
\limsup_{J\to\infty}\big(H_k(J)-2\sqrt J\log(2\sqrt J)\big)=+\infty.
$$
Indeed, decay implies the term test by the slope-four limit. Convergence to zero gives Taylor radius at least one. Under failure of RH the exceptional-slope bound above, proved in `successfulSlopes_log_bound`, gives a fixed upper bound on the displayed difference. Under RH every slope passes and $H_k(J)=J-3$ for $J\ge4$. To deduce RH it suffices to verify decay on a subset with this count excess. Such a subset can have density zero. The signed estimate itself remains open.

## 10. Formal statements and sources

**Lean scope.** The files below are in `RiemannResearch/Analysis/`. The radius is Mathlib's extended nonnegative radius of `FormalMultilinearSeries.ofScalars ℂ`. The public definitions involve actual finite readings. No zero-free region, independence, simplicity, or statistical conjecture is a hypothesis of the equivalences.

- [GeometricPoles.lean](Analysis/GeometricPoles.lean) proves `principal_part` and `cancellation`. They split a finite sum at an arbitrary point, with a holomorphic remainder. The nonzero case has meromorphic order $-1$.
- [RunRiseGenerating.lean](Analysis/RunRiseGenerating.lean) gives `riseCoeff_eq`, `riseRatio_norm`, `rise_remainder_radius`, `rise_generating_hasSum`, `rise_generating_germ`, `rise_meromorphic` and `rise_pole_test`. The test uses the exact complex sum `aliasAmplitude`.
- [RunRiseRadius.lean](Analysis/RunRiseRadius.lean) gives `rise_radius_of_rates`, `wide_rises_iff_sparse`, `wide_rises_iff_term_test`, `wide_rises_through_204`, `wide_rises_iff_RH` and `unit_disk_iff_RH`. These use the original $j+1$ tests. The proof of the equivalences is independent of the code for the meromorphic formula.

- [RunRiseBoundary.lean](Analysis/RunRiseBoundary.lean) proves `log_circle_iff_rates`, `log_circle_iff_RH` with ordinary ordered partial sums and `rise_radius_through_202` with the full lower bound $e^{h b}$.
- [RisePoleRadius.lean](Analysis/RisePoleRadius.lean) gives `alias_balance` and `rise_radius_pole_iff`. It tests (4) at every real $0<r<L$, including when no pole survives. The parity classes are represented by equal and opposite square roots of the common ratio.
- [HalfStepAlias.lean](Analysis/HalfStepAlias.lean) and [RiseVisibility.lean](Analysis/RiseVisibility.lean) isolate every nondecaying group by finite differences. The conclusion `odd_partner` applies even to a nonleading mode. [StrideParity.lean](Analysis/StrideParity.lean) proves `odd_stride_step` and `stride_branching` over integer grids.
- [RunRiseLogarithmic.lean](Analysis/RunRiseLogarithmic.lean) gives `alias_capacity`, `family_term_iff_rates`, `log_radii_iff_sparse` and `log_radii_iff_RH`. The logarithmic reduction uses $j\ge5$. The through-204 result covers the starting slope.
- [PositiveTaylor.lean](Analysis/PositiveTaylor.lean) proves `pringsheim` and `regular_iff`. [FiniteSquareTaylor.lean](Analysis/FiniteSquareTaylor.lean) proves `square_radius`, `closed_interval_iff` and `open_interval_iff`. [RunRiseEnergy.lean](Analysis/RunRiseEnergy.lean) specializes these to the actual readings. The logarithmic versions are `log_energy_closed_iff_RH` and `log_energy_open_iff_RH`.
- [RunSelfAlias.lean](Analysis/RunSelfAlias.lean) proves `eventually_no_self` uniformly over all progression indices. [RunRiseDensity.lean](Analysis/RunRiseDensity.lean) proves `successfulSlopes_bound`, `successfulSlopes_log_bound`, `successfulSlopes_density_zero` and `one_progression_iff_RH`. Under failure of RH, even the union of successes over all indices has size at most $C+N(2\sqrt J)$.
- [RunThetaIntegral.lean](Analysis/RunThetaIntegral.lean) proves `signedThetaIntegral_eq` and `signedTheta_boundary`. [RunRiseArithmetic.lean](Analysis/RunRiseArithmetic.lean) proves `two_sample_coeff`, `two_sample_hasSum`, `prime_tail_radius`, `theta_iff_term` and `log_theta_iff_RH`. The arithmetic criterion uses the full-line integral above. The two-sample identity (8) holds coefficientwise and wherever both sampled series sum.
- [PrimeLogResolvent.lean](Analysis/PrimeLogResolvent.lean) proves `higherPowerLog_summable`, `higherPowerLog_analytic`, `primeLogResolvent_eq` and `primeLogResolvent_meromorphic`. Equation (7) uses the single Dirichlet series of $\Lambda(n)$ restricted to nonprimes. Its absolute convergence for $\sigma>1/2$ follows by comparison on $p^{k+2}$ with $(\log p)p^{-2\sigma}2^{-k\sigma}$.
- [PrimeHeatBranch.lean](Analysis/PrimeHeatBranch.lean) proves `inverseHeat_eq`, `inverseHeat_half`, `inverseHeat_one`, `inverseHeat_growth`, `heatHarmonic_meromorphic` and `heatHarmonic_analytic`. The branch is $\sqrt{(2j+1/2)^2+4ju}-2j$. The real-part estimate $2j|\Im u|\le(\Re S_j(u)+2j)^2$ suffices for the tail.
- [PrimeHeatHarmonics.lean](Analysis/PrimeHeatHarmonics.lean) proves `inverseHeat_deriv_le`, `shiftedHeat_meromorphic`, `liftedPrimeSum_eq` and `sampledPrimeSum_meromorphic`. On any horizontal strip $|\Im w|<M$ in the right half-plane the high harmonics have a summable $K/\ell^2$ majorant. Changing a logarithm by $2\pi\mathrm i k$ reindexes the sum, including its exterior phase.
- [RunPrimeTransform.lean](Analysis/RunPrimeTransform.lean) proves `primeTransform_meromorphic` for the whole right side of (5) on the prescribed half-step lattice. The theorem `primeTransform_iff_full` reduces equality with the finite readings, inside the convergence disks for the main term and tail, to the untruncated prime sampling identity.

- [ReciprocalGaussian.lean](Analysis/ReciprocalGaussian.lean) proves `ReciprocalGaussian.scalar_transform` for every real $B\ge0$ and complex $A$ with $\Re A>0$, together with `scalar_integrable`. For real $A,B>0$, `scalar_deriv_B` proves $I_B=-\sqrt{A/B}\,I$ by composing the dominated derivative with $b=\sqrt B$; `derivative_integral` and `scalar_deriv_under_integral` retain the exact $-t^{-3/2}\exp(-At-B/t)$ derivative integral. The Gaussian endpoint is `scalar_transform_zero`, holomorphy in $A$ is `scalar_analytic_A`, and continuity in $B$ through zero is `scalar_continuous_B`. The proof uses reciprocal substitution, the Gaussian integral and holomorphic uniqueness; no Bessel-function identity is used. [PrimeHeatLaplace.lean](Analysis/PrimeHeatLaplace.lean) proves (6) as `laplace_heat_eq`.
- [PrimeHeatPoisson.lean](Analysis/PrimeHeatPoisson.lean) proves `fourier_heatPulse`, `fourier_heat_summable` and `heat_poisson` for $j,h,L>0$, $0<a<1$ and $\Re w>0$. [PrimeSampling.lean](Analysis/PrimeSampling.lean) proves `primeWave_summable`, `primePoint_summable` and `full_poisson` under $\Re w>B_j$. The high-harmonic argument in [PrimeHeatHarmonics.lean](Analysis/PrimeHeatHarmonics.lean) now controls the absolute prime mass.
- [RunPrimeGerm.lean](Analysis/RunPrimeGerm.lean) proves `primeTransform_hasSum` for the prescribed lattice and `shiftedPrimeTransform_hasSum` on arbitrary shifted lattices. The continuation statements are `shiftedPrimeTransform_meromorphic` and `primeRiseTransform_meromorphic`. Theorems `shiftedPrimeTransform_series`, `primeTransform_series` and `primeRiseTransform_series` give actual Taylor expansions at zero for (5) and (8) after inserting their constant coefficients.
- [RunThetaDensity.lean](Analysis/RunThetaDensity.lean) proves `thetaSlopes_log_bound` and `sparse_theta_iff_RH` for any prescribed choice of one progression per slope.

**Remaining paper arguments.** The separate Fourier-inversion derivation of (6), the residue calculation directly from (5), and the quantitative tail and reflection estimates in Section 7 remain paper arguments. The Lean tail radius uses the existing arithmetic majorant. **Open arithmetic estimate.** Prove the displayed full-line decay at $b=1/j$ either on the logarithmic families for arbitrarily large slopes or with the single-progression count excess in Section 9. The transform identities and the two equivalences give no such estimate.

**Verification follow-up (14 December 2026).** The [verification receipt](PRIME_TRANSFORM_VERIFICATION_20261214.md) records a successful Bazel check of the existing prime-transform development at the exact mathematical revision, together with an enforced axiom audit of 21 declarations. This is a verification of the already published analytic results; the cofinal signed arithmetic estimate remains open.

**Sources**

1. C. Noack, *RiemannResearch*, [first-difference commit 24fee42c](https://github.com/Cnoack3/RiemannResearch/commit/24fee42c9f7bc7e16e5f8e11cebf726480723ec7), [RunIncrementSpectrum](Analysis/RunIncrementSpectrum.lean) and [RunProgressions](Analysis/RunProgressions.lean). These supply (1), the prescribed list and the bounded-gap implication.
2. Same repository, [RunTrough](Analysis/RunTrough.lean), [RunVerifiedHeight](Analysis/RunVerifiedHeight.lean), [RunIncrementBudget](Analysis/RunIncrementBudget.lean) and [RunPrimeReading](Analysis/RunPrimeReading.lean). These supply the leader budget, height comparison and arithmetic conventions.
3. NIST Digital Library of Mathematical Functions, [Section 1.8(iv)](https://dlmf.nist.gov/1.8.iv), Poisson summation applied after translation and scaling.
4. NIST DLMF, [10.32.10](https://dlmf.nist.gov/10.32.E10) and [10.39.2](https://dlmf.nist.gov/10.39.E2), the integral for $K_\nu$ and its half-integer evaluation, used in (6).
5. E. Hasanalizade, Q. Shen and P.-J. Wong, [Counting zeros of the Riemann zeta function](https://doi.org/10.1016/j.jnt.2021.06.032), *J. Number Theory* **235** (2022), 219–241. Only $N(T)=O(T\log(2T))$ is used.
6. P. Flajolet and R. Sedgewick, [Analytic Combinatorics](https://algo.inria.fr/flajolet/Publications/book061023.pdf#page=237), Theorem IV.6 in the linked edition, for the positive-coefficient theorem.
