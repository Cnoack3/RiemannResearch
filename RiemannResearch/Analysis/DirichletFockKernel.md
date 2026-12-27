# Dirichlet Fock kernels, deleted primes and the two translated tests

The Gram identity and boundary analysis are unconditional. They hold at arbitrary samples. GRH enters when representing the sampled zeros by critical-line frequencies in the applications. The explicit estimates below are paper proofs. The [declaration index](../THEOREM_CATALOG_DIRICHLET_FOCK_20261227.md) separates the Lean results.

## 1. The logarithmic feature and the coherent vector

Use the inner product conjugate-linear in the first variable. A character at level $m$ is zero off the units, including when induced from a proper divisor. For $s=\sigma+i\gamma$, $\sigma>1/2$, let

$$
a_{\chi,s}(p,k)=\frac{\chi(p)^k p^{-ks}}{\sqrt{k}},\qquad
\Phi_\chi(s)=\bigoplus_{j\ge0} a_{\chi,s}^{\otimes j}/\sqrt{j!}.
$$

The tensor of degree zero is the scalar 1. The squared feature norm is bounded by $\sum_p-\log(1-p^{-2\sigma})=\log\zeta(2\sigma)$. For levels $m,n$ put $Q=[m,n]$, $z=\bar s+w$, and let $\theta$ be the inverse of the lift of $\chi$ times the lift of $\psi$ to $Q$. Then $\theta(k)=\overline{\chi(k)}\psi(k)$ for every integer $k$, including nonunits. Absolute convergence gives

$$
\langle\Phi_\chi(s),\Phi_\psi(w)\rangle
=\exp\!\sum_{p,k\ge1}\frac{\theta(p)^k}{k p^{kz}}
=\prod_p(1-\theta(p)p^{-z})^{-1}
=L_Q(z,\theta).
$$

Here and below $p$ ranges over primes. No global choice of logarithm of an L-function is needed. The integer vector $f_{\chi,s}(k)=\chi(k)k^{-s}$ for $k\ge1$ has the identical Gram. Equating norms of finite linear combinations therefore gives a well-defined isometry of the closed spans. This allows the operators below to be computed on integer coordinates.

The quotient is principal exactly when the two lifts agree, equivalently when the primitive characters inducing them agree by uniqueness of the primitive source. If $\theta^*$ has conductor $d$, the exact factorization is

$$
L_Q(z,\theta)=L_d(z,\theta^*)\prod_{p\mid Q,\ p\nmid d}(1-\theta^*(p)p^{-z}).
$$

One must keep these factors even if the ordinates come from primitive L-functions.

## 2. Explicit uniform estimate, with the original norms

Put $t=2\varepsilon>0$, $\sigma=1+t$, $u=\gamma_j-\gamma_i$, $z=\sigma+iu$, and take both samples on the line of real part $\sigma/2$. Define

$$
W_m(t)=\prod_{p\mid m}(1-p^{-1-t}),\quad
A_m=W_m(0)=\varphi(m)/m,\quad
H_m(t)=\sum_{p\mid m}\frac{\log p}{p^{1+t}-1}.
$$

Write $D_m=\zeta(\sigma)W_m(t)$, the exact squared norm, and $G_{ij}=L_Q(z,\theta)/\sqrt{D_mD_n}$. Integral comparison gives $1\le t\zeta(1+t)\le1+t$. Since $(\log W_m)'=H_m$ decreases,

$$
1\le tD_m/A_m\le(1+t)e^{tH_m(0)}.
$$

For $S_m=\{p:p\mid m\}$ write $S=S_m\triangle S_n$. Then

$$
R(t)=\frac{W_Q(t)}{\sqrt{W_m(t)W_n(t)}}=\prod_{p\in S}\sqrt{1-p^{-1-t}},\qquad |G_{ij}|\le R(t).
$$

The last inequality follows by taking absolute values in the integer series. Let $\kappa=1_{\theta=1}$, $C_t(u)=t/(t+iu)$,

$$
M=\left\lceil Q|z|/\sigma\right\rceil,\qquad B=2+\log M+H_Q(0).
$$

**Uniform bound for every pair.**

$$
\boxed{\quad |G_{ij}-\kappa R(0)C_t(u)|\le (e+1)tR(t)B.\quad} \tag{1}
$$

For a nonprincipal quotient the sharper right side $tR(t)(1+eB)$ also works. One can always replace a bound by its minimum with the trivial bound $R(t)+\kappa R(0)|C_t(u)|$.

**Proof.** On $x\ge M$, let $E(x)=\sum_{M<k\le x}\theta(k)-\kappa A_Q(x-M)$. Whole periods cancel. For the remainder, a nonprincipal character contributes at most $\varphi(Q)$ in absolute value, and in the principal case both the count and its prediction lie in $[0,\varphi(Q)]$. Partial summation gives the exact identity

$$
L_Q(z,\theta)=\sum_{k\le M}\theta(k)k^{-z}
 +\kappa A_Q\frac{M^{1-z}}{z-1}
 + z\int_M^\infty E(x)x^{-z-1}\,dx.
$$

The last term has modulus at most $\varphi(Q)|z|M^{-\sigma}/\sigma\le A_Q$. For $\delta=1/B$ the finite sum is at most

$$
M^\delta\zeta(\sigma+\delta)W_Q(t+\delta)
\le W_Q(t)B\exp(\delta(1+\log M+H_Q(0)))\le eBW_Q(t).
$$

Here $1+1/\delta\le e^\delta/\delta$. Normalization bounds these two errors by $tR(t)(1+eB)$. The pole term is
$\kappa R(0)C_t(u) M^{1-z} b$, where
$b=\sqrt{A_m A_n/(W_m(t)W_n(t))}/(t\zeta(\sigma))\in(0,1]$.
Now $1-b\le t(1+H_Q(0))$ and $|M^{1-z}-1|\le |z-1|\log M$ by integration. The additional cost is at most $\kappa tR(0)(B-1)$. Adding the bounds proves (1).

A second bound uses the **conductor of the quotient**. When $\theta\ne1$, let $M_d=\lceil d|z|/\sigma\rceil$. The same tail estimate at level $d$ costs at most 1. Bounding the initial part by the harmonic sum and restoring the omitted Euler factors gives

$$
|G_{ij}|\le
\frac{t(2+\log M_d)}{\sqrt{W_m(t)W_n(t)}}
\prod_{p\mid Q,\ p\nmid d}(1+p^{-1-t}). \tag{2}
$$

The analogous direct numerator estimate at $Q$ is $2+\log M$. For general growth take the better bound. In particular $H_Q(0)\le\log Q$, $M\le Q(2+|u|)$, so $t\log(2Q(2+|u|))\to0$ suffices in (1), even without a uniform positive lower bound on $\varphi(Q)/Q$.

## 3. Which blocks survive

For fixed levels, sample a cluster at $\gamma_i=a+t x_i+o(t)$. Its limiting entries are

$$
B_{ij}=\mathbf 1_{\chi_i^*=\chi_j^*}
\frac{\displaystyle\prod_{p\in S_i\triangle S_j}\sqrt{1-1/p}}
     {1+i(x_j-x_i)}. \tag{3}
$$

Different fixed centers decouple. More generally, use (1) with the actual differences whenever they vary. If a bounded rescaled difference has no limit, the approximation still holds and a subsequence may be needed. When both vectors are **first** lifted to the same modulus and renormalized, all their supports are equal, and the numerator product in (3) is 1. For the original principal characters of levels 1 and 2 it is $1/\sqrt2$. A change of level can therefore change the Gram even for the same zero.

A sharper same-source comparison avoids the full $\log Q$ cost. Put $Y=\zeta(z)/\zeta(\sigma)$, $Y_Q=L_Q(z,1)/D_Q$. The ratio $Y/Y_Q$ is the characteristic function at $-u$ of $\log k$ with mass proportional to $k^{-\sigma}$ on integers supported on primes dividing $Q$. Its mean is $H_Q(t)$ by the independent geometric exponents. Thus $|Y-Y_Q|\le\min(2,|u|H_Q(t))$. Comparing the zeta sum and integral on each unit interval costs at most $\int_1^\infty |z|x^{-\sigma-1}dx=|z|/\sigma$. Consequently

$$
|G_{ij}-R(0)C_t(u)|\le R(t)
\left[\min(2,|u|H_Q(t))+t(1+|z|/\sigma)+\tfrac12t\sum_{p\in S}\frac{\log p}{p-1}\right]. \tag{4}
$$

For bounded $u/t$, $tH_Q(0)\to0$ suffices here.

**Unrestricted growth.** Absolute convergence of the logarithmic expansion gives the exact modulus

$$
-\log |G_{ij}|=-\log R(t)+
\sum_{p\nmid Q}\sum_{k\ge1}\frac{1-\Re[(\theta(p)p^{-iu})^k]}{kp^{k(1+t)}}. \tag{5}
$$

The part $k\ge2$ is nonnegative and bounded by $2\sum_{n\ge2}1/(n(n-1))=2$. Thus decay to zero is equivalent to divergence to $+\infty$ of the deleted-prime term plus the $k=1$ sum. This is a precise criterion even when the levels and characters vary arbitrarily.

For a failure example let $Y=\lceil\exp(2/t^2)\rceil$ and use a common level divisible by every prime through $Y$. Only $k=1$ survives through $Y$ in the integer series and the remaining absolute tail is at most $Y^{-t}/t=o(1)$. All entries then approach 1, even with distinct primitive sources or $u=t$. Even **primitive** levels alone can fail. Choose two distinct primes $r,s$ congruent to $1$ modulo $8\prod_{p\le Y}p$. Such primes exist by Dirichlet's theorem. By quadratic reciprocity and the supplementary law at 2, the two primitive Legendre characters are 1 through $Y$. At equal ordinates both squared norms and the cross numerator differ from the same partial sum by $o(1)$. These examples concern samples, with no assertion of zeros at prescribed heights.

### A finer same-source growth law

There is an exact microscopic threshold after dividing out $R(t)$. Along any sequence $t\downarrow0$, set

$$
\nu_t=t\sum_{p,k\ge1}\frac{\log p}{p^{k(1+t)}}\delta_{tk\log p},\qquad
\nu_{Q,t}=\nu_t\text{ restricted to terms with }p\mid Q .
$$

The Laplace transform of $\nu_t$ at $s\ge0$ is $-t\zeta'(1+(1+s)t)/\zeta(1+(1+s)t)\to 1/(1+s)$ by the simple pole at 1. This includes convergence of masses. Equivalently push forward by $y\mapsto e^{-y}$ onto $[0,1]$ and use polynomial approximation, since the limiting moments are those of the uniform law with no mass at zero. Thus $\nu_t\Rightarrow e^{-y}dy$, and every subsequence of $\nu_{Q,t}$ has a further weak limit $f(y)e^{-y}dy$, $0\le f\le1$, by domination. For $u/t\to x$, logarithmic Euler expansion on that subsequence gives

$$
\frac{G_{ij}}{R(t)}
\longrightarrow
\frac{1}{1+ix}
\exp\left(\int_0^\infty\frac{1-e^{-ixy}}{y}f(y)e^{-y}dy\right)
\qquad(\kappa=1).
$$

Indeed the exponent before passage to the limit is the same integral against $\nu_{Q,t}$ with $x$ replaced by $u/t$. The integrand extends continuously at zero and changes by at most $|u/t-x|$. For fixed $x\ne0$ the real part of the exponent is strictly positive for every nonzero limiting submeasure. The ordinary Cauchy limit for $G_{ij}/R(t)$ is therefore equivalent to $tH_Q(t)\to0$, its deleted mass tending to zero. At $u=0$ this ratio is always 1.

## 4. Finite matrices and repeated labels

For a finite set of $N$ labels let $B$ be the right hand model of (1), with actual $u$ for each pair. Use symmetric off-diagonal error bounds $e_{ij}$ from (1), (2) or (4), and $e_{ii}=0$. Put $\eta=\max_i\sum_j e_{ij}$. The model is positive semidefinite with diagonal 1. Within one source it is the Gram of

$$
c_{x_i}\otimes r_{S_i},\qquad
c_x(y)=e^{-ixy}\text{ in }L^2(e^{-y}dy,\ y\ge0),\quad x_i=\gamma_i/t,
$$

where $r_S$ is the tensor over the finite union of prime supports. At prime $p$ its factor is $e_0$ when absent and $\sqrt{1-1/p}\,e_0+p^{-1/2}e_1$ when present. Take different source spaces orthogonal. This also constructs (3). If replacing actual scaled differences by limiting differences, add their absolute discrepancies to the error on retained pairs by the 1-Lipschitz bound for $1/(1+ix)$. On discarded pairs include the discarded model modulus.

The symmetric row bound and min-max principle give, with eigenvalues in the same order,

$$
\|G-B\|_{\rm op}\le\eta,\quad
|\lambda_k(G)-\lambda_k(B)|\le\eta,\quad
\prod_k(\lambda_k(B)-\eta)_+\le\det G\le
\min\{1,\prod_k(\lambda_k(B)+\eta)\}.
$$

If $b=\lambda_{\min}(B)>\eta$, the relative determinant lies between $(1-\eta/b)^N$ and $(1+\eta/b)^N$ by conjugation by $B^{-1/2}$. This exhibits the extra dimension dependence for determinant control. At a single support and source the Cauchy determinant identity gives exactly

$$
\det C(x)=\prod_{i<j}\frac{(x_j-x_i)^2}{1+(x_j-x_i)^2}.
$$

Indeed apply the double alternant formula to $a_i=1/2-ix_i$, $b_j=1/2+ix_j$ and pair conjugate factors. For different sources multiply their block determinants.

**Repeated heights.** Within a source, group equal scaled heights $x_a$ with multiplicities $m_a$. Let $R_a$ be the tensor Gram of their supports. The smallest eigenvalue of the block is at least $\lambda_{\min}(C_{\rm distinct})\min_a\lambda_{\min}(R_a)$ and the largest is at most the corresponding product of maxima. Indeed group the quadratic form by height, using vector coefficients $\sum_{i\in a}v_i r_{S_i}$. For $m_a$ in decreasing order,

$$
\det B_{\rm source}\ \ge\
\prod_a\det R_a
\prod_{a<b}\left(\frac{(x_b-x_a)^2}{1+(x_b-x_a)^2}\right)^{\min(m_a,m_b)} .
$$

In block Gram–Schmidt, projecting off the entire earlier height span tensored with the mask space removes at least as much as projecting off the actual earlier vectors. The residual Gram for group $a$ in that larger projection is $R_a$ times the squared distance of $c_{x_a}$ to the preceding heights. The latter is the ratio of successive Cauchy determinants. Multiplying proves the claim, with singular groups trivial. For distinct supports in a group, the tensor-coordinate minor indexed by these same supports is triangular in order of cardinality with diagonal $\prod_{p\in S_i}p^{-1/2}$. Cauchy–Binet yields $\det R_a\ge\prod_{i\in a}1/\operatorname{rad}(q_i)$.

**Exact rank at positive $t$.** Repetition of the triple (primitive source, prime support, actual ordinate) gives identical vectors. These are the only dependencies after duplicates are removed. In a vanishing linear combination of the integer vectors, remove the common power $k^{-\sigma/2}$ and absorb the norms into coefficients. On each progression $k\equiv a\bmod M_0$, $M_0=\operatorname{lcm}_i q_i$, average against $M_0 k^{-1+i\gamma}/\log Y$ through $Y$. This isolates each frequency since for fixed nonzero $\beta$, $\sum_{k\le Y,\ k\equiv a} k^{-1+i\beta}=O_{M_0,\beta}(1)$ by integral comparison with integrable derivative. For each height one gets $\sum_i b_i\chi_i(a)=0$ for every $a$. Set $a=v\prod_{p\in T}p$ with $v$ ranging through the units modulo $M_0$. Character orthogonality isolates each source. Taking $T$ disjoint from that source's conductor gives $\sum_{i:S_i\cap T=\varnothing} b_i=0$ inside it. Inversion on subsets of the optional primes gives zero total coefficient at each support. Thus the rank is the number of distinct triples. A limiting collision need not be an exact collision.

## 5. Growing dimension can defeat entrywise decay

Take every character modulo $h$ at the same ordinate, $N=\varphi(h)$. For $1\le r\le h$ a unit put

$$
d_r=\sum_{k\ge0}(r+hk)^{-1-t},\qquad D_h=\sum_r d_r.
$$

The unitary character table diagonalizes $G$ with eigenvalues $\lambda_r=N d_r/D_h$ and determinant $\prod_r\lambda_r$. Inserting a unit phase depending on $r$ multiplies the corresponding eigenvalue by that phase. For $h\to\infty$ and $t\downarrow0$ one has the sharp threshold

$$
\|G-I\|_{\rm op}\to0\quad\Longleftrightarrow\quad th\to0.
$$

Indeed $d_r=r^{-1-t}+h^{-1-t}(1/t+O(1))$, with error inside parentheses at most 1 by bounding the $k\ge1$ sum between $\zeta(1+t)-1$ and $\zeta(1+t)$. If $th\to0$, the common term dominates uniformly. Conversely $(d_1-d_{h-1})/d_1$ must tend to zero, while the numerator is at least $1-(h-1)^{-1-t}$ by monotonicity. This forces $h^{-1-t}/t\to\infty$.

If $th\to c\in[0,\infty)$, then uniformly in $r$,

$$
\lambda_r=1+c/r+o(1),\qquad
\log\det G=\sum_{r\in U_h}\big[\log(1+c/r)-c/r\big]+o(1).
$$

For the second assertion divide $d_r$ by $h^{-1-t}/t$ to obtain $1+x_r$, $x_r=t h^{1+t}r^{-1-t}+O(t)\ge0$ (compare $d_h$). The mean $\bar x=O((1+\log h)/N+t)$ obeys $N\bar x^2=o(1)$ since $\varphi(h)\ge\sqrt{h/2}$ by the prime power formula. Subtract $N\log(1+\bar x)$ from the sum of the logs. The linear terms cancel, and $|x_r|\ll1/r$ allows dominated convergence of the remainders, extending by zero outside the moving units. For levels eventually divisible by each fixed prime, only $r=1$ survives at bounded $r$, so $\det G\to(1+c)e^{-c}$. Meanwhile every off-diagonal entry tends to zero by (1).

The same Fourier transform on a full character table at each of finitely many heights $a+t x_j$ gives a block for each $r$. Its $(i,j)$ entry is $N/D_h$ times $\sum_{k\ge0}(r+hk)^{-1-t-it(x_j-x_i)}$. For $th\to c$ each such block equals $C(x)+(c/r)\mathbf1\mathbf1^*+o_{\rm op}(1)$ uniformly in $r$. For $k\ge1$ factor out $h^{-1-t-it(x_j-x_i)}$ and compare the remaining sum to the integral from 1 to infinity. The derivative has bounded integral uniformly over $r/h\in[0,1]$ and the fixed differences, giving $1/(t+it(x_j-x_i))+O(1)$. The phases from $h$ and $r$ tend uniformly to 1. The exceptional rank-one term comes from $k=0$.

## 6. What the translations measure in TP-02

There are two separate operators here. On integer coordinates the map $k\mapsto k+2$ is a shift, whereas in the auxiliary finite Fourier representation the gap produces an additive multiplier. Neither is the identity defining the Fock Gram.

For real columns obtained from complex readings, put $Z_i(n)=\Re V_i(n)$, $V_i(n)=b_i(n) f_{\chi_i,s_i}(n+h_i)$, $h_i\in\{0,2\}$, with conjugation of the feature if required by the chosen sign. Imaginary parts are covered by replacing $b_i$ by $-ib_i$. On $I_X=(X,2X]\cap\mathbb N$,

$$
(Z^\top Z)_{ij}=\tfrac12\Re\sum_{n\in I_X}
 \big(\overline{V_i(n)}V_j(n)+V_i(n)V_j(n)\big). \tag{6}
$$

This identity includes the two frequency orientations, the unequal arguments, the observation weights and the finite window. Even the first summand with $h_i=0,h_j=2$ contains $\overline{\chi_i(n)}\chi_j(n+2)$, generally no character of $n$. A character in a residue expansion can instead be a coefficient indexed by $a$, independent of the power $n^{i\gamma}$. One must use the actual readout in (6).

For the main TP-02 arithmetic target let $P(n)=\log n\,1_{n\ {\rm prime}}$ for $n\ge2$, and $P_h(n)=P(n+h)$. If a real reading $Y_h$ approximates $\Lambda(n+h)$, put $F_h=Y_h-c_h$, $E_h=Y_h-\Lambda(n+h)$, $B_h=\Lambda(n+h)-P_h$, $L_h=E_h+B_h$. The center $c_h$ may vary by class. With unnormalized inner products on $I_X$, exact expansion gives

$$
\begin{aligned}
\langle P_0,P_2\rangle
={}&\langle F_0,F_2\rangle+\langle c_0,F_2\rangle+
\langle F_0,c_2\rangle+\langle c_0,c_2\rangle\\
&-\langle L_0,Y_2\rangle-\langle Y_0,L_2\rangle+\langle L_0,L_2\rangle.
\end{aligned} \tag{7}
$$

This retains both marginal terms, the proper prime powers and all errors, including the endpoint $2X+2$. A common orthogonal projection of the readings kills the two mixed center terms only for its own inner product. A single twin contributes at least $\log^2 X$ here, or $\log^2 X/X$ after averaging. A positive lower bound on that scale along unbounded blocks suffices. In the alternative symmetric retained-pair calculation of Mixed papers 3872 and 4237, expanding the difference of the model and residual quadratic forms gives $2AB_C-AA_C$. Neither the model pairing including its endpoint corrections nor the full within-fiber term is a Fock norm. Both arithmetic terms are zero for an empty set of starts.

### An exact bridge for the auxiliary Gauss rows

Use the notation of [the character trace](../THEOREM_CATALOG_PARETO_CHARACTER_TRACE.md) and [the translated phase](../THEOREM_CATALOG_PARETO_JOINT_PHASE.md). Here $h=2Q$ is a common level, $e(x)=e^{2\pi ix}$, $U_h$ is the unit group with uniform probability, and $(Ub)(a)=e(a/Q)b(a)$. For $d_r$ from Section 5 the isometry

$$
(Jb)(k)=1_{(k,h)=1}\frac{k^{-(1+t)/2}b(k\bmod h)}
                         {\sqrt{\varphi(h)d_{k\bmod h}}}
$$

is defined as zero at nonunits. Summing separately over each unit class proves the isometry. It intertwines $U$ with multiplication by $e(k/Q)$. Starting from a normalized integer feature at common level $h$, multiply by $k^{i\gamma}\sqrt{D_h/(\varphi(h)d_r)}$ on units to obtain $J\chi$. This removes the ordinate phase separately for each label and reweights residues. Thus

$$
\langle J\psi,J\chi\rangle=\mathbf1_{\psi=\chi},\qquad
\langle J\psi,UJ\chi\rangle
=\frac1{\varphi(h)}\sum_{a\in U_h}e(a/Q)\chi(a)\overline{\psi(a)} .
$$

The second matrix is unitary on the full character table. Its diagonal is $\mu(Q)/\varphi(Q)$, zero when $Q$ has a square factor. This is a concrete instance of perfect orthogonality coexisting with large off-diagonal operator norm.

There is also a comparison **without dephasing**. Write $v_i=f_{\chi_i,s_i}/\sqrt{D_h}$ at common level $h$, $\tau=\varphi(h)^{-1}\sum_{a\in U_h} e(a/Q)\overline{\chi_i(a)}\chi_j(a)$. With $M_h=\lceil h|z|/\sigma\rceil$ and $B_h=2+\log M_h+H_h(0)$ one has

$
\left|\langle v_i,U v_j\rangle-\tau C_t(u)\right|
\le (e+2)t B_h. \tag{6a}
$

Indeed the periodic coefficient $e(k/Q)\overline{\chi_i(k)}\chi_j(k)$ is supported on units and has mean $A_h\tau$. Its incomplete-period discrepancy has magnitude at most $2\varphi(h)$ by subtracting the mean. In the proof of (1), the finite sum is unchanged in absolute majorant, the integral costs at most $2t$, and the pole comparison costs at most $t(B_h-1)$ because $|\tau|\le1$. This proves (6a). Thus the leading block of the inserted operator has Gauss entries even when the uninserted leading block is diagonal. To sum (6a) against coefficient vectors $b,c$, the absolute error can be as large in the entrywise estimate as $(e+2)t\max_{ij}B_{h,ij}\|b\|_1\|c\|_1$. Obtaining a signed gain from many zeros requires further control. A microscopic Cauchy weight in (6a) also differs from the unit-modulus difference twist of the real translated row.

Write the real even row, with both signs and multiplicities retained, as

$$
D_s(a)=\sum_{\chi\ {\rm even}}
 \frac{\tau_h(\bar\chi)}{\varphi(h)}\,\chi(a)
 \sum_\gamma m_\chi(\gamma)\widehat g(\gamma)e^{i(\log X+s)\gamma}.
$$

Use the nonprincipal rows of the auxiliary wheel, on which the principal Gauss factor vanishes. For finite conjugation-stable windows reality follows by pairing $(\chi,\gamma)$ with $(\bar\chi,-\gamma)$ and using a real test. The identities extend to convergent rows. The pre-trimming statistic at one modulus with test 1 is exactly $2\langle JD_{-s},UJD_s\rangle$. In the complex-linear product it carries the difference twist $e^{is(\gamma-\gamma')}$ and character product $\chi\psi$. Converting to the Hermitian convention also conjugates the first character and reverses its ordinate. Averaging uses the original $\beta_Q/\rho'$ weights. For a general triple-constant test one inserts that test as an additional multiplier.

A quotient character at level $h$ contributes zero unless it descends to $Q$, by summing on fibers. If it descends with primitive source $\xi$ of conductor $f\mid Q$, its coefficient is exactly
$\mu(Q/f)\xi(Q/f)\tau_f(\xi)/\varphi(Q)$.
Indeed insert $\sum_{d\mid(a,Q)}\mu(d)$ and write $a=db$. Terms with $(d,f)>1$ vanish, and summing over lifts modulo $Q/d$ cancels unless $Q/d=f$. This explains why restriction to conductor exactly $Q$ is an additional step.

For clarity, let $\omega=e(1/3)$ and $u_s(a)=\frac13\sum_{j=0}^2 D_s(a+jh/3)\omega^{-j}$. When $9\mid Q$ the Gauss rows have zero sum on each such triple by the local support condition at 3 proved below. Thus their values are $u_s\omega^j+\overline{u_s}\omega^{-j}$. Multiplication by $e(a/Q)\omega^{2j}$ and averaging the product over $j$ gives exactly $e(a/Q)\overline{u_s(a)u_{-s}(a)}$. This recovers the orientation and normalization of the triple formula in the translated-phase note.

### Spectrum on the actual untrimmed Gauss support

Suppose $36\mid Q$, as eventually on the auxiliary wheel. Let $\mathcal H$ be spanned by the characters with $\tau_h(\bar\chi)\ne0$. Let $B=P_{\mathcal H}U|_{\mathcal H}$ and $C=(B+B^*)/2$. Define

$$
d=\varphi(h)\prod_{p^2\mid h}(1-1/p),\qquad
r=d\prod_{\substack{p^2\mid h\\ p\ {\rm odd}}}\frac{p-2}{p-1}.
$$

Then $\dim\mathcal H=d$, $B$ is a rank-$r$ partial isometry with $B^2=0$, and on the **even** part of $\mathcal H$,

$$
\operatorname{spec}(C_+)=
\{(+1/2)^{[r/2]},(-1/2)^{[r/2]},0^{[d/2-r]}\},\qquad
\det(I+v C_+)=(1-v^2/4)^{r/2}. \tag{8}
$$

**Proof.** By CRT and the preceding Gauss formula with additive frequency 1, a prime appearing just once allows every local character. At $p^a\Vert h$, $a\ge2$, the allowed characters are exactly those nontrivial on the order-$p$ kernel of reduction by one power. Here the elementary nonvanishing of primitive Gauss sums follows since all unit frequencies give rotations of the same sum, nonunit frequencies vanish by primitivity, and finite Fourier Parseval gives magnitude $\sqrt{p^a}$. Thus the allowed functions have zero mean on each $p$-point fiber. These descriptions give $d$.

The local multiplier has additive frequency 2 times a unit. At odd $p^a$, $a\ge2$, the fiber Fourier basis consists of the nonzero modes. Multiplication shifts the mode by a fixed nonzero residue up to a phase, and compression kills just the mode shifted to zero. This gives rank $p-2$ out of $p-1$ per fiber. At 3 its square is zero. At 2 the multiplier is constant on each two-point fiber and retains its norm. The squarefree factors also give unitary maps. Tensoring proves the rank and square-zero assertions. The initial and final spaces are orthogonal, so $C$ pairs their orthonormal bases with entries $1/2$ and kills their common orthogonal complement. Reflection $a\mapsto-a$ interchanges $B$ and $B^*$ and preserves $C$. At the 2-part, $8\mid h$ ensures that reflection exchanges distinct base fibers while $C$ preserves each base fiber. Paired base fibers therefore split every eigenvalue equally between parities. This proves (8).

For real even rows the sine part vanishes by reflection. Define $E_\pm=2C_+^2\pm C_+$, the two spectral projections. Exactly

$$
2\langle D_{-s},UD_s\rangle=
\langle E_+D_{-s},E_+D_s\rangle-
\langle E_-D_{-s},E_-D_s\rangle . \tag{9}
$$

At zero translation this is a difference of energies of equal-dimensional projections. The fraction of visible dimensions is $2r/d$, yet the norm is $1/2$. The projections permit both signs. The actual coefficients from the zeros decide the balance. These multiplicities live on the character space. For an amplitude map $A_s$ from the repeated zero labels, the pulled-back bilinear operator is $A_{-s}^* C_+ A_s$. It need not have the spectrum in (8). Formula (8) is for the full Gauss support before quotient trimming. It does not assume that the actual rows exhaust this space, nor that selective deletion of matrix entries preserves this spectrum.

## 7. TP-06 and the best synthesized joint surplus

Write $a(n)=1_{\mathbb P}(n)$, $b(n)=1_{\mathbb P}(n+2)$ on $I_X$, $y=a+b$, $N_X=a^\top b$. For a real observation matrix $Z$ with any finite choice of columns, put $K=Z^\top Z$, $g=Z^\top y$. By [the joint identity](TwinJointGram.lean),

$$
\begin{aligned}
\mathcal D(Zc)&=2c^\top g-c^\top Kc-\|a\|^2-\|b\|^2
=2N_X-\|Zc-y\|^2,\\
\max_c\mathcal D(Zc)&=g^\top K^\dagger g-\|a\|^2-\|b\|^2
=2N_X-\|(I-P_{\operatorname{ran}Z})y\|^2 .
\end{aligned} \tag{10}
$$

Indeed $g\perp\ker K$ and completing the square costs exactly $(c-K^\dagger g)^\top K(c-K^\dagger g)$. Repeated columns cause no difficulty. A positive surplus is equivalent to the **physical** squared projection error being strictly smaller than $2N_X$. Even a perfect isometry for $K$ supplies no target coefficients $g$. For example in $\mathbb R^2$ let $a=e_1,b=e_2$, and use both coordinate columns. Then $K=I$, reconstruction is exact and the maximum is zero. With $a=b=e_1$ the identical $K$ gives maximum 2. This is a logical test of what Gram information alone can imply.

### A specific synthesis, with the mask stated explicitly

Use [LocalizedTwins.all_jumps](LocalizedTwins.lean) and [the calibrated reading](CalibratedTwins.lean). Fix a smooth profile supported on $[-1,1]$ with value 1 at zero. For all sufficiently large $X$, the actual finite zeta band, counted with multiplicity, gives

$$
r_X(m)=-\frac1{\log m}\Re\sum_{T<\gamma\le2T}
 m^\rho H_{X,m}(\rho-3iT/2),\qquad
|r_X(m)-\Lambda(m)/\log m|\le1/(8X)
$$

for $X<m\le2X+2$ with the repository height and kernel. Under RH, at modulus 1 and $\rho=1/2+i\gamma$, the factor $m^\rho$ is exactly
$m^{1+\varepsilon}\overline{f_{1,1/2+\varepsilon+i\gamma}(m)}$
for the **unnormalized** integer feature. Thus these are real observations of a conjugated, weighted, restricted and translated modulus-one subfamily. The weights depend on the zero as well as the site. The recovery estimate itself is unconditional.

Let $b_*(m)$ exclude proper prime powers and 1. The same error estimate holds if one excludes all perfect powers of exponent at least 2, since the additional excluded composites have zero target. The two filtered readings need not coincide. The Lean filter uses $1<m$ and the implication that if $m$ is a prime power then it is prime. Put

$$
A_X(m)=b_*(m)r_X(m),\qquad z_X(n)=A_X(n)+A_X(n+2).
$$

The extra deterministic diagonal filter is part of this column family. It retains every prime. On excluded sites the target is zero and on retained sites $\Lambda(m)/\log m=1_{\mathbb P}(m)$. Therefore each individual error is at most $1/(8X)$ and the joint squared error on the $X$ sites is at most $1/(16X)$. In particular

$$
\boxed{2N_X-1/(16X)\le\mathcal D(z_X)\le2N_X.} \tag{11}
$$

Likewise $\left|\sum_{I_X}A_X(n)A_X(n+2)-N_X\right|\le 1/4+1/(64X)$ by expanding both errors. Thus **eventually** this last sum exceeds $1/2$ exactly when $\mathcal D(z_X)>0$, exactly when $I_X$ contains a twin start. This provides a concrete synthesis with a uniform error, including the translated endpoint. It makes no claim that this extra filter or the modulus-one family belongs to a prescribed primitive-only TP-02 packet.

The missing result is an independent cofinal signed lower bound for the actual data. Formula (9) identifies the imbalance in the auxiliary character representation. Equations (6), (7) and (10) identify the physical quantities required by the two tasks. No equality between these distinct statistics is assumed.

## Sources and scope

* [ZetaFockKernel](ZetaFockKernel.lean), [ZetaFockScaling](ZetaFockScaling.lean) and [DivisibilityCharacterGram](../CategoryTheory/DivisibilityCharacterGram.lean) give the existing zeta and integer-coordinate precedents. The latter uses the opposite placement of conjugation.
* [Mathlib Euler product](https://github.com/leanprover-community/mathlib4/blob/v4.33.0-rc2/Mathlib/NumberTheory/EulerProduct/DirichletLSeries.lean) and [Dirichlet continuation](https://github.com/leanprover-community/mathlib4/blob/v4.33.0-rc2/Mathlib/NumberTheory/LSeries/DirichletContinuation.lean) supply the exponential identity and the residue used in Lean.
* [Ternary trace](../THEOREM_CATALOG_PARETO_TERNARY_TRACE.md) and [ParetoJointPhase](ParetoJointPhase.lean) give the pre-trimming ternary cancellation and translated frequency conventions. The spectral calculation here concerns the explicitly defined finite compression.
* [TwinJointGram at 31147ae8](https://github.com/Cnoack3/RiemannResearch/commit/31147ae806b072315cb412a2e3964d8a4314f570) supplies the surplus convention. The fixed-shift and twin-infinitude goals remain open.
