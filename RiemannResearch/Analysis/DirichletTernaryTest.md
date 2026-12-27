# The signed Gauss energy at gap two

The original fixed-test inequality is open. This note distinguishes four quantities. Section 4 gives a smooth zero-only test with exact integer gap on a polynomial level. For dyadic blocks its minus energy counts isolated primes with weight 1/4. The argument stops at strict positivity on arbitrarily large blocks.

| Statistic | Result | Scope |
|---|---|---|
| Untrimmed auxiliary average, fixed smooth test | Exact spectral decomposition and the lower floor from the earlier trace formula | Strict improvement over the arithmetic baseline open |
| Polarization of two consecutive site readings at distance two | Nonnegative and equal to the number of twin starts on the block | Lean theorem under Dirichlet GRH, including the vertical contour term and power filter |
| Raw even zero statistic on a different family of levels | Strictly positive with an explicit contribution from trivial zeros | Paper proof under Dirichlet GRH, with a sharp distinction between sign and arithmetic excess |
| Smooth test annihilating the trivial-zero term, level $(12X)^2$ | The two energies are $(K_X\pm 2N_X)/4$ | Finite Gauss and counting step in Lean. Smooth explicit formula and evaluation of the separate projections on paper |

## 1. The original inequality

Use the [character trace](../THEOREM_CATALOG_PARETO_CHARACTER_TRACE.md), [joint phase](../THEOREM_CATALOG_PARETO_JOINT_PHASE.md) and [Fock kernel](DirichletFockKernel.md) conventions. Let $L=\log X$, $H=2\lfloor L/32\rfloor$, $W=\prod_{p\le H}p$ and $h=2Q$ with $W^2\mid Q$ in the auxiliary family of the character trace. Use the probability weights $\beta_Q/\rho'$ relative to its uniform average. For a real Schwartz function $g$ with smooth compactly supported Fourier transform and $\widehat g(t)=\int g(v)e^{itv}\,dv$, let

$$
Z_\chi=\sum_\gamma m_\chi(\gamma)e^{iL\gamma}\widehat g(\gamma),
\qquad
D(a)=\frac{1}{\varphi(h)}\sum_{\chi\ {\rm even}}\tau_h(\bar\chi)\chi(a)Z_\chi.
$$

The ordinates are from the primitive inducer. Include both signs and all multiplicities. The principal Gauss factor vanishes. Evenness and zero conjugation make $D$ real. Write $U$ for multiplication by $e(2a/h)$ where $e(v)=\exp(2\pi i v)$, and $B$ for its compression to all characters with nonzero Gauss coefficients. Put $T=B+B^*$. The ternary part gives $B^2=0$ and the fiber action gives $BB^*B=B$. Consequently $T^3=T$ and $E_\pm=(T^2\pm T)/2$ are mutually orthogonal projections. For an even row in that support,

$$
\Delta_Q=\|E_+D\|^2-\|E_-D\|^2
=\langle D,TD\rangle=2\operatorname{Re}\langle D,UD\rangle .
$$

The [operator calculation](GaussSignedProjection.lean) proves the algebra given the indicated operator identities. The identification of the full arithmetic support by CRT is the paper argument in Section 6 of the Fock note. In particular, one cannot assign the multiplicities of this ambient operator to the array of zero labels.

On a unit triple $a,a+h/3,a+2h/3$ put $\omega=e(1/3)$, $\xi=e(a/h)$ and $u=(D_0+\omega D_1+\bar\omega D_2)/3$. The zero-sum condition gives $D_j=u\omega^{-j}+\bar u\omega^j$. The local contribution is

$$
q_\xi(u)=2\operatorname{Re}(\xi^2u^2)
=2(\operatorname{Re}\xi u)^2-2(\operatorname{Im}\xi u)^2.
$$

The two squares correspond to the entire ternary plane. Their difference computes $\Delta_Q$ after averaging. When other local restrictions are present the individual squares need not be the two projected energies in the smaller space. They include equal contributions from directions invisible to the signed form.

This proves the exact lower floor $q_\xi(u)\ge-2|\xi u|^2$ and the full remainder $4(\operatorname{Re}\xi u)^2$. The old trace formula (13) at test 1 and translation 0 gives the much sharper arithmetic floor, on paper under RH and GRH,

$$
\Delta_X(g):=\mathbb E'_Q(\beta_Q/\rho')\Delta_Q
=-2C_2\|g\|_2^2+\nu_X(g^2)+R_X,\qquad
|R_X|\ll_{g,N}(1+\log H)^{-N},
$$

where $\nu_X=\sum_{p,p+2\ {\rm prime}}\frac{\log p\log(p+2)}{\sqrt{p(p+2)}}\delta_{\log(p/X)}$. Hence $\liminf_X\Delta_X(g)\ge-2C_2\|g\|_2^2$. The strict limsup inequality in the question's original normalization would follow from independent arithmetic control of the remaining signed energy. It would be sufficient for TP-06. Even an excess of $(1+\log H)^{-A}$ for fixed $A>0$ cofinally would suffice by taking $N>A$. If only finitely many pairs existed, their Schwartz tails would contribute $O_{g,N}(L^{-N})$ for every $N$. A single pair in the window contributes on the much smaller scale $L^2/X$ where the stated error cannot detect it.

## 2. A corrected Dirichlet reading that resolves one hit

Use the full Dirichlet GRH of [Growth.lean](../NumberTheory/GRHProgressions/Growth.lean), including the level-one character. Write $F_\chi=L(s,\chi)$ except that the principal pole is removed by multiplication by $s-1$. Let $\delta_\chi$ be 1 for a principal character, 0 otherwise. Define

$$
K_v(s)=\frac{(v+1)^{s+1}-v^{s+1}}{s(s+1)},\quad
G_\chi(s)=-F_\chi'(s)/F_\chi(s)+\delta_\chi/(s-1).
$$

Choose good ordinates $\ell_j\to-\infty$, $u_j\to+\infty$ avoiding zeros using the uniform logarithmic derivative estimates, once per character for every positive integer cutoff $v\ge2$. Take all zeros of $F_\chi$ in the rectangle $[9/20,2]+i[\ell_j,u_j]$. Define

$$
R_{\chi,j}(v)=\frac1{2\pi}\int_{\ell_j}^{u_j}G_\chi(9/20+it)K_v(9/20+it)\,dt
+\delta_\chi K_v(1)-\sum_{\rho\text{ in rectangle}}m_\rho K_v(\rho).
$$

The horizontal integrals tend to zero by the existing contour estimates for fixed $v$. On the right edge Mellin inversion uses a unit-width cutoff, 1 through $v$ and 0 from $v+1$ onward. This gives the simultaneous identity

$$
\lim_{j\to\infty}[R_{\chi,j}(n)-R_{\chi,j}(n-1)]=\chi(n)\Lambda(n)\qquad(n\ge3).
$$

The result preserves multiplicity. It does not remove the left vertical integral or assert a uniform finite truncation error. The proof adapts the rectangle identity of [GRHProgressions](../NumberTheory/GRHProgressions/Progression.lean), retaining the signed terms before the original norm bound. See [DirichletContourReadout](DirichletContourReadout.lean).

Screen integers of the form $a^k$, $k\ge2$, then divide the remaining limiting values by $\log n$. No prime test is needed in this definition. Denote the resulting vector at site $n$ by $F_n(\chi)$. The proved value is $\chi(n)1_{\mathbb P}(n)$. The following procedure acts on those character vectors.

### A single triple suffices

Let $a,a+r,a+2r$ be units modulo $h$, $r\ne0$, $3r=0$. Put $\xi=e(a/h)$ and $\omega=e(r/h)$. For a coefficient vector $v$ let $A(v)$ be the $(1,\omega,\bar\omega)/3$ projection of its even Gauss row on this triple. At unit sites, character inversion sends $\chi\mapsto x\chi(n)$ to $x\cos(2\pi an/h)$ after even projection. If $3\mid n+1$, then $rn=-r$ and $r(n+2)=r$ in the residue ring. Thus for real weights $x,y$ and both sites units,

$$
A(x\chi(n))=\tfrac x2 e(an/h),\quad
A(y\chi(n+2))=\tfrac y2 e(-a(n+2)/h).
$$

Polarize the local signed form using two separately synthesized columns,

$$
P_\xi(u,v)=\frac{q_\xi(u+v)-q_\xi(u-v)}2
          =4\operatorname{Re}(\xi^2uv).
$$

The phases cancel exactly, so $P_\xi(A(x\chi(n)),A(y\chi(n+2)))=xy$. The factor $1/2$ in this definition is important. For the screened readings, a composite endpoint gives a zero input. A prime endpoint is a unit when $h\le X<n$. All twin starts greater than 3 satisfy $3\mid n+1$. Consequently

$$
\boxed{\mathcal P_X=\sum_{\substack{X<n\le2X\\3\mid n+1}}
P_\xi(A(F_n),A(F_{n+2}))=N_X\ \ge0.}
$$

This holds for any such triple with $3\le X$ and $h\le X$. In particular $h=72$, $(a,a+r,a+2r)=(1,25,49)$ works for every $X\ge72$. The last site may be $2X+2$. The coefficient transformation is [TernaryPairReadout](TernaryPairReadout.lean), the block argument is [TernaryTwinCriterion](TernaryTwinCriterion.lean), and the assembly is [DirichletTernaryTest](DirichletTernaryTest.lean).

At level 72 the limit has a finite-rectangle detection threshold. Form the same filtered vectors from the finite differences before taking the limit, including the finite left integrals. For every fixed $X\ge72$, the resulting score tends to $N_X$ by continuity of the finite transform, hence eventually exceeds $1/2$ exactly when there is a twin start on the block. This does not specify an effective truncation height uniform in $X$.

For the full original auxiliary family one can average this identity over triples and moduli with the usual positive weights. The value is unchanged. This test isolates one pair's contribution by applying two site-dependent filters and retaining the vertical correction. It does not give the sign of the original fixed-test average by itself. The assertion that $\mathcal P_X>0$ cofinally is still exactly the missing existence assertion.

## 3. A positive raw zero energy which still needs an arithmetic excess

Here is a different, unsplit test. This section is a paper proof. It keeps all the actual Dirichlet zeros, changes the levels, and uses a compactly supported physical test. It explains why even a strict sign can be misleading.

Fix a nonnegative smooth $g$ compactly supported in $(0,\log 3)$ and bounded below by a positive constant on $[\log(5/4),\log(5/2)]$. Take

$$
R=\prod_{p\le\sqrt{3X}}p,\quad h=R^2,\qquad
w_X(x)=x^{-1/2}g(\log(x/X)),\qquad
M_X(s)=\int_0^\infty w_X(x)x^{s-1}\,dx.
$$

Then $R>6X+4$ eventually by the prime number theorem. The only units modulo $h$ in the support of $w_X$ are primes. Every character with nonvanishing primitive-frequency Gauss sum is primitive at every local factor. Indeed a character induced from a lower exponent at $p^2$ is constant on the $p$-lift fibers whereas the primitive additive character sums to zero there. In particular no principal coefficient survives. Use the same $Z_\chi$ as in Section 1, now with the full convergent sum over the ordinates of each even primitive character.

For these characters, the explicit formula gives

$$
Z_\chi=-\sum_n \chi(n)\Lambda(n)w_X(n)-A_X,\qquad
A_X=\sum_{j\ge0}M_X(-2j)
=\int_0^\infty\frac{w_X(x)}{x(1-x^{-2})}\,dx .
$$

To see the sign, integrate $(-L'/L)(s,\chi)M_X(s)$ on the right of 1. The nontrivial zeros have residues $-m_\rho M_X(\rho)$ and the simple trivial zeros at $0,-2,-4,\ldots$ have residues $-M_X(-2j)$. There is no pole at 1. On the critical line $M_X(1/2+i\gamma)=e^{iL\gamma}\widehat g(\gamma)$. For each fixed $X,h$ shift to real part $-2J-1$ first. The good horizontal heights in the usual contour shift can be taken at distances $\gg1/\log(h(2+|t|))$ from the ordinates by the unit-interval zero count. The partial fraction bound on vertical strips then costs logarithmic powers, absorbed by arbitrarily rapid vertical decay of $M_X$. On the new left line the functional equation, the gamma logarithmic derivative away from its poles and the absolutely convergent reflected series bound $|L'/L|$ by $O(\log(h(2+J+|t|)))$. Two integrations by parts in the log coordinate bound $|M_X|$ on that line by $O_g(X^{-2J-3/2}(1+J)^2/(1+t^2))$. Send $J\to\infty$. This derivation also explains why a contribution at the trivial zeros survives. For related conventions see [Fiorilli–Miller, §3](https://web.williams.edu/Mathematics/sjmiller/public_html/math/papers/DirichletZeros_DFandSJM_240arxiv.pdf) and the [project contour discussion](../THEOREM_CATALOG_PARETO_PRIMITIVE_GAP.md). The asymmetric positive-log support here is used before even character projection.

By character inversion the actual zero row is therefore

$$
D(a)=-A_X\cos(2\pi a/h)-\sum_{p\ {\rm prime}} b_p\cos(2\pi ap/h),
\qquad b_p=\log p\, w_X(p).
$$

For an integer $k$ the unit mean of $e(ka/h)$ is zero unless $R\mid k$, since $a\mapsto a+R$ permutes the units and multiplies the summand by $e(k/R)$. In the expansion of $2\operatorname{Re}\langle D,UD\rangle$ all frequencies $2\pm n\pm m$ have modulus below $R$. Only exact zero frequencies survive. The ordered differences give the prime pairs, and the only surviving sum is $1+1=2$. The mixed terms with site 1 vanish since the support is beyond 3. This proves

$$
\boxed{\|E_+D\|^2-\|E_-D\|^2
=\frac{A_X^2}{2}+\sum_{p,p+2\ {\rm prime}} b_p b_{p+2}.}
$$

In particular the raw gap is strictly positive for all sufficiently large $X$ under GRH. Since
$A_X=X^{-1/2}\int g(v)e^{-v/2}(1-X^{-2}e^{-2v})^{-1}\,dv$,
the first term is positive of order $1/X$ independently of twins. Strict excess over this term cofinally is equivalent to TP-06. One twin in the inner part of the plateau contributes $\gg_g \log^2 X/X$. Conversely arbitrarily large twin starts can be placed inside that plateau, for example by $X=2p/3$.

The same conclusion has a finite-height version. For any fixed $\delta>0$, truncate every zero sum at $X^\delta$. The zero count per unit interval and rapid Fourier decay give, for each $N>2$, uniform error
$O_{g,N}((X^\delta)^{1-N}\log(h(2+X^\delta)))$ per character. Here $\log h=O(\sqrt X)$. By character Parseval and $\sum_\chi|\tau_h(\bar\chi)|^2=\varphi(h)^2$ the row norm error obeys the same estimate with no character-count loss. The full row has at most polynomial norm by its prime representation. Cauchy–Schwarz and $\|U\|=1$ therefore allow an error $O_{g,\delta,B}(X^{-B})$ for every fixed $B$. In particular the finite raw gap is strictly positive as well. Eventual excess above $A_X^2/2+1/X$ on a cofinal sequence is equivalent to infinitude. The proof gives neither that excess nor an independent lower bound for the second term.

## 4. Removing the bias with a single smooth test at a polynomial level

Here is a more economical version using only nontrivial zero coefficients. The analytic identification is a paper argument. The square-level energy identity, including the sum over all units, is formalized below the explicit formula.

Take an integer $X\ge12$, $R=12X$, $h=R^2$. Put $I=(X,2X+2]\cap\mathbb N$, $P=I\cap\mathbb P$. Every member of $P$ is a unit modulo $h$. Choose a real $f\in C_c^\infty((-1/3,1/3))$ with $f(0)=1$ and $\int f=0$. For example take the derivative of $t\eta(t)$ where $\eta$ is a smooth cutoff equal to one near zero. Define a single smooth weight, the same for all characters,

$
w(x)=\sum_{\substack{n\in I\\n\ne a^k\ (a\ge2,\,k\ge2)}}
 \frac{x-x^{-1}}{(n-n^{-1})\log n}\,f(x-n),
\qquad M(s)=\int_0^\infty w(x)x^{s-1}\,dx.
$

The perfect-power screen is independent of primality tests. At the integers $\Lambda(m)w(m)=1_{m\in P}$. The denominator of the trivial-zero integral is exactly $x-x^{-1}$. Consequently

$
\sum_{j\ge0} M(-2j)=\int\frac{w(x)}{x-x^{-1}}\,dx=0.
$

Thus the negative lobes between the integer samples remove the entire common correction. At every prime-power factor $p^e\Vert h$ one has $e\ge2$, so a nonzero Gauss sum requires a primitive local character by summing over the $p$ lifts modulo $p^e$. For each contributing even character, the same contour shift as in §3 proves under GRH that the **actual zero coefficient** satisfies

$
Z_\chi=\sum_{\gamma}m_\chi(\gamma)M(1/2+i\gamma)
       =-\sum_{p\in P}\chi(p).
$

There is no left integral in this definition. In Section 1 notation the test has $g_X(v)=(Xe^v)^{1/2}w(Xe^v)$. In particular this is an $X$-dependent, sign-changing test, with a different level and bandwidth from Section 1. The arithmetic side follows from the zero sum by the explicit formula. It is not needed to define $Z_\chi$.

Character inversion now gives $D(a)=-\sum_{p\in P}\cos(2\pi ap/h)$. For $n,m\in\pm P$, $|2+n+m|\le4X+6<R$. Translating by $R$ kills every nonzero frequency in the unit average, so the only surviving ordered pairs are $(p,-p-2)$ and $(-p-2,p)$. Each contributes $1/2$. Thus

$
\boxed{\|E_+D\|^2-\|E_-D\|^2=2\operatorname{Re}\mathbb E_{a\in U_h}e(2a/h)D(a)^2=N_X\ge0.}
$

There is a useful exact formula for the two energies separately. At a squarefull level the active space is the span of primitive characters. Write $v_n(a)=e(an/h)$. Its projection onto that space equals $v_n$ if $n$ is a unit and zero otherwise. Indeed its character coefficients are Gauss sums. For a unit argument only primitive characters survive, and for a nonunit argument each primitive coefficient vanishes by twisting with a unit in the kernel of reduction at a bad prime. This also follows from the local fiber projections. Therefore $Tv_n$ for a unit $n$ is the sum of the unit modes among $v_{n-2},v_{n+2}$. At most one survives by reduction modulo 3. When one survives, $T$ sends it back to $v_n$. This proves the cubic identity here directly since the unit modes span the active space by character inversion. Set

$
K_X=\sum_{p\in P}\big(1_{(p-2,R)=1}+1_{(p+2,R)=1}\big).
$

The modes from distinct signed primes are orthogonal by translation by $R$. Since $T^2$ keeps precisely those with a surviving neighbor, $\langle D,T^2D\rangle=K_X/2$. Consequently

$
\boxed{\|E_\pm D\|^2=\frac{K_X\pm2N_X}{4}.}
$

For $X=2^k$ the only level primes are 2 and 3. Then $K_X=|P|$, and the minus energy is precisely one quarter of the number of primes in $P$ unpaired within $P$. Distinct twin edges have disjoint endpoints here because three primes at successive gaps two above 3 are impossible modulo 3. An empty block has both energies equal to $|P|/4$. Even an asymptotic estimate with a small relative error on that scale need not distinguish equality from a one-pair difference.

### A pure finite-height test

For $T=X^{1+\delta}$ with any fixed $\delta>0$, retain $|\gamma|\le T$ in each coefficient. In the variable $\log x$ the $j$th derivative of $x^{1/2}w(x)$ is $O_{f,j}(X^{1/2+j}/\log X)$ because the supports are disjoint and the total logarithmic support has bounded length. Integration by parts gives

$
|M(1/2+it)|\ll_{f,j}\frac{\sqrt X}{\log X}(1+|t|/X)^{-j}.
$

The standard unit-interval zero count with multiplicity thus bounds each omitted tail by
$O_{f,j}(\sqrt X X^j T^{1-j}\log(h(2+T))/\log X)$ for $j>2$. For every fixed $B>0$ this is $O_{f,\delta,B}(X^{-B})$ by choosing $j$ sufficiently large. The same bound holds in row norm by the Parseval argument of §3. Since $\|D\|^2=|P|/2$, the projected energies and their difference each have error $O_{f,\delta,B}(X^{-B})$ after increasing $j$. In particular the zero-only gap truncated at $T$ eventually exceeds $1/2$ if and only if $N_X>0$. Infinitely many dyadic crossings would suffice and are necessary, by the partition into dyadic blocks. The estimate is uniform as $X$ grows for each fixed choice of $f,\delta$.

### Verification boundary

[SignedWheelEnergy](SignedWheelEnergy.lean) proves the finite translation cancellation, the self-pair correction, strict positivity with that correction and the strict-excess criterion in §3. [PolynomialWheelTest](PolynomialWheelTest.lean) proves the polynomial-level identity starting at the displayed active character equations, including the Gauss inversion and the two copies of each twin. It also proves the score identity under GRH for the negative sum of the contour-corrected readings in §2, with no extra character equation assumed. The derivation of the zero-only active equations by shifting past the trivial zeros, the individual energy formula using the arithmetic description of the projections, and the height estimates in §§3–4 are paper results. The cofinal strict inequality remains open for all the exact tests.

## Remaining obligation

For the original wheel one must beat the negative baseline with a controlled error. For the exact polarized reading one must show that the nonnegative sum is nonzero cofinally. For the raw zero reading in §3 one must beat the trivial-zero contribution. For §4 one needs strict imbalance at arbitrarily large scales. These assertions cannot be substituted for one another without their respective transfers. None is discharged here.
