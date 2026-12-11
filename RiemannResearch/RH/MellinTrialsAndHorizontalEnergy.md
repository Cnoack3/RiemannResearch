# What the Mellin trials and the marked zero sums establish

The results below use actual zeta zeros or actual Dirichlet character sums. None uses GRH as an input. No all-height zero-location theorem follows from the estimates obtained here.

## A finite unconditional result for the Dirichlet beta function

Let $\chi_4$ be the primitive real character modulo four, so $L(s,\chi_4)$ is the Dirichlet beta function. For $\tfrac12<\sigma<1$, put $s=\sigma+it$. Then

$$
|s|^2\le 50(2\sigma-1)\quad\Longrightarrow\quad L(s,\chi_4)\ne 0.
$$

In particular, if $0<\sigma<1$, $t^2\le391/16$ and $L(s,\chi_4)=0$, then $1/4<\sigma<3/4$. The [height-four theorem](../Analysis/ModFourHeightFour.lean) already excludes all strip zeros through $|t|=4$. The new rectangle extends the exclusion on the outer quarters. This strengthens the repository's analytic certificate. [Platt's rigorous numerical verification](https://arxiv.org/abs/1305.3087) already establishes critical-line location for this character to a much greater height.

Use the [seventeen-dilation trial](../Analysis/ModFourZeroFreeDisk.lean) $g$ with the existing signed coefficients. Its complete squared error satisfies

$$
E=\|1-g\|_2^2\le \frac{593457}{16777216}+\frac{(94/32)^2}{2049}
=\frac{1360762417}{34376515584}<\frac{99}{2500}.
$$

Suppose $s$ is a zero in the stated disk. The height-four result excludes the real case. Reality of the character makes $\bar s$ a second, distinct zero. The unbalanced trial's Mellin transform vanishes at both. Under the logarithmic isometry, the trial lies in the intersection of two evaluation kernels, represented by the corresponding Volterra product range. The squared norm of the projection of the unit target onto that range is

$$
\left|\frac{1-s}{s}\right|^2
\left|\frac{1-\bar s}{\bar s}\right|^2=(1-D)^2,
\qquad D=\frac{2\sigma-1}{|s|^2}.
$$

Consequently $E\ge 1-(1-D)^2$. The disk inequality gives $D\ge 1/50$, and $1-D=|1-s|^2/|s|^2\ge0$. This forces $E\ge 1-(49/50)^2=99/2500$, a contradiction. Minimizing $50(2\sigma-1)-\sigma^2$ over $3/4\le\sigma<1$ gives $391/16$. The primitive functional equation gives the left rectangle. See [the paired proof](../Analysis/ModFourPairedZeroDisk.lean).

The projection argument works for any finite list of distinct vanishing evaluations in the right half-plane of the log chart. In particular any finite set $F$ of distinct beta-function zeros in $1/2<\Re s<1$ obeys the finite product bound
$$
\prod_{s\in F}\biggl(1-\frac{2\Re s-1}{|s|^2}\biggr)\ge 1-E.
$$
Since $x\le -\log(1-x)$ for $0\le x<1$, taking the supremum over finite subsets gives an unconditional all-height bound over distinct zeros,
$
\sum_{\substack{L(s,\chi_4)=0\\1/2<\Re s<1}}\frac{2\Re s-1}{|s|^2}
\le -\log(1-E)
\le -\log\!\left(1-\frac{1360762417}{34376515584}\right).
$
The same inequality holds on paper with analytic multiplicities. For the signed dilation coefficients $c_d$ the trial transform on the open strip is $L(s,\chi_4)(\sum_d c_d d^{-s})/s$. Hence a zero of order $m$ gives order at least $m$ for the trial transform there. Repeating the shifted evaluation parameter $m$ times is permitted by [the Volterra product-range theorem with analytic order](BurnolNymanProductGap.lean). Applying its projection formula to each finite sublist and taking the supremum proves $\sum_s m_s(2\Re s-1)/|s|^2\le -\log(1-E)$. The new Lean budget theorem treats distinct points. The passage to an infinite sum and the multiplicity extension are paper deductions. An exception at sufficiently high ordinate has arbitrarily small weight.

## Why balancing defeats the constant target

For a nonprincipal character let $A_\chi(x)=\sum_{n\le x}\chi(n)$ for $x>0$. It is bounded and vanishes for $x<1$. Write $F_r(t)=A_\chi(1/(rt))$ on $0<t\le1$. For $r\ge1$, a change of variables gives
$$
\int_0^1 F_r(t)\,dt=\frac1r\int_0^1 F_1(v)\,dv .
$$
Every balanced row $F_r-dF_{dr}$ with $d\ge1$ therefore has mean zero. Any $g$ in their closed span satisfies
$$
\|1-g\|_2^2=1+\|g\|_2^2 .
$$
The exact best error is one. Positive definiteness of a finite Gram matrix cannot improve this error. The [Lean theorem](../Analysis/CharacterMellinFixedZero.lean) treats the repository's $d=4$ rows and arbitrary finite complex coefficients. For the [GRH chapter’s](https://zeta-dpp-spectral-program.dreamymeter1.chatgpt.site/generalized-rh/index.html) integer rows $F_1-dF_d$, adding $F_1$ recovers $F_d=(F_1-(F_1-dF_d))/d$. This repair removes the mean obstruction. It does not prove that the resulting closed span contains the unit. For a finite independent set of unbalanced integer rows with Gram matrix $G$, let $b_d=1/d$. Summation by parts gives $\int_0^1 F_1=L(1,\chi)$, so the least squared error is $1-|L(1,\chi)|^2 b^*G^{-1}b$. If this error tends to zero on any cofinal family for a primitive nonprincipal character, each fixed right-half-strip zero contradicts the one-point lower bound. Reflection then excludes the left half-strip. This is a precise sufficient arithmetic target even for $\chi_4$. The finite certificate gives a positive upper bound on the error and cannot make it vanish.

For complex characters, conjugation can exchange a character with its inverse, so the paired beta-function argument cannot automatically be applied to each character.

## The arithmetic scale needed for zeta

Let $H(T)$ be the horizontal energy of all positive-height zeros through $T$, counted with analytic multiplicities.
$$
H(T)=\sum_{0<\gamma\le T} m_\rho(\beta-1/2)^2.
$$
For each fixed $u\ne0$ the [empty-selection comparison](SparseParetoEmptyCriterion.lean) bounds $2\pi N(T)\Delta_r(T,u)$ above and below by positive constant multiples of $H(T)$ uniformly in $r\ge1$. Here $\Delta_r$ is the difference of two probabilities of selecting the empty set of occurrence labels. The associated event is different from a microscopic zero gap.

Selberg's density theorem gives $N_+(1/2+x,T)\ll T\log T\,e^{-x\log T/4}$ for $0\le x\le1/2$, where $N_+$ counts zeros strictly to the right. See [Simonič](https://arxiv.org/abs/1910.08274). Reflection at fixed positive ordinate and the layer-cake identity give
$$
H(T)=4\int_0^{1/2} x N_+(1/2+x,T)\,dx
\ll T/\log T.
$$
Using the actual zero count $N(T)\sim T\log T/(2\pi)$ gives $\Delta_r(T,u)\ll_u1/(\log T)^2$. The Lean transfer states its positive-slope density estimate as a hypothesis. It does not formalize Selberg's analytic proof.

One fixed off-line zero contributes a permanent positive amount to $H(T)$. The upper bound $T/\log T$ is compatible with that contribution. To finish this route, an independent arithmetic argument must make $N(T)\Delta_{r(T)}(T,u)$ arbitrarily small on an unbounded sequence with positive ranks. Equivalently, at regular cutoffs, the [reciprocal contour limit](../Analysis/ReciprocalMellinEnergyLimit.lean) identifies the extended limit of $2T^2R(A,T,1/T)$ as the total all-height horizontal energy, for a positive anchor $A$ below the first ordinate. Its vanishing remains unproved.

## Other routes reviewed

The [capacity product](BurnolNymanHardyRange.lean) records each right-half-strip zeta zero through the factor $1-(2\beta-1)/|\rho|^2$, with analytic multiplicity. A fixed positive tolerance on $1-C_*$ cannot rule out a conjugate pair sufficiently high or sufficiently close to the line. The [Hilbert–Pólya chapter](https://zeta-dpp-spectral-program.dreamymeter1.chatgpt.site/hilbert-polya/index.html) likewise requires arithmetic spectral coverage of the full parameter $\gamma-i(\beta-1/2)$.

A paper consequence of [single-zero test interpolation](WeilSingleZeroTest.lean) and the [arithmetic Weil pairing](WeilConverse.lean) gives a different arithmetic target. RH is equivalent to the assertion that every two-test Hermitian Weil matrix has at least one nonnegative eigenvalue. Under RH the whole form is positive semidefinite. In the opposite direction an off-line zeta zero of multiplicity $m$ gives a nonreal quartet. On the positive-height reflected pair take a test with transform values $+1,-1$, zero at the other zeros. Take a second such test on the disjoint negative-height pair. The exact pairing yields the diagonal matrix $-2m I_2$. Thus an independent upper bound of one on the complex negative index would suffice. No such arithmetic bound is established here.
