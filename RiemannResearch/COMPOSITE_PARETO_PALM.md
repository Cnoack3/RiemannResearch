# Composite legal rank, Palm traces and zeta pair correlation

## The prime feature

At each prime period $p$, the full-divisor legal Pareto stage is one-dimensional.
The coordinate function on the positive sites is $g_p(n)=(n\bmod p)/p$.
With $b_p=\|g_p\|_P$ its exact normalized generator is $e_p=g_p/b_p$, where
$$
 b_p^2=\sum_{n\ge1}\frac{((n\bmod p)/p)^2}{n(n+1)}.
$$
The term at site one is positive. The first $p-1$ sites give $b_p^2\ge1/(4p)$.
The complete norm also has a finite special-function evaluation, where $\psi$ denotes the digamma function:
$
 b_p^2=p^{-3}\sum_{r=0}^{p-1}\big((r+1)\bmod p\big)^2
 \left[\psi\!\left(\frac{r+2}{p}\right)-\psi\!\left(\frac{r+1}{p}\right)\right].
$
In particular $b_2^2=\log(2)/4$. See `actualPrimeGenerator_norm_sq_digamma` and `actualPrimeGenerator_norm_sq_two` in [the legal quotient module](RH/ParetoLegalQuotientPalm.lean).

With $s=1/2+it$, the angular Mellin transform of $e_p$ is
$(p^{-1}-p^{-s})\zeta(s)/(s b_p)$ and uses $dt/(2\pi)$.
In the chart $t=c+2\pi x/\log p$ the feature against $dx$ is
$$
 \phi_{p,c}(x)=\frac{(p^{-1}-p^{-s})\zeta(s)}{s b_p\sqrt{\log p}}.
$$
The angular and unfolded squared masses both equal one. These are frequency measures.

| Required input | Lean declaration |
| --- | --- |
| Prime span, exact norm, normalization | `paretoStage_prime_eq_span`, `actualPrimeGenerator_norm_sq`, `actualPrimeUnit_norm` |
| Actual Mellin symbol and angular mass | `actualPrimeGenerator_mellin_zeta`, `actualPrimeUnit_mellin_mass` |
| Unfolded integrability and unit mass | `actualPrimeUnfoldedFeature_integrable`, `actualPrimeUnfoldedFeature_mass` |
| Auxiliary reduced diagonal, continuous and nonnegative | `continuous_unfoldedPalm_diag`, `unfoldedPalm_diag_nonneg` |
| Fixed-center auxiliary diagonal limit | `unfoldedResidueKernel_palm_diag_tendsto` |
| Fixed bounded measurable window comparison | `unfoldedPalm_actual_prime_set_trace_deficit_tendsto` |

See [the prime-period calculation](PRIME_PERIOD_PALM_WINDOWS.md) for the precise namespaces, the uniform local bound $784|W|/\log p$, and the distinction between a finite Schur expression and a probabilistic Palm law at an intensity-zero point.

## Composite periods

For each integer $j\ge0$, set $L_j=\operatorname{lcm}(1,\ldots,j+4)$, $N_j=L_j-1$ and let $A_{L_j}$ be the full-divisor legal Pareto stage. The period is divisible by four, the stages are nested, and each $d\ge1$ divides every sufficiently late $L_j$. For every $L\ge1$ the rank is $\tau(L)-1$. The nontrivial divisor atoms are independent in the physical Hilbert space and span the stage. Since $1,\ldots,j+4$ divide $L_j$, its rank is at least $j+3$ and tends to infinity. See [the exact rank and pair bound](RH/ParetoCompositeTowerRank.lean).

The [factorial and balanced tower arithmetic](RH/ParetoCompositeTowerArithmetic.lean) proves the corresponding assertions for $(j+4)!$ and for the product of the first $j$ primes, each raised to power $j$. The natural LCM at cutoff $j+4$ divides $(j+4)!$; its factorial legal rank is at least $j+3$. The balanced rank is exactly $(j+1)^j-1$. Both towers are nested under divisibility and exhaust every fixed positive divisor. These arithmetic theorems do not establish a fixed-center trace-deficit limit for either tower.

Let $U_{N,c}(x)$ be the real diagonal of the reduced auxiliary residue kernel and $A_{N,c}(x)$ the **ordinary** full legal diagonal in the same period chart, with reference measure $dx$. In the physical weighted class coordinates the two components of the true Mellin evaluation are represented by the real and imaginary parts of the class-feature vector, padded by zero on the multiples class. Project these two vectors onto the legal space. The sum of their squared norms divided by $\log(N+1)$ is $A_{N,c}(x)$. The class-coordinate map preserves the legal physical norm, and projection can only decrease the two norms. The resulting ordinary-diagonal comparison and continuity are in [the legal quotient calculation](RH/ParetoLegalQuotientPalm.lean).

* **Fixed center, prime periods.** For every sequence of primes $p_j\to\infty$, every fixed $c\in\mathbb R$ and every bounded measurable $W$,
  $\int_W (U_{p_j-1,c}-|\phi_{p_j,c}|^2)\,dx\to\int_W[1-S(x)^2]\,dx$, where $S(x)=\sin(\pi x)/(\pi x)$ with $S(0)=1$. At $W=[0,3]$ the limit exceeds $5/2$. Wolfram independently evaluates the integral as $3-\mathrm{Si}(6\pi)/\pi\simeq2.51679478250225$.
* **Fixed center, composite LCM periods.** For every fixed real $c$ and bounded measurable $W$, the auxiliary trace has the same reduced sine limit. The fixed-simple-zero comparison with the full legal trace on this natural tower remains open.
* **Comparable centers, all periods.** For every sequence $N_j\to\infty$ of natural numbers, every real sequence $c_j$ with $N_j\le c_j\le2N_j$ eventually, and every fixed finite $a\le b$, both $\int_a^b A_{N_j,c_j}$ and $\int_a^b U_{N_j,c_j}$ tend to zero. Their difference tends to zero. The assertions mean that for every $\varepsilon>0$ all sufficiently late indices have absolute error below $\varepsilon$. No zero or primality restriction is required. In particular one can use $N_j=L_j-1$ on the composite tower. This schedule yields an empty local trace even as the legal rank tends to infinity.
* **Physical pair budget.** Take $T_j=L_j$. For every sequence of sets of ordered pairs $S_j\subseteq\{1,\ldots,\dim A_{L_j}\}^2$, $|S_j|/[T_j\log T_j/(2\pi)]\to0$. Even counting all these legal particles cannot give the positive sine pair mass at this normalization. The count does not bound the actual zeta-occurrence pairs.

## A sparse composite tower at fixed centers

The DPP Atlas records an obstruction on a different tower. The sparse Gram limit, inverse-Gram bound, recursive construction, and fixed-center trace deficit are formalized in the `ParetoSparse*` modules. The following paragraph explains that construction; `slow_center_trace_deficit` in [the tower module](RH/ParetoSparseCompositeTower.lean) also allows every moving center satisfying $(1+|c_j|)/\log L_j\to0$. Its companion `slow_center_trace_deficit_not_tendsto_zero` rules out a zero deficit limit on every bounded measurable window of positive Lebesgue measure. No hypothesis on critical zeros, their simplicity, RH, or GUE is used.

For a fixed integer $H\ge4$ and a prime $p>H$, the nontrivial divisors of $Hp$ consist of $d\mid H$, $d>1$, together with $pd$, $d\mid H$. Keep the old columns and rescale the new physical columns to $\sqrt p\,g_{pd}$. The limiting Gram of the latter block has entries
$
 \lim_{p\to\infty} p\langle g_{pd},g_{pe}\rangle_P
 = \int_0^\infty \{x/d\}\{x/e\}\,\frac{dx}{x^2}.
$
Indeed the sum uses mesh $1/p$ with denominator $(n/p)((n+1)/p)$. The integrand is bounded near zero, Riemann integrable on compact subintervals of $(0,\infty)$, and the tail beyond $R$ is bounded by $O(1/R)$ uniformly in $p$. This Gram is positive definite. A combination zero almost everywhere has zero jump at the smallest remaining conductor, forcing that coefficient to vanish, and induction removes all of them. The rescaled columns have bounded norm and each fixed physical coordinate tends to zero, hence they tend weakly to zero and the two cross blocks vanish. The old block is positive definite. For this fixed $H$ the inverse rescaled Gram therefore has norm bounded independently of all sufficiently large primes $p$.

On the critical line, the Dirichlet multiplier for a rescaled new column has modulus at most $1/(\sqrt p\,d)+1/\sqrt d$. The old columns are fixed and $|\zeta(s)/s|\le7$. Consequently the full ordinary legal diagonal after unfolding is at most $C_H/\log(Hp)$ uniformly in the center and offset. Set $L_0=4$, $H_j=(j+4)!L_{j-1}$ for $j\ge1$ and choose $p_j>H_j$ sufficiently large that this bound is at most $2^{-j}$, then put $L_j=H_jp_j$. Every positive integer eventually divides every $L_j$ and the exact rank tends to infinity. For every bounded measurable $W$, the legal trace tends to zero uniformly over all real centers. For every **fixed** center $c$, the auxiliary-minus-ordinary-legal trace tends to $\int_W(1-S^2)\,dx$. This is positive if $|W|>0$, including when $c$ is a fixed simple critical zero. The tower's very large fresh prime is essential to this argument. It supplies no fixed-simple-zero limit for the ordinary running LCM tower.

## The remaining arithmetic comparisons

For $0<h\le1$ the Fourier projection of bandwidth $h$ has kernel $hS(h(x-y))$. On every bounded measurable window $W$ the compression of the difference from the unit-band projection is positive with trace norm $(1-h)|W|$. Thus $h\uparrow1$ identifies a limit within the Fourier model. Obtaining PCC for zeta requires the height limit of an actual occurrence statistic. With the repository's positive-gap convention the exact condition is
$$
 \forall q\in\mathbb Q_{>0},\qquad
 \lim_{T\to\infty}\operatorname{sampledArgumentIncrement}(T,q)
 =-\int_0^q S(x)^2\,dx .
$$
See [the signed equivalence](RH/ParetoResiduePalmSineLimit.lean). At every finite height, decoding a displacement from the modular prime readings simply recovers the input displacement. To take the indicated limit one needs arithmetic control of its law. The [chronological Airy and gap theorem](Analysis/ConsecutiveOrdinateAiryGaps.lean) expressly takes the GUE forward-spacing law as a hypothesis. The scaling limit in the [directed-landscape theorem](https://doi.org/10.4310/ACTA.2022.v229.n2.a1) concerns last-passage values. [Arias de Reyna and Rodgers, Theorem 2](https://doi.org/10.1016/j.exmath.2024.125588) show that the correct *actual* joint forward spacing laws at every finite order would suffice for full GUE.

[Goldston, Lee, Schettler and Suriajaya](https://doi.org/10.1112/mtk.70127) show that actual PCC gives density one of simple critical zeros without assuming RH. A change restricted to a single ordinate $\gamma$ leaves every dyadic sample $(T,2T]$ with $T\ge\gamma$ unchanged. This explains why a typical-root limit, even an ergodic one, cannot by itself exclude each exceptional zero. The prime-frequency DPP can select one label in every tied fiber while the original fiber still has several labels. An absolute Fejér estimate that detects each such fiber or an arithmetic bound forcing the Burnol trace to zero would supply information of a different kind. The known [finite capacity estimate](BURNOL_TRACE_FINITE_CAPACITY.md) gives $0\le\mathrm{tr}\,D<0.00882$. The remaining finite Möbius sum has no proved zero subsequential limit.

In the Pareto decomposition $V=M\oplus^{\perp_P}\mathbb R u$, identifying the normalized complement vector $u$ with the ambient constant is the further RH-equivalent step. Exact rank growth leaves this step open.
