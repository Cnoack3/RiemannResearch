# Recovering positive-gap PCC from fourth-order GUE tests

Write \(L_T=\log T/(2\pi)\). Sample \(t\) uniformly in \((0,T]\) and use the unfolded coordinates \(L_T(\gamma-t)\) of the zero occurrences with \(0<\gamma\le T\). Fix \(q\in\mathbb Q_{>0}\) and \(H=n+12\). Take the disjoint intervals \(A=[0,q)\) and \(B=[q,q+H)\). Write \(X,M\) for the two counts and \((m)_j=m(m-1)\cdots(m-j+1)\).

## The two arithmetic tests

Define \(S(x)=\sin(\pi x)/(\pi x)\), with \(S(0)=1\), and \(\rho_j(\mathbf x)=\det[S(x_i-x_k)]_{i,k=1}^j\). For each fixed \(q,H\), the sufficient fourth-order inputs are
\[
\begin{aligned}
\mathbb E_T[(M)_4]/H^4 &\longrightarrow H^{-4}\int_{B^4}\rho_4(\mathbf x)\,d\mathbf x,\\
\mathbb E_T[(X)_2(M)_2]/H^2 &\longrightarrow H^{-2}\int_{A^2\times B^2}\rho_4(\mathbf x)\,d\mathbf x .
\end{aligned}
\]
Both numerators sum over four distinct occurrence labels. Distinct labels at the same ordinate are retained. These bounded-box tests follow from vague convergence of the full fourth factorial measure because the target density is continuous and the box boundaries have Lebesgue measure zero. The list of required widths is countable. This application uses the randomly translated finite cutoff specified above.

On the sine-process side, the mean count in \(B\) equals \(H\). The matrix defining \(\rho_4\) is the Gram matrix of four unit vectors \(v_x(s)=e^{2\pi ixs}\) in \(L^2[-1/2,1/2]\). Its determinant lies between zero and one, so the first normalized target is at most one. The local sine pair mean is \(\int_{A^2}(1-S(x-y)^2)\,dx\,dy\). These facts specify the comparison-law inputs to the Lean theorem.

For disjoint windows the covariance of the pair counts equals the integral over \(A^2\times B^2\) of
\[
\rho_4(x_1,x_2,x_3,x_4)-\rho_2(x_1,x_2)\rho_2(x_3,x_4).
\]
On the model side, \(\rho_4(x,y,R,2R)\to 1-S(y-x)^2\) as \(R\to\infty\): the two distant points separate from each other and from both fixed points. The pointwise statement for the model and the integrated statement for actual zero statistics use different arguments. [Four-by-four sine determinant](Analysis/DysonFourPointCluster.lean)

## Removing two labels

Put \(e=1/H\), \(Z=eM\), \(W=e^2(M)_2\), and \(F=e^4(M)_4\). For any nonnegative integer count and \(H\ge12\), Lean proves the pointwise inequality
\[
 (W-1)^2\le(1+12e)F+3+12e-(4-2e)Z .
\]
The physical first moment tends to one by the actual zero-count mean at fixed widths \(q+H\) and \(q\). Combining this with the pure fourth-order test gives \(\limsup_{T\to\infty}\mathbb E_T(W-1)^2\le26/H\). The same estimate holds under the reference sine law. For \(P=(X)_2\), the elementary bound \(P^2\le36+6(X)_4\) shows that boundedness of the local fourth factorial moment suffices. Full fourth-correlation convergence on \(A^4\) supplies it. Fujii’s raw fourth-moment estimate also gives \(\sup_{T\gg1}\mathbb E_T P^2<\infty\) at each fixed \(q\). Cauchy–Schwarz now bounds \(|\mathbb E_T P-\mathbb E_T(PW)|\) by a constant depending on \(q\) times \(H^{-1/2}\) in the height limsup. The proof in Lean uses the equivalent weighted quadratic inequality. The mixed fourth-order test transfers \(\mathbb E(PW)\) at fixed \(H\). Letting \(H\) tend to infinity recovers the local pair mean.

Finally \(X^2=X+(X)_2\). The intensity and the recovered pair mean give the sine second moment at all positive rational widths. The existing theorem `positiveGapPCC_of_sineWindowMoment` gives ordinary positive-gap PCC uniformly on compact positive width intervals. Its treatment of ties uses the entire window second moment. The same input gives density one of simple critical-line zeros in `simple_critical_density_of_four_point_windows`. No simplicity or critical-line premise enters this argument.

## Scope and verification

[Comparison of factorial counts at orders four and two](Analysis/FourPointFactorialComparison.lean) · [Application to actual zero windows](Analysis/MontgomeryFourPointWindows.lean) · [Earlier sine-window implication](Analysis/MontgomeryWindowPairCorrelation.lean)

The Lean application quantifies over a comparison law and specifies its intensity, normalized fourth-factorial bound, local pair mean and integrability. The sine determinantal process satisfies these conditions by its correlation formulas. The arithmetic hypotheses on the actual ordinates are the two fourth-order limits and a bounded local fourth factorial moment. Full fourth-order convergence gives all three. The verified implication `boundedLocalFourthFactorial_of_fujii` also obtains the local bound from Fujii’s fixed-width moment estimate. The required limits for the actual zeros remain open here. A bound on the raw fourth moment alone supplies no four-point correlations. In particular \(X^4=(X)_4+6(X)_3+7(X)_2+X\).

[Arias de Reyna and Rodgers, GUE correlation hypothesis and Fujii's count bounds](https://arxiv.org/abs/2311.13441) · [Soshnikov, determinantal point fields](https://arxiv.org/abs/math/0002099)

## The three GLSS counts

Write \(N=N(T)\) for the total number of zero occurrences in \((0,T]\), \(N_s\) for the number of simple zeros at all real parts, and \(N_0^s\) for the number of simple critical-line zeros. The checked bijection in `simpleZeroCount_eq_card_copies` identifies ordinary simple zeros with their unique occurrence labels. Let \(H_T(\gamma)\) count every occurrence at a given ordinate and sum over distinct ordinates. For every real cutoff,
\[
2N-\sum_{\gamma}H_T(\gamma)^2\;\le\;N_0^s\;\le\;N_s\;\le\;N.
\]
The first inequality uses signed integer subtraction. An off-line zero has a reflected companion, while a multiple zero contributes at least two labels at its ordinate. Thus a singleton ordinate carries a simple critical-line zero. [Finite comparison and singleton proof](Analysis/GLSSZeroCounts.lean)

`glss_counts_of_horizontal_multiplicity` proves that \(\sum_\gamma H_T(\gamma)^2\sim N\) implies \(N_0^s\sim N\) and \(N_s\sim N\). Under `FourPointWindowTests`, `glss_counts_of_four_point_windows` gives ordinary positive-gap PCC and all three asymptotic equivalences with the actual \(N(T)\) denominator. This route has no separate Fujii hypothesis. The fourth-order zeta limits remain open.

For ordinary positive-gap PCC by itself, the paper uses Fujii's unconditional second-moment estimate. The Lean theorem `fujiiArgumentIncrementUpper_of_prop_two` specializes equation (5.6) to \(U=R/L_T\), with \(L_T=\log T/(2\pi)\), for the actual count discrepancy. The resulting logarithmic bound implies the required one-sided triangle bound in `shortWindowUpper_of_fujiiArgumentIncrement`. The combination with PCC is `glss_counts_of_positiveGapPCC`. **Open formalization obligation:** a proof of the Fujii estimate for the zeta discrepancy without an analytic hypothesis. [Goldston, Lee, Schettler and Suriajaya, §§5, 7–8](https://arxiv.org/html/2503.15449v4#S5)

## Projected multiplicity, HMH and stationarity

At each height in the positive cutoff, let $a$ be the critical-line order (zero when absent) and $r$ the total right-hand multiplicity. The proof pairs the distinct left and right roots and preserves their analytic orders. The resulting identity `projectedMultiplicity_eq_critical_add_twice_right` gives $m=a+2r$. The parity, singleton and double-fibre classifications follow. In the off-line case with $m=2$, the right-hand root set is a singleton, and that root and its reflection both have order one. [Pointwise proofs](Analysis/ProjectedOrdinateMultiplicity.lean)

Writing $E$ for the ordered distinct-label tie count, `horizontalMultiplicity_iff_excess_ratio` identifies the GLSS square-sum asymptotic with $E(T)/N(T)\to0$. The finite collision identity includes the self-pairs. The repeated-label fraction is bounded by $E(T)/N(T)$, and HMH gives density one of simple critical-line zeros. For the pointwise conclusion the existing `frequently_collision_lt_count_add_two_iff_global` requires $E(T)<2$ at cofinally large cutoffs. [Absolute criterion](Analysis/MontgomeryPhysicalGapTransfer.lean) · [Normalization](Analysis/GLSSZeroCounts.lean) · [Repeated-label fraction](Analysis/PrimeWindowCollisionStrip.lean)

The $O(N(T))$ bound uses `UnshiftedSelbergFourthMoment`. At half-width $\log\log T/\log T$, the exterior estimate uses the Conrey–Baluyot density and Fujii row moments. At three times this half-width the exterior bound is $O(N(T)/\log T)$ without these inputs. The unconditional central crowding bound is $q(s)\le s/2$ for $0<s\le1$. **Open for actual ordinates.** The small-width limit $q(s)/s\to0$ would imply HMH using the published Selberg fourth-moment input. [Exterior estimate](Analysis/InghamCollisionStrip.lean) · [Central crowding](Analysis/CentralStripWindowCrowding.lean)

The doubled period-two lattice under a uniform shift has a translation-invariant joint count law, unit intensity on every interval, and two labels at every occupied site. For countably labelled configurations, zero diagonal mass of the second factorial measure is equivalent to almost-sure injectivity of all locations. The full sine pair density supplies this criterion for a law that has it. For the original cells, equal tie probabilities and almost-sure zero density of tied cells suffice for simultaneous simplicity. A fixed additional double point is visible from a uniform start on $(0,R]$ with probability at most $s/R$ at width $s$. Applying the law-level criterion to the entire zeta configuration remains open. [Lattice](Analysis/StationaryDoubledLattice.lean) · [Factorial measure](Probability/LabelledFactorialMeasure.lean) · [Cell criterion](Analysis/StationaryCellDefects.lean)

The bounded-square form of the simplicity test is `ae_injective_iff_bounded_diagonals`. For a fixed occupied zeta height, `fixed_height_tie_mass_tendsto_zero` divides its actual ordered distinct-label count by the actual total number of occurrences. [Bounded diagonals](Probability/LabelledFactorialMeasure.lean) · [Fixed heights](Analysis/MontgomeryFixedDuplicate.lean)

## Radial strip width and moving ordinate phases

For positive strip width and each fixed positive slope, `tendsto_log_pairCost_div_log` gives the exact exponent of the two normalized radial costs. Its upper bound uses the proved reciprocal-height estimate. Its lower bound holds for each off-line occurrence separately and then takes the supremum over displacements. Decay at unbounded slopes remains open. [Radial exponent](Analysis/RadialStripExponent.lean) · [RH criterion](Analysis/ActualRadialShortening.lean)

**Conditional research reductions in Lean.** The moving arc estimate `actual_arc_bound_of_physicalCountMoment` takes one translated count moment at the even order $2\lceil\log(2+q)\rceil+2$. All window widths, arc endpoints and multiplicity copies are explicit. The theorem folds the ordinary count over a period containing the entire sample, applies the moment estimate on a subinterval of length $1/q$, and gives a common bound for all arcs. The square-root-log and convergence statements are `sqrtLog_arc_bound` and `moving_arc_error_tendsto`. Open Lean input: the actual all-width bound `PhysicalCountMoment` from Tsang's Theorem 4. For one harmonic, `sqrtLog_single_harmonic_bound` is uniform for $1\le |u|\le B\sqrt{\log T}$. Open Lean inputs: the absolute Landau envelope from Ford–Zaharescu (3.1) and the horizontal comparison (3.8). These analytic estimates are published. [Arc proof](Analysis/MovingOrdinateArc.lean) · [Fourier proof](Analysis/MovingOrdinateHarmonic.lean) · [Moving-frequency derivation and sources](RH/ActualHalfPeriodOrdinateMatching.md)

## Signed radial counts and whole-line triangle centering

At each regular radius the ordered tie excess bounds twice the real radial count. The GLSS horizontal multiplicity hypothesis therefore gives uniform radial smallness. HMH also lets the self-pair center replace the full collision center uniformly at bounded triangle widths. HMH remains an open input. [Radial bound](Analysis/SignedPrimeRadialCount.lean)

Fourier inversion over the real line gives twice the integrated strict positive-gap mass after centering by the complete collision count per $D_T$. Retaining every self-pair and the ordered ties inside the closed strip of half-width $3\log\log T/\log T$ leaves a signed remainder equal to the exterior tie count times $q/D_T$. Ingham bounds it by $O(q/\log T)$, which vanishes for moving widths $q=o(\log T)$. With the Conrey–Baluyot density family and the unshifted Selberg fourth moment, the bound at scaled half-width $x$ is $O_c(qe^{-cx})$ for $0<c<16/21$. The comparison of the remaining positive-gap mass with the sine law is open. [Whole-line identities and bounds](Analysis/PositiveGapFourierTruncation.lean)

## A fixed-width prime-contour criterion for HMH and central crowding

Put $L_T=\log T/(2\pi)$, $D_T=T L_T$, and $h=v/L_T$. For an empty positive base cutoff $A$, let $K(t)$ be the complete right-continuous prime-rectangle increment in the clipped window. Its normalized factorial slope is
$$
F_T(v)=\frac{1}{Tv}\int_{\mathbb R} K(t)(K(t)-1)\,dt
      =\frac{E(T)}{D_T}+\frac{2}{v}\int_0^v P_T(u)\,du,
$$
where $P_T(u)$ counts strictly positive unfolded gaps per $D_T$. The equality holds at every $T>1$ with $0<h\le A$. The zero-gap atom survives with coefficient one at every such width. For $0<s\le v$ the central-strip crowding probability satisfies $p_T(s)/s\le F_T(v)/2$. Monotonicity follows term by term from the weights $(1-d/v)_+$ at positive unfolded gaps $d$. [Checked prime-contour comparison](Analysis/PrimeFactorialWindowCrowding.lean)

**Open arithmetic estimate.** For every $\varepsilon>0$, find a fixed $v>0$ with $F_T(v)\le\varepsilon$ for all sufficiently large $T$. This implies both $q(s)=o(s)$ and HMH directly. Lean also proves that the estimate is equivalent to the conjunction of HMH and $\inf_{v>0}\limsup_{T\to\infty} P_T(v)=0$, expressed through eventual upper bounds. Subtracting two normalized width averages removes the common term $E(T)/D_T$, so that difference alone leaves its size undetermined.

**Conditional on positive-gap PCC and the GLSS short-window moment upper bound**, the actual fixed-width second moment gives
$$
q(s)\le\int_0^s(s-x)\bigl(1-\operatorname{sinc}^2(\pi x)\bigr)\,dx
\le\pi^2s^4/36.
$$
GLSS obtain the required one-sided moment bound from Fujii's estimate. The strengthened conclusion still requires the arithmetic PCC hypothesis. In the stationary doubled lattice the crowding probability is exactly $s/2$ and the fourth moment is $8s$ throughout $0\le s\le2$. These model values demonstrate the limitation of the first moment and an order-$s$ fourth-moment bound. [Doubled lattice](Analysis/StationaryDoubledLattice.lean) · [Goldston, Lee, Schettler and Suriajaya](https://doi.org/10.1112/mtk.70127)
