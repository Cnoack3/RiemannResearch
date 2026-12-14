# Ingham's density bound for the actual zeta zeros

**14 December 2026.** [The joint envelope](Analysis/ActualSelbergOne.lean)
replaces the total-count branch by $T^{3/2-\sigma}\log T$ and retains
the full Ingham branch. [Pair deletion](Analysis/DyadicInghamPairDeletion.lean)
now accepts any positive slope with its log loss. With $L=\log S$,
`selberg_pair_deletion` costs $O(L e^{-x})$. Together with the Ingham
estimate below one can take the smaller cost at each $x$.
For $g(S)\to\infty$, `hmh_iff_selberg_ties` localizes the horizontal
multiplicity hypothesis to half-width $(\log L+g(S))/L$ with no
density assumption. The retained tie limit is open.

## Joint Ingham and Selberg bounds

**Signed contour and the inner stop-loss.** On a cell of width $1/\log S$, the signed Littlewood identity gives the inner stop-loss after subtracting the exterior count with its full weight. Both horizontal argument integrals appear in the equality. At every interior integer strike there is a regular rectangle with the same two height cutoffs and a uniformly bounded horizontal error. A uniform one-sided upper bound $O(S^{q(s)})$ on the vertical difference is equivalent to the curved one-log count. The unconditional inner increment has the target scale at bounded microscopic depth and the bound $O(S^{q(s)}(\log S)^{1+q(s)})$ across the strip. **Conditional research reduction.** The uniform vertical estimate at unbounded depth is open in Lean. [Signed identity and bounds](Analysis/ActualDyadicInghamStopLoss.lean)

**Dyadic pair deletion for HMH.** For $L=\log S$ and half-width $x/L$, deleting all pairs touching an exterior occurrence costs $O(L^3 e^{-4x/3})$ unconditionally, and $O(L e^{-4x/3})$ under the one-log count. Both endpoints come from $(S,2S]$, with denominator $N(2S)-N(S)$ throughout. The bounds hold uniformly for signed tests of bounded magnitude in a fixed unfolded window, including the indicator of zero. If $g(S)\to\infty$, HMH is equivalent to decay of the retained tie test at $x=\tfrac34(3\log L+g(S))$ unconditionally, or $x=\tfrac34(\log L+g(S))$ under the signed vertical bound. The retained tie limit is open at both widths. [Pair identity, error bounds and HMH equivalence](Analysis/DyadicInghamPairDeletion.lean)

**Dyadic curved one-logarithm estimate.** Put $q(s)=3(1-s)/(2-s)$, $L=\log(2S)$ and $u=\log L/L$. The inclusive exterior starting at $b=\min\{1,\sigma+(2-\sigma)(5-4\sigma)u/[3+4(2-\sigma)u]\}$ obeys $N_+(b;S,2S)\ll S^{q(\sigma)}\log S$ unconditionally. `profile_le_one_log_iff` computes the exact crossing of the curved majorants. `oneLog_iff_uniformBandBound` reduces the original one-log count to the occurrences with $\sigma\le\Re\rho<b$. The largest raw width is exactly $3u/[2(1+2u)]$ at $\sigma=1/2$. For every fixed $A$, the actual full count has the requested one-logarithm bound when $(\sigma-1/2)\log S\le A$. `oneLog_iff_band_above_fixed_depth` leaves only the inner count at greater depths open. [Proof and boundary conventions](Analysis/ActualDyadicInghamOneLogBand.lean)

**Exact detector hypotheses.** `detectorExcess_iff_uniformBandBound_and_cap` identifies the full detector with the inner-band estimate and its occupied-window cap. `oneLog_window_excess` integrates the curved count with its upper-endpoint correction. `cap_iff_abscissa` gives the exact cap boundary, and `occupiedCap_of_bellotti` discharges this part from the explicitly stated Bellotti zero-free count. The count in the inner band and the unconditional VK provider are open in this Lean route. [Detector equivalence](Analysis/ActualDyadicInghamDetectorEquivalence.lean)

**Finite large-values test at slope two.** `uniformSelbergDensity_two_of_middle_finite_levels_bgstb` takes the weak-square estimate for every real level $1\le z\le S^{3/5}$ on $[2S/3,3S]$. The four-thirds moment of the same middle inverse controls the tail. The quartic detector reaches $4/5$, and BGSTB (6.5) supplies the far-strip input. **Conditional research reduction.** The finite-level bound is open. The physical four-thirds moment, regular-edge contour comparison, and published far-strip estimate are explicit hypotheses of this declaration. At the moving endpoint the existing one-log estimate is $N_+\le T\log T/e$. [Finite levels and endpoint](Analysis/ActualSlopeTwoFiniteLargeValues.lean)

**Uniform strong density in scaled coordinates.** `bgstbStripDensity_iff_scaled_count` proves that the strong estimate is equivalent to $e^{2X}N_+(1/2+X/\log T,T)\le\varepsilon T$ uniformly for $1/2\le X\le(b-1/2)\log T$. At $X=1/2$ it requires $N_+=o(T/e)$. The equivalence is established. The uniform estimate for the actual zeros remains open. [Scaled count and endpoint](Analysis/ActualBGSTBDensity.lean)

**Exact slope-$4/3$ crossing.** For $L=\log T$, $u=\log L/L$ and $r=4d/(3-2d)$, `ingham_four_thirds_majorant_ratio` gives the ratio $L^{2-r}\exp[-8d^2L/(3(3-2d))]$. For $T>e$ and $0\le d\le1/2$, `ingham_four_thirds_ratio_le_one_iff` puts its first crossing at $d_*=(3/2)(\sqrt{u^2+u}-u)$ whenever that point lies in the strip. [Finite-height comparison](Analysis/ActualInghamOneLogBand.lean)

**Arbitrary logarithmic savings on a closed right strip.** `rightInclusiveCount_rightStrip_logSaving` and `rightInclusiveCount_slopeTwo_logSaving` give a conditional research reduction for the actual inclusive count. Given $3/4<a<1$ and $c>3/(2a)$, there is a single $C>0$ such that for each real $B\ge0$ and all sufficiently large $T$, every $\sigma\in[a,1]$ satisfies $N_+(\sigma,T)\le C T^{c(1-\sigma)}(\log T)^{-B}$. The height threshold may depend on $B$. Setting $c=2$ gives the slope-two corollary. Local Lean providers remain open for `LewkoDensityHypothesis` (registered uniform density away from three quarters), `HuxleyDensityHypothesis` (uniform density with the 44th log power), and `BellottiKorobovVinogradovCount` (the zero-free cap, which also follows from the per-ordinate nonvanishing input). [Closed right-strip estimates](Analysis/ActualRightStripLogSaving.lean)

**Slope two with coefficient one near the critical line.** Let $L=\log T$ and $y=(\sigma-1/2)L$. For each fixed $2h<1+\log(2\pi)$, Lean proves $N_+(\sigma,T)\le T^{2(1-\sigma)}L$ throughout $0\le y\le \tfrac12\log(4\pi)+h/L$ at all sufficiently large heights. At each height the actual off-line mass $N-N_0$ also gives the sufficient radius $\tfrac12\log(2TL/(N-N_0))$ at positive displacement when $N>N_0$. A critical-line lower proportion $\kappa$ supplies every fixed radius $A$ with $(1-\kappa)e^{2A}<4\pi$. Reflection and the checked cumulative zero-count second term suffice for the first bound. An unbounded rescaled transition requires further density control. [Actual slope-two unit bounds](Analysis/ActualSelbergUnitBand.lean)

**Sparse middle coefficients.** The actual critical-line moment of $\zeta M Q_P$ on $[2S/3,3S]$ is $O_B(S^{0.996})$ whenever $|m_d|\le B$, $D\le S^{0.001}$, $|q_n|\le1$ on $P$, $n>\lfloor S^\theta\rfloor$ and $|P|\le S^{\theta/2-0.005}$. In particular the cardinality exponent is $0.26$ above the middle cutoff and $0.49$ above $S^{0.99}$. [Uniform mixed second moment](Analysis/SparseMiddleMixedMoment.lean)

**Uniform divisor bound.** For each fixed $\varepsilon>0$, `divisor_count_subpower` gives a single $C>0$ with $\tau(n)\le C n^\varepsilon$ for every $n\ge1$. The proof factors the divisor count over prime powers, applies Bernoulli’s inequality, and bounds the finitely many primes with $p^\varepsilon<2$. This controls the divisor weight in the sparse inverse moment independently of height. [Divisor count theorem](Analysis/DivisorCountSubpower.lean)

**Divisor-weighted middle energy.** For any selected indices $P$ with $mn\ge S$ on $P^2$, the fourth moment of $Q_P$ is at most $55(\sum_{n\in P}\tau(n)|q_n|^2)^2$. If this energy sum is at most $A S^{0.4982}$, the actual mixed second moment is $O_{A,B}(S^{0.9994})$. It applies in particular to any $S^{0.4982}$ selected middle primes with coefficient of modulus at most one. [Weighted energy and prime specialization](Analysis/SparseMiddleDivisorEnergy.lean)

**Actual sparse inverse moment.** For each fixed positive taper-plateau exponent and every $\kappa<0.4982$, any $S^\kappa$ selected actual inverse coefficients above $\lfloor S^{0.53}\rfloor$ and through $S$ have mixed second moment $O(S^{0.9994})$. The implied constant is uniform in the height and the selected support. The endpoint cardinality $S^{0.4982}$ holds for selected prime indices. [Actual sparse middle theorems](Analysis/ActualSparseMiddleMixedMoment.lean) · [Uniform inverse coefficient bound](Analysis/DyadicInversePointwise.lean)

**Unconditional finite-height one-log theorem.** Write $d=\sigma-1/2$, $u=\log\log T/\log T$, and $s=\sqrt u$. At $0<d_0\le d\le1/2$, the proved Gabriel–Littlewood profile supports the slope $A(u,d_0)=4(1+u)/(3-2d_0)-2u/d_0$ throughout the band with one absolute constant. At $d_0=3s/2$, this gives $N_+(1/2+d,T)\ll T^{1-[4/3+8u/(3-3s)]d}\log T$ for $T>\max(2,e)$ whenever the band is nonempty. The slope is sharp for the curved majorant with unit leading factor at its left edge. The proof uses the repository’s all-heights Ingham count. [Exact majorant criterion and actual count](Analysis/ActualInghamOneLogBand.lean)

**The tangent crossing and the calculator cutoff.** With $s=\sqrt u$ and $y=\sqrt{u(1+u)}$, the positive switch $r$ for slope $4/3$ is $(3/2)(y-u)$. For every $\log T>1$, Lean proves $(3/2)s-r=3us/(s+u+y)>0$. On the physical band, the lower-edge theorem therefore gives a strict gain from the calculator cutoff. The joint count uses the larger slope under its uniform Selberg input. Its switch has coefficient $6/(4-3a)$ for fixed $0<a<4/3$, tending to $21/2$ as $a$ approaches $8/7$ from below. [Exact calibration and joint comparison](Analysis/ActualSelbergInghamSwitch.lean)

**Closed BGSTB strip.** Write $E_T(a)=\sum_{0<\gamma\le T}m_\rho(\Re\rho-a)_+$, $w_T=1/(2\log T)$ and $s_T=1/2+w_T$. The theorem `bgstbStripDensity_iff_gridExcess` characterizes uniform strong density on $[s_T,b]$ for every fixed $b>1/2$. At doubled height the single difference $E_{2T}(s_{2T})-E_{2T}(s_T)$ detects the closed left endpoint. The line spacing is exactly $\log 2/(2\log T\log(2T))$. The other tests are the differences $E_T(a)-E_T(a+w_T)$ at $a=s_T+k w_T$, for natural $k$ with $a+w_T\le b$. Each height uses finitely many lines with analytic multiplicity. The checked one-log bound for the doubled-height difference is $(\log 2/e)T/\log T$. The normalized minimum of the Ingham and slope-two one-log majorants is exactly $\log T$ at every abscissa in the closed half strip when $\log T\ge1$. [Lean declarations](Analysis/ActualBGSTBExcessIncrements.lean)

**Exact dyadic endpoint criterion.** At height $T_j=2^j$, put $s_j=1/2+1/(2j\log 2)$, $h_j=s_j-s_{j+1}$, and $\Delta_j=W_{T_j}(s_{j+1})-W_{T_j}(s_j)$. The inclusive count $F(T)=N_+(1/2+1/(2\log T),T)$ satisfies $F(T)=o(T/e)$ exactly when $\Delta_j=o(2^j/j^2)$. The unconditional sandwich is $h_jF(2^j)\le\Delta_j\le h_jF(2^{j+1})$. A sufficient condition is $W_T(1/2+1/(4\log T))=o(T/\log T)$. The total count gives $\Delta_j=O(2^j/j)$, and the Ingham cutoff bounds the far contribution by $O(2^j/j^3)$. The required little-o bound for the remaining near contribution is open. [Dyadic endpoint proof](Analysis/ActualBGSTBDyadicEndpoint.lean)

**Signed integral for the fixed dyadic increment.** Write $T=2^j$, $L=\log T$ and $h_j=s_j-s_{j+1}$. Regular adjacent lines and a common upper height can be chosen to retain exactly the original inclusive cutoff. Their signed vertical log difference is $2\pi\Delta_j+O(1/j)$, with one fixed bottom height. For any $g_j\to\infty$, a uniform Selberg slope $A>0$ gives a count of order $T e^{-g_j}$ above $1/2+(\log L+g_j)/(A L)$. The corresponding contribution above the larger of that threshold and $s_j$ is $o(2^j/j^2)$. The fixed slopes $0<A<8/7$ are furnished by Conrey–Baluyot in the literature and are explicit density premises in Lean. At $s_j$ the ratio of the width-weighted Selberg envelope with unit constant to $2^j/j^2$ is $e^{-A/2}j^2/[2(j+1)]$. Decay of the signed integral, equivalently decay of the remaining near-line sum, is open. [Lean proofs](Analysis/ActualBGSTBDyadicSignedLog.lean)

**Ingham localization of both open differences.** At height $U$ put $L=\log U$, $\ell=\log L$, $p=[2(1-a)L-3\ell]/(L+\ell)$ and $v=(3-2p)/(3-p)$. For $L\ge1$ the actual count satisfies $N_+(v,U)\ll U^{2(1-a)}/L$, uniformly for $a\ge1/2$. In an increment from $a$ to $s$ the summands with $\beta\ge\max(s,v)$ contribute exactly $(s-a)N_+(\max(s,v),U)$. For the doubled-height edge use $U=2T$ and price the count at $a=1/2$. This gives $v=1/2+3\ell/(L+3\ell)$ and a far contribution of order $O(T/(\log T)^3)$. Every grid cell gains the same relative factor $1/\log T$ on its far contribution. **Open** are the equivalent little-o estimates for the remaining sums below these cutoffs. An edge estimate would also settle every fixed finite initial portion of the grid. With a supplied positive Selberg slope $A$, the joint cutoff is the smaller of $v$ and $1/2+[2(a-1/2)+2\ell/L]/A$. [Lean proof](Analysis/ActualBGSTBInghamLocalization.lean)

**Signed vertical integrals for the actual zeta function.** Set $V_{H,T}(a)=\int_H^T\log|\zeta(a+it)|\,dt$. Subtracting adjacent Littlewood rectangles with a common right side at 2 leaves $V_{H,T}(a)-V_{H,T}(s)$ and the two horizontal argument integrals over $[a,s]$. The Backlund crossing bound makes their sum $O((s-a)(1+\log T))$. The same order covers the cumulative increment after including the finite initial segment at fixed $H\ge4$. On regular contours the error is $o((s-a)T^{2(1-a)})$ uniformly for $1/2\le a\le b<1$, with a single threshold before both abscissae. For arbitrary upper heights and $1/2<a\le s<2$, an arbitrarily small outward perturbation gives an upper bound for the original inclusive increment, using one fixed $4<H<5$. The signed vertical integral itself still needs a little-o upper estimate at the doubled-height edge and on the interior grid. [Vertical logarithms](Analysis/ActualBGSTBVerticalLog.lean) · [Regular contours](Analysis/ActualBGSTBRegularContours.lean)

**Open.** Strong density for the actual zeros requires $E_{2T}(s_{2T})-E_{2T}(s_T)=o(T/(\log T)^2)$ and $E_T(a)-E_T(a+w_T)=o(w_T T^{2(1-a)})$ uniformly over those grid points. The equivalence retains one height threshold after the tolerance and before the grid index. BGSTB Theorem 3 uses the resulting estimate for $b>25/32$. The conditional theorem `bgstbStripDensity_iff_short_grid_of_lewko` allows the grid to stop at any fixed $3/4<c\le b\le1$. Lewko's density estimate, Huxley's estimate and Bellotti's zero-free input are explicit premises in that theorem. [BGSTB, Theorem 3 and §6](https://arxiv.org/abs/2306.04799)

The [joint proof](RH/JointInghamSelbergBounds.md) compares the two profiles for the same inclusive zero count, quantifies the moving critical-line window and bounds selected shifts in the actual middle-coefficient second moment. The remaining signed sum is the full-inverse obligation.

The Lean modules [JointDensityEnvelope](Analysis/JointDensityEnvelope.lean), [CurvedSelbergGain](Analysis/CurvedSelbergGain.lean), [InclusiveCriticalLineDensity](Analysis/InclusiveCriticalLineDensity.lean) and [MiddleShiftMoment](Analysis/MiddleShiftMoment.lean) record the proved implications and identify external analytic inputs in their statements.

The [centered Fourier expansion](Analysis/MiddleBlockFourier.lean) identifies each signed pair of physical middle coefficients at frequency log(m/n) for the critical-line mollifier. Subtraction of the weight's interval mean kills every diagonal entry. Linear growth of the mixed energy is equivalent to a signed upper bound on the complementary pairs under the stated coefficient and selected-pair budgets. The uniform estimate on the complementary sum is open. For any partition of the coefficient indices, the full-weight middle energy equals the total packet energy plus the signed sum between distinct packets. The tapered Möbius inverse satisfies this identity for every finite middle block.

**Conditional research reduction.** [The Lewko–Bellotti right-strip family](Analysis/ActualLewkoBellottiBand.lean) gives one height and one constant for all abscissae on each fixed interval from b to 1, where 3/4 < b < 1. For c > 3/(2b) and k > 0 the count is bounded by a constant times the maximum of 1 and T to the power c(1−σ)−kw(T). At k = c the zero-free count removes the floor. **Open** as local Lean providers are Lewko's registered density estimate, Huxley's estimate and Bellotti's bounded window count. The floor-free conclusion also requires Bellotti's zero-free cap.

### Exponential horizontal moments at the moving edge

Write $A=\mathrm{bellottiAbscissa}(T)$, $w=1-A$, $L=\log T$ and $y=L(A-\beta)$. The inclusive right strip uses $\beta\ge b$ and $0<\gamma\le T$, with one index per analytic multiplicity. For a finite set of copies with $R\le y\le Y$, the exact layer cake retains the term $e^{-aY}F(Y)$. If $F(t)\le C e^{ct}$ and $0\le c<a$, its sum is at most $Ca/(a-c)e^{-(a-c)R}$. Reflection across the critical line gives exactly twice the right-strip sum for any signed test at the folded abscissa $1/2+|\beta-1/2|$, provided $b>1/2$. [Finite layer cake](Analysis/FiniteEdgeMass.lean) · [Reflection and test comparisons](Analysis/ActualEdgeReflection.lean)

**Conditional research reduction.** For fixed $3/4<b<1$ and $3/(2b)<c<a$, the normalized right-strip sum of $T^{a(\beta-1/2)}$ is bounded by a constant times $T^{a/2-1}e^{-awL}/L$. The same constant works at every radius $R\ge0$ with the additional factor $e^{-(a-c)R}$ when the test keeps $y>R$. At radius zero the test includes the entire strip. The cap puts every actual right copy strictly below $A$. The previous slope-two estimate is the $a=2$, $R=0$ case. [Actual normalized moments](Analysis/ActualBellottiEdgeMoment.lean)

**Separate endpoint.** Ford's published near-one estimate has exponent $58.05(1-\sigma)^{3/2}$ and logarithmic power 15 on $[0.9,1]$, with inclusive real-part and absolute-height cutoffs. On $b=0.9999$ the effective coefficient is at most $0.5805$, so $c=1$ and $a=3/2$ give $T^{-1/4} e^{-3wL/2-R/2}/L$. The general threshold is $B\sqrt{1-b}<c<a$ for a near-unity density with coefficient $B$. Tao–Trudgian–Yang's Theorem 50 gives $3/(10\sigma-7)$ at each fixed $\sigma>7/10$. A finite mesh below $0.9999$ extends the endpoint to every fixed $b>0.9$ with a strip-dependent $c<3/2$. Since $3/(10b-7)<3/(2b)$ above $b=7/8$, this alternative density input also lowers the threshold for general weights there. At $b=0.9$ the shoulder margin for $a=3/2$ vanishes. For $3/4<b\le0.9$ the Lewko route alone gives a weaker endpoint consequence. Use a fixed comparison weight $a'>c>3/(2b)$ and $d\ge b-1/2$ to obtain $O(T^{-1/4+(a'-3/2)(1-b)}e^{-a'wL-(a'-c)R}/L)$ at weight $3/2$. [Near-unity transfer](Analysis/ActualBellottiNearUnityEdge.lean) · [Compact shoulder](Analysis/ActualTTYEdgeShoulder.lean) · [Ford, §1(iii)](https://doi.org/10.1112/S0024611502013655) · [Tao–Trudgian–Yang, Definition 37 and Theorem 50](https://doi.org/10.1090/mcom/4138)

**Analytic inputs.** The Lewko branch uses the positive gap $\delta=b-3/4$ and a fixed $\varepsilon>0$ on its compact shoulder, with one constant preceding abscissa and height. Cook's Lemma 3 gives Huxley's uniform estimate with logarithmic power 44 on $[3/4,1]$. Bellotti's cap uses the asymptotic constant $48.0718$. Her Theorem 1.2 bounds the count on each fixed multiple of the VK width. The endpoint argument picks that multiple before increasing $T$, and uses a separate constant for each of finitely many shoulder abscissae. **Open** as local providers are Lewko, Huxley, Ford, Tao–Trudgian–Yang and the two Bellotti inputs, as applicable to each theorem. [Pinned Lewko solution](https://github.com/mrklwk/zeta-density-39-over-17-lean/blob/ee2a8a32be49a4f73c7386e9dffdea24d7e3d8c0/lean/Solution.lean) · [Cook, Lemma 3](https://doi.org/10.1017/S0017089500003700) · [Bellotti's zero-free region](https://arxiv.org/abs/2306.10680) · [Bellotti's bounded edge](https://doi.org/10.1112/blms.70442)

**Consumers and open obligations.** Set $d=|\beta-1/2|$. The far contribution to an Ingham polynomial tilt $d^k e^{vd}$ inherits $2^{-k}e^{-(aL-v)(b-1/2)}$ for $v\le aL$. For Landau's $\cosh(ud)-1$ and the FMZ Taylor remainder after degree $2J$, the corresponding factor is $(|u|/v)^{2J+2}e^{-(aL-v)(b-1/2)}$ for $0<v\le aL$, $|u|\le v$. Both comparisons preserve a nonnegative localization mask. The slope-two Selberg count on $[1/2,b]$, the near-line Ingham tangent, and the near part of the signed Landau/FMZ correction have their own hypotheses. The full inverse still needs a one-sided $O(S)$ estimate for the signed middle contribution, equivalently a linear critical-line second-moment budget after the controlled blocks have been removed. [Joint density and detector obligations](RH/JointInghamSelbergBounds.md) · [Full-inverse reduction](RH/DyadicInverseDetectorEndpoint.md)

## The long inverse in the slope-two detector

**Finite large values for the quartic detector.** For $J_S=[2S/3,3S]$ and $K=S^{3/10}$, the [finite-range estimates](Analysis/QuarticDetectorWeakTail.lean) control the first moment above $K$ by $(3A+B)S/K$, given a weak-square constant $A$ through $K^2$ and a four-thirds moment at most $BS$. Testing only $z=2^j\le K^2$ changes the distribution constant by at most a factor of four. The test and physical bounds are required only at heights $S=2^n$. Two adjacent windows at these heights cover any window $(T/2,T]$. The [actual middle detector](Analysis/ActualSlopeTwoFiniteLargeValues.lean) normalizes with the same finite Dirichlet inverse, uses the physical interval, and converts the quartic cost to the one-log count under its regular-edge comparison and the far-strip inputs. At the moving endpoint, reflection and the cumulative count directly give the eventual upper bound $T\log T/e$ with coefficient one.

**Shorter test for the tapered inverse.** The [fourth-moment proof](Analysis/TaperedMiddleLargeValues.lean) gives $\int_{J_S}|g|^4\ll_\lambda S^{3.01}$ for the whole middle of the normalized taper of length at most $S^{0.001}$, with a fixed positive plateau exponent. For the same one-log count it now suffices to check weak-square bounds at dyadic amplitudes through $S^{0.535}$. **Open** is the uniform level bound for these actual coefficients. The [signed Littlewood rectangle](Analysis/QuarticInverseDetectorRectangle.lean) retains exact zeta and multiplier orders. Its physical Perron boundary estimate remains an explicit paper input. BGSTB (6.5), specialized at $\eta=3/160$, supplies the far-strip estimate in the literature, or the Lean assembly accepts the named Lewko, Huxley and Bellotti inputs. The stronger endpoint $o(T/e)$ remains open.

**Unconditional coefficient theorem.** For a normalized mollifier supported through D, the [middle convolution](Analysis/DyadicInverseMiddleCoefficients.lean) constructs the Dirichlet inverse q of ζ ∗ m and proves m ∗ q = μ. Restricting this same q to U < e ≤ R gives product coefficients equal to μ(n) on D U < n ≤ R and zero for n ≤ U or n > D R. The finite divisor-pair formula also applies at both interfaces. With R = S − H, the uniform time-integrated middle estimate remains open.

**Unconditional arithmetic support.** At every positive D-rough index, meaning an index whose only divisor through D is 1, the same middle product is exactly the restricted Möbius coefficient. In particular q(p) = −1 for primes p > D. If p² divides n for a prime p > D then q(n) and the middle product both vanish, even in the two interface intervals. The unrestricted inverse prefix through R gives Möbius coefficients in its product with m for every n ≤ R.

**Conditional research reduction.** The [centered-weight identity](Analysis/DyadicInverseWeightedMoment.lean) expresses the full-detector obligation as a one-sided signed covariance on the middle coefficients, assuming the removed blocks and separate means have linear budgets. The finite Dirichlet-block estimate retains the Montgomery–Vaughan error with constant 52. The partition estimate controls weighted energy by local weight mass and variation. **Open** is the required upper bound for the actual signed covariance, or the weaker middle-block large-values criterion.

**Conditional research reduction.** The [inverse detector proof](RH/DyadicInverseDetectorEndpoint.md) removes the prefix through any fixed exponent κ with κ+ν<207/389 using Pascadi's preprint, or κ+ν<17/33 using the published Bettin–Chandee–Radziwiłł theorem. Shiu’s coefficient estimates and Bourgain–Watt’s local zeta mean square also control the terminal block of length S^h for h<1−(1273/4053+ν)/2. The arithmetic main term is bounded even at full length on paper. Lean records the [finite energy](Analysis/DyadicInverseConvolution.lean), [prefix and tail equivalence](Analysis/DyadicInversePrefix.lean), [signed log-gcd budget](Analysis/DyadicTwistGcdBudget.lean), [quartic weak-tail inequality](Analysis/QuarticDetectorWeakTail.lean) and [compact-to-full strip transfer](Analysis/ActualSlopeTwoCompactDetector.lean). **Open** is the actual middle-coefficient large-values estimate, or the strong mixed second moment itself. The published far-strip route takes b>25/32, and the transfer with explicit Lewko, Huxley and zero-free inputs takes b>3/4. The physical twisted moment and Perron–Littlewood applications are paper deductions. The one-log conclusion at the moving endpoint has scale T log(T)/e.

### Cumulative horizontal excess at slope two

Let $L=\log T$ and $W_T(v)=\sum_{0<\gamma\le T}m_\rho(\beta-v)_+$. The full-strip one-log count $N_+(\sigma,T)\ll L T^{2(1-\sigma)}$ is equivalent to $W_T(v)\ll T^{2(1-v)}-1$ uniformly on $[1/2,1]$. Integration gives the excess constant $C/2$ from a count constant $C$. Given an excess constant $D$, the shift $v=\sigma-1/L$ gives $N_+(\sigma,T)\le D L(e^2T^{2(1-\sigma)}-1)$ for $\sigma\ge 1/2+1/L$. The total count controls the rest of the strip. Establishing the uniform bound for the actual zeros remains open. [Lean equivalence](Analysis/ActualSelbergNearExcessCriterion.lean)

## Selberg slope two and the moving endpoint of the 61.7% paper

**Conditional research reduction.** For fixed `b > 25/32` and `k > 0`,
`rightInclusiveCount_bellotti_floor` gives a uniform count of order
`max(1, T^{2(1−σ)−kw})`, with `w = 1 − bellottiAbscissa T`. At `k = 2`,
`rightInclusiveCount_full_bellotti_width` removes the constant floor. **Open** as Lean providers are `TaoBourgainFarDensityHypothesis`, `HuxleyDensityHypothesis`, `BellottiBoundedEdgeCount`, and, for the second theorem, `BellottiKorobovVinogradovCount`.
[Inclusive far-strip proofs](Analysis/ActualBellottiDensityBand.lean) · [Bellotti, Theorem 1.2](https://doi.org/10.1112/blms.70442)

Let \(L=\log T\) and \(\sigma_0=1/2+1/(2L)\). In the arXiv version of Baluyot–Goldston–Suriajaya–Turnage-Butterbaugh, Theorem 3 assumes a uniform little-\(o\) bound for the inclusive, multiplicity-weighted count starting at \(\sigma_0\). For scaled displacement \(d\), the exact comparison power is \(T^{2(1-(1/2+d/L))}=T e^{-2d}\). At \(d=1/2\) the power is \(T/e\).

- **Conditional research reduction.** Under the strip hypothesis with any fixed upper cutoff \(b>1/2\), the endpoint count is \(o(T/e)\), \(o(N(T)/L)\), and \(o(N(T)/e)\). The unconditional Riemann–von Mangoldt lower bound gives the changes of normalization. A signed pair remainder of size \(o(TL)\), as in the paper's (6.3) for Lemma 7, likewise has size \(o(N(T)/e)\). The latter declaration takes the pair-remainder estimate as its premise. [Endpoint identities and normalizations](Analysis/ActualBGSTBDensity.lean) · [Theorem 3 and Lemma 7](https://arxiv.org/abs/2306.04799)
- **Conditional research reduction.** With a fixed overlap \(b>25/32\), the short-strip hypothesis and the three named far-strip inputs imply uniform \(o(T^{2(1-\sigma)})\) through \(\sigma=1\). The total count on \([1/2,\sigma_0]\) then gives \(\mathrm{UniformSelbergDensity}(2)\) on the entire closed half strip, with one logarithm. **Open** as Lean providers are the moving-strip hypothesis, `TaoBourgainFarDensityHypothesis`, `HuxleyDensityHypothesis`, and `BellottiKorobovVinogradovCount`. [Far-strip proof](Analysis/ActualSelbergSlopeTwo.lean)
- **Conditional research reduction.** The thin box in Theorem 2 at all sufficiently large heights gives the full moving-strip estimate and slope two by itself. For \(\sigma_0\le\sigma\le3/4\) all contributing zeros have height at most \(T^{3/8}\). For \(\sigma\ge3/4\), testing the box at each zero's own height leaves a fixed finite head whose largest real part is strictly below one. The same hypothesis is equivalent to the one-sided closed lower edge at every sufficiently large real height. For a zero with strict lower height cutoff, increase the height slightly to tighten the edge, then reflect at the same ordinate. **Open** is the thin-box hypothesis for actual zeros. Reflection gives the entire count outside the open box as twice the right inclusive count at positive half-width. Under Theorem 3 this is little-o of the height divided by Euler’s number. Under Theorem 2 there is also a finite upper bound by the initial count at height \(T^{3/8}\). [Thin-box proof](Analysis/ActualBGSTBThinBox.lean)

The Selberg comparison in (1.7) has a different normalization from the strong-density hypothesis (1.6). At the moving endpoint, the one-logarithm majorant divided by \(N(T)/e\) tends to \(2\pi e^{1-a/2}>0\) for every fixed \(a\). With the extra denominator \(\sqrt{\log\log T}\) the endpoint estimate implies \(o(N(T)/e)\). **Open** is a provider for this conjectural saving at the moving endpoint. [Exact limit and saving](Analysis/ActualSelbergEndpointSaving.lean)

The simple-zero step uses the complex diagonal \(M_2(T)=\sum_{\rho\text{ distinct}}m(\rho)^2\). Lean proves \(2N(T)\le N_s(T)+M_2(T)\) unconditionally. **Conditional research reduction.** If \(k M_2(T)\le A(T)-S(T)\), \(A(T)/N(T)\to a\), \(S(T)=o(N(T)/e)\), and \(a<(2-p)k\) with \(k>0\), the actual simple fraction eventually exceeds \(p\). In the paper \(k=2\pi K(0)\) and its tested constant permits \(p=617/1000\). **Open** as Lean providers are the actual tested-sum evaluation, its analytic-diagonal domination, the signed-pair remainder estimate and the numerical threshold for this kernel. [Multiplicity and proportion proof](Analysis/BGSTBSimpleProportion.lean) · [BGSTB, Sections 5–7](https://arxiv.org/abs/2306.04799)

## Curved Ingham slopes and the one-logarithm Selberg transition

Write \(L=\log T\), \(\ell=\log L\), \(d=\sigma-1/2\), and \(r(d)=4d/(3-2d)\). Counts include each analytic zero occurrence with real part at least \(\sigma\). The actual density input is \(\ll T^{1-r(d)}L^{3-r(d)}\).

- `ingham_low_price`, `ingham_middle_price`, and `ingham_high_price` give the least intercept \(b\) for \(a d\le r(d)+b\) throughout \(0\le d\le1/2\). It is zero for \(a\le4/3\), \(3a/2+2-2\sqrt{3a}\) for \(4/3\le a\le3\), and \(a/2-1\) for \(a\ge3\). `exists_ingham_priced_density` retains the complete factor \(\exp((L+\ell)(b-ad))\).
- `eventually_ingham_substrip_one_log` gives \(N(1/2+d,T)\ll T^{1-ad}L\) on \(d_0\le d\le1/2\) for every fixed \(0<d_0\le1/2\) and \(a<4/(3-2d_0)\).
- `tendsto_tilted_moment_loglog_window` gives \(T^{-1}\sum_{\rho} |\beta-1/2|^{p+1}\exp(v_T|\beta-1/2|)\to0\) if \(p\ge7\), \(0\le c<(4/3)\sqrt{p-6}\), and eventually \(0\le v_T\le(4/3)L+c\sqrt{L\ell}\).
- `ingham_one_log_iff_transition_displacement` gives the exact comparison of the Ingham majorant with \(T^{1-ad}L\) at \(T>e,\ a>0\). The comparison holds precisely when \(2aLd^2+((4-3a)L+8\ell)d-6\ell\ge0\). `exists_actual_selberg_above_transition` transfers this to actual counts with an absolute constant. For any fixed \(M\), `uniformSelbergDensity_iff_exact_transition` reduces the global slope to the band \(M/L<d<d_T(a)\), where \(d_T(a)\) is the positive root.
- At the fixed abscissa \(\sigma=5/6\), `one_log_five_sixths_of_far_density` gives every \(a<21/10\) from the repository's `TaoBourgainFarDensityHypothesis`. The published table gives \(q=3/10\) there. **Open in Lean** is a provider for the fixed-abscissa literature estimate. [Zero-density exponent table](https://teorth.github.io/expdb/blueprint/zero-density-chapter.html)

- **Conditional research reduction.** `dyadic_one_log_curved_density` gives \(N(\sigma,T)\ll_\eta T^{\max(\eta,3(1-\sigma)/(2-\sigma))}L\) for every fixed \(\eta>0\). `dyadic_one_log_moving_selberg` yields the full-strip one-log slope \(4/3+c/\sqrt L\) with prefactor \(\exp(9c^2/32)\). `dyadic_one_log_priced_density` retains the exact height price and one logarithm wherever the resulting height exponent is at least a fixed positive number. `dyadic_one_log_tilted_moment_loglog` gives the same growing critical tilt for \(p\ge3\) and \(c<(4/3)\sqrt{p-2}\). **Open in Lean** is a provider for `DyadicInghamOneLog`. The dyadic case of rStation Paper 184, Theorem 1, supplies the written input. The detector and zero-free-cap formalizations keep their analytic hypotheses explicit. In the detector's Hölder step the exponents are 4 for the mollified zeta factor and 2 for the finite inverse on an actual dyadic height interval. To reach slope 3/2 by this same step, one sufficient replacement is a uniform sixth moment for the mollified factor. Another is a uniform moment of order 12/5 for the finite inverse together with the existing fourth moment. Either replacement must hold with the detector's coefficient-gap construction.

[Ingham slopes and moments](Analysis/ActualInghamSlopeFrontier.lean) · [Actual Selberg transition](Analysis/ActualSelbergCurvedFrontier.lean) · [Chourasiya and Simonič, Theorem 1](https://arxiv.org/abs/2507.15184) · [Dyadic fourth-moment input](https://rstation.ai/problems/riemann_hypothesis/papers/184/v1)

The declaration `RiemannResearch.Analysis.ActualZeroOrdinate.inghamDensityBound`
in [ActualInghamDensityBound.lean](Analysis/ActualInghamDensityBound.lean) proves
the uniform, inclusive, multiplicity-weighted statement
`ActualZeroOrdinate.InghamDensityBound`. Write
\[
  q(\sigma)=\frac{3(1-\sigma)}{2-\sigma}.
\]
The stronger declaration `exists_ingham_density_log_profile` supplies a single
constant and threshold, uniform for every real height above the threshold and
every \(1/2\le\sigma\le1\), such that
\[
  N(\sigma,T)\le C(T/\log T)^{q(\sigma)}(\log T)^5
  = C T^{q(\sigma)}(\log T)^{5-q(\sigma)} .
\]
The count includes every copy of a nontrivial zero with
\(0<\Im\rho\le T\) and \(\Re\rho\ge\sigma\). The theorem uses the actual
zeta function and its finite Möbius mollifier. All moment and zero-count
inputs in the proof have unconditional Lean declarations.

The declaration `exists_ingham_density_all_heights` absorbs the finite
initial range and combines the result with the total count. For every real
height \(T\ge2\) and every \(1/2\le\sigma\le1\), one positive constant gives
\[
  N(\sigma,T)\le C\min\{T\log T,\;T^{q(\sigma)}(\log T)^{5-q(\sigma)}\}.
\]
At \(\sigma=3/4\), the density term is \(T^{3/5}(\log T)^{22/5}\).

## Proof

Let \(F_X(s)=\zeta(s)\sum_{n\le X}\mu(n)n^{-s}-1\), \(X=\lceil T\rceil\),
\(d=1/\log X\), \(Y=T/\log T\), and
\(L=3\log Y/[2(2-\sigma)]\). At a zeta zero, \(F_X(\rho)=-1\).
The exact normalized, positively oriented rectangle integral of
\[
  F_X(s)\frac{\exp(L(s-1/2)+(s-\rho)^2)}{s-\rho}
\]
is \(-\exp(L(\rho-1/2))\). The vertical sides lie at \(1/2\) and \(1+d\);
the horizontal sides lie at heights 1 and \(2T\). The source identity
`cauchyDetector_rectangle` retains all four signed integrals.

1. The actual left endpoint is
   \(\int_0^{2T}|F_X(1/2+it)|^{4/3}\,dt\ll T(\log T)^2\).
   It follows from the zeta fourth moment and the mollifier second moment.
   The moving right endpoint in
   [ActualInghamRightMoment.lean](Analysis/ActualInghamRightMoment.lean)
   gives \(\int_1^{2T}|F_X(1+d+it)|^2\,dt\ll(\log T)^3\).
2. If \(r\ge d>0\), \(U\ge0\), and \(1\le p\le2\), splitting at
   \(U=d/r\) gives \(U/r\le U^p/d+d/r^2\).
   On a vertical edge the complement is bounded by the Poisson kernel
   \(d/(d^2+(t-\Im\rho)^2)\). Its interval integral is exactly an arctangent
   difference and is at most \(\pi\). Thus either endpoint moment costs
   just \(1/d\). The Gaussian factor supplies the common integrable weight
   \(1/(1+(t-\Im\rho)^2)\).
3. For \(1+4\log T<\Im\rho\le T\), Gaussian decay bounds each horizontal
   edge after normalization by \(1/8\). The low ordinates contribute
   \(O((\log T)^2)\) via the actual total zero count. If
   \(\sigma-1/2<d\), total counting alone suffices.
4. The local multiplicity bound makes the sum of the common weights over
   the zero copies at most \(C\log(T+3)\). The precise tilt identities are
   \[
     Ye^{(4/3)L(1/2-\sigma)}=Y^{q(\sigma)},\qquad
     e^{2L(1-\sigma)}=Y^{q(\sigma)}.
   \]
   The additional right-line shift costs a bounded factor since \(Ld\le2\).
   Including the moment, inverse separation, and local count, the left side
   contributes \(O(Te^{(4/3)L(1/2-\sigma)}(\log T)^4)\)
   and the right side contributes \(O(e^{2L(1-\sigma)}(\log T)^5)\).
   Both have the claimed order.

## Related estimates

The sharper Gabriel–Littlewood profile has logarithmic exponent at most
three. At distance $b=(3/2)\log\log T/\log T$, the exponential factor
absorbs the surplus two powers over the total-count scale. The squared
excess $(|\beta-1/2|-b)_+^2$ then sums to $O(T/\log T)$. Keeping the
actual Riemann–von Mangoldt leading count in the complementary bound
gives the unconditional estimate
\[
  \limsup_{T\to\infty}\frac{E(T)}{T(\log\log T)^2/\log T}
  \le \frac{9}{8\pi}.
\]
See `eventually_horizontalEnergy_ratio_le_ingham` in
[ActualZeroInghamHorizontalEnergy.lean](Analysis/ActualZeroInghamHorizontalEnergy.lean).

For the count-normalized moments, put \(X_\rho=\Re\rho-\tfrac12\),
\(M_k(T)=N(T)^{-1}\sum_{0<\Im\rho\le T}|X_\rho|^k\), and
\(s_T=\log\log T/\log T\). Counting the central strip only on its off-line
copies gives, for each fixed positive integer \(k\),
\[
   \limsup_{T\to\infty} M_k(T)/s_T^k \le (3/2)^k/3,
   \qquad M_k(T)\longrightarrow 0.
\]
In particular \(M_2=E(T)/N(T)\). The squared, cubed and fourth powers of
the per-copy energy \(X_\rho^2\) have respective means \(M_4,M_6,M_8\).
Reflection makes every signed odd moment vanish at finite height, even
with an arbitrary real ordinate weight. At order two, Riemann–von Mangoldt
converts the improved coefficient \(3/4\) into \(3/(8\pi)\) in the
preceding height normalization. The proof uses the checked Ingham envelope
and the checked two-thirds critical-line theorem. It retains the finite
Mellin tail identity and bounds the positive excess using Euler's gamma
integral. [Displacement moments](Analysis/ActualZeroDisplacementMoments.lean)

The joint empirical law of the ordinate modulo \(2\pi\) and \(X_\rho\)
converges to angular Haar measure pushed forward under \(t\mapsto(t,0)\).
The horizontal marginal converges weakly to \(\delta_0\).
The infinite prime-torus word-character law and each fixed Hilbert-orbit
pushforward now use this unconditional second-moment input. Their
former full-strip Selberg hypothesis has been discharged.
[Infinite prime torus](Analysis/ActualInfinitePrimeTorus.lean) · [Joint law and Lipschitz coupling](Analysis/ActualZeroAngleDisplacementLaw.lean)

For the zero-label DPP, give each selected label with inclusion probability
\(\pi_i\) the signed weight \(X_i|X_i|^p/\sqrt{\pi_i}\), and call its sum
\(H_p\). Reflection centres every ordinate fibre. For each dictionary and
cutoff, \(\mathbb E[H_p H_r]/N(T)=M_{p+r+2}(T)\). The weighted identity
allows moving bounded ordinate tests and gives both Fourier quadratures at
a difference frequency. [DPP moments](Analysis/ZeroDPPHorizontalVariance.lean)

**Conditional research reduction.** The classical single-logarithm
Selberg estimate gives \(M_k(T)\ll_k(\log T)^{-k}\).
The finite bound in Lean is
\(M_k(T)(a\log T)^k\le 2C\,T\log T\,k!/N(T)\).
The positive-exponent full-strip provider for the actual zeros remains
open in Lean. [Ford–Zaharescu, Lemma 2](https://arxiv.org/abs/math/0405459)

The away-line Selberg transfer in
[ActualSelbergIngham.lean](Analysis/ActualSelbergIngham.lean) now has its
Ingham hypothesis supplied. The unconditional corollary
`exists_selberg_far_windows_on_fixed_strip` gives a single logarithm for
all \(\sigma\ge1/2+\eta\) in the half strip and every fixed slope
\(a<4/(3-2\eta)\), with \(0<\eta\le1/2\). The separate near-line Conrey–Baluyot dyadic
mollified moment for lengths cofinal below \(T^{4/7}\) stays open in Z03.
The dyadic and Gaussian cofinal theorems in
[ActualConreyBaluyotDensity.lean](Analysis/ActualConreyBaluyotDensity.lean)
now take only their respective near-line moment input.
The preceding proof records the original three-logarithm endpoint. The following refinements use the sharp right-line moment.

[Chourasiya and Simonič](https://arxiv.org/abs/2507.15184) state the
classical Ingham bound and prove an explicit estimate with log exponent
\((7-5\sigma)/(2-\sigma)\). This source supports the analytic context and
the moment orders. The Lean proof above counts via individual Cauchy
rectangles and uses its own constants.

## Sharp right edge and Gabriel interpolation

Write \(F_X(s)=\zeta(s)M_X(s)-1\), where \(M_X(s)=\sum_{n\le X}\mu(n)n^{-s}\).
For each fixed \(\delta>0\), all integers \(X\ge2\), all real \(H\le T\), and
\(\beta=1+\delta/\log X\), the actual right-line error satisfies
\[
   \int_H^T |F_X(\beta+it)|^2\,dt
   \le C_\delta\bigl((T-H)/X+\log X\bigr).
\]
The cutoff and both interval endpoints are uniform. The complementary-divisor
estimate bounds the diagonal by an absolute constant divided by \(X\).
[Sharp interval estimate](Analysis/ActualInghamSharpLength.lean)
· [Complementary-divisor argument](Analysis/ActualInghamComplementaryDiagonal.lean)
· [One-log Gaussian endpoint with its full \(\Gamma(3/2)\) term](Analysis/ActualInghamSharpEndpoint.lean)

On \(\Re s>1\) the error is the tail with the actual truncated Möbius divisor
coefficients \(a_X(n)=\sum_{d\mid n,\ d\le X}\mu(d)\).
For \(\tau>1\), its exact squared coefficient sum is
\[
   \sum_{n>X} a_X(n)^2 n^{-\tau}
   =\zeta(\tau) S_X(\tau)-1,\qquad
   S_X(\tau)=\sum_{d,e\le X}\mu(d)\mu(e)[d,e]^{-\tau}.
\]
The signed off-diagonal mean-square error is bounded on both sides by 52
times the weighted coefficient sum. The totient expansion and uniform
coprime Möbius estimate give \(S_X(1)\le K\) with absolute \(K\).
The prime-by-prime comparison gives
\(S_X(1+b/\log X)\le e^{4b} S_X(1)\) for \(b\ge0\). These inputs all have
Lean proofs. [Coefficient identity](Analysis/ActualInghamMobiusCoefficients.lean)
· [Signed mean square](Analysis/ActualInghamSharpRightMoment.lean)
· [Totient expansion](Analysis/MobiusLCMTotientExpansion.lean)
· [Moving-line comparison](Analysis/ActualMobiusLCMTransport.lean)

The theorem `actual_gabriel_moving_window` proves the analytic mixed-norm
inequality for the pole-removed, Gaussian-damped actual error on the strip
from \(1/2\) to \(\beta\). The observation exponent is \(p=4/(3-\theta)\) at
\(\sigma=(1-\theta)/2+\theta\beta\), \(0\le\theta\le1\). It retains the
factor \(e^{b(\sigma^2-T^2)}(1-1/H)\), positive for \(H>1\). The theorem
`exists_actual_gabriel_sharp_window` supplies the two-log critical-line
and one-log right-line Gaussian budgets together, for \(2\le X\le T\) and
\(1\le H\le T\). Its constants are uniform in the window and interpolation
position. [Full strip theorem](Analysis/ActualInghamGabrielMovingWindow.lean)
· [Both endpoint estimates](Analysis/ActualInghamGabrielSharp.lean)

If \(2\le X\le T\le DX\) and \(2\le H\le T\), set
\(\theta=(\sigma-1/2)/(\beta-1/2)\) and
\(q_\theta=3(1-\theta)/(3-\theta)\). For every \(1/2\le\sigma\le1\),
the undamped actual moment then satisfies
\[
 \int_H^T |F_X(\sigma+it)|^{4/(3-\theta)}\,dt
 \le C_{\delta,D}\,T^{q_\theta}(\log T)^{1+q_\theta}.
\]
[Comparable-cutoff Gabriel moment](Analysis/ActualInghamGabrielComparable.lean)

## Inclusive zero counting

The actual Gabriel–Littlewood argument gives, uniformly for all \(T\ge2\)
and \(1/2\le\sigma\le1\),
\[
  N(\sigma,T)\le C\min\{T\log T,\;T^{q(\sigma)}(\log T)^{2+q(\sigma)}\}.
\]
The count includes analytic multiplicities at both inclusive upper thresholds.
Here \(2+q(\sigma)=(7-5\sigma)/(2-\sigma)\), the logarithmic exponent
in Chourasiya and Simonič's Theorem 1. The Lean theorem supplies one
existential constant. At \(\sigma=3/4\) the second term is
\(T^{3/5}(\log T)^{13/5}\).

Littlewood's lemma is applied to \(1-F_X^2\) on a single outward-shifted,
zero-free rectangle, with fixed lower height. A Jensen argument bounds
the signed top-minus-bottom horizontal argument integral by
\(O(1+\log(T+2)+\log(X+1))\). The left edge uses the undamped Gabriel
moment. Choosing \(X=\lfloor T\rfloor\) gives a uniform cost for moving
the counting line by at most \(2/\log T\).
[All-height counting theorem](Analysis/ActualInghamLittlewoodDensity.lean)
· [Horizontal argument](Analysis/ActualInghamHorizontalBoundary.lean)
· [Outward rectangle and moment count](Analysis/ActualInghamLittlewoodAssembly.lean)
· [Focused Bazel check](https://app.buildbuddy.io/invocation/035fedd8-2df2-4930-af8a-ec8c8bc885dc)

For every \(T\ge2\) and \(1/2\le\sigma\le1\), the sharp right edge in the
two-edge argument gives a single absolute constant for
\[
   N(\sigma,T)\le C\min\{T\log T,\;T^{q(\sigma)}(\log T)^{3+q(\sigma)}\}.
\]
At \(\sigma=3/4\) the second term is \(T^{3/5}(\log T)^{18/5}\).
[Sharp Cauchy counting theorem](Analysis/ActualInghamSharpDensity.lean)
· [Focused Bazel check](https://app.buildbuddy.io/invocation/10258554-1b74-4bdb-8389-d5213db28ded)

## The independent Selberg estimate

For \(0\le a<4/3\), any fixed \(A\), and \(u=(\sigma-1/2)\log T\), the
uniform one-log Selberg estimate is equivalent to its restriction to
\[
  A<u<\frac{2\log\log T}{4/3-a}.
\]
The dyadic and all-height statements are both available with uniform
constants. [Transition window](Analysis/ActualSelbergTransitionWindow.lean)

[ActualStopLossCharacter.lean](Analysis/ActualStopLossCharacter.lean) identifies
the actual squared displacement and the reflected-character cosh majorant as
weighted integrals of the empirical stop-loss over the full microscopic range.
At \(T\ge1\) both identities keep the exact normalization \(N(T)\). The finite
strike theorem combines any finite collection of Conrey bounds with a uniform
exponential tail obtained from one stronger one-log density slope. Its Conrey
and density inputs are explicit hypotheses.
The integrated positive excess above any measurable pointwise upper
profile tends to zero against the cosh kernel at every scaled frequency
strictly below the available uniform density slope. The Conrey
specialization uses the same named analytic hypotheses.

[ActualZeroLogExcessIntegral.lean](Analysis/ActualZeroLogExcessIntegral.lean)
gives the exact identity
\[
  W_{H,T}(\alpha)=\int_{\alpha}^{1} N_{H,T}(\sigma)\,d\sigma
\]
for \(\alpha\le1\). Both sides count the actual zeros with analytic
multiplicity on \(H<\Im\rho\le T\). The threshold is inclusive.

[ActualSelbergNearExcessCriterion.lean](Analysis/ActualSelbergNearExcessCriterion.lean)
proves `uniformSelbergDensity_iff_truncated_near_excess` for \(0<a\le4/3\).
This is the fixed-strip Z1 condition from the Ingham / Z03 checkpoint
with the Ingham argument supplied by `inghamDensityBound`. The converse
integrates the Selberg profile and retains the upper-endpoint subtraction
before bounding it by zero.

The sharper moving-window theorem
`uniformSelbergDensity_iff_dyadic_transition_logExcess` works for
\(0<a<4/3\) and any fixed \(A\ge0\). At the Z03 exponent \(a=1/4\),
`uniformSelbergDensity_quarter_iff_dyadic_transition_logExcess` gives the
equivalent provider
\[
  W_{T/2,T}(\alpha)\le D T e^{-u/4},
  \qquad A<u<\frac{24}{13}\log\log T,\qquad
  u=(\alpha-\tfrac12)\log T.
\]
Here \(D\ge0\) and the height threshold are uniform, with
\(\alpha\in[1/2,1]\). Recovering the count uses the existing shift
\(1/(a\log T)\), with the lower count cutoff raised to \(A+1/a\).
Baluyot's Theorem 1.2.1 gives the corresponding arithmetic estimate on paper,
since its exponent in these coordinates is twice the mollifier-length
parameter. An unconditional Lean proof of this arithmetic input remains open.

At the arithmetic level the actual Gaussian moment is the signed residue
sum plus the signed vertical integral minus the pole correction, including
both rays. The normalized pole correction is \(O_A(T^{-A})\) for every
fixed \(A\ge0\), uniformly over the padded Gaussian centers. For the full
\(0<a<8/7\) range, the remaining sufficient input is
`UniformGaussianMellinPartsBound` for an admissible \(a\le2\theta<8/7\):
uniformly in the height, center and near-line strip, the real part of
the combined arithmetic terms must be \(\le1+C y^{1-2\sigma}\), with
\(y=T^\theta\). The growing-modulus averaged Kloosterman estimate in
Baluyot's Chapter 3 is an external analytic input. The Lean reduction
retains the cancellation between the two arithmetic contributions.
[Pole estimate](Analysis/ConreyBaluyotGaussianPoleReduction.lean)
· [Exact signed splitting and conditional density theorem](Analysis/ConreyBaluyotRayMellinSeparation.lean)
· [Baluyot, Chapter 3, Lemma 3.1.6 and equation (3.4.61)](https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=183460&itemId=33320)

The declarations `exists_estermannMellin_logRay_majorant` and
`integrable_gaussianEstermannLogMellinKernel` supply the Fubini input for
both outward Gaussian rays. For (x=log r), the shifted Estermann
Mellin kernel on (s=-1/2+it) is bounded in norm by a constant times
((e^{-11x/2}+e^{x/2})/(1+t^2)). The constant is for fixed twist modulus,
shifts and damping scale. The Gaussian in (x) makes the product
integrable. The equality `mollifiedGaussianMoment_eq_swapped_mellin`
retains the full residue sum and the signed pole correction for
(1/2<l<1). At (l=1/2),
`mollifiedGaussianMoment_critical_eq_collision_swapped` assembles the
two double-pole residues with the exchanged remainders and the signed
pole correction in the same finite coefficient array.
The uniform arithmetic bound above remains open.
[Joint domination and exchanged formulas](Analysis/ConreyBaluyotRayMellinFubini.lean)

## Additive moving-line error in the strip

For fixed \(\delta>0\), write \(F_X(s)=\zeta(s)\sum_{n\le X}\mu(n)n^{-s}-1\)
and \(\beta=1+\delta/\log X\). The translated second-moment theorem
`exists_actual_moving_right_error_moment_add_log` bounds the integral over
\([H,T]\) by \(C_\delta((T-H)/X+\log X)\).
Averaging the affine majorant at \(U=Ta\sqrt v\) against \(e^{-v}dv\)
gives the right Gaussian endpoint
\[
 C_\delta\bigl(\log X+\Gamma(3/2)Ta/X\bigr).
\]
The declaration `exists_actual_gabriel_right_endpoint_add_log` proves this
bound and integrability on the complete positive ray.
The declaration `exists_actual_gabriel_sharp_window_add_log` transfers it
to every \(0\le\theta\le1\), \(p=4/(3-\theta)\), and damping \(b>0\)
with right scale \(a=1/(T\sqrt{2b})\). In particular the length term
in the right boundary budget is free of a multiplicative \(\log X\).
[Strip and endpoint proofs](Analysis/ActualInghamGabrielSharp.lean)

For a literature proof with explicit dependence on \(\delta\), put
\(c_X(n)=\sum_{d\mid n,\ d\le X}\mu(d)\). De la Bretèche, Dress and
Tenenbaum prove \(\sum_{n\le y}c_X(n)^2\ll y\), uniformly in \(X,y\).
Partial summation on \(n>X\) at \(s=2\beta\) and \(s=2\beta-1\), followed
by the Montgomery–Vaughan mean-value theorem, bounds the interval moment by
\[
 \ll e^{-2\delta}\bigl((T-H)/X+1+(\log X)/(2\delta)\bigr)
\]
with an absolute implied constant, also for real cutoffs \(X\ge2\).
This dependence on \(\delta\) is a paper refinement.
[Divisor-sum estimate, (1.5)](https://tenenb.perso.math.cnrs.fr/PPP/Sxz.pdf)
· [Dirichlet mean-value estimate, Lemma 10](https://arxiv.org/html/2507.15184v2)

## Verification

The focused Bazel check of the downstream Conrey–Baluyot module passed with the
all-heights estimate and the strengthened cofinal theorems in its imports.
The source includes guarded axiom checks for the classical proposition and both
logarithmic refinements. Each lists propext, Classical.choice, and Quot.sound.
[Focused BuildBuddy record](https://app.buildbuddy.io/invocation/d0388711-1695-4867-b75d-4aeba2bd7db3).
