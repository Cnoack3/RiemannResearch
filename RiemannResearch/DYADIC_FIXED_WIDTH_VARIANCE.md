# Fixed-width number variance and zeta pair correlation

## Finite identities

Let D be the number of zero occurrences in (T,2T], counted with analytic multiplicity, and let L = log(T/(2π))/(2π). Give each ordered pair of different occurrence labels mass 1/D. For its signed unfolded gap u use the triangle (r−|u|)₊ and the closed box 1{|u|≤r}. Denote their sums by F_T(r) and A_T(r). Thus A_T(0) counts other labels at the same ordinate, including reflected off-line partners.

For physical width w = r/L let V and m be the variance and mean for a uniformly sampled starting height. Let E be the signed difference of the factorial counts on the endpoint strips as defined in `DyadicGapVarianceDuality.lean`. The exact normalized triangle is

$$
 F_T(r)=\frac{TL}{D}\,[V+m^2-m-E].
$$

At fixed r the endpoint contribution vanishes, m tends to r and D/(TL) tends to one. The signed contour gives the same triangle by integrating the closed box from zero to r. Its integrand is the unrounded cutoff-two interval mean **minus** the omitted right-edge correction. At zero the unrounded cutoff-two count is already exact.

## Quantitative conclusions

Write M(r) for the integral of 1−sinc²(πu) from zero to r, with sinc(x) = sin(x)/x and sinc(0) = 1. The sine triangle F(r) is the integral of 2M(u) from zero to r. Equivalently it is twice the integral of (r−u)(1−sinc²(πu)) on this interval. Its second derivative lies between zero and two. For h>0 the backward and forward secants of F_T enclose A_T(r), including atoms at the boundary.

* For r≥h, errors of at most ε at r−h, r and r+h give |A_T(r)−2M(r)| ≤ h+2ε/h. If those three widths are available, h=√(2ε) gives 2√(2ε).
* At zero, a single upper bound F_T(h) ≤ F(h)+ε suffices. The cubic bound on M gives F(h) ≤ π²h⁴/18, hence A_T(0) ≤ ε/h+π²h³/18. At h=(6ε/π²)^(1/4) this gives (4/3)(π²/6)^(1/4) ε^(3/4). The comparison is needed at this specific width.

## Conditional research reductions

**Open for PCC.** For every positive rational r, prove that V_T(r/L) tends to r−r²+F(r). Equivalently, prove the signed, tail-corrected contour triangle tends to F(r) at these widths. The limits are pointwise in r. No specified rate, compact uniform comparison, or comparison along moving widths is required.

These limits imply the closed dyadic sine box limits with the actual D denominator, the repository's cumulative strict-positive `PositiveGapPCC`, and density one of simple critical-line occurrences, both on (0,T] and on (T,2T]. The change from L to log(T)/(2π) is accounted for before cumulative transfer.

**A local alternative for PCC.** Write B_T = F_T−F, using the full corrected variance expression for F_T. For each positive rational r and each δ>0, it suffices to find a fixed 0<h<min(r,δ) such that eventually both B_T(r−h)−B_T(r) and B_T(r+h)−B_T(r) are at most δh. The secants then give |A_T(r)−2M(r)|≤h+δ. No absolute level of B_T is prescribed in this criterion.

**Open for density alone.** For every c>0 find one fixed w>0 such that eventually V_T(w/L) ≤ w−w²+c w. One sufficient way to meet this budget is to obtain limsup as T tends to infinity of V_T(w_j/L)/w_j ≤ 1+o(1) along fixed w_j decreasing to zero. No sine coefficient is needed. An exact characterization of vanishing mean tied partners permits the width to depend on T. For every η>0 and all sufficiently large T there must be some w>0 for which the full corrected variance triangle is less than ηw. This is an equivalence for the tied-partner statistic. It makes no necessity assertion about density one by itself.

Fujii’s mesoscopic leading variance does not provide the fixed-width estimate. The independently displaced sine example in `DisplacedSineVariance.lean` preserves the leading mesoscopic variance and changes the microscopic profile. None of the conclusions excludes a zero-density exceptional set or proves global RH. See Goldston, Lee, Schettler and Suriajaya, [Pair correlation conjecture I](https://doi.org/10.1112/mtk.70127), for the cumulative pair-correlation and critical-line density context.

## What the signed cutoff-two contour controls near zero

Let H_T(u) be the average signed horizontal argument increment for the closed symmetric box [−u,u] around an occurrence in (T,2T]. Its two ends use inclusive and exclusive counting limits. At zero the one-sided jump is the sum of squared total ordinate multiplicities divided by D. The self-label contributes one. Write S_T(u) for the smooth edge and λ_T = D/(TL). The exact finite equalities are

$$
 A_T(u)=H_T(u)+S_T(u)-1,\qquad
 F_T(r)=\int_0^r H_T(u)\,du+\int_0^r S_T(u)\,du-r .
$$

The unrounded cutoff-two box equals the actual box plus the omitted Euler correction. Its integral differs from F_T(r) in absolute value by at most tailRate(2) r²/L for every r≥0 when T>2π and the block is nonempty. The integrated smooth edge differs from r² by at most (K/L+C/T)r² whenever 0≤r≤L and T is sufficiently large. The constants and the height threshold here are independent of r.

With the observed mean and the two endpoint strips included, the ordinary variance satisfies

$$
 \forall R>0,\qquad
 \sup_{0<r\le R}\frac{\left|V_T(r/L)-\lambda_T\int_0^r H_T(u)\,du\right|}{r}
 \longrightarrow 0 .
$$

The proof keeps the physical-width factor in both the first-moment boundary estimate and the factorial endpoint error. It does not require any bound for H_T, and it retains λ_T in front of the horizontal integral.

### The remaining arithmetic estimate

For every c>0 the existence of a fixed r>0 with V_T(r/L)≤r−r²+cr eventually in T is equivalent to each of the following statements.

1. For every c>0 some fixed u>0 satisfies A_T(u)≤c for all sufficiently large T. The unrounded, signed cutoff-two box can replace A_T here.
2. For every c>0 and J≥0 there is an integer j≥J for which H_T(2⁻ʲ)≤1+c eventually in T. The dyadic radius is fixed before the height threshold.
3. Along every sequence of heights tending to infinity and every positive sequence of unfolded radii tending to zero, the corresponding closed factorial box masses tend to zero.

For a concrete witness, fix r>0 and suppose H_T(r)≤1+b eventually. If 2r+b<c, that same r satisfies the variance inequality for c. The strict slack absorbs the vanishing errors.

The elementary finite comparison is (r/2) A_T(r/2) ≤ F_T(r) ≤ r A_T(r). It detects both tied occurrences and positive gaps collapsing on the unfolded scale. In particular, the variance bound requires the normalized sum of squared height multiplicities to tend to one. Controlling only that sum leaves the near-positive gaps untreated. This is the dyadic analogue of the two conditions in Goldston, Lee, Schettler and Suriajaya, [Pair correlation conjecture II, §1](https://arxiv.org/abs/2507.06823).

**Still open.** An upper estimate for the occurrence-sampled horizontal increments in item 2 has not been established for the actual zeros. Neither taking the cutoff equal to two nor the uniform remainder estimate supplies it. No unconditional density-one assertion, positive-gap sine law, or global RH assertion follows from the new estimates alone.

Lean sources are [DyadicGapContourVariance](Analysis/DyadicGapContourVariance.lean) and [DyadicSparseContourBound](Analysis/DyadicSparseContourBound.lean).

### A comparison model with double occurrences

There is also an obstruction specific to the proposed density bound. Given any counting function N and one fair bit p shared by all windows, replace each prefix count k by 2⌊(k+p)/2⌋. This pairs consecutive occurrence labels at a common height. In a window with n original labels, the two parity choices give n when n is even, and n−1 and n+1 when n is odd. Averaging the choices preserves the window mean exactly and gives

$$
  V_{\mathrm{paired}}=V_{\mathrm{original}}+\Pr(n\text{ is odd}).
$$

Thus every leading variance limit with a diverging normalization is preserved. Every new count is even, so its variance at mean m is at least 2m−m². Whenever m tends to a fixed r>0, this exceeds the proposed budget r−r²+cr eventually for every c<1. This comparison applies even if one starts with an intensity-one family having the Fujii leading term. It identifies information missing from that asymptotic alone and makes no assertion that the paired process is a zeta-zero process or satisfies the zeta contour identities. See [PairedWindowVariance](Analysis/PairedWindowVariance.lean).
