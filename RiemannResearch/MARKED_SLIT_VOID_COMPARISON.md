# Marked slit, collision majorant, and disconnected void comparison

Continuation of `fe39b24174f7a317d49e087824ba767ba82d569d` in `Cnoack3/RiemannResearch`, prepared 2026-12-03.

## Scope and verification status

Every nontrivial zero in the observation window is indexed once per analytic
multiplicity. Equal ordinates are retained. Nothing below assumes RH, GUE,
PCC, HMH, or simplicity. Finite identities are distinguished from the
unproved asymptotic comparisons needed for a sine–Palm limit.

The finite identities and analytic sine bound are implemented in the modules
below. The conditional transfer records every arithmetic premise explicitly;
all limiting comparisons listed as Open below remain unproved.

| Module | Main declarations |
| --- | --- |
| `Analysis/SignedPrimeMarkedSlit.lean` | `singleton_indicator_eq_void_sub_collision`, `integral_centralSlitChoose`, `slitVoidDifference_volume_eq`, `slitCollision_volume_le_pairs`, `slitCollision_volume_le_occupancyDeficit`, `markedSingletonMean_exact`, `twoGapSurvival_of_voidDifference_bounds` |
| `Analysis/TranslatedSlitPairs.lean` | `integral_slitChoose_eq_unorderedPairs`, `integral_slitChoose_eq_allPairs`, `slitCount_measurable` |
| `Analysis/SineSlitCollision.lean` | `pairIntegral_le`, `pairIntegral_div_le`, `normalized_error_le` |
| `Analysis/PositiveGapFourierTruncation.lean` | `diagonalCenteredTriangle_exact`, `diagonalCenteredTriangle_normalized` |
| `Analysis/SignedPrimeSlitFourier.lean` | `actualSlitPairMean_eq_fourier`, `actualSlitPairMean_eq_ties_add_positive`, `tiedExcess_le_actualSlitPairMean` |

The kernel-checked sine result concerns the displayed analytic pair integral.
Interpreting it as the second factorial moment of a sine point process uses
the standard determinantal moment identity [1]; this continuation does not
construct a new point-process realization.

## 1. Exact pointwise decomposition

For physical lengths `a,b >= 0` and `ell > 0`, let `C(t)` count occurrences in
`(t,t+ell]`, and let `F(t)` count occurrences in the two disjoint flanks
`(t-a,t] union (t+ell,t+ell+b]`. All counts are nonnegative integers.

Define the void difference before integrating:

\[
D(t)=\mathbf1_{\{F(t)=0\}}-\mathbf1_{\{C(t)+F(t)=0\}}
    =\mathbf1_{\{C(t)\ge1,F(t)=0\}}.
\]

Then, exactly,

\[
\mathbf1_{\{C=1,F=0\}}
=D-\mathbf1_{\{C\ge2,F=0\}},\qquad
0\le\mathbf1_{\{C\ge2,F=0\}}\le\binom C2.
\]

The first identity is just the disjoint split of `C >= 1` into `C = 1` and
`C >= 2`. The second retains all occurrences; it never replaces counts by
the number of distinct heights.

## 2. Whole-line integrability and finite normalization

For a finite list `gamma_1,...,gamma_N`, the nonzero set of `D` is contained
in the finite union of intervals `[gamma_i-ell,gamma_i)`. The singleton and
multiple-occupancy events have the same support bound. Moreover,

\[
0\le D(t)\le\mathbf1_{\{C(t)\ge1\}}\le C(t),
\qquad \int_{\mathbb R}C(t)\,dt=N\ell.
\]

Thus all three relevant indicator functions are integrable. For `N > 0`, set

\[
G_T=\frac1{N\ell}\int_{\mathbb R}D(t)\,dt,\quad
R_T=\frac1{N\ell}\int_{\mathbb R}\mathbf1_{\{C(t)\ge2,F(t)=0\}}\,dt.
\]

The existing `markedSingletonMean` is exactly `J_T = G_T - R_T` after the
same physical-to-unfolded substitution. A convenient set formulation is
`{C >= 1,F = 0} = {C = 1,F = 0} disjoint-union {C >= 2,F = 0}`.

Do not subtract separate whole-line void integrals: both are infinite for
a finite configuration. In particular, Lean's `volume.real` uses
`ENNReal.toReal`, which sends infinity to zero; subtracting the two separate
`volume.real` values would not implement the intended regularized difference.

If the list is clipped to `(0,T]`, the support above lies in `(-ell,T)`.
For bounded-start void frequencies `V^cl_[0,T]` on this same clipped list,

\[
\left|\int_{\mathbb R}D
 -T\bigl(V^{cl}_{[0,T]}(\mathrm{flanks})
          -V^{cl}_{[0,T]}(\mathrm{whole})\bigr)\right|\le\ell.
\]

This costs at most `1/N` after normalization by `N ell`. Separately, clipped
and ordinary unclipped local counts agree for `a <= t <= T-ell-b`.
Their bounded-start void differences therefore differ by at most
`(a+b+ell)/T`. These are separate errors; a direct triangle bound for the
whole-line-to-unclipped comparison is `a+b+2 ell` before normalization.
For unfolded `a,b,h`, replace these physical lengths by `a/L_T,b/L_T,h/L_T`.

## 3. Translation integral and exact Fourier bridge

Finite expansion of `choose(C(t),2)` and interval intersection give

\[
\int_{\mathbb R}\binom{C(t)}2\,dt
=\sum_{i<j}(\ell-|\gamma_i-\gamma_j|)_+.
\]

For a tied pair the intersection has length exactly `ell`. Put
`L_T = log(T)/(2 pi)`, `D_T = T L_T`, `ell = h/L_T`, and

\[
Q_T(h)=\frac1{N\ell}\sum_{i<j}(\ell-|\gamma_i-\gamma_j|)_+,
\qquad E(T)=\sum_\tau m_\tau(m_\tau-1).
\]

Then `0 <= R_T <= Q_T(h)`. The exact normalization in
`PositiveGapFourierTruncation.lean` yields

\[
Q_T(h)=\frac{D_T}{2Nh}
 \operatorname{centeredTriangle}(T,h,N/D_T)
=\frac{E(T)}{2N}
 +\frac{D_T}{Nh}\int_0^h\operatorname{positiveGapMass}(T,u)\,du.
\]

The bridge uses `wholeLine_power_eq_tents`, `centeredTriangle_eq_power_sub`,
and `centeredTriangle_exact`. The first center removes only the self-pairs;
the second term in the displayed decomposition counts strict positive gaps.
All distinct-label equal-ordinate pairs remain as `E(T)/(2N)`.

Consequently `Q_T(h) >= E(T)/(2N)` for every positive `h`. The sufficient
condition `lim_(h downarrow 0) limsup_(T to infinity) Q_T(h) = 0` already
implies HMH. Reflection of off-line zeros then also forces their occurrence
count to be `o(N)`. Neither conclusion has been established by this reduction.

`wholeLine_triangle_ingham_slack` removes only exterior ties relative to
`stripCenter`; central ties remain in that center. The normalized
`O(1/B)` Fourier tail estimate requires a fixed cell-energy bound or the
explicit `ShortWindowSecondMomentUpper` premise. Even granting it leaves
the bounded-frequency sine comparison to be proved. After division by the
slit width, this tail estimate is `O(1/(h B))`. Thus a moving mesh needs
`h(T) B(T) -> infinity`, together with the requisite bounded-frequency error
small compared with `h(T)`.

## 4. Sine-model error, with the constant

For the stationary unit-intensity sine process, write
`S(r) = sin(pi r)/(pi r)`, with `S(0)=1`. Its second factorial density is
`rho_2(x,y) = 1-S(x-y)^2` [1]. Thus for a central interval of length `h`,

\[
\mathbb E\binom C2
=\int_0^h(h-r)(1-S(r)^2)\,dr
\le\frac{\pi^2}{3}\int_0^h(h-r)r^2\,dr
=\frac{\pi^2h^4}{36}.
\]

Here `1-sinc(x)^2 <= x^2/3` holds globally: the existing quadratic
lower bound `sinc(x) >= 1-x^2/6` and `(1-sinc(x))^2 >= 0` give it
by algebra. The value at zero is exact. The reusable Lean declaration is
`FejerFrequencyGrid.sinc_sq_complement_le`.
Dropping the flank condition can only enlarge the collision event, so

\[
0\le h^{-1}\mathbb P(C\ge2,F=0)\le\pi^2h^3/36.
\]

This bound is uniform in the flank lengths. It is a theorem about the sine
model, and supplies no unconditional bound for actual zeta pairs by itself.

Writing `D(a,b)` for the reduced-sine Palm void, the standard Campbell/Janossy
identity gives the normalized sine singleton mean as
`h^(-1) integral_0^h D(a+x,b+h-x) dx`. Thus it lies between
`D(a+h,b+h)` and `D(a,b)`. The sine normalized void difference is this mean
plus a nonnegative error at most `pi^2 h^3/36`. This model identification is
used analytically here; the new Lean declarations do not construct its
point-process provider.

## 5. Unit flanks, rational flanks, and the order of limits

For `a=b=1`, use unfolded sets
`A_h=(-1,0] union (h,h+1]` and `B_h=(-1,h+1]`.
The arithmetic statistic is `[V_T(A_h)-V_T(B_h)]/h`, with the exact factor
`D_T/N` when changing from ordinary-height averaging to occurrence averaging.
Its sine counterpart is `[det(I-K_Ah)-det(I-K_Bh)]/h` [1,2]. As `h` decreases
to zero, the latter tends to the sine–Palm two-gap void
`det(I-K^0_(-1,1))`, where `K^0(x,y)=S(x-y)-S(x)S(y)`.

For fixed `h`, individual void errors `o_T(1)` suffice if the height limit
is taken first. A moving slit `h=h(T)` instead requires the difference
error to be `o(h(T))`; two individual `o(1)` errors do not suffice.
The collision remainder must also be controlled in the same limit order.
The new `twoGapSurvival_of_voidDifference_bounds` allows an error `e_n -> 0`
in the two void-difference comparisons and in the actual collision bound;
it does not require exact finite-slit sine agreement. Its lower squeeze
retains both this slack and the existing `2/N` boundary allowance.

The base file already contains `twoGapSurvival_slit_squeeze`,
`twoGapSurvival_of_markedSlits`, `unitTwoGapSurvival_of_markedSlits`, and
`rationalTwoGapSurvival_of_markedSlits`, all conditional on their stated
comparison inputs. For rational positive `a,b`, the mesh
`h_n=min(a,b)/(n+1)` remains rational. The unit-flank comparison does not
imply other rectangles by scaling; prove the arithmetic input at each
rational pair, then use monotonicity and sine-model continuity if extending
to positive real flanks.

## 6. A sufficient mixed-moment route and its missing inputs

For each relevant bounded set `A`, it suffices to prove, for every fixed `k`,

\[
\mathbb E\binom{N_T(A)}k\longrightarrow
 \frac1{k!}\int_{A^k}\det[S(x_i-x_j)]_{i,j=1}^k\,dx.
\]

Odd and even Bonferroni truncations sandwich the void probability. The sine
coefficient bound `|A|^k/k!` closes the truncation tails after taking the
height limit; no uniform-in-height exponential-moment assumption is needed.
For `A=L union R`, the left side expands into mixed factorial moments
`sum_(r+s=k) E[choose(N_L,r) choose(N_R,s)]`. Separate flank marginals do
not determine these quantities. At order three the sine density contains
`2 S_12 S_23 S_31` in addition to `1-S_12^2-S_13^2-S_23^2`; pair data alone
does not determine this cyclic term.

The remaining analytic inputs are: the disconnected and connected void
comparison (or sufficient mixed factorial moments), actual small-slit
collision control, and any fixed cell/short-window estimate used to obtain
uniform Fourier truncation. The bounded-frequency spectral comparison is
still required if pursuing the Fourier route. The exact signed-contour
identity, including `truncatedSingletonStarts_eq` at `X=2`, retains the full
left and horizontal contour terms; it does not prove their limiting law.

An alternative collision bound is `1{C>=2} <= (C-1)_+`, with
`E[(C-1)_+] = E C - P(C>=1)`. First intensity plus connected-center void
convergence can therefore control the actual remainder without separately
assuming HMH; this can be weaker than the pair majorant for rare large
clusters. More precisely, center-void convergence at each fixed `h` bounds
the limiting normalized remainder by `(h-1+V_sine(h))/h`, which is at most
the sine pair integral divided by `h`, hence `pi^2 h^3/36`. The first-moment
normalization follows from the exact translated count and `N(T)/D_T -> 1`.
Thus comparisons for the flank union, the enclosing interval, and the center
interval give a sufficient route without a separate HMH hypothesis. These
three actual-void comparisons remain Open, including for the unit flanks.

## References

[1] A. Soshnikov, *Determinantal Random Point Fields*, Theorem 2, (1.28),
(1.31)–(1.32): https://arxiv.org/pdf/math/0002099 .
Supports joint count generating functions, factorial expansions, and bounds.
[2] C. Charlier, *Large gap asymptotics for the generating function of the
sine point process*: https://arxiv.org/pdf/1906.11079 .
Supports the multiple-interval sine generating-function formulation.
[3] H. L. Montgomery, *The pair correlation of zeros of the zeta function*:
https://public.websites.umich.edu/hlm/paircor1.pdf . The original theorem
assumes RH and proves spectral information in the initial band; it is not
an unconditional full-frequency input for the present task.
