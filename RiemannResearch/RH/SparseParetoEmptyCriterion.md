# What a marked empty selection detects

Fix a real frequency $u$. Use all the analytic copies of positive
nontrivial zeros through $T$, including occurrences at tied ordinates.
Write $n=N(T)$, $s=2\pi n$, and $x_c=\gamma_c/T$. At mode cutoff
$r$, put

$$
 v_c=(f_j(x_c))_{0\le j<r},\qquad
 b_c=\cosh(u(\beta_c-1/2)),\qquad
 A=s^{-1}\sum_c v_c^*v_c,\quad B=s^{-1}\sum_c b_c v_c^*v_c .
$$

Here the vectors are rows. At an empty cutoff both matrices are zero.
These features are evaluated at macroscopic ordinates. The event studied
here is selecting no labels in a randomized finite subset. A microscopic
interval containing no zeta zeros is a different event.

## The exact expansion

Let $X$ have rows $v_c/\sqrt{s}$ and $L=XX^*$.
Set $w(S)=\det L_{S,S}$ and $b_S=\prod_{c\in S} b_c$.
The marked ensemble has weights $b_Sw(S)$, precisely the principal
minors of $\operatorname{diag}(\sqrt b)L\operatorname{diag}(\sqrt b)$.
The empty subset has weight one in both laws. The rectangular determinant
identity gives $Z_a=\det(I+A)$, $Z_b=\det(I+B)$ and

$$
 Z_b-Z_a=\sum_S (b_S-1)w(S),\qquad
 \Delta=P_a(\varnothing)-P_b(\varnothing)=
 \frac{Z_b-Z_a}{Z_aZ_b}.
$$

In particular the relevant parameter for the normalizers is $+1$.

Write $d_c=L_{cc}$ and $D=\operatorname{tr}(B-A)$. The singleton
sum is exactly $D=\sum_c (b_c-1)d_c$. Every other summand is
nonnegative. By Hadamard's inequality $w(S)\le\prod_{c\in S}d_c$, so

$$
 D\le Z_b-Z_a
 \le \prod_c(1+b_cd_c)-\prod_c(1+d_c)
 \le e^{\operatorname{tr}B}D.
$$

In the last step telescope the products one factor at a time.
The removed factor contributes $(b_c-1)d_c$, and the remaining factors
are bounded in product by $\exp(\sum_j b_jd_j)$. The same product
majorant gives $1\le Z_a\le Z_b\le e^{\operatorname{tr}B}$.

## Bounds independent of the cutoff

Take any summable $M_j\ge\sup_{0\le x\le1}|f_j(x)|^2$. Put

$$
 K=\sum_j M_j,\quad C_u=\exp\!\left(\frac{K\cosh(|u|/2)}{2\pi}\right),
 \quad m=\min_{0\le x\le1}|f_0(x)|^2.
$$

The [feature majorant](SparseParetoZeroFredholm.lean) supplies such a
sequence. The [zero exclusion](../Analysis/ShiftedXiZeroCount.lean)
through height 12 and nonvanishing at the origin give $m>0$ by
continuity. The conductor-two symbol is nonzero on the entire real axis.
We have $e^{\operatorname{tr}B}\le C_u$. With
$M_r=\sum_c(b_c-1)\|v_c\|^2=sD$, the bounds read

$$
 C_u^{-2}M_r\le s\Delta\le C_u M_r .
$$

For every $r\ge1$, write $H(T)=\sum_c(\beta_c-1/2)^2$. Then

$$
 \boxed{\ \frac{m\,u^2}{2C_u^2}H(T)\le s\Delta
       \le 4 C_u K(\cosh(|u|/2)-1)H(T).\ }
$$

The left side uses $\cosh y-1\ge y^2/2$. For the right side use
[the sharp strip comparison](../Analysis/ActualZeroCoshMass.lean).
This controls every zero up to the current cutoff, including those at its
upper edge.

If $u\ne0$ and $r(T)\ge1$ eventually, a single off-line zero
contributes a positive lower bound from its height onward. Hence
arbitrarily small values of $s\Delta$ at arbitrarily large cutoffs are
equivalent to RH. Under RH both laws coincide at every cutoff. Allowing
rank zero cofinally would trivialize the test, as would $u=0$.

## The arithmetic gap

The [unconditional energy estimate](../Analysis/ActualZeroLoglogRate.lean)
bounds $H(T)/T$ by $O((\log\log T)^2/\log T)$. With
$s\sim T\log T$, it follows uniformly in the rank that

$$
 \Delta=O_u((\log\log T)^2/\log^2 T).
$$

Thus along every growing rank schedule the marked law has the same limiting
empty probability as the unmarked law. Detecting RH requires cofinal
smallness on the much finer scale $o(1/N(T))$.

At a regular height $T$ and below-cutoff anchor $a>0$ with no positive
zero through $a$, let $R(a,T,v)$ be the real signed rectangle residual
of [the low-frequency detector](../Analysis/LowFrequencyMellinPrimeDetector.lean).
With $v=1/T$, every phase has cosine at least $1/2$. Thus
$H(T)\le 4T^2 R(a,T,1/T)$, giving direct control of $s\Delta$.
The existing result `cofinal_reciprocal_residual_iff_RH` identifies
cofinal smallness of this upper bound as an open RH-equivalent estimate.

The [aggregate prime-axis law](../Analysis/DyadicPrimeAxisLaw.lean)
concerns normalized differences of powers on $(T,2T]$ at prime
frequencies. For each test, its dyadic sum is exactly invariant under
changes to the test on any fixed initial segment once $T$ exceeds that
segment. This remains true for moving frequencies and their finite
aggregates. Such estimates alone do not recover the missing initial
contribution without an additional arithmetic identity linking the
dyadic data to the full prefix. This observation concerns the statistic,
and does not assert that the actual zeta zeros can be altered.

## Lean statements

The main results are `marked_label_ensemble`, `marked_determinant_bounds`,
`scaled_empty_bounds`, `first_feature_floor`, `energy_le_scaledEmptyGap`,
`cofinal_scaled_empty_iff_RH`, `growing_rank_empty_iff_RH`,
`emptyGap_isBigO`, `marked_empty_tendsto`, `scaledEmptyGap_le_contour`
and `dyadic_prefix_invariance`.

- [General bounds for marked finite weights](../Probability/MarkedSelectionBounds.lean)
- [Marked law, determinant identity and bounds](SparseParetoMarkedSelection.lean)
- [Energy comparison, RH criteria, contour transfer and decay](SparseParetoEmptyCriterion.lean)
