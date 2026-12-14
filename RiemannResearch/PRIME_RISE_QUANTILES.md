# Prime-rise thresholds at two scales

The earlier [edge theorem](Analysis/RunPairEdge.lean) gives the exact
classification for fixed corrections to the unknown maximal displacement
$D=\sup_{\rho}|\Re\rho-1/2|$ over nontrivial zeta zeros. Here both the test
levels and the comparison between scales can be
specified without $D$. The argument uses the repository's bounds on actual
zeta zeros. It makes no assumption of RH, simplicity or spectral separation.

## The arithmetic statement

Use the [sampled prime readings](PRIME_RISE_GENERATING_FUNCTIONS.md) and
the two-position test [expRiseWindows](Analysis/RunSquareWindows.lean).
For a slope $j$ choose one progression index $k\ge0$ and use
$v=2^{j-4}(2k+3)-1$. A pass at $u$ means that there is a fixed
$C>0$ and there are arbitrarily late starts $a$ such that both
$n=2^v(2a+1)$ and $n=2^v(2a+3)$ satisfy

$$
Y_n-Y_{n-1}\le C e^{uH_n},\qquad Y_{n+1}-Y_n\le C e^{uH_n}.
$$

Here $Y_n$ is the normalized sampled reading from §1 of the linked note and
$H_n=n(1+\sqrt2/(\nu_2(n)+2))$. The same progression
and constant work for both positions and every required start at this
slope. They can change with the slope and the allowance.

Let $F_M(u)$ mean that $u\ge0$ and at least $\lceil M/2\rceil$ slopes in
$M^2-M<j\le M^2$ pass. We use $M\ge4$ throughout. The exact criterion is

$$
\mathrm{RH}\iff
\text{for arbitrarily large integers } M,\quad
\forall n=0,\ldots,\lceil M^2/150\rceil,\qquad
F_M(75n/M^2)\ \Longrightarrow\ F_{2M}(75n/M^2).
$$

The denominator stays $M^2$ on both sides. At scale $2M$ the slope
interval is $(4M^2-2M,4M^2]$ and at least $M$ slopes must pass.
The grid of exponents is finite for each $M$. The quantifiers in a
window test remain infinite.

**Open.** Establish this implication simultaneously across the grid on
an unbounded sequence of scales from the arithmetic of the prime readings.
The equivalence alone does not establish the implication.

## The exact remainder for moving exponents

Write $S(j)=\mathrm{riseSaving}(j)$,
$E(j)=S(j)-(1/2-D)j$ and $r_j=1/2-S(j)/j$. For $j\ge4$,

$$
r_j=\max\!\left(\{0\}\cup
\left\{\beta-\tfrac12-\frac{q(z)}j:\ z=\beta+i\gamma,\ 0<\gamma\le2j\right\}\right),
\qquad
q(z)=\frac{\gamma^2+1/4-\beta^2}{4}.
$$

Only nontrivial zeros are included. Thus $E(j)=j(D-r_j)$. Both $E$ and
$r$ are nondecreasing, $r_j\to D$, and $r$ strictly increases once positive.
The supporting lines for $S$ have nonnegative intercept and slope at least
$1/2-D$.

Let $B_M(u)$ be the set of passes in $[M,M^2]$ and
$C_M(u)=\{j\in[M,M^2]:(D-u)j\le E(j)\}$. Define $X_M$ to contain
every slope at which some progression passes at some $u\ge0$ strictly
below a mode rate. This is `pairMissBand` from [RunTwoPositions](Analysis/RunTwoPositions.lean).
The [weighted result](Analysis/RunPairMass.lean) already gives a finite sum
of inverse square roots over exceptional slopes. Here we sharpen the height
cutoff in the counting bound. For every $u\ge0$,

$$
B_M(u)=C_M(u)\ \dot\cup\ \bigl(B_M(u)\setminus C_M(u)\bigr),\qquad
B_M(u)\setminus C_M(u)\subseteq X_M.
$$

Equality at the threshold belongs to the first set because a fixed
multiplier absorbs the bounded leading trace. The same $X_M$ works
simultaneously for all allowances and all progressions.

### Bounding the exceptions

For a positive leader at slope $j$, the identity
$E(j)=(D-(\beta-1/2))j+q(z)$ implies

$$
\gamma^2\le4E(j)+\tfrac34\le4E(M^2)+\tfrac34=:L_M^2.
$$

Take the nonnegative square root for $L_M$. For any fixed $0\le b<D$ the selected
leaders eventually have $\beta>1/2+b$. As in [RunTwoPositions](Analysis/RunTwoPositions.lean),
select the leader of smallest real part among ties. If it leads again,
it was unique at the earlier slope. A premature pass at that earlier
slope forces an odd-integer phase relation for its conjugate pair.
Three such relations for the same zero within one band are impossible,
even if the progression indices differ. Counting the possible final tie
gives at most three charges to each selected zero.
Writing $N_+(\sigma,T)$ for the count
with multiplicity at real part at least $\sigma$ and ordinate in $(0,T]$,
we have eventually

$$
|X_M|\le3N_+(1/2+b,L_M).
$$

If $D=0$ there is no positive rate. If $D>0$ is attained the earlier
stable threshold makes $X_M$ eventually empty. Otherwise $E(j)\to\infty$.
For $0<b<\min(D,1/2)$ the repository's Ingham bound now gives
$|X_M|=o(L_M^s)$ for every $s>3(1/2-b)/(3/2-b)$. We can use $s=1$.
Since $E(j)/j\to0$, this proves $|X_M|=o(M)$ in every case.

In particular $|B_M(u_M)|=|C_M(u_M)|+o(M)$ for **arbitrary** eventually
nonnegative $u_M$. When $D>0$, choosing $u_M=r_{j_M}$ for any
$j_M\in[M,M^2]$ gives $|B_M(u_M)|=j_M+1-M+o(M)$, including ranks near
the lower end of the band.

## Recovering the second-order saving

Set $Q_M=\inf\{u\ge0:F_M(u)\}$. The proof does not require the infimum
to be a pass. Since $|X_M|<M/2$ eventually, every passing quorum contains
a nonexceptional slope. At $r_{M^2}$ all slopes pass. Hence eventually

$$
r_{M^2-M}\le Q_M\le r_{M^2},\qquad Q_M\longrightarrow D.
$$

By monotonicity of $E$, with $V_M=M^2(D-Q_M)$ we obtain the bounds

$$
(1-1/M)V_M\le E(M^2)\le V_M.
$$

Thus the same prime data recover the saving to relative error at most
$1/(M-1)$ whenever the saving is positive. The difference

$$
W_M=\frac43M^2(Q_{2M}-Q_M)=\frac43(V_M-V_{2M}/4)
$$

uses no zero data. Under RH it is eventually zero. If the positive edge
is attained then $E$ is eventually the least intercept $q_*$ on that
edge. The bounds give $V_M\to q_*$ and $W_M\to q_*$.

### Why the unattained case forces divergence

Divergence of $V_M$ alone would leave open the size of its difference
with $V_{2M}/4$. Instead use a supporting line $pj+q$ for $S$ at slope $j$.
It has $q\ge0$, so $p\le1/2-r_j$. At $2j$ it gives
$q\le 2j(r_{2j}-r_j)$. For each fixed $i\ge4$,

$$
E(i)\le i(D-r_j)+2j(r_{2j}-r_j).
$$

Taking $j=M^2$, the lower quantile bound at $2M$ gives
$Q_{2M}\ge r_{4M^2-2M}\ge r_{2M^2}$, while $Q_M\le r_{M^2}$. Hence

$$
W_M\ge \tfrac23\bigl(E(i)-i(D-r_{M^2})\bigr).
$$

First choose $i$ with $E(i)$ arbitrarily large, then let $M$ increase.
This proves $W_M\to+\infty$ without an assumed rate of approach to the
edge.

## From the difference to a rational grid

The certified low-zero check used in [RunRiseExcess](Analysis/RunRiseExcess.lean)
implies $q_*>101.2174$ at any positive attained edge. Therefore

$$
\mathrm{RH}\iff W_M\le101.2174\quad\text{for arbitrarily large }M.
$$

For the forward arithmetic implication, suppose every $u$ with $F_M(u)$
also satisfies $F_{2M}(u+75.91305/M^2)$. Taking infima gives
$W_M\le101.2174$ at that scale. The finite grid suffices because the
same witnesses pass at every larger allowance. Round $0\le u<1/2$
up to the next multiple of $75/M^2$ and use the assumed transfer there.
For $u\ge1/2$ every slope already passes. Conversely, RH implies every
nonnegative allowance passes at both scales.

The choice $75$ makes the grid endpoint simple. The exact permitted
increase is $75.91305/M^2=(3/4)\,101.2174/M^2$.

## What transfers unconditionally

For every fixed $\epsilon>0$, all sufficiently large $M$ and **all**
$N>M$, simultaneously in $u$,

$$
 F_N(u)\ \Longrightarrow\ F_M(u),
 \qquad F_M(u)\ \Longrightarrow\ F_N(u+\epsilon).
$$

Indeed $N^2-N\ge M^2$. A pass at scale $N$ puts $u$ at least at
$r_{N^2-N}$, which suffices for every slope at scale $M$. Conversely a
pass at $M$ puts $u$ above $D-\epsilon$ eventually, uniformly in $N$.
Thus the missing estimate concerns the size of the allowed increase as
a function of $M$. A fixed positive slack cannot be substituted for the
required inverse-square slack.

## Measuring the intercept by integer indices

For any spacing $d>0$ let $g_N(d)$ be the first nonnegative integer $n$
such that $F_N(nd)$ holds. This index exists for $N\ge4$ and is at most
$\lceil (1/2)/d\rceil$. Monotonicity and rounding give

$$
0\le d\,g_N(d)-Q_N\le d.
$$

This works even when $Q_N$ itself fails. For a positive integer refinement
$R$, use $d=75/(M^2R)$ at both scales. The two rounding errors belong to
the same interval, so their difference has absolute value at most $d$.
Consequently

$$
\left|\frac{100}{R}\big(g_{2M}(d)-g_M(d)\big)-W_M\right|\le\frac{100}{R}.
$$

With $R=1$ the upper and lower indices are eventually ordered. The grid
criterion asks whether they coincide cofinally. With $R=M$ their scaled
difference recovers the full limiting intercept or diverges in the
unattained case. This estimates the error from discretizing the exponent
alone. Deciding an individual pass still requires information about
arbitrarily late prime readings.

## Lean entry points

- [RunTwoPositions.lean](Analysis/RunTwoPositions.lean) proves `pairMissBand_count_at_height`.
- [RunPairProfile.lean](Analysis/RunPairProfile.lean) proves `pairMissBand_height_power_zero`,
  `expBandPairs_split`, `expBandPairs_moving_profile` and `expBandPairs_at_rank`.
- [RunPairQuantile.lean](Analysis/RunPairQuantile.lean) proves
  `pairQuantile_excess_bounds`, `pairSecant_of_edge`, `pairSecant_atTop`,
  `pairSecant_iff_RH`, `pairQuorum_step_iff_RH`, `pairQuorum_grid_iff_RH`,
  `pairQuorum_transfer`, `pairGridFirst_spec` and `pairGridSecant_error`.
