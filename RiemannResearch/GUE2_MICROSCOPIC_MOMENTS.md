# Microscopic counts and the high-frequency dilation

## What the proof gives

Write $L_T=\log T/(2\pi)$ and list the positive ordinates up to $T$ in
nondecreasing order as $\gamma_i$. Each occurrence gets a separate index,
including zeros off the line and multiple copies at equal heights. Put

$$
W_r(u)=(2r-|u|)_+-\tfrac32(r-|u|)_+,\qquad
S(r)=r+2\int_0^r(r-u)(1-\operatorname{sinc}^2(\pi u))\,du.
$$

Here $\operatorname{sinc}(v)=\sin(v)/v$ with value one at zero.
The full sine response to dilation is $B(r)=S(2r)-\tfrac32 S(r)$.
For the full signed Selberg remainder set $F_T(r)$ equal to
**remainderTrace** minus **highVariance** and write
$D_T(r)=F_T(2r)-\tfrac32F_T(r)$. The preceding
[prime edge analysis](GUE2_SIEVED_EDGE.md) underlies the comparison
with the zero statistic

$$
A_T(r)=\frac{1}{T L_T}\sum_{i,j}W_r(L_T(\gamma_j-\gamma_i))-B(r).
$$

The Lean code uses the homogeneous physical weight at $h=r/L_T$, divided
by $T$. This is the same expression when $T>1$. For fixed $r>0$,
**dilation_transfer** proves $A_T(r)-D_T(r)\to 0$.

For one absolute $K>0$, each fixed real $r>0$ and any $\varepsilon>0$,
the [signed bounds](Analysis/HighDilationBounds.lean) give eventually

$$
-\frac{\pi^2(2r)^4}{18}-\varepsilon\ \le\ D_T(r),
\qquad |D_T(r)|\le K(r+r^2).
$$

The threshold in $T$ can depend on $r$. This proves small absolute
error in the iterated limit with $T$ first and $r\downarrow0$ second.
The desired upper bound for each fixed $r$ is still open.

## Which inequality remains

Let $A_{T,J}$ denote the same sum restricted to $|i-j|\le J$, with
the full $B(r)$ subtracted. As $0\le W_r\le r$, dropping ranks has
a known sign. Also $W_r(0)=r/2$, so deleting all equal ordinates would
change the test. In particular the diagonal stays in every cutoff.

The [rank bound](Analysis/MicroscopicRankDilation.lean) proves that for
each $Q>0$ and $p\in\mathbb N$ there is $C_{Q,p}$ such that eventually

$$
0\le A_T(r)-A_{T,J}(r)\le C_{Q,p}\frac{r}{J^p}
\quad (0\le r\le Q,\ J\ge1).
$$

The height threshold here is common to all those $r,J$. The constant
may depend on the chosen power. After the trace comparison the same
inequality for $D_T(r)-A_{T,J}(r)$ has an arbitrarily small additive
error on each side at each fixed positive width.

By [dyadicGUE2_iff_fixedRankUpper](Analysis/HighDilationFiniteRanks.lean)
full dyadic GUE2 is equivalent to

$$
\limsup_{T\to\infty} A_{T,J}(r)\le 0
\quad\text{for each fixed } r\in\mathbb Q_{>0},\ J\ge1.
$$

Necessity follows by positivity. For sufficiency take $p=1$, then
choose a finite $J$ large enough for the requested error before sending
$T$ to infinity. No rate of convergence in a growing rank is required.

Each row has at most $2J+1$ terms. The limiting upper bound on the
retained sum before subtraction is therefore $(2J+1)r$. Since
$r^2\le S(r)\le r+r^2$, one has
$B(r)\ge \tfrac52r^2-\tfrac32r$. Thus **fixedRankUpper_wide** proves
the required inequality whenever $5r\ge4J+5$.

**Remaining problem.** Prove the sharp comparison above for
$5r<4J+5$. The width condition depends on the rank, so the wide case
alone does not settle any fixed width for all cutoffs.

## How the count moments are obtained

For a fixed physical numerator $A\ge0$ and integer $n\ge2$,
[dyadic_count_moments](Analysis/MicroscopicDyadicMoments.lean) proves

$$
\int_U^{2U} \bigl(N(t+A/\log U)-N(t)\bigr)^n\,dt \le C(A,n)U\qquad(U\ge3),
$$

where the count is over the half-open interval $(t,t+A/\log U]$.
The target agrees with the dyadic estimate in
[Arias de Reyna and Rodgers, Corollary 35](https://arxiv.org/abs/2311.13441).
The proof uses the project's mollifier and its mean square, with no
assumed moment estimate for the zeta argument.

1. **Move away from the vertical line.** Fix $a=k/\log T$ for integer
   $2\le k\le B\log\log T$. Freeze the square-root mollifier $M$ at
   that level and let $f_t(z)=(\zeta M)(1/2+a+it+z)-1$.
   On $T/2+1\le t\le T-1$, average $|f_t|^2$ over $t$. The
   [circle mean argument](Analysis/VerticalDiskEnergy.lean) and
   [half-disk estimate](Analysis/VerticalDiskPropagation.lean)
   use the analytic factor $\exp(256\log T\,(z^2-sz))$ with
   $s=\pm1$. The diameter uses the vertical mean square. The circular
   arc of radius $1/8$ uses the polynomial bound. Undoing the damping
   costs at most $\exp(1024\log T\,|z|)$ in the integrated estimate.

2. **Pay for disks with large error.** On the rim $|z|=12a$ the
   [mollified product](Analysis/MollifiedVerticalDisk.lean) therefore
   costs $O(T e^{12288k})$ in mean square. Combine four times the
   center square error with $e^{-12290k}$ times the rim mean square.
   Its integral is $O(T e^{-k})$. Where this sum is less than one, the
   product has modulus at least $1/2$ at the center. The circle bound
   on $|z|=6a$ and [Jensen's formula](Analysis/MicroscopicDiskCount.lean)
   then allow at most $30000k$ zero occurrences in the disk of radius $3a$.

3. **Count all omitted zeros.** For a window of length at most $a$,
   a zero inside the strip $|\beta-1/2|\le a$ lies in that disk.
   Charge each exterior occurrence on an interval of length $2a$.
   The proved Selberg density bound makes this integral $O(T k e^{-k})$.
   Together the two costs yield a nonnegative
   [majorant](Analysis/MicroscopicCrowding.lean) for the event that the
   count exceeds $31000k$, with integral $O(T e^{-k/2})$.

4. **Sum the levels.** The [moment estimate](Analysis/MicroscopicMomentEnvelope.lean)
   uses a convergent sum of polynomial weights times $e^{-k/2}$.
   Stop at $\lfloor(2n+1)\log\log T\rfloor$. The classical local count
   $O(\log T)$ controls all larger values and the two unit end intervals.
   A bounded initial height range is handled separately.

5. **Pass to ranks.** The existing [dyadic summation](Analysis/DyadicOrdinateFourthMoment.lean)
   gives the prefix moment of order $p+2$ at width $4Q$. The
   [rank cover](Analysis/MontgomeryPolynomialRankTail.lean) then bounds
   omitted occurrences at width $2Q$. Each has weight at most $r$ in
   each orientation, giving the stated error for $A_{T,J}$.

## Other consequences

[MicroscopicMomentConsequences](Analysis/MicroscopicMomentConsequences.lean)
supplies the actual integer moments of the microscopic Cauchy rows
and the cubic bound on horizontal multiplicities. In particular,
**glss_iff_adjacent_ties** identifies the GLSS count asymptotics with
$o(N(T))$ equal adjacent gaps. This leaves the tie estimate open.
The signed deletion estimate allows exponents $\kappa<1-2\theta$
for $\theta>0$ and $\kappa\ge0$ under its displayed test-function bound.

Guarded axiom checks cover the count moments, the row and tie results,
the signed bounds, the approximation and the GUE2 equivalences.
Only the standard Lean axioms are allowed by these guards.
