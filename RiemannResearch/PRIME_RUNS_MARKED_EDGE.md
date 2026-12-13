# The prime threshold at the marked soft edge

Read [the finite prime test](PRIME_RUNS_FIXED_CONTOUR.md) first. Its least admissible exponent is the maximal horizontal displacement $D$. The following theorems give a probabilistic interpretation of that same number. The marked tilt keeps the real parts of zeros.

## The marked edge has the same exponent

Use the [reflected passage](REFLECTED_PASSAGE_TILT.md) with displacement $d_i$ on each of the $N$ actual occurrences, partition sum $Z=\sum_i e^{\tau d_i}$, and tilted mean $M=\sum_i d_i e^{\tau d_i}/Z$. For a level $s$ at or below the critical cap the tilted CDF $F_\tau(s)$ is exactly the number of surviving copies divided by $Z$. Define
$$
 F^*_\tau(s)=\max\{1/Z,F_\tau(s)\},\qquad I_\tau(s)=-\log F^*_\tau(s)/\tau .
$$
For $N\ge1$ and $\tau>0$ the floor changes only an empty event. It is a convention for the log statistic, not a new distribution function. The [finite estimate](Analysis/RunEdgeRate.lean) is
$$
 |I_\tau(s)-M|\le\frac{\log N}{\tau}.
$$
Indeed $1\le ZF^*_\tau(s)\le N$. Every log weight is at most $\log Z$, so $\tau M\le\log Z$. The entropy identity gives $\log Z\le\tau M+\log N$. The estimate is uniform in every admissible level.

Now let $\tau=u(T)\log N$ with $u(T)\to\infty$. Any diverging row count and either row order work. The tilted mean tends to $D$. Hence the rate tends to the **least admissible exponent in the finite prime test**, even for moving levels below the cap. Every fixed real level is eventually below it. See [RunPrimeEdge](Analysis/RunPrimeEdge.lean) for the equality, including its version without a floor whenever the event is eventually occupied.

The observation is *marked*. It retains the real parts of zeros through the reflected passage and the change of measure. An ordinary Tracy–Widom CDF on ordinates can ignore finitely many exceptional copies. Its limit alone supplies no control of this exponential tilt. The rate equality makes the required additional control quantitative.

## Two ways to remove the floor

* At a single level, an eventual on-line fraction at least $c$ and an ordinary limiting CDF strictly greater than $1-c$ force [an overlap](Analysis/RunEdgeOverlap.lean). The ordinary and marked scores coincide on that copy.
* On the cubic schedule, fix $r<s$. A positive lower bound for the ordinary CDF at $r$ suffices without an on-line fraction input. [RunEdgeSurvivors](Analysis/RunEdgeSurvivors.lean) transports scores between the two observations with horizontal tolerance `fieldBudget T` and exceptional fraction `strictTail T (markCut T) / N`. Both errors vanish. The count at $s$ stays positive, so $-\log F_\tau(s)/\tau\to D$. A positive ordinary Tracy–Widom limit at $r$ supplies that lower bound. Its convergence and positivity are explicit inputs to the Airy corollary.

## Centering removes the entire partition factor

At every level below the cap, $Z F_\tau(s)/N$ equals the empirical CDF of the marked scores **before** reweighting. This is exact for every tilt, even negative or bounded tilts. If the ordinary CDF converges in a neighborhood of $s$ to a function $F$ continuous at $s$, the two-sided score comparison squeezes that empirical CDF to $F(s)$. Consequently
$$
 \frac{Z}{N}F_\tau(s)\to F(s).
$$
When $F(s)>0$ this implies
$$
 -\log F_\tau(s)-\log(Z/N)\to -\log F(s).
$$
[RunEdgePrefactor](Analysis/RunEdgePrefactor.lean) specializes the product to the Airy Fredholm function with the ordinary convergence and continuity assumptions visible. The partition factor is exactly where an exceptional ordinate can dominate. The ordinary limit does not bound this factor.

## Quantitative prefactors and moving levels

The [quantitative supplement](MARKED_AIRY_PREFACTOR_BOUNDS.md) proves a tilt-uniform error bound equal to the ordinary neighboring CDF error plus the exceptional fraction plus the local endpoint modulus at the field-budget scale. If this total error is at most half the positive reference CDF, the centered logarithmic error is at most twice the relative error. The full refined Ingham exponents yield an explicit curved cutoff with exceptional budget $C e^{-g}$. The alternative Selberg improvement retains `UniformSelbergDensity a` as an explicit premise. Admissible moving levels remove the floor in the secant criterion by exact common-count cancellation; actual-ordinate convergence and high-tilt partition control remain separate obligations.

## Detecting a strip from finite differences

Let $Y_n=(E_n-P_n)/R_n$ use the centers and slopes of [the finite prime test](PRIME_RUNS_FIXED_CONTOUR.md). For $b\ge0$ put $Z_n=e^{-bH_n}Y_n$ and $\Delta f(n)=f(n+1)-f(n)$. Fix an integer $r\ge1$ and any $C>0$.

[RunFiniteDifference](Analysis/RunFiniteDifference.lean) gives the following equivalence in `sparse_difference_iff_strip`. The closed strip $D\le b$ holds precisely when, for every $\varepsilon>0$ and every $A,K$, some $a\ge A$ and $L>K$ satisfy
$$
  \#\{a\le n<a+L:\Delta^r Z(n)>C\}<\varepsilon L .
$$
Only the upward tail enters. At $b=0$ this is `sparse_difference_iff_RH`. For instance $r=C=1$ asks how often $Y_{n+1}>Y_n+1$. The exact identity `runDifference_add` makes the test invariant under adding any sequence $g$ with $\Delta^r g=0$.

If $D>b$, choose $b<d<D$. The two prime excursions at rate $d$ force both signs of $Z$ beyond every fixed threshold with bounded gaps. To see that differences preserve this, choose $L$ so every block of length $L$ contains a negative value of $f$. Start at $n$ with $f(n)>L C$ and choose a negative $f(m)$ in the next $L$ positions. If $f(i)-f(i+1)\le C$ throughout, telescoping gives $f(n)\le f(m)+(m-n)C<LC$. Apply the same argument to $-f$ and iterate. Thus `prime_difference_gaps` forces each tail at each fixed order to have positive lower frequency, uniform over long intervals.

If $D\le b$, the fixed-slope scaled reading tends to the common value $1/2$ for $b=0$ and $0$ for $b>0$. On arbitrarily long blocks one can keep every reading within $\varepsilon/2^r$ of this value. Each difference doubles the tolerance and shortens the block by one. This proves `prime_difference_small`. The [first-difference estimates](PRIME_FIRST_DIFFERENCES.md) now bound the exceptional fraction unconditionally and isolate the exact growth test on $j+1$ progressions per slope. Establishing the arithmetic sparsity estimate at $b=0$ remains open.


## The same marked level at two different tilts

[RunEdgeSecant](Analysis/RunEdgeSecant.lean) gives a local measurement of
the prime exponent. For $a<b$ and any level $s$ at or below the cap put

$$
S(a,b;s)=\frac{\log F^*_a(s)-\log F^*_b(s)}{b-a}.
$$

Both readings have the same numerator $\max(1,\#\{i:X_i\le s\})$.
It cancels **exactly**, even for an empty event. With $p_a(i)=e^{a d_i}/Z_a$
and $M_a=\sum_i p_a(i)d_i$, the exact remainders are

$$
(b-a)(S-M_a)=D_{\rm KL}(p_a\Vert p_b),\qquad
(b-a)(M_b-S)=D_{\rm KL}(p_b\Vert p_a).
$$

Indeed $\log(p_a(i)/p_b(i))=\log Z_b-\log Z_a-(b-a)d_i$.
The finite proof writes each divergence as a sum of supporting-line
remainders for the exponential. Thus $M_a\le S\le M_b$.

* When $0\le b\le (4/3)\log T+r\sqrt{\log T}$ for fixed $r$, the
  Ingham estimate on $M_b$ gives $S\to0$.
* When $a=u(T)\log N$ with $u(T)\to\infty$ and the row count diverges,
  $M_a\to D$ and $M_b\le D$. Hence $S\to D$ for **every** positive
  spacing $b-a$, including arbitrarily fast shrinking spacings. The
  result concerns exact readings. At small spacing, errors in the two
  logarithms are amplified by $1/(b-a)$.

In particular $F^*_a(s)/F^*_{a+1}(s)\to e^D$. A limit of one is
equivalent to RH. This is a statement about the marked partition sums.
No estimate proving that the high-tilt ratio tends to one is supplied
by the ordinary soft-edge law.

## Upper endpoint and the exceptional partition

The [quantitative supplement](MARKED_AIRY_PREFACTOR_BOUNDS.md) gives the exact pressure identity and its consequences in Sections 11 and 12. For $0\le a<b$, the finite estimate $0\le M_b-S\le(\log N)/b$ allows $a=0$. Thus $b=u(T)\log N$ with $u(T)\to\infty$ suffices for convergence to $D$, uniformly over lower endpoints in range. Raw readings require a nonempty event. The estimate on the floored statistic also holds for an empty event.

The same strict tail used in the marked CDF comparison yields a separate test. For every fixed $\epsilon>0$, seek arbitrarily large $T$ with

$$
\sum_{|\beta_i-1/2|>3\log\log T/\log T} N^{d_i/\epsilon}\le N^2 .
$$

This is [equivalent to RH](Analysis/RunEdgeExceptionalPartition.lean). The unweighted density theorem bounds the number of summands. The required exponential-weight estimate remains open.
