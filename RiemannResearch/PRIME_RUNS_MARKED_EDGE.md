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
