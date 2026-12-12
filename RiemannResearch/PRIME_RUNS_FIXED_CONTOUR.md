# One prime inequality and its frequency

**Status.** The equivalences below leave an arithmetic problem open. They leave RH open. The elimination of the Gaussian comparison uses a separate fixed rectangle for each integral slope. The proof does not invoke an alleged RH proof.

## The shortest arithmetic statement

For a positive integer $n$, let
$$
 v=v_2(n),\qquad j=4+v_2(v+1),\qquad
 H=n(1+\sqrt{2}/(v+2)),\qquad W=H/j.
$$
Use the finite sum
$$
 P_n=\frac1{\sqrt{\pi W}}\sum_{p\le e^{2H}}(\log p)e^{-(\log p-H)^2/W},
 \qquad E_n=e^{H+W/4},\qquad R_n=e^{H/2+W/16}.
$$

**[Theorem](Analysis/RunPrimeCriterion.lean).** RH holds if and only if $P_n\le E_n$ on arbitrarily long intervals of consecutive indices. Equivalently, for each $\varepsilon>0$ some arbitrarily late and long intervals have a fraction of strict overshoots less than $\varepsilon$.

In Lean the statement is `RiemannResearch.Analysis.PrimeRuns.prime_runs_iff_RH`. It has no analytic inputs. The use of index zero is immaterial. Any run of length $A+L$ contains a run of length $L$ starting at or after $A$. See [the finite spectrum and arithmetic](PRIME_RUNS_LEAN.md) for the modules leading up to the contour step and [the earlier paper argument](PrimeRuns.md) for an alternative with an infinite zero sum.

## How the fixed rectangle closes the comparison

Fix $j\ge4$ and let $t$ grow independently of the index. Write $W=t/j$, $g(s)=\exp(ts+Ws^2/4)$ and $K(s)=g(s)(-\zeta'/\zeta)(s)$. Choose $T>2j$ so that the positive zeros through $T$ are exactly those through $2j$ and no ordinate equals $T$. This choice is made in [RunContourGeometry](Analysis/RunContourGeometry.lean). There is no requirement on the spacing of consecutive zeros. A zero right at $2j$ stays inside.

1. On $\Re s=2$, the full upward line gives the sum with von Mangoldt weights. The absolute integrability argument in [RunRightTail](Analysis/RunRightTail.lean) also follows from the positive term at 2 and the proved inversion formula. Outside $|\Im s|\le T$ the real exponent per unit $t$ is at most $-1$. Comparison to the integrable kernel at $t=1$ bounds the absolute tail by a constant times $e^{1-t}$.
2. On the left side $\Re s=0$ and both horizontals, $\Re s+((\Re s)^2-(\Im s)^2)/(4j)\le0$. Compactness and regularity bound the [three remaining integrals](Analysis/RunBoundary.lean) independently of $t$. Dividing by $R=e^{t/2+W/16}$ kills them.
3. The [weighted residue identity](Analysis/RunRectangle.lean) includes the pole with coefficient $+1$. It excludes real zeros throughout the rectangle and pairs nonreal zeros at their analytic orders. The real part of the normalized contour is $E-RZ_j(t)$, by [RunHeatTrace](Analysis/RunHeatTrace.lean). The signs are bottom minus top, right minus left.
4. [RunContourAssembly](Analysis/RunContourAssembly.lean) proves `fixedContour`. The same formula at $(2j,t/2)$ absorbs the square series. The omitted primes and higher powers tend to zero after normalization. This proves
$$
 (E-P)/R=\tfrac12+Z_j(t)+o_j(1)
$$
with the finite trace $Z_j(t)$ in [RunSpectrum](Analysis/RunSpectrum.lean). The constant is exactly the pole contribution at the square scale.

On RH every finite trace decays. For any zero beyond a proposed strip, one fixed $j$ yields a leading exponential strictly faster than the proposed rate. An irrational offset in the centers allows one progression avoiding simultaneous phase collisions. A finite geometric projection detects one nonzero coefficient uniformly on long blocks. Combined with the bounded untwisted sums, it forces both signs in each sufficiently long block. This argument preserves multiplicities and uses no pair correlation or independence.

## Quantifiers that weaken the target

Write $D=\sup_\rho|\Re\rho-1/2|$ over nontrivial zeros and $b\ge0$. The [upper-tail condition](Analysis/RunTightness.lean) is
$$
 \forall\varepsilon>0\ \exists C>0\ \forall A,K\ \exists a\ge A,\ L>K:\quad
 \frac1L\#\{a\le n<a+L:P_n>E_n+C R_ne^{bH_n}\}<\varepsilon .
$$
It holds **exactly for $b\ge D$**, including the endpoint. At $b=0$ it is equivalent to RH. The constant may depend on the tolerated fraction. It must be chosen before the interval. If $b<D$, choose $d\in(b,D)$. The progression argument gives a fixed positive fraction of overshoots by $R_ne^{dH_n}$ in every long block. The same fraction and minimum length defeat every $C$, since $e^{(d-b)H_n}\ge C$ eventually. Only the earliest start depends on $C$. The lower tail alone with $C=1$ also detects $D$ by [RunSparseStrip](Analysis/RunSparseStrip.lean).

The [uniform assertion](Analysis/RunDensityCriterion.lean) is stronger in form. On RH the fraction with $|(E_n-P_n)/R_n-1/2|\ge\delta$ tends to zero for every $\delta>0$, uniformly over all starting points. The new counting fact is that $j>3+e$ forces $2^{2^e-1}\mid n$. In any length $L$ there are at most $\lfloor L/2^{2^e-1}\rfloor+1$ such indices. Use [this count](Analysis/RunExceptionalSlopes.lean) and handle the finitely many other slopes past a common starting point. The initial finite prefix costs at most its length divided by $L$. The formal proof gives convergence in uniform density. The stronger eventual assertion in the earlier paper uses a different argument.

## A concrete next estimate

Set $X_n=[(P_n-E_n)/R_n]_+$. The [logarithmic cost](Analysis/RunLogCost.lean) gives an exact alternative. RH is equivalent to the existence of $M>0$ such that on arbitrarily late and long intervals the mean of $\log(1+X_n)$ is bounded by $M$. For any $\varepsilon>0$, choose $C=\exp(2M/\varepsilon)$ before choosing the interval. Each exceedance costs at least $2M/\varepsilon$, so its fraction is at most $\varepsilon/2$. Conversely, clean intervals cost zero. Any nonnegative penalty tending to infinity and vanishing at zero works, however slowly it grows.

There is also a [normalized version](Analysis/RunNormalizedCost.lean). For every $\varepsilon>0$, it suffices to find arbitrarily late and long intervals with
$$
 \frac{1}{L}\sum_{a\le n<a+L}\frac{\log(1+X_n)}{n+1}\le\varepsilon.
$$
If RH fails, fix $0<d<D$. A positive fraction of every sufficiently long interval has $n\ge1$ and $X_n>e^{dH_n}$. On these indices the summand is at least $d/2$ since $H_n\ge n$. The entire mean is bounded below by a common positive constant.

The task is to establish a cost bound using information about primes. A bound for the fraction of off-line zeros alone would not establish it. The intervals concern the prime readings, and a single off-line zero forces a positive fraction of exceptional readings.
