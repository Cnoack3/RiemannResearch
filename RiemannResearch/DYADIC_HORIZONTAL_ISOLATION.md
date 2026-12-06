# Short consecutive gaps and the signed horizontal estimate

Let D = N(2T)−N(T), L = log(T/(2π))/(2π), and use all D occurrence labels in (T,2T], with their analytic multiplicities. Write H_T(r) for the mean signed horizontal increment at the endpoints of the symmetric unfolded box [−r,r]. The open assertion asks for each η>0 and integer J to choose a fixed j≥J such that H_T(2⁻ʲ)≤1+η at every sufficiently large T. The radius is chosen before the height threshold. This assertion would imply density one of simple critical-line zeros.

## A finite bound using consecutive gaps

Write G_T(r) for the number of internal consecutive gaps with L(γᵢ₊₁−γᵢ)≤r, divided by D. Ties give zero gaps. Let P_T(r) be the fraction of occurrence labels having any companion in the closed box, Kᵢ(r) their individual companion counts, M_T(r) their mean square, and A_T(r) their mean. The set of nonisolated labels is exactly the union of the two endpoint sets of those short consecutive gaps. Consequently

$$
 G_T(r)\le P_T(r)\le 2G_T(r),\qquad
 P_T(r)\le A_T(r),\qquad A_T(r)^2\le P_T(r)M_T(r).
$$

For 0≤r≤1 and a nonempty block above 2π, the signed cutoff-two rectangle C and its omitted Euler correction τ satisfy the exact equality

$$
 z=C-\tau=H_T(r)+S_T(r)-1=A_T(r).
$$

Here S_T is the clipped smooth edge. In particular, G_T(r)≤z and z²≤2G_T(r)M_T(1). At sufficiently large T the smooth increment is nonnegative simultaneously on [0,1]. At a fixed radius, a bound M_T(1)≤C and a short-gap fraction at most η²/(2C), with C>0, are sufficient for H_T(r)≤1+η.

The regular terms also give an unconditional pointwise comparison, uniform in 0≤r≤1. For every e>0, once T is large enough,

$$
 |H_T(r)+2r-1-A_T(r)|\le e r.
$$

Local zero counting alone gives H_T(r)≤1+2A log(2T+4) on the whole unit window for one absolute A and all sufficiently large T.

## Which number-theoretic input is available?

[Lamzouri, Lemma 2.3](https://arxiv.org/abs/2611.14486) proves an unconditional bound for moments of cumulative Cauchy-weighted rows from Fujii's short-interval zero-count moment estimates. Only the second moment is needed here. The Lean theorem takes this precise published bound as an explicit hypothesis. The comparison to the actual block at height 2T, the log(2T) change of scale, the deletion of self labels, and the division by D are proved in Lean. They give an eventual constant upper bound for M_T(1), hence H_T(r)≤1+M for one finite M and all 0≤r≤1 simultaneously. This proves the requested quantifiers for every η≥M, without identifying a numerical M or an effective starting height.

With this second moment, the requested horizontal estimate is equivalent to the following consecutive-gap statement. For every δ>0 there is a fixed 0<r≤1 for which G_T(r)≤δ for all sufficiently large T. No full sine gap law, pair correlation conjecture, Riemann hypothesis, or external Gaussian process is used. The available row moment does not prove that δ can be made arbitrarily small.

## A fixed-band Fourier test

Let E_T(B) be the triangular-band energy per occurrence on the unfolded ordinates at bandwidth B>0. Its diagonal is exactly one. Removing the diagonal before bounding the sinc-squared kernel gives

$$
 \left(1-\frac{(Br)^2}{12}\right)A_T(r)\le E_T(B)-1 .
$$

Conversely, grouping unfolded ordinates in cells of width r gives, for r>0,

$$
 E_T(B)\le \left(1+\frac{160}{(Br)^2}\right)(1+A_T(r)).
$$

Thus the signed horizontal condition is also equivalent to obtaining for each ε>0 a fixed B>0 with E_T(B)≤1+ε eventually. This equivalence requires no external moment theorem. Taking B to infinity separately for each finite block would change the quantifiers and would lose control of shrinking positive gaps. The arithmetic estimate for these fixed bands remains open.

See [the signed Fejér bounds](Analysis/DyadicHorizontalFejer.lean), [the row and isolation bounds](Analysis/DyadicNeighborIsolation.lean), [the consecutive-gap comparison](Analysis/DyadicConsecutiveIsolation.lean) and [the cumulative second-moment transfer](Analysis/DyadicNeighborRowMoment.lean).
