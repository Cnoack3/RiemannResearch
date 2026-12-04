# Mellin multiplicities and one-period rational trials

## What the closure ledger already proves

The factorial transport identifies the completed legal stages with the continuous Nyman closed span `𝒩` in complex `L²(0,1)`. In particular, the squared distance of the constant one to `𝒩` is `1−C_*`. Trials using one arbitrary numerator per distinct large prime have this same infimal squared residual. The infinite Volterra range intersection `W` has projection energy equal to Burnol’s multiplicity-weighted zero product. These identifications are recorded in the [closure ledger](LEGAL_TAIL_CAPACITY_CLOSURE_UPDATE_20261127.md).

## Multiplicity under Hilbert-space completion

For `x ∈ 𝒩` put
\[
 M_x(s)=\int_0^1 t^{s-1}x(t)\,dt .
\]
Fix `1/2 < b < Re(s) < 1`. The norm of the Mellin evaluation kernel throughout `b < Re(z) < 1` is bounded by the norm at the real point `b`. This follows from the pointwise inequality `t^{Re(z)−1} ≤ t^{b−1}` for `0<t≤1`. Thus a sequence of finite trials converging to `x` in norm has transforms converging uniformly on that strip. Every finite trial has transform `q(z)ζ(z)` with `q` holomorphic there. Local uniform convergence preserves each holomorphic derivative. When `ζ` has order `m` at `s`, every derivative of `M_x` of order below `m` therefore vanishes there. The generator with parameter `1/2` attains the exact order because its numerator is nonzero throughout this strip. No zero-free or simplicity premise enters.

The proof in [NymanMellinMultiplicity.lean](RH/NymanMellinMultiplicity.lean) works with the physical interval measure and uses the actual fractional-part generator formula. A separate Wolfram check gives the squared norm of the derivative evaluation kernel,
\[
 \int_0^1 t^{2\Re s-2}(\log t)^{2j}\,dt
   =\frac{(2j)!}{(2\Re s-1)^{2j+1}},
 \qquad j\ge0,\quad \Re s>1/2.
\]
The Lean proof uses convergence of derivatives and only needs the zeroth kernel bound.

## A Lean certificate for a specified rational trial

Set `J_Q = ∫₁^{Q+1} d(u) du/u²`. The theorem `rationalTrial_one_period_upper` proves `‖1−f‖² ≤ 4 J_Q` for a positive integral common period and arbitrary complex coefficients. For legal parameters, `capacity_deficit_le_one_period` gives `1−C_* ≤ 4 J_Q`. The integral involves only finitely many floor-function cells. For the lower bound, `rationalTrial_periodic_error_lower` sums every forced zero cell and gives `A_Q ≤ ‖1−f‖²`. See [NymanRationalPeriod.lean](RH/NymanRationalPeriod.lean).

The upper estimate follows by comparing the translated periods `u+kQ` for `1≤u≤Q+1`. Since `u≤2Q`, their weights relative to the first period are bounded by `4/((k+1)(k+2))`, whose sum is four. The proof applies to free numerators with pairwise coprime denominators by taking their product for `Q`.

For a given stage `K`, a witness satisfying `4J_Q < 1−C_K` forces a strict gain at some multiple of `K+1` by cofinality and divisibility monotonicity. This is a sufficient test with an independently computable left-hand side. A fixed witness gives a single bound on the deficit. To rule out every positive deficit requires a sequence with `J_Q → 0`.

## One-period residual certificate for free rational numerators

This is a paper proof. It applies to arbitrary complex coefficients and allows one free numerator per distinct prime. It extends the reciprocal-only periodic example in [the trial certifier](NYMAN_TRIAL_CERTIFIER.md). The [generic finite-head theorem](RH/NymanFiniteTrialResidual.lean) already bounds a tail in terms of coefficient size.

Let `Q ≥ 2` be any common denominator of a finite set of parameters `0 < a_i < 1`. Write `f = Σ c_i g_{a_i}`, with `g_a(t) = {a/t} − a{1/t}`. For real `u ≥ 0` set
\[
d(u)=\left|1-\sum_i c_i\left(a_i\lfloor u\rfloor-\lfloor a_i u\rfloor\right)\right|^2,
\qquad H_Q=\int_1^Q d(u)\,\frac{du}{u^2}.
\]
Both floor increments cancel after shifting by `Q`, since each `Qa_i` is an integer. Hence `d` is `Q`-periodic, including for non-reciprocal parameters. On `[0,1)` it equals one. Inverting `u = 1/t` and partitioning `[1,∞)` modulo `Q` now gives, by Tonelli,
\[
\|1-f\|_2^2
 = A_Q+\int_1^Q d(u)\sum_{k=0}^\infty\frac{1}{(u+kQ)^2}\,du,
\qquad A_Q=\sum_{k=1}^\infty\frac1{kQ(kQ+1)}.
\]
Here `A_Q` is the integral over the cells `[kQ,kQ+1)`. On `1 ≤ u ≤ Q` the ratio `u/(u+kQ)` is at most `1/(k+1)`. Retaining its zeroth term for the lower bound gives
\[
 A_Q+H_Q\ \le\ \|1-f\|_2^2\ \le\ A_Q+\frac{\pi^2}{6}H_Q,
 \qquad \frac1{Q(Q+1)}\le A_Q\le\frac{\pi^2}{6Q^2}.
\]
The comparison constant is the supremum of the weight ratio on this interval. This does not assert optimality over the smaller class of trial residuals. Rational real and imaginary coefficient parts give an exact rational `H_Q`: split at integers and at points `k/a_i`; a constant squared residual `d` on `[v,w)` contributes `d(1/v−1/w)`. The rational upper bound `2H_Q+2/Q²` is also valid.

Wolfram independently evaluated `A_Q = (ψ(1+1/Q)+γ)/Q` and the weight ratio `(u/Q)² ψ₁(u/Q)`, which equals `π²/6` at `u=Q`. The elementary inequalities above require neither special-function evaluation.

For example, take parameters `1/2, 2/3` and coefficients `2−4d/3, d` for real `d`. Splitting `[1,6]` at `3/2,2,3,4,9/2,5` gives
\[
 H_6=\frac{13}{60}-\frac{2d}{15}+\frac{13d^2}{54}.
\]
For `d=18/65`, the coefficients are `106/65,18/65` and `H_6=773/3900`. This minimizes the head on this specified one-parameter family.

For a sequence with `Q → ∞`, the full residual tends to zero exactly when `H_Q → 0`. Thus an independently constructed family with a vanishing one-period head would suffice for saturation. Periodicity and prime-denominator rounding give no such bound by themselves. Weak-* compactness still allows the atom of mass `1−C_*` at zero.

## Remaining obligations

1. Identify the logarithmic Nyman image with the full Volterra intersection for the actual multiset. The common interior divisor gives necessary conditions on the transforms. A proof of sufficiency must connect the range tests to the Mellin image and account for any boundary singular inner factor and delay. [Burnol, Theorem 1.2, equation (2.3) and Lemma 2.4](https://arxiv.org/pdf/math/9910055).
2. Produce a sequence of rational trials with vanishing one-period residual by an arithmetic argument independent of saturation. Prime rounding transfers a given trial to distinct prime denominators at a controlled cost. It supplies no initial sequence of increasingly accurate trials.
3. Even with the projection identity, excluding a positive limiting deficit still requires the product to equal one, or an independent construction of witnesses. The published Mellin obstruction links that step to RH.
