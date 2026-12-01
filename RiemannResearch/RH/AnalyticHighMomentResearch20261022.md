# Analytic high moments: prime-polynomial theorem and the remaining zeta input

Date: 22 October 2026.

The exact Tsang theorem for the actual zeta argument remains an open
formalization obligation. This development proves its prime-polynomial
mean-value ingredient and the general integral transfer. It does not assert
that the Selberg approximation is available in Lean.

## Prime-polynomial analytic theorem

Let p be an injective finite family of primes bounded by a natural number X,
let a be arbitrary complex coefficients, let k be a natural number, and A ≤ B.
Write P(t)=Σ_x a_x exp(i t log p_x). The new theorem is

\[
\int_A^B |P(t)|^{2k}\,dt
\le (B-A+52X^k)\,k!\left(\sum_x|a_x|^2\right)^k.
\]

There are no zeta, density, moment, simplicity, or RH assumptions in this
statement. The result includes k=0 and empty coefficient families, with Lean's
usual zeroth-power convention. If 52X^k ≤ B−A, the right side is at most
2(B−A) k! (Σ|a_x|²)^k.

The proof has four explicit steps:

1. Expand P^k over tuples of k primes and regroup by the product n.
2. Unique factorization makes every tuple fiber a set of permutations of one
   prime list. Its cardinality is at most k!, giving
   Σ_n |b_n|² ≤ k! (Σ_x|a_x|²)^k.
3. Integrate the complete finite double sum. The exact identity retains the
   diagonal and every signed off-diagonal term, including both endpoints.
4. The repository's proved `Zeta23.MV.mvDiag_thirteen` bounds the two endpoint
   Hilbert forms by 26 Σ_n |b_n|²/δ_n. The proved logarithmic separation
   δ_n=1/(2n) gives the error 52 X^k Σ_n |b_n|².

The generic weighted mean-value error and its exact signed endpoint identity
are in `Analysis/DirichletMeanSquare.lean`. Combinatorics are in
`Analysis/PrimeMomentDiagonal.lean`; assembly and the short-length corollary are
in `Analysis/PrimeDirichletHighMoment.lean`.

## Integral transfer

`Analysis/HighMomentTransfer.lean` proves

\[
\int |S(t+h)-S(t)|^{2k}\,dt
\le 3^{2k-1}\left(\int |P|^{2k}+\int|R(t+h)|^{2k}+\int|R|^{2k}\right)
\]

from the stated decomposition S(t+h)−S(t)=P(t)+R(t+h)−R(t). The primary theorem
requires integrable powers rather than continuity, so jumps in the actual S
function are permitted. Every component bound remains an explicit hypothesis.
Polynomial budget T(CkL)^k and the two remainder budgets T(Ck²)^k give

\[
J_{2k}\le T[9Ck(L+k)]^k.
\]

This is a conditional research reduction when S is intended to be the actual
zeta argument. It does not prove the component estimates.

## Exact target and open obligations

The proposition `TsangHighMomentAsymptotic S` records, without asserting, the
following dyadic form. There exist C>0 and T₀≥3 such that for every T≥T₀,
integer k≥1, and 0<h<1, with L=log(2+h log T),

\[
\left|J_{2k}-\frac{(2k)!}{2^k\pi^{2k}k!}\,T L^k\right|
\le T(Ck)^k\bigl(k^k+L^{k-1/2}\bigr).
\]

C and T₀ precede k,h,T in the quantifiers. The safe all-k upper scale is
T[Ck(k+L)]^k. The scale T(CkL)^k needs a restriction such as k≲L. For fixed
microscopic h=A/log T, the safe bound grows as T(C_A k²)^k.

Open formalization obligations:

- **Completed by the subsequent discrepancy development:** the exact actual
  zero-count interface, its zeta-contour increment identity, integrability of
  all finite powers, and invariance of moments under zero-height conventions
  are in `Analysis/ActualZeroDiscrepancy.lean`. It uses the exact gamma
  primitive; it does not identify principal `Complex.arg` with S.
  See `RH/ActualZeroDiscrepancyResearch20261022.md`.
- **Open:** Selberg's high-moment prime approximation, including the actual
  unconditional zero-density provider. `ActualZeroSelbergDensity.lean`
  currently exposes density as an explicit hypothesis.
- **Open:** the prime-variance asymptotic needed for the exact Gaussian main
  term. Chebyshev's prime bound would suffice for a coarse variance upper
  bound, but not the exact main term.
- **Partly completed:** the new discrepancy module reuses Backlund's theorem
  to prove logarithmic increment control at good endpoints; the exceptional
  heights are proved null. The complementary large-k and exact asymptotic
  assembly with uniform quantifiers remain to be formalized.

STTB Corollaries 1–2 provide, in ordinary mathematics, a remainder bound
T(ω₀k)^(2k) at cutoff X=T^(3/(88k)), with ω₀=exp(12.8471), for
T≥exp(1760000k), uniformly in shifts 0≤u≤1. Its proof requires substantial
Selberg analysis; it is not supplied by finite moment algebra or by the
Montgomery–Vaughan inequality alone.

## Provenance

The statement and analytic decomposition follow K.-M. Tsang,
*Some Ω-theorems for the Riemann zeta-function*, Acta Arith. 46 (1986),
Theorem 4 and Section 4:
https://matwbn.icm.edu.pl/ksiazki/aa/aa46/aa4646.pdf

The explicit Selberg input and reproduced Tsang theorem are in A. Simonič,
T. S. Trudgian and C. L. Turnage-Butterbaugh,
*Some explicit and unconditional results on gaps between zeroes of the
Riemann zeta-function*, Theorem 2 and Section 3:
https://arxiv.org/abs/2010.10675

The Hilbert-inequality ingredient is the existing repository formalization
of Montgomery–Vaughan, *Hilbert's inequality* (1974), with proved constant 13.
The present work combines that provider with finite integration and unique
factorization; no mathematical novelty is claimed.

## Moving-arc specialization (1 December 2026)

The selected order is $2k=2\lceil\log(2+q)\rceil+2$. The Lean theorem
`uniform_physicalCountMoment_of_dyadic` derives the physical moment in
`MovingOrdinateArc.lean` from dyadic upper bounds for the actual discrepancy.
It accumulates the subunit-shift bounds above a fixed height, then doubles
the shift twice. For the smooth drift on $[1,T]$, integration of
$t(\log T-\log t)^{r+1}$ gives the recurrence
$I_{r+1}=(r+1)I_r-(\log T)^{r+1}$ and the bound $I_r\le T r!$.
The physical interval includes padding at both ends. The proof uses the
exact clipped count with actual multiplicities and handles negative
frequency by an almost-everywhere change of endpoint convention.

The coefficient estimate in `shifted_prime_variance_le` has the factor
$32\log(1+(h\lfloor\log_2 X\rfloor)^2)$ for weights bounded by one.
The finite sine increment therefore has a verified even-moment estimate
at every order. At the full second-moment cutoff $2T$, the normalized
bound at unfolded width $v$ is $3360\log(1+(8\pi v)^2)$.
The proof of STTB Lemma 7 bounds the same phase difference using its
linear estimate, which gives a coefficient upper bound of order
$(h\log X)^2$. When $h\log X$ grows, the bound above improves that
prime-polynomial step to $O(\log(1+(h\log X)^2))$. Lemma 7 itself treats
inverse-logarithmic shifts. [STTB, proof of Lemma 7](https://arxiv.org/pdf/2010.10675#page=21)

The remaining prime-approximation statement is
`MovingOrdinateArc.UniformSelbergPrimeRemainder`. For fixed positive
range constant `η` and fixed `V`, it asks for a short prime cutoff at each
$1\le k\le\eta\log Y$ with

$$
\int_Y^{2Y+1}|\mathrm{discrepancy}(t)-P_X(t)|^{2k}\,dt
\le Y(Vk)^{2k}.
$$

STTB Corollary 1 bounds shifts between zero and one with the same cutoff
$Y^{3/(88k)}$ at $\varepsilon=1/88$. Its translates at zero and one
cover the enclosing interval for $Y\ge1$. With $x_0=\exp(20000)$ in
Corollary 2, the height condition $Y\ge x_0^{k/\varepsilon}$ becomes
$k\le (\log Y)/1760000$, and the normalized remainder norm is at most
$e^{12.8471}k$. [Theorem 5 and Corollaries 1–2, pp. 7–9](https://arxiv.org/pdf/2010.10675#page=7)

In Lean, `contourArgument` evaluates the
vertical branch at $2+it$ and integrates $\zeta'/\zeta$ along the
horizontal segment. The folded argument principle identifies its increments
at good heights exactly with the discrepancy increments. One fixed
constant relates the two values above a good base height.
`uniformSelbergPrimeRemainder_of_contour_translates` absorbs that constant
in the prime remainder and proves the short-cutoff condition uniformly.
At all orders, `dyadic_sqrt_moment_of_selberg_remainder` bounds the
normalized $L^{2k}$ norm by $A(k+\sqrt{k\log(2+d\log Y)})$ for
$0<d<1$. Backlund's bound handles larger orders directly.
An independent route,
`dyadicArgumentMomentUpper_of_contour_tsang`, requires precisely Tsang's
dyadic moment formula for the path argument. The published analytic estimate
on the path argument remains to be formalized.

Bazel checked ten declarations, including the two assembled corollaries,
and verified that their transitive axioms lie in
`{propext, Classical.choice, Quot.sound}`.
[Moving-arc verification run](https://app.buildbuddy.io/invocation/612e7a5b-f282-4c4c-ac2f-285870354847)

## Verification record before publication

- Combined proof candidate: `job_b1mERBtaZPfFm_jSPqCcmKiK7p0do4eR`,
  exit 0, verified=true; reported server verification duration 7.100 seconds.
- Standalone imports of the actual four modules and five central axiom audits:
  `job_RRcFxliqlBKvrMMeo2zTbO61l10bm7AN`, exit 0, verified=true;
  reported server duration 17.707 seconds, including the changed-module build.
- All five audits used only `propext`, `Classical.choice`, and `Quot.sound`.
  This does not discharge hypotheses explicitly present in transfer theorems.
- The final publishing checkpoint separately validates the aggregate project
  and changed modules. Its terminal publication result is the final gate.

Timing: the workspace-opening request was batched with independent reads, so
its individual round-trip duration was not measured. An earlier development
job waited about 223 seconds for the worker; that was queue time, not Lean
checking time. Several intervening status requests timed out in transport.
The verification durations above are the server's reported measurements and
are separate from those delays.
