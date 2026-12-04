# Effective approximation of prime-denominator Nyman trials

Continuation of commit `5884908807b7145d198850d4c63305a117670ea2`.
Source of the modulus argument: user-provided jump-interval construction.
All norms in this note use Lebesgue measure on `(0,1)`; replacing that
interval by `(0,1]` does not change an integral.

## Results and scope

For `0 <= a < b <= 1`, write `delta = b-a` and

\[
 g_a(t)=\{a/t\}-a\{1/t\}.
\]

The physical complex Hilbert-space generators satisfy

\[
 \frac{\delta}{4}H_{\lfloor a/(2\delta)\rfloor}
 \le \|g_b-g_a\|_2^2
 \le 2\delta\bigl(4+\log(1/\delta)\bigr),
 \qquad H_n=\sum_{k=1}^n\frac1k.
\]

The upper estimate is `generator_sub_norm_sq_le` in
[NymanGeneratorModulus.lean](RH/NymanGeneratorModulus.lean). The arbitrary
finite-cutoff and floor-cutoff lower estimates are
`generator_sub_norm_sq_lower` and `generator_sub_norm_sq_lower_floor` in
[NymanGeneratorLowerBound.lean](RH/NymanGeneratorLowerBound.lean).
These statements have no RH or capacity-saturation hypothesis. Their
guarded axiom checks use only `propext`, `Classical.choice`, and `Quot.sound`.

The rounding and explicit cutoff results are in
[NymanPrimeTrialApproximation.lean](RH/NymanPrimeTrialApproximation.lean).
The finite residual bound is in
[NymanFiniteTrialResidual.lean](RH/NymanFiniteTrialResidual.lean).
Publication of these Lean sources is gated by the managed full-project
Bazel/BuildBuddy checkpoint. Isolated snippet checks and external arithmetic
are distinguished from that acceptance below.

## Exact identities and the upper estimate

The cancellation of the continuous terms gives the pointwise identities

\[
 g_a(t)=a\lfloor1/t\rfloor-\lfloor a/t\rfloor,
 \qquad
 g_b(t)-g_a(t)=\delta\lfloor1/t\rfloor-D(t),
\]

where

\[
 D(t)=\lfloor b/t\rfloor-\lfloor a/t\rfloor,
 \qquad h(t)=\{b/t\}-\{a/t\}=\delta/t-D(t).
\]

On `(0,delta]`, `|h| <= 1`, so its squared integral is at most `delta`.
For `t >= delta`, `0 <= delta/t <= 1`, hence `D(t)` is either zero or one.
Consequently

\[
 h(t)^2\le\delta^2/t^2+D(t).
\]

The jump intervals are

\[
 J_k=(a/k,b/k].
\]

The half-open convention agrees exactly with crossing an integer:

\[
 a/t<k\le b/t \quad\Longleftrightarrow\quad t\in J_k.
\]

Thus, for `t >= delta`, all jumps occur among
`1 <= k <= floor(1/delta)`, and

\[
 D(t)=\sum_{k=1}^{\lfloor1/\delta\rfloor}{\bf1}_{J_k}(t).
\]

The Lean upper proof uses the corresponding finite indicator majorant;
it does not require an infinite sum or an exchange of infinite integrals.
Each interval has length `delta/k`. With
`N=floor(1/delta)` and `H_N <= 1+log(1/delta)`,

\[
 \int_\delta^1 D(t)\,dt\le\delta H_N,
 \qquad
 \int_\delta^1\frac{\delta^2}{t^2}\,dt
 =\delta-\delta^2\le\delta.
\]

It follows that

\[
 \int_0^1 h(t)^2\,dt\le\delta\bigl(3+\log(1/\delta)\bigr).
\]

Finally, `g_b-g_a=h-delta{1/t}`, so

\[
 \|g_b-g_a\|_2^2
 \le2\int_0^1h(t)^2\,dt+2\delta^2
 \le2\delta\bigl(4+\log(1/\delta)\bigr).
\]

The Hilbert norm is connected to this actual integral by
`generator_sub_norm_sq_eq_integral`; integrability is supplied by
`realGenerator_sub_sq_integrable`.

## Disjoint jumps and the lower estimate

The stronger finite-cutoff form is: for any natural number `n` satisfying
`2 delta n <= a`,

\[
 \frac\delta4\sum_{k=1}^n\frac1k\le\|g_b-g_a\|_2^2.
\]

The case `n=0` is immediate. Otherwise `a>0`. If `1 <= k < l <= n`,

\[
 \frac b l\le\frac b{k+1}\le\frac a k,
\]

because `k delta <= a/2 <= a`. The intervals `J_k` are therefore disjoint,
including their endpoint conventions, and are contained in `(0,1]`.

For `t in J_k`, the floor gap is at least one and
`delta/t <= delta k/a <= 1/2`. Since `{1/t} >= 0`,

\[
 g_b(t)-g_a(t)
 =\delta/t-D(t)-\delta\{1/t\}\le-1/2.
\]

Integrating the lower bound `1/4` over the disjoint intervals proves the
finite-cutoff claim. Substituting `n=floor(a/(2 delta))` proves the requested
formula. The Lean lower proof needs only `D >= 1`, not an exact one-jump
identity, so it retains every crossing before bounding it.

For fixed `a in (0,1)` and `delta -> 0`, the harmonic lower bound has order
`delta log(1/delta)`. Hence the upper modulus has the correct order in the
parameter error. This does not assert that every prime rounding loses that
much: its actual parameter error can be much smaller than `1/p`, or zero,
and different summands may cancel.

## Prime-denominator rounding and effective cutoffs

For a finite trial `f=sum_i c_i g_{a_i}` with `0<a_i<1`, select distinct,
strictly increasing primes `p_i` and set

\[
 m_i=\lfloor p_i a_i\rfloor,\qquad
 b_i=m_i/p_i,\qquad f_p=\sum_i c_i g_{b_i}.
\]

If `p_i>1/a_i`, then `0<m_i<p_i`; this is proved by
`primeRoundedNumerator_proper`. The actual floor-rounding arithmetic gives
`0 <= a_i-b_i < 1/p_i`. Exact rounding is handled separately and has zero
cost. The function `x(4-log x)` increases on `(0,1]`, so

\[
 \|g_{b_i}-g_{a_i}\|_2
 \le\sqrt{\frac{2(4+\log p_i)}{p_i}}.
\]

The triangle inequality in the complex Hilbert space now gives

\[
 \boxed{\quad
 \|f_p-f\|_2\le
 E:=\sum_i|c_i|\sqrt{\frac{2(4+\log p_i)}{p_i}}.
 \quad}
\]

This is `primeRoundedTrial_error`, with the more general admissible-grid
form `finiteTrial_prime_rounding_norm_le`. The numerical estimate is valid
for all positive integer denominators; primality and distinctness place
the rounded sum in the dictionary from the starting commit. Choose primes
successively above the previous prime and all numerical cutoffs, as in
the existing `PrimeTrial` construction. They can also be required to exceed
any prescribed denominator cutoff or to lie in a given unbounded supply
of primes. No uniform gap bound for an arbitrary prime supply is asserted.

An explicit sufficient prescription is

\[
 A=\sum_i|c_i|,\quad \varepsilon>0,\quad
 q=\max\{1,A/\varepsilon\},\quad
 P(q)=16q^2(1+\log q).
\]

Choose each prime so that

\[
 p_i\ge P(q),\qquad p_i>1/a_i,
\]

as well as the distinctness and cutoff conditions. Then

\[
 \sqrt{2(4+\log p_i)/p_i}\le1/q,
 \qquad E\le A/q\le\varepsilon.
\]

The Lean declarations `effectiveDenominatorCutoff_budget`,
`denominator_error_le_effective`, `effectiveDenominator_coefficient_budget`,
and `finiteTrial_effective_rounding` prove these constants. The proof uses
`log 16 <= 4` and `log(1+log q) <= log q` for `q>=1`. The denominator
requirement therefore has size

\[
 O\!\left((A/\varepsilon)^2
          (1+\log(A/\varepsilon))\right)
\]

when `A/epsilon >= 1`. Different per-term budgets can be used in the
coefficient-weighted bound instead of the uniform cutoff.

The residual transfer preserves the full square:

\[
 \|1-f_p\|_2\le\|1-f\|_2+E,\qquad
 \|1-f_p\|_2^2\le(\|1-f\|_2+E)^2.
\]

These are `trial_residual_transfer` and `trial_residual_sq_transfer`.

## Certified finite residuals

For rational parameters and rational real coefficients, the exact floor
identity makes `r(t)=1-sum_i c_i g_{a_i}(t)` a rational step function. Given
a rational cutoff `0<tau<=1`, partition `[tau,1]` at the points

\[
 \{\tau,1\}\cup\{1/k\in[\tau,1]\}
 \cup\bigcup_i\{a_i/k\in[\tau,1]\}.
\]

For consecutive distinct breakpoints `x_j<x_{j+1}`, evaluating the residual
at their midpoint gives the exact rational head integral

\[
 S_\tau=\sum_j(x_{j+1}-x_j)
 r\!\left(\frac{x_j+x_{j+1}}2\right)^2.
\]

Since `|g_a|<=1` for `0<=a<=1`,

\[
 \boxed{\quad S_\tau\le\|r\|_2^2
 \le S_\tau+\tau(1+A)^2.\quad}
\]

Thus `tau <= eta/(1+A)^2` certifies the squared residual to uncertainty at
most `eta`. The Lean residual module proves the exact head/tail split and
its analytic inequalities for complex coefficients and real parameters.
The finite breakpoint enumeration and Python arithmetic are external
computations, not kernel-checked evaluations of those integrals.

The complete reproduction program is in
[NYMAN_TRIAL_CERTIFIER.md](NYMAN_TRIAL_CERTIFIER.md).
It accepts exact rational data and rejects floating-point inputs. Copy its
Python block to a local file named `nyman_trial_certificate.py` and run

```sh
python3 nyman_trial_certificate.py --output nyman_trial_certificate.json
```

The deterministic output is retained in
[NYMAN_TRIAL_CERTIFICATE.json](NYMAN_TRIAL_CERTIFICATE.json).

### Accelerated reciprocal example

For reciprocal integer parameters `a_i=1/p_i`, put `u=1/t` and

\[
 r_n=1-\sum_i c_i\frac{n\bmod p_i}{p_i},\quad
 Q=\operatorname{lcm}(p_i),\quad
 \mu=Q^{-1}\sum_{n=0}^{Q-1}r_n^2.
\]

For integer `U` divisible by `Q`, define
`S_U=sum_{n=1}^{U-1} r_n^2/(n(n+1))`. Periodic integration by parts gives

\[
 \left|\|r\|_2^2-(S_U+\mu/U)\right|
 \le\mu Q/U^2.
\]

Indeed, the primitive of `r_floor(u)^2-mu` vanishes after each full period
and has absolute value at most `mu Q`. Integrating it against `2/u^3`
gives the displayed tail radius. This accelerated tail argument is recorded
here analytically and used by the script; it has not been formalized in Lean.

For

\[
 (a_i)=(1/2,1/3,1/5,1/7),\qquad
 (c_i)=(4619/5000,4197/5000,3209/5000,4891/10000),
\]

the exact-rational computation at `Q=210`, `U=21000` yields

\[
 \mu=116523742771/735000000000,
 \qquad
 0.029870921\le\|r\|_2^2\le0.029871073.
\]

The endpoints are rounded outwards using rational arithmetic. The script
checks zero and endpoint trials and independently compares the two head
integration methods at `U=420`. This example validates a finite certificate;
it is not a new small-deficit bound competing with the existing capacity
estimates. It uses only reciprocal generators, a restricted dictionary.

## What remains open

The starting commit already proves

\[
 \inf_{x\in\mathrm{PrimeTrial}(P,B)}\|1-x\|_2^2
 =1-C_*,\qquad
 C_*=\sup_K C_K,
\]

for every unbounded supply of primes and every lower denominator cutoff.
See `primeTrial_infDist_sq` in
[NymanPrimeDenominatorTrials.lean](RH/NymanPrimeDenominatorTrials.lean).

The new modulus supplies an effective replacement of a specified finite
trial by legal prime-denominator trials. The finite residual bound supplies
a way to certify specified rational trials. Neither statement supplies
trials whose certified residuals tend to zero. To prove capacity saturation
one still needs a sequence `f_n` with certified `||1-f_n||_2 -> 0`, together
with a rounding budget `E_n -> 0`, or another independent argument forcing
`1-C_*=0`. If coefficient masses grow, the denominator requirements must
grow with them. Increasing denominators while holding an arbitrary trial
fixed merely recovers that trial and its existing residual.

**Open obligation: capacity saturation `C_*=1`. No RH conclusion is claimed.**

## Direct staircase bound and finite-search conditioning

Let \(\delta=b-a\) and \(D(t)=\lfloor b/t\rfloor-\lfloor a/t\rfloor\).
On \(t\ge\delta\), the exact half-open jump sum is \(D(t)\in\{0,1\}\).
With \(v(t)=\delta\lfloor1/t\rfloor\in[0,\delta/t]\), one has
\((v-D)^2=v^2+D-2vD\le(\delta/t)^2+D\).
On \(0<t<\delta\), the difference of two fractional parts has absolute
value at most one, so \(|g_b-g_a|\le 1+\delta\). Keeping the exact integral
\(\int_\delta^1(\delta/t)^2\,dt=\delta-\delta^2\) gives
\[
 \|g_b-g_a\|_2^2
 \le \delta(1+\delta)^2+\delta-\delta^2+
       \delta H_{\lfloor1/\delta\rfloor}
 \le \delta(3+\delta+\delta^2+\log(1/\delta)).
\]
The exact crossing identity is `nymanJumpSum_eq_floor_sub` and the
upper bound is `generator_sub_norm_sq_le_sharper`.
The same disjoint-interval argument gives the leading constant analytically.
For \(k\le a/\delta\), disjointness follows from
\(b/(k+1)\le a/k\). Each such interval lies above \(\delta\) and
has \(D=1\) and \(v\le\delta k/a\). The squared difference is
\((1-v)^2\ge1-2\delta k/a\). Integrating over these intervals gives
\[
 \|g_b-g_a\|_2^2\ge
 \delta H_{\lfloor a/\delta\rfloor}
 -2\delta^2\lfloor a/\delta\rfloor/a
 \ge \delta\log(a/\delta)-2\delta.
\]
For fixed \(0<a<1\), the lower and upper bounds give
\(\|g_{a+\delta}-g_a\|_2^2=\delta\log(1/\delta)+O_a(\delta)\).

The increasing envelope \(\delta(5+\log(1/\delta))\) gives the squared
grid error \((5+\log p)/p\). With \(A=\sum_i|c_i|\),
\(q=\max(1,A/\varepsilon)\), the cutoff \(8q^2(1+\log q)\) suffices.
At \(P=8q^2(1+\log q)\), use \(\log 8\le3\) and
\(\log(1+\log q)\le\log q\) to get \(5+\log P\le P/q^2\).
The same coefficient weights give `primeRoundedTrial_error_sharper`.
The theorem `exists_primeTrial_norm_sub_le_budget` selects a legal trial
from any unbounded supply of primes.

For a dictionary with synthesis operator \(S\) and rounded operator \(S'\),
let \(e_i\) bound the norm error of column \(i\) and \(e=(\sum_i e_i^2)^{1/2}\).
Cauchy–Schwarz gives \(\|S'-S\|_{\rm op}\le e\), so its singular values
move by at most \(e\). If the original least singular value is greater
than \(e\), this certifies full column rank after rounding and bounds the
rounded condition number by
\((\sigma_{\max}(S)+e)/(\sigma_{\min}(S)-e)\). Conversely,
the unit coefficient vector \((e_i^{\rm std}-e_j^{\rm std})/\sqrt2\)
for a pair of neighboring parameters gives the bound
\(\lambda_{\min}(S^*S)\le\|g_{a_i}-g_{a_j}\|_2^2/2\).
Fine parameter meshes can therefore introduce nearly dependent columns.
For a rational dictionary, the exact head Gram matrix is a positive
semidefinite lower bound for the full Gram matrix. Checking that this
head matrix minus \(sI\) is positive definite gives a lower bound
\(\sqrt{s}\) for the original least singular value.
For a fixed coefficient vector, the appropriate error in transferring a
residual certificate is the directly weighted bound \(E=\sum_i|c_i|e_i\).
A squared certificate \([L,U]\) for the original trial transfers to
\[
 [\,\max(0,\sqrt L-E)^2,\;(\sqrt U+E)^2\,].
\]
A direct head/tail computation on the rounded trial yields a second
interval for the same squared residual, which can be intersected with
the transferred interval.

For the four fixed denominators \(2,3,5,7\), exact rational minimization
on \((1/210,1)\) over all coefficient vectors gives a lower bound
\(0.030709129\) for every numerator tuple other than \((1,1,1,1)\).
The existing all-one trial has full squared residual at most
\(0.029871073\), so that numerator tuple is optimal among these 48
tuples. The argument holds for complex coefficients because the imaginary
part adds a nonnegative squared norm to the real target error. These
comparisons use external rational arithmetic. The reproduction code is
in [NYMAN_TRIAL_CERTIFIER.md](NYMAN_TRIAL_CERTIFIER.md#fixed-denominator-search).

The approximation and finite certificates leave the cofinal question
\(1-C_*=0\) open.
