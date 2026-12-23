# Two-mark Gibbs coupling on one actual-ordinate ensemble

Date: 2026-12-22

## Status

| Item | Status |
|---|---|
| Finite covariance polarization | Lean-verified |
| Gibbs specialization for two marks on the same state space | Lean-verified |
| Nonnegativity of each single-mark pair energy | Lean-verified |
| Exact scaled-square identity for the mixed interaction | Lean-verified |
| Two-sided scaled absolute bound | Lean-verified |
| Nonnegative interaction from co-monotone exponentiated marks | Lean-verified |
| Compact translated fields for growing X with log X = o(log log T) | Paper proof, conditional on the character estimate (3). Independent constant limits at the unfolded scale |
| Brownian paths and Airy sheet after changing to cumulative variance and segmenting rows | Separate paper construction, with Brownian last-passage input |
| Joint invariance principle with localization for the original Gibbs passage | Open |
| Identification with an SHE, Airy sheet, or directed landscape | Conditional on that joint invariance principle and the model-specific scaling theorem |
| Shrinking-window transfer to fixed-shift prime counts | Open; weak field convergence is insufficient |

See [the two-mark limit proof](Analysis/TwoMarkGaussianLimit.md). The finite
lemmas in `Analysis/TwoMarkMoments.lean` cover `mixed_exact`, `mixed_bound`,
`bulk_bound`, `defect_exact`, `defect_bound`, `clock_variance`, `clock_mass`
and `fourth_transfer`. The character estimate, prime asymptotics, Gaussian
limits, tightness and passage theorems remain outside those declarations.

### Conditional reductions for the translated fields and variance paths

In `Analysis/TwoMarkGaussian.lean`, `Expansion.transfer` and
`comparison_of_moments` reduce the comparison of characteristic functions
to fixed character boxes, vanishing coefficient costs, Taylor inequalities
and an even-moment tail on the Haar side. `local_block` bounds a centered
block's characteristic error by twice its uniform bound times its variance
when the uniform bound is at most one. `Blocks.gaussian_product`,
`Blocks.cf_limit` and `joint_gaussian` give a four-dimensional weak limit
from these comparisons, limiting variances and local block errors.
`carrier_limit` and `spatial_limit` treat a pair of continuous functions on
one compact set, for the real sinusoidal carrier (constant at
frequency zero). This does not cover the continuous spectrum when W(0) ≠ 0.

In `Analysis/TwoMarkPassage.lean`, `bulkLaw` is the actual multiplicity-weighted
dyadic sample. `Sample` specifies a complete ordered enumeration of the
nonzero weighted prime powers in the two residue classes. `Sample.variance_identity`
checks its normalization. `translated_limit` transfers the coefficient law to
compact translated fields with deterministic continuous scaling and centering,
given an integrable uniform error of vanishing mean. `Layer.start`, `Layer.finish` and
`clock_quadrature` relate the paths and quadratures at one shared ordinate.
`field_lipschitz` is uniform over the endpoint set. `loss_rate` controls
edge amplification of a C/q² comparison error with 2q rows. `airy_transfer`
and `clock_sheet` transport an input Brownian endpoint limit through the
specified alternating segmentation of two variance paths.

| Provider for the arithmetic specialization | Status |
|---|---|
| Construction of the required Sample sequence and actual Fourier word and Taylor estimates | Open in Lean |
| Haar block instantiation, projected variance limits and compact spatial approximation | Open in Lean |
| Clock comparison against two independent Brownian paths at the required rate | Open in Lean |
| Brownian segmentation law and DOV Theorem 1.3 for the particular input measures | External input |
| Physical Gibbs passage localization and fixed shift-two positivity | Open |

The formal reductions make no assertion of shift-two positivity. The
quantitative lemmas in the manuscript are paper arguments unless separately
identified above.

The Gibbs declarations are in `RiemannResearch/Analysis/TwoMarkGibbsCoupling.lean`.
They are deterministic finite identities and use neither RH nor GRH.

**Evidence.** Commit 682997cce43da1fa3a9763fa2435ec85e84ba5b7;
authoritative checkpoint job_PoVA1i5r-6YO5WxYp7MMOHMVSWHMhwui;
clean integrated full-build receipt
<https://app.buildbuddy.io/invocation/bd0fc512-1427-4261-a171-6018f48989e1>.

The scaled extension passed focused Bazel job
`job_qiE3WH3vgLL3QEoXrHBUuC_tmmzn8PdU`. Its declarations are
`markEnergy_nonneg`, `gibbs_scaled_square_identity`,
`gibbs_scaled_upper`, and `gibbs_scaled_abs_bound`.

## One common averaging space

For a bulk height \(T\), sample an actual nontrivial zeta ordinate
\(\gamma\in(T,2T]\) with probability proportional to its analytic
multiplicity \(m_\gamma\). No simplicity assumption is made. Local spatial
coordinates are unfolded by \(u\mapsto\gamma+2\pi u/\log T\).

Use two prime families fixed independently of the desired twin-prime outcome:
\[
 \mathcal P=\{p>3:p\equiv2\pmod 3\},\qquad
 \mathcal Q=\{q>3:q\equiv1\pmod 3\}.
\]
For a compactly supported smooth weight \(W\), define the signed marked field
\[
 \Phi_{\mathcal P,X}(\gamma,u)=
 \sum_{\substack{p\in\mathcal P,\ k\ge1}}
 \frac{\log p}{p^{k/2}}W(p^k/X)
 \cos\!\left(k\log p\,(\gamma+2\pi u/\log T)\right),
\]
and define \(\Phi_{\mathcal Q,X}\) by replacing \(\mathcal P\) with
\(\mathcal Q\). The support of \(W\) makes both sums finite. Prime powers,
their coefficients, the signs of the cosine terms, the weight endpoints, and
the shared sampled ordinate are all retained. Centering and normalization must
use this same multiplicity-weighted ordinate law.

Every twin pair above \(3\) has its lower prime in \(\mathcal P\) and upper
prime in \(\mathcal Q\). Thus the dyadic gap-two count is
\[
 \#\{p\in(X,2X]\cap\mathcal P:p+2\in\mathcal Q\}.
\]
This definition does not supply or detect a pair by construction.

## Exact finite identity

Let \(I\) be a finite path or mesh-state space, \(A_i\) the common base
energy, and \(P_i,Q_i\) the two accumulated mark energies. At inverse
temperature \(\beta\), put
\[
 Z(E)=\sum_{i\in I}e^{\beta E_i}
\]
and
\[
 \mathcal C_{P,Q}
 =Z(A+P+Q)Z(A)-Z(A+P)Z(A+Q).
\]
Then
\[
 2\mathcal C_{P,Q}
 =\sum_{i,j\in I}e^{\beta A_i}e^{\beta A_j}
   \bigl(e^{\beta P_i}-e^{\beta P_j}\bigr)
   \bigl(e^{\beta Q_i}-e^{\beta Q_j}\bigr).
\]
This is an exact finite equality, not an asymptotic statement. It applies
after any finite Brownian concatenation or polymer discretization by taking
\(i\) to be the path index. It also exposes the central obstruction:
\(\mathcal C_{P,Q}\) has no unconditional sign. A nonnegative conclusion
needs a separately proved covariance estimate, for example pairwise
co-monotonicity of the exponentiated marks. RH and GRH alone do not provide
that sign in the current argument.

A constant mark gives exactly zero interaction.  Therefore adding a
deterministic centering constant to either field does not manufacture mixed
dependence.

For the single-mark pair energies
\[
 E_P=\sum_{i,j}e^{\beta A_i}e^{\beta A_j}
       \bigl(e^{\beta P_i}-e^{\beta P_j}\bigr)^2,
 \qquad
 E_Q=\sum_{i,j}e^{\beta A_i}e^{\beta A_j}
       \bigl(e^{\beta Q_i}-e^{\beta Q_j}\bigr)^2,
\]
the formalized scaled-square identity is
\[
 t^2E_P+E_Q-4t\mathcal C_{P,Q}
 =\sum_{i,j}e^{\beta A_i}e^{\beta A_j}
   \left[t\bigl(e^{\beta P_i}-e^{\beta P_j}\bigr)
    -\bigl(e^{\beta Q_i}-e^{\beta Q_j}\bigr)\right]^2.
\]
Consequently, for every real \(t\),
\[
 \left|4t\mathcal C_{P,Q}\right|\le t^2E_P+E_Q.
\]
These are deterministic finite statements. They assume neither RH, GRH,
simplicity, GUE, Hardy--Littlewood, ratios, independence, nor a covariance
sign. They are upper-control identities only: they do not prove that the
mixed interaction is positive or that shift-two pairs occur.

## Relation to stochastic limits

Alberts--Khanin--Quastel construct the continuum directed random polymer from
space-time white noise, with transition probabilities determined by the
stochastic heat equation (arXiv:1202.4403).  Dauvergne--Ortmann--Virág
construct the Airy sheet and directed landscape as the Brownian
last-passage scaling limit (arXiv:1812.00309).  Wu proves a positive-temperature
KPZ-to-directed-landscape convergence for narrow-wedge solutions
(arXiv:2301.00547).  None of these theorems identifies the arithmetic fields
above with their driving noise.  The missing arithmetic statement is a joint
functional invariance principle for
\((\Phi_{\mathcal P,X},\Phi_{\mathcal Q,X})\), including its cross-covariance and
uniform localization error.

The exact finite identity survives before the limit and therefore gives the
correct quantity that a two-field convergence theorem must control.  It does
not by itself imply simplicity, bulk GUE, Hardy--Littlewood, or any
shrinking-window prime-pair lower bound.

## Next obstruction

Prove a quantitative bound for the signed pair sum on the actual
multiplicity-weighted ordinate ensemble, uniformly at the polymer mesh scale.
For the gap-two application, the estimate must distinguish
\(\mathcal P\)-to-\(\mathcal Q\) correlations at shift \(2\) and must remain
strong enough after localization to dyadic blocks.  A fixed-dimensional weak
limit cannot supply this rare-event estimate.
