# Two-mark Gibbs coupling on one actual-ordinate ensemble

Date: 2026-12-22

## Status

| Item | Status |
|---|---|
| Finite covariance polarization | Lean-verified |
| Gibbs specialization for two marks on the same state space | Lean-verified |
| Nonnegative interaction from co-monotone exponentiated marks | Lean-verified |
| Joint invariance principle for the two arithmetic mark fields | Open |
| Identification with an SHE, Airy sheet, or directed landscape | Conditional on that joint invariance principle and the model-specific scaling theorem |
| Shrinking-window transfer to fixed-shift prime counts | Open; weak field convergence is insufficient |

The Lean declarations are in `RiemannResearch/Analysis/TwoMarkGibbsCoupling.lean`.
They are deterministic finite identities and use neither RH nor GRH.

**Evidence.** Commit 682997cce43da1fa3a9763fa2435ec85e84ba5b7;
authoritative checkpoint job_PoVA1i5r-6YO5WxYp7MMOHMVSWHMhwui;
clean integrated full-build receipt
<https://app.buildbuddy.io/invocation/bd0fc512-1427-4261-a171-6018f48989e1>.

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
