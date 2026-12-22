# Two-mark Gibbs coupling on one actual-ordinate ensemble

Date: 2026-12-22

## Status

| Item | Status |
|---|---|
| Finite covariance polarization | Lean-verified after the receipt below |
| Gibbs specialization for two marks on the same state space | Lean-verified after the receipt below |
| Nonnegative interaction from co-monotone exponentiated marks | Lean-verified after the receipt below |
| Joint invariance principle for the two arithmetic mark fields | Open |
| Identification with an SHE, Airy sheet, or directed landscape | Conditional on that joint invariance principle and the model-specific scaling theorem |
| Shrinking-window transfer to fixed-shift prime counts | Open; weak field convergence is insufficient |

The Lean declarations are in `RiemannResearch/Analysis/TwoMarkGibbsCoupling.lean`.
They are deterministic finite identities and use neither RH nor GRH.

## One common averaging space

For a bulk height (T), sample an actual nontrivial zeta ordinate
(gammain(T,2T]) with probability proportional to its analytic
multiplicity (m_gamma).  No simplicity assumption is made.  Local spatial
coordinates are unfolded by (umapstogamma+2pi u/log T).

Use two prime families fixed independently of the desired twin-prime outcome:
[
 {cal P}={p>3:pequiv2pmod 3},qquad
 {cal Q}={q>3:qequiv1pmod 3}.
]
For a compactly supported smooth weight (W), define the signed marked fields
[
 Phi_{{cal P},X}(gamma,u)=
 sum_{substack{pin{cal P},,kge1}}
 rac{log p}{p^{k/2}}W(p^k/X)
 cos!left(klog p,(gamma+2pi u/log T)ight),
]
and define (Phi_{{cal Q},X}) by replacing ({cal P}) with ({cal Q}).
The support of (W) makes both sums finite.  Prime powers, their coefficients,
the signs of the cosine terms, the weight endpoints, and the shared sampled
ordinate are all retained.  Centering and normalization must be performed
with respect to this same multiplicity-weighted ordinate law.

Every twin pair above (3) has its lower prime in ({cal P}) and upper
prime in ({cal Q}).  Thus the dyadic gap-two count is
[
 #{pin(X,2X]cap{cal P}:p+2in{cal Q}}.
]
This definition does not supply or detect a pair by construction.

## Exact finite identity

Let (I) be a finite path or mesh-state space, (A_i) the common base
energy, and (P_i,Q_i) the two accumulated mark energies.  At inverse
temperature (eta), put
[
 Z(E)=sum_{iin I}e^{eta E_i}
]
and
[
 {cal C}_{P,Q}
 =Z(A+P+Q)Z(A)-Z(A+P)Z(A+Q).
]
Then
[
 2{cal C}_{P,Q}
 =sum_{i,jin I}e^{eta A_i}e^{eta A_j}
   igl(e^{eta P_i}-e^{eta P_j}igr)
   igl(e^{eta Q_i}-e^{eta Q_j}igr).
]
This is an exact finite equality, not an asymptotic statement.  It applies
after any finite Brownian concatenation or polymer discretization by taking
(i) to be the path index.  It also exposes the central obstruction:
({cal C}_{P,Q}) has no unconditional sign.  A nonnegative conclusion needs
a separately proved covariance estimate, for example pairwise co-monotonicity
of the exponentiated marks.  RH and GRH alone do not provide that sign in the
current argument.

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
((Phi_{{cal P},X},Phi_{{cal Q},X})), including its cross-covariance and
uniform localization error.

The exact finite identity survives before the limit and therefore gives the
correct quantity that a two-field convergence theorem must control.  It does
not by itself imply simplicity, bulk GUE, Hardy--Littlewood, or any
shrinking-window prime-pair lower bound.

## Next obstruction

Prove a quantitative bound for the signed pair sum on the actual
multiplicity-weighted ordinate ensemble, uniformly at the polymer mesh scale.
For the gap-two application, the estimate must distinguish
({cal P})-to-({cal Q}) correlations at shift (2) and must remain
strong enough after localization to dyadic blocks.  A fixed-dimensional weak
limit cannot supply this rare-event estimate.
