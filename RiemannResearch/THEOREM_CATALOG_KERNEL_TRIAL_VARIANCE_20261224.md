# Trial variance on two intervals

[KernelTrialVariance](Analysis/KernelTrialVariance.lean) uses the namespace
`RiemannResearch.Analysis.KernelTrialVariance` (ZS-02 paper-694).

- `split_square` splits the squared errors for positive real weights a,b,
  means x,y and common trial u into the squared weighted mean deviation
  and the exact dispersion ab(x−y)²/(a+b).
- `dispersion_floor` proves the dispersion is positive for unequal means
  and bounds the squared errors below for every u.

These are finite algebraic results. Open in the zeta application are the
uniform choice of witness intervals in Lean and the independent cofinal
estimate with every occurrence retained. The algebra assumes no RH.

## Gain from one split (ZS-02 paper-762)

- `refinement_gain` gives the change in the sum of squared widths over
  increments when a cell splits into widths x,y with increments J,K > 0.
  For arbitrary real x,y the gain is (Kx−Jy)² / (JK(J+K)).
  This finite identity uses no zeta assumptions and gives no cofinal bound.

## Dual trial errors (ZS-02 paper-896)

- `dual_cell` retains the square (x−Jz)²/J for any real x,z and J > 0.
- `dual_node` combines two adjacent trials z,w at a shared endpoint x.
  Both outer endpoints survive, and the shared box [l,u] contributes
  2((z−w)x−min((z−w)l,(z−w)u)). The equality holds for arbitrary real
  endpoints with positive denominators. Membership l ≤ x ≤ u is needed
  only to infer a nonnegative box term.

The independent cofinal estimate for all occurrences remains open.
