# Finite rational grids for simplicity

[XiRationalFocus](Analysis/XiRationalFocus.lean) and
[XiRationalGrid](Analysis/XiRationalGrid.lean) use
`RiemannResearch.Analysis.XiRationalFocus`.
[ParetoGramRationalGrid](RH/ParetoGramRationalGrid.lean) applies them in
`RiemannResearch.RH.Pareto.GramTransport`. The starting point is the
[56-reading certificate](RH/ParetoGramHeight.lean) for height 22.4961.
The new family retains real prime readings and changes the numerator and
pole locations. The case with 28 pairs also uses 56 nodes.

## Established identities and estimates

Write $q_i = Q+1-1/(i+1)$, $s_i=q_i^2$, $x=\gamma^2$, and $b=n+1$.
For $Q\ge 1$ and $0\le a\le Q^2$ the pulse is

$$
P_b(a,x)=\prod_{r=0}^{b-1}\left(1-\frac{(x-a)^2}
 {(x+s_{2r})(x+s_{2r+1})}\right).
$$

- `pulse_nonneg`, `pulse_center`, `pulse_anti` and `pulse_le_geometric`
  prove nonnegativity, value one at the center, monotonicity
  in the order, and geometric decay off the center for all $x\ge0$.
- `budget_eq_sum` gives the exact finite linear combination
  $B_n(Q,a)=\sum_{i<2b} c_i(Q,n,a)\,\mathrm{primeReading}(q_i)$.
  `node_mem`, `coeff_mem` and `scan_coeff_mem` keep nodes and coefficients
  in the prime subfield for rational inputs. `budget_le_enclosure` charges
  $\sum_i |c_i|e_i$ for reading errors bounded by $e_i$. The same table
  of rational enclosures works across the new cells in `extend_of_boxes`.
  Each exact real reading includes the archimedean term and the convergent
  von Mangoldt series in [PrimeXiResolventReadings](Analysis/PrimeXiResolventReadings.lean).
  A numerical application must supply verified enclosures.
- `covered` and `pulse_floor` give a deterministic sampling rule. Split
  $[0,Q^2]$ into $k$ equal cells and take $a_j=(j+1/2)Q^2/k$ for $j<k$.
  For $1\le b\le k^2$ a point in that cell has $P_b(a_j,x)\ge 3/4$,
  including both endpoints.

## Conditional research reduction under RH

- `budget_hasSum` identifies $B_n(Q,a)$ with the sum of $m_\rho P_b(a,\gamma^2)$
  over all distinct nontrivial zeros, including both signs with their analytic
  multiplicities. `budget_tendsto` and `atom_eq` give limit $2m_\rho$ at
  the squared ordinate of a zero and zero away from the squared ordinates.
- `Pass Q k n` tests $B_n(Q,a_j)<3$ at the $k$ midpoints, with $k>0$ and
  $n+1\le k^2$. `near_charge` uses both signs, so a double zero contributes
  at least $2\cdot 2\cdot(3/4)=3$ at its cell. `pass_simple` certifies all
  zeros through $Q$ from a single passing order.
- `eventually_uniform` gives an eventual simultaneous bound below every
  prescribed $c>2$ on the entire interval of targets if the cutoff is
  simple. Compactness of the target interval and monotonicity in $n$ yield
  one common order. `eventually_pass` takes $b=k^2$ and lets $k$ grow.
  `simple_iff_pass` is the fixed-height equivalence. `simple_iff_cofinal`
  uses unbounded integer cutoffs.
- `count_le_cells` gives $N(0,Q)\le k$ for a passing full grid.
  `pairs_lower` proves $Q^4<4b A^4$ as soon as $N(0,A)\ge2$. Indeed, if
  $A^2\le Q^2/(2\sqrt b)$, the first center and all those low squared
  ordinates lie in the same interval of length $Q^2/(2\sqrt b)$.
  Their two-sided charge is already at least three. The zero-count lower
  bound in [ActualZeroCountAsymptotics](Analysis/ActualZeroCountAsymptotics.lean)
  supplies such an $A$ once and for all. Thus `quartic_cost` gives a
  positive constant $c$ with $b>cQ^4$, and `fixed_order_fails` rules out
  any bounded order for these full scans. This bound concerns this family
  and this sampling rule only.
- `extend_simple` restricts tests to the cells whose upper endpoint reaches
  $L^2$ when simplicity through $L$ is known. `grid_base` applies the
  existing finite result at 22.4961. `unique_of_extension` and
  `no_bad_of_extension` recover uniqueness of labelled transport and the
  eventual disappearance of the factor-three exception set.
  `simple_iff_dyadic_extensions` starts at 22.4961 and doubles the height
  at each step.

## Open obligations

- **Standing input.** RH appears explicitly. GRH and ERH are unnecessary
  for these implications.
- **Open.** Bound the signed reading sums strictly below three on every
  required cell of each new shell, independently of simplicity. Equivalently,
  prove that full scans pass at cofinally many integer cutoffs. The convergence
  argument alone gives no such bound at a multiple zero. An isolated double
  zero would have limiting budget four at its squared ordinate.
- **Open.** Supply the arithmetic enclosures for a new numerical cutoff.
  The results above preserve the established height 22.4961.
