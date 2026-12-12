# Periodic centering of logarithmic prime-pair spectra

Source baseline: `e3be3d734679a4c1a89fc2c47457144adbe200e4`.
The full proofs and growth regimes are in [Periodic prime centering](PERIODIC_PRIME_CENTERING.md).

## Established Lean declarations

The underlying coefficient is the actual Mathlib von Mangoldt function.
The annulus is `Ioc floor(A X) floor(B X)`, with `0 < A < B`, and both sites
remain inside this annulus in each autocorrelation.

- `parity_one_limit`: with baseline `2 1_{n odd}`, the lag-one correlation
  divided by X tends to zero. There is no PNT or prime-pair hypothesis.
- `parity_odd_annular_rate`: for each fixed d > 0, the absolute normalized
  correlation is at most `8 k log(2) log(X)/X`, uniformly over every odd
  `h <= floor(d log X)`, eventually. Here k is fixed with `B < 2^k A`.
- `odd_supported_product_exact`: both power-of-two exception terms are
  retained exactly for any baseline vanishing on even sites.
- `wheel_odd_shift_limit`: for even wheel schedules and odd shifts
  `h(X) <= floor(d log X)` eventually, normalized vanishing follows from
  `(W/phi(W))/X -> 0`; `W=o(X)` is a sufficient
  elementary condition. Fixed even W satisfies this automatically.
- `alternating_geometric_exact` and `interval_power_change_bound`: exact
  geometric cancellation and a finite diagonal-energy perturbation estimate.
- `parity_intervalMass_difference_tendsto`: the two fixed-radius masses
  differ by a quantity tending to zero unconditionally.
- `rationalParitySpectralIntervalMass_iff`: the old and parity-centered
  rational interval-mass criteria are equivalent.
- `sharpPairAverage_of_parity_intervalMass`: the existing sharp prime-pair
  conclusion follows from the equivalent parity-centered arithmetic premise.
- `sum_wheelCentering`, `sum_one_sub_wheelCentering`, and
  `sum_sq_one_sub_wheelCentering`: period mean W, correction mean zero, and
  correction energy `W (W/phi(W)-1)` for every positive W.
- `geometricPolynomial_mul_completeBlocks`: exact complete-period
  cancellation holds also at z = 1.
- `wheel_intervalMass_difference_tendsto` and `wheel_intervalMass_limit_iff`:
  every fixed positive W preserves every fixed-radius finite mass limit.

## Paper proofs and growth investigations

The written proof gives the sharper parity comparison

`|M_2-M_1| <= 4 sqrt(C r/X) + 4r/(X log X)`

from `D_1 <= C X log X`. Fixed wheels have Fourier correction at most
`(pi+2)W` on `|x| <= 1/(2W)`. Thus W=o(log X) gives unconditional mass
comparison on every fixed unfolded interval. The largest primorial below
sqrt(log X) supplies an explicit schedule without using prime asymptotics.

For squarefree W, the stronger Fourier-cell estimates give:

- Unconditional difference tending to zero if
  `H_W=o(log X)` and `W(2^omega(W)-1)=o(sqrt X)`, with
  `H_W=product_{p|W}(1+p^2/(p-1)^2)`.
- Equivalence of finite limits under the weaker costs
  `W/phi(W)=o(log X)` and
  `W(2^omega(W)-1)=o(sqrt(X log X))`. For primorial cutoffs, classical PNT
  and Mertens estimates permit `w <= (1/2-epsilon) log X`.

The latter preserves conjectural finite limits without claiming that the
difference tends to zero when both masses diverge.

For any fixed W and odd prime q not dividing W, fixed-modulus AP-PNT gives
the remaining half-period uniform-discrepancy obstruction
`liminf sup |M_W-m_X r| >= (B-A)/(q-1)^2`, including fitted slopes m_X.
Parity centering still has the q=3 obstruction `(B-A)/4` at moving radius
`(log X)/3`. These growing-modulus and rational-peak arguments are not
claimed as newly Lean-verified declarations.

## Open arithmetic inputs

The actual fixed-radius limit remains open. Removing local residue bias
does not prove even-shift Hardy--Littlewood correlations. Fixed-W AP-PNT
does not automatically supply uniform estimates for a prescribed growing W.

The [FMZ/Pareto audit](FMZ_AND_PARETO_CENTERING_AUDIT.md) records the existing
moving-test Fourier budgets, the distinction between the arithmetic value
at the identity and the zero-ordinate average, and the current exclusions of
both centered and positive Fourier-band targets on the fixed Montgomery
chart. None of these supplies the missing prime-pair interval-mass estimate.
