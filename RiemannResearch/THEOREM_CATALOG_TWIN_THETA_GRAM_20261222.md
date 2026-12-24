# Ordinary and inert endpoints in the mixed Gram matrix

[Theta Gram](Analysis/TwinThetaGram.lean) · [Anchored columns](Analysis/TwinThetaOrdinateGram.lean) · [Paper argument](Analysis/TwinThetaGram.md)

## Established finite results

* `curvature_eq` and `weight_test` recover the upper endpoint from the ramp
  $x S_d(x)$ of Rubinstein (2.3). The threshold is strict. The code treats
  every prime $d$ and the fixed progression $1\bmod 18480$. The lift application
  restricts $d$ further to $9239\bmod 18480$.
* `mixed_count`, `gap_exact` and `strict_iff` identify the
  off-diagonal entry, the squared count and the single-pair test. The start
  variable $p$ indexes the sites $n-2,n$ with $n=p+2$.
* `partner_average`, `partner_inj`, `separated_exact` and `partner_strict_iff`
  distinguish averaging a single partner over a bijection from comparing
  both partners at one common input. The latter requires a modulus larger
  than the upper endpoints. The former is stated for any supplied bijection.
* `readout_surplus`, `robust_test` and `lift_gap_exact` give a second
  threshold at $3\log n/2$ for the normalized lift surplus. The last theorem
  requires the three-site identity and a scaled second difference of the
  second-scale error strictly smaller than $\log n/2$ in absolute value.
* `coarse_finest`, `multiscale` and `gap_of_details` retain all signed
  contributions from successively doubling a partner modulus.
* `ramp_split` verifies the local perturbation inequality used for the
  model obstruction in §4 of the note.
* `correction` and `gap_of_correction` retain the signed error of replacing
  the first prime row.
* In `TwinThetaOrdinateGram`, `transported_pair` and `anchored_split`
  express the full Gram entry as the sum over a mask and its complement.
  `anchored_diagonal` and `anchored_pos_iff` recover a positive weighted
  count precisely when the mixed determinant has a strict deficit.
  `jump_eq` and `adjacent_jumps` detect all ordinary twin starts at
  arbitrary physical anchors using fixed-normalization cutoff jumps.

## Paper arguments under RH and Dirichlet GRH

The note applies Rubinstein (9.6) with varying auxiliary data to the
finite transfer. It estimates the coincidence at resolution
$B=o(X/\log^2 X)$ by character orthogonality and a smooth explicit
formula. It also estimates the signed divisor approximation in §5.
These analytic inputs are not formalized in this module.

## Conditional research reduction

`twins_of_gap` proves that a positive deficit for unbounded windows
gives arbitrarily large ordinary twin starts. `twins_of_anchored` gives
the same conclusion from positive diagonal entries on unbounded windows.

**Open.** Prove the strict deficit on arbitrarily large windows for an
admissible prime $d$. Equivalently, at the chosen starting resolution
the signed refinements must sum to strictly more than the negative of
the coarse coincidence. This restricted progression and splitting condition is
a sufficient strengthening of ordinary twin infinitude. The CM theta-lift
estimate controls a smoothed single row. No theorem here supplies a mixed
determinant saving from RH or GRH. The analytic estimates in the note are
paper arguments.

## Finite signed deletion discrepancy

[DyadicDeletion](Analysis/DyadicDeletion.lean) supplies the exact identity
`deficit_identity` and its consequence `deficit_bound` for real rows
indexed by a finite integer set (TP-05 paper-387). The signed sum and twice
the negative part give the total absolute error. No arithmetic or zero
distribution premise is used; the independent lower responses remain open.

## Cofactor shell bounds

`TPSignedCofactor.cofactor_shell_majorant` groups finite nonnegative
cofactor weights by their natural-number shell index and combines supplied
Gaussian pointwise bounds and shell mass bounds (TP-05 paper-395).
The analytic curvature, sieve estimates and prime-pair asymptotic remain
separate paper obligations.

`DyadicDeletion.two_mode_defect` (TP-05 paper-480) is an exact real
polynomial identity for the cleared two-harmonic coefficient defect.
The Fourier projection, prime-power comparison, covariance decay and
independent frequency bound are separate analytic obligations.
