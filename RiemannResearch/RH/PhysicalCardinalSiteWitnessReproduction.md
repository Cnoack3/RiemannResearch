# Reproducing the sitewise residue trials

The program below generates the proposed integer coefficients and computes the exact rational bounds printed by the Lean certificates. It uses NumPy for the linear solve. After rounding the coefficients, the head and both covariance-tail terms use integer or rational arithmetic. The Lean proofs read the explicit lists and independently check their bounds.

```python
"""Reproduce the sitewise residue certificates with Python and NumPy.

Run with --coefficients for the ordered integer lists as well as the exact
rational bounds. Floating point proposes the lists. Every comparison after
rounding uses integer or Fraction arithmetic.
"""

import argparse
from fractions import Fraction
from math import gcd, lcm

import numpy as np


DENOMINATOR = 10**8
ENERGY_SCALE = 10**12
ALLOWANCE = dict(zip(range(12, 26), [188, 196, 128, 90, 66, 85, 65,
                                    80, 57, 41, 29, 36, 29, 30]))
ALLOWANCE[31] = 27


def covariance_tail(coefficients, divisors, cutoff):
    twice_mean = 2 * DENOMINATOR - sum(a * (d - 1) for a, d in zip(coefficients, divisors))
    linear = sum(abs(a) * d**2 for a, d in zip(coefficients, divisors))
    signed_covariance = 0
    quadratic_envelope = 0
    for a, d in zip(coefficients, divisors):
        for b, e in zip(coefficients, divisors):
            covariance = gcd(d, e)**2 - 1
            signed_covariance += a * b * covariance
            quadratic_envelope += abs(a * b) * lcm(d, e) * (12 * d * e + covariance)
    mean = Fraction(3 * twice_mean**2 + signed_covariance, 12 * DENOMINATOR**2)
    defect = Fraction(3 * abs(twice_mean) * linear + 2 * quadratic_envelope, 24 * DENOMINATOR**2)
    return mean / (cutoff + 1) + defect / ((cutoff + 1) * (cutoff + 2))


def reproduce(rank, cutoff, sites, emit_coefficients):
    divisors = list(range(2, rank + 2))
    d = np.array(divisors, dtype=np.int64)
    j = np.arange(1, cutoff + 1, dtype=np.int64)
    residues = j[:, None] % d
    design = residues / d
    weights = 1.0 / (j * (j + 1))
    mu = (d - 1) / (2 * d)
    covariance = (np.gcd.outer(d, d)**2 - 1) / (12 * np.outer(d, d))
    gram = design.T @ (weights[:, None] * design) + (covariance + np.outer(mu, mu)) / (cutoff + 1)
    rhs = design.T @ weights + mu / (cutoff + 1)
    for k in sites:
        row = (k % d) / d
        weight = 1 / (k * (k + 1))
        c = np.linalg.solve(gram - weight * np.outer(row, row), rhs + weight * row)
        a = np.rint(DENOMINATOR * c / d).astype(np.int64).tolist()
        # This bound also covers every partial sum in the integer matrix product.
        if DENOMINATOR + sum(abs(x) * (m - 1) for x, m in zip(a, divisors)) >= 2**63:
            raise OverflowError("The integer matrix product requires arbitrary precision")
        residuals = (DENOMINATOR - residues @ a).tolist()
        head_units = 0
        for site, residual in enumerate(residuals, 1):
            divisor = DENOMINATOR**2 * site * (site + 1)
            head_units += (ENERGY_SCALE * residual**2 + divisor - 1) // divisor
        upper = Fraction(head_units, ENERGY_SCALE) + covariance_tail(a, divisors, cutoff)
        center = 1 + Fraction(sum(x * (k % m) for x, m in zip(a, divisors)), DENOMINATOR)
        threshold = center**2 / (k * (k + 1))
        special_allowance = {26: Fraction(27, 1000), 27: Fraction(273, 10000),
                             28: Fraction(277, 10000), 29: Fraction(7, 200),
                             30: Fraction(29, 1000), 32: Fraction(31, 1000)}
        allowance = Fraction(ALLOWANCE[k], 1000) if rank == 64 else special_allowance[k]
        if not (center > 0 and upper <= allowance < threshold):
            raise ArithmeticError(f"Reflected certificate failed at rank {rank}, site {k}")
        print(f"rank={rank} site={k} upper={upper} allowance={allowance} threshold={threshold}")
        if emit_coefficients:
            print(a)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--coefficients", action="store_true")
    args = parser.parse_args()
    reproduce(64, 20000, sorted(ALLOWANCE), args.coefficients)
    reproduce(79, 40000, [26], args.coefficients)
    reproduce(104, 40000, [27], args.coefficients)
    reproduce(192, 160000, [28, 29, 30, 32], args.coefficients)
```
