# Reproducing the finite Nyman trial certificate

This document contains the complete Python 3 reproduction program. It uses only standard-library exact rational arithmetic. Copy the code block to a local file named `nyman_trial_certificate.py` and run:

```sh
python3 nyman_trial_certificate.py --output nyman_trial_certificate.json
```

The checked-in [output](NYMAN_TRIAL_CERTIFICATE.json) and [analytic justification](NYMAN_GENERATOR_MODULUS.md#certified-finite-residuals) distinguish the generic bounded-tail certificate from the accelerated periodic example. The Python program and the accelerated tail argument are external computations, not Lean kernel checks. The generic analytic head/tail theorem is formalized in [NymanFiniteTrialResidual.lean](RH/NymanFiniteTrialResidual.lean).

The managed publication API does not permit standalone Python source files, so this is a reproduction document. It does not change or run the repository's protected tooling.

```python
#!/usr/bin/env python3
"""Exact rational certificates for finite Nyman trial residuals.

For 0 <= a <= 1 and t > 0,
    g_a(t) = {a/t} - a{1/t} = a floor(1/t) - floor(a/t).
Consequently a rational trial is a rational step function. The generic
certifier integrates its squared residual exactly on [tau, 1], splitting
at every 1/k and a_i/k, and uses
    0 <= integral_0^tau residual(t)^2 dt
      <= tau * (1 + sum_i abs(c_i))^2.

For reciprocal integer parameters a_i = 1/p_i, put
    r_n = 1 - sum_i c_i * (n mod p_i)/p_i,
    Q = lcm(p_i),  mu = (1/Q) sum_{n=0}^{Q-1} r_n^2.
The sequence r_n is Q-periodic. For an integer U divisible by Q,
    S_U = sum_{n=1}^{U-1} r_n^2/[n(n+1)],
    abs(R - S_U - mu/U) <= mu*Q/U^2,
where R is the full squared L2 residual. To prove the last inequality,
write F(u)=r_floor(u)^2 and H(v)=integral_U^v (F(u)-mu) du. Every full
period contributes zero to H; on a partial period abs(H) <= mu*Q.
Integration by parts against u^(-2) gives the stated bound.

All certificate computations and outward decimal rounding use Fraction.
Numerical coefficient selection is not needed to reproduce a certificate.
The coefficient choices in the examples are fixed rational inputs.
Executing this script is an arithmetic certification, not a Lean kernel
check of the analytic lemmas or of this Python program.

Usage:
    python nyman_trial_certificate.py --output nyman_trial_certificate.json
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import json
from math import lcm
from pathlib import Path
from typing import Iterable


Rational = int | str | Fraction


def rational(value: Rational) -> Fraction:
    """Reject floats, so intended exact inputs cannot silently become binary."""
    if isinstance(value, float):
        raise TypeError("Use integers, Fraction, or exact strings; floats are rejected")
    return Fraction(value)


def floor_q(value: Fraction) -> int:
    return value.numerator // value.denominator


def rational_string(value: Fraction) -> str:
    if value.denominator == 1:
        return str(value.numerator)
    return f"{value.numerator}/{value.denominator}"


def outward(value: Fraction, digits: int, *, upper: bool) -> Fraction:
    scale = 10**digits
    scaled = value * scale
    integer = -floor_q(-scaled) if upper else floor_q(scaled)
    return Fraction(integer, scale)


def fixed_decimal(value: Fraction, digits: int) -> str:
    """Render a rational whose denominator divides 10**digits, exactly."""
    scale = 10**digits
    scaled = value * scale
    if scaled.denominator != 1:
        raise ValueError("value is not on the requested decimal grid")
    integer = scaled.numerator
    sign = "-" if integer < 0 else ""
    integer = abs(integer)
    whole, part = divmod(integer, scale)
    return f"{sign}{whole}.{part:0{digits}d}" if digits else f"{sign}{whole}"


def outward_interval(low: Fraction, high: Fraction, digits: int = 9) -> dict:
    if low > high:
        raise ValueError("reversed interval")
    lower = outward(low, digits, upper=False)
    upper = outward(high, digits, upper=True)
    assert lower <= low <= high <= upper
    return {
        "lower": fixed_decimal(lower, digits),
        "upper": fixed_decimal(upper, digits),
        "lower_exact": rational_string(lower),
        "upper_exact": rational_string(upper),
    }


def checked_inputs(
    parameters: Iterable[Rational], coefficients: Iterable[Rational]
) -> tuple[list[Fraction], list[Fraction]]:
    aa = [rational(a) for a in parameters]
    cc = [rational(c) for c in coefficients]
    if len(aa) != len(cc):
        raise ValueError("parameters and coefficients must have the same length")
    if any(a < 0 or a > 1 for a in aa):
        raise ValueError("all parameters must lie in [0, 1]")
    return aa, cc


def nyman_value(a: Fraction, t: Fraction) -> Fraction:
    if t <= 0:
        raise ValueError("t must be positive")
    return a * floor_q(1 / t) - floor_q(a / t)


def residual_value(
    aa: list[Fraction], cc: list[Fraction], t: Fraction
) -> Fraction:
    return 1 - sum((c * nyman_value(a, t) for a, c in zip(aa, cc)), Fraction(0))


@dataclass(frozen=True)
class HeadTailCertificate:
    head: Fraction
    tail_lower: Fraction
    tail_upper: Fraction
    tau: Fraction
    l1_mass: Fraction
    interval_count: int
    constant_residual: bool

    @property
    def lower(self) -> Fraction:
        return self.head + self.tail_lower

    @property
    def upper(self) -> Fraction:
        return self.head + self.tail_upper

    def report(self) -> dict:
        return {
            "method": "exact rational partition plus bounded tail",
            "cutoff_tau": rational_string(self.tau),
            "coefficient_l1_mass": rational_string(self.l1_mass),
            "head_exact": rational_string(self.head),
            "tail_lower_exact": rational_string(self.tail_lower),
            "tail_upper_exact": rational_string(self.tail_upper),
            "partition_intervals": self.interval_count,
            "constant_residual_shortcut": self.constant_residual,
            "squared_residual": outward_interval(self.lower, self.upper),
        }


def certify_trial(
    parameters: Iterable[Rational],
    coefficients: Iterable[Rational],
    tau: Rational,
) -> HeadTailCertificate:
    aa, cc = checked_inputs(parameters, coefficients)
    cutoff = rational(tau)
    if not 0 < cutoff <= 1:
        raise ValueError("tau must lie in (0, 1]")
    mass = sum(map(abs, cc), Fraction(0))
    active = [(a, c) for a, c in zip(aa, cc) if a not in (0, 1) and c != 0]
    # g_0 = g_1 = 0 identically. This exact special case also checks zero trials.
    if not active:
        return HeadTailCertificate(1 - cutoff, cutoff, cutoff, cutoff, mass, 0, True)

    breakpoints = {cutoff, Fraction(1)}
    for a in [Fraction(1), *(a for a, _ in active)]:
        for k in range(1, floor_q(a / cutoff) + 1):
            point = a / k
            if cutoff <= point <= 1:
                breakpoints.add(point)
    ordered = sorted(breakpoints)
    head = Fraction(0)
    for left, right in zip(ordered, ordered[1:]):
        midpoint = (left + right) / 2
        value = residual_value(aa, cc, midpoint)
        head += (right - left) * value * value
    return HeadTailCertificate(
        head, Fraction(0), cutoff * (1 + mass) ** 2,
        cutoff, mass, len(ordered) - 1, False,
    )


@dataclass(frozen=True)
class PeriodicCertificate:
    head: Fraction
    mean_square: Fraction
    period: int
    cutoff_u: int
    tail_center: Fraction
    tail_radius: Fraction

    @property
    def lower(self) -> Fraction:
        return self.head + max(Fraction(0), self.tail_center - self.tail_radius)

    @property
    def upper(self) -> Fraction:
        return self.head + self.tail_center + self.tail_radius

    def report(self) -> dict:
        # The exact head has a very large denominator. The algorithm computes it
        # exactly; the compact report gives outward decimal bounds instead.
        return {
            "method": "exact rational reciprocal-periodic head and accelerated tail",
            "period_Q": self.period,
            "cutoff_U": self.cutoff_u,
            "head_terms": self.cutoff_u - 1,
            "mean_square_exact": rational_string(self.mean_square),
            "tail_center_exact": rational_string(self.tail_center),
            "tail_radius_exact": rational_string(self.tail_radius),
            "head": outward_interval(self.head, self.head, 12),
            "squared_residual": outward_interval(self.lower, self.upper),
        }


def certify_reciprocals(
    denominators: Iterable[int], coefficients: Iterable[Rational], cutoff_u: int
) -> PeriodicCertificate:
    pp = list(denominators)
    if any(not isinstance(p, int) or isinstance(p, bool) or p < 2 for p in pp):
        raise ValueError("reciprocal denominators must be integers at least 2")
    cc = [rational(c) for c in coefficients]
    if len(pp) != len(cc):
        raise ValueError("denominators and coefficients must have the same length")
    period = lcm(*pp)
    if (
        not isinstance(cutoff_u, int)
        or isinstance(cutoff_u, bool)
        or cutoff_u < period
        or cutoff_u % period != 0
    ):
        raise ValueError("U must be a positive integer multiple of the period")
    squares = []
    for n in range(period):
        value = 1 - sum((c * Fraction(n % p, p) for c, p in zip(cc, pp)), Fraction(0))
        squares.append(value * value)
    mean = sum(squares, Fraction(0)) / period
    head = sum(
        (squares[n % period] / (n * (n + 1)) for n in range(1, cutoff_u)),
        Fraction(0),
    )
    return PeriodicCertificate(
        head, mean, period, cutoff_u, mean / cutoff_u,
        mean * period / (cutoff_u * cutoff_u),
    )


def example_report() -> dict:
    zero = certify_trial([], [], "1/20")
    assert zero.lower == zero.upper == 1
    endpoint = certify_trial([1], [123], "1/20")
    assert endpoint.lower == endpoint.upper == 1

    # This signed-coefficient example includes a numerator greater than 1,
    # exercising the additional a_i/k breakpoints in the generic algorithm.
    generic = certify_trial(["1/2", "2/3"], [1, "-1/3"], "1/30")

    denominators = [2, 3, 5, 7]
    coefficients = [Fraction(4619, 5000), Fraction(4197, 5000),
                    Fraction(3209, 5000), Fraction(4891, 10000)]
    # Independently formulated t-partition and integer-u sum must give the
    # same exact finite head for this reciprocal example.
    head_check = certify_trial([Fraction(1, p) for p in denominators], coefficients, "1/420")
    periodic_check = certify_reciprocals(denominators, coefficients, 420)
    assert head_check.head == periodic_check.head

    prime_trial = certify_reciprocals(denominators, coefficients, 21000)
    assert prime_trial.mean_square == Fraction(116523742771, 735000000000)
    outward = outward_interval(prime_trial.lower, prime_trial.upper)
    assert outward["lower"] == "0.029870921"
    assert outward["upper"] == "0.029871073"

    return {
        "status": "exact rational arithmetic certificate; not Lean verification",
        "norm": "squared L2 norm on (0, 1), Lebesgue measure",
        "residual": "1 - sum_i c_i * g_{a_i}",
        "checks": {
            "zero_trial_squared_residual_exactly_one": True,
            "g_one_identically_zero": True,
            "two_exact_head_algorithms_agree_at_U_420": True,
        },
        "zero_trial": zero.report(),
        "endpoint_trial": endpoint.report(),
        "generic_signed_rational_trial": {
            "parameters": ["1/2", "2/3"],
            "coefficients": ["1", "-1/3"],
            **generic.report(),
        },
        "prime_trial": {
            "parameters": [f"1/{p}" for p in denominators],
            "coefficients": [rational_string(c) for c in coefficients],
            **prime_trial.report(),
        },
        "limitation": "One finite certificate does not establish a cofinal sequence, capacity saturation, or RH.",
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="save deterministic example JSON")
    args = parser.parse_args()
    report = example_report()
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.output:
        args.output.write_text(rendered, encoding="utf-8")
    print(rendered, end="")


if __name__ == "__main__":
    main()
```

## Fixed-denominator search

This exact arithmetic check uses the functions in the preceding script.
It certifies which numerator tuple minimizes the full residual over a
dictionary with denominators 2, 3, 5, and 7 and one numerator per prime.
It computes lower bounds for competing tuples by optimizing only the
retained head, over all real coefficients. The all-one upper bound uses
the existing reciprocal-periodic certificate. Complex coefficients
cannot decrease the minimum because the target and columns are real.

```python
from fractions import Fraction
from itertools import product

from nyman_trial_certificate import certify_reciprocals, floor_q, nyman_value

primes = (2, 3, 5, 7)
numerators = tuple(range(1, p) for p in primes)
parameters = tuple(Fraction(b, p) for p, choices in zip(primes, numerators)
                   for b in choices)
tau = Fraction(1, 210)
cutpoints = {tau, Fraction(1)}
for a in (Fraction(1), *parameters):
    cutpoints.update(a / k for k in range(1, floor_q(a / tau) + 1))
cutpoints = sorted(cutpoints)
size = len(parameters)
gram = [[Fraction(0) for _ in parameters] for _ in parameters]
rhs = [Fraction(0) for _ in parameters]
for lo, hi in zip(cutpoints, cutpoints[1:]):
    weight = hi - lo
    midpoint = (lo + hi) / 2
    row = [nyman_value(a, midpoint) for a in parameters]
    for i, value_i in enumerate(row):
        rhs[i] += weight * value_i
        for j in range(i + 1):
            gram[i][j] += weight * value_i * row[j]
for i in range(size):
    for j in range(i):
        gram[j][i] = gram[i][j]


def head_minimum(indices):
    # Positive elimination pivots certify that the symmetric Gram
    # matrix is positive definite and the normal equations give its minimum.
    rows = [[gram[i][j] for j in indices] + [rhs[i]] for i in indices]
    for i in range(len(indices)):
        pivot = rows[i][i]
        assert pivot > 0
        rows[i] = [x / pivot for x in rows[i]]
        for j in range(len(indices)):
            if j != i:
                factor = rows[j][i]
                rows[j] = [x - factor * y for x, y in zip(rows[j], rows[i])]
    return 1 - tau - sum(rhs[i] * row[-1] for i, row in zip(indices, rows))


competing = []
for choice in product(*numerators):
    if choice == (1, 1, 1, 1):
        continue
    indices = [parameters.index(Fraction(b, p)) for b, p in zip(choice, primes)]
    competing.append((head_minimum(indices), choice))

lower, second = min(competing)
assert len(competing) == 47
assert second == (1, 1, 1, 2)
assert floor_q(10**9 * lower) == 30_709_129
all_one_coefficients = [Fraction(4619, 5000), Fraction(4197, 5000),
                        Fraction(3209, 5000), Fraction(4891, 10000)]
upper = certify_reciprocals(primes, all_one_coefficients, 21000).upper
assert upper <= Fraction(29_871_073, 10**9) < lower
```
