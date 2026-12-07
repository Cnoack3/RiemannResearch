# Reproducing the cubic Möbius and Dirichlet beta computations

The four Python programs below reproduce the bounds in the [finite arithmetic note](FINITE_ARITHMETIC_CHECKS_20261207.md). Save each code block under the filename in its heading, in the same directory. Use Python 3.10 or later. The two cubic programs require NumPy. The two Dirichlet beta programs use the standard library.

## Cubic Möbius trial

For a short replay, the first command checks the complete cubic interior for cutoffs 2 through 32. The second checks the single site at which the squared ratio exceeds $3/4$.

```sh
python3 verify_cubic_stop_loss.py --through 32 --below 3/4
python3 check_peak_site.py
```

The full runs below reproduce the five rows of the finite arithmetic table. The option `--below A/B` compares integers by cross multiplication and returns a failing exit status if a cutoff misses the strict bound. The default strike checks a squared ratio at most one. The peak site in the output maximizes the midpoint defect for the reported cutoff. The upper bound includes the rounding error at every site.

```sh
python3 verify_cubic_stop_loss.py --through 256 --below 3/4
python3 verify_cubic_stop_loss.py 320 384 448 512 --below 1
python3 verify_cubic_stop_loss.py --square --through 512 --below 511/1000
python3 verify_cubic_stop_loss.py --square --through 1024 --below 143/250
python3 verify_cubic_stop_loss.py --square 512 768 1024 1536 2048 --below 5/8
```

## Dirichlet beta

The height-six run covers the right half-strip with 113 rectangles. The height-ten run uses 324 exterior rectangles and six rectangles inside the disk of radius $1/128$ centered at $1/2+6.021i$. It checks the strict Rouché inequality on the boundary of that disk. Both runs print their exact rational margins.

```sh
python3 verify_mod_four_height_six.py
python3 verify_mod_four_first_zero.py
```

## verify_cubic_stop_loss.py

```python
"""Certify the cubic trial's squared stop-loss at the strike sqrt(N+1).

For the actual physical coordinate j, the row at y is
sum_{d<=y} mu(d)*floor(j/d) - (y+1)*m(y)*floor(j/(y+1)).
Averaging over row cutoffs gives one coefficient a_d per floor function.
Here m(y) = sum_{k<=y} mu(k)/k and P(Y >= d) = N(N+1)/(d(d+1))
for N <= d <= N^2. The adjacent jumps of a floor function occur exactly at
multiples of its denominator. Every coefficient is enclosed using integer arithmetic. A divisor sieve
then tests every interior site, retaining the full propagated rounding error.
"""
import argparse
from fractions import Fraction

import numpy as np

COEFFICIENT_SCALE = 1 << 34
RECIPROCAL_SCALE = 1 << 70
INT64_LIMIT = (1 << 63) - 1


def mobius(limit):
    values = [1] * (limit + 1)
    primes = [True] * (limit + 1)
    for p in range(2, limit + 1):
        if primes[p]:
            for j in range(p, limit + 1, p):
                primes[j] = False
                values[j] = -values[j]
            for j in range(p*p, limit + 1, p*p):
                values[j] = 0
    values[0] = 0
    return values


def ceil_ratio(num, den):
    return -((-num) // den)


def coefficients(n, mu, stop):
    cap, scale = n*n, COEFFICIENT_SCALE
    a, m_lo, m_hi, error = [], 0, 0, 0
    for d in range(1, cap + 2):
        # S(d) = P(Y >= d); the row law terminates with an atom at Y = N^2.
        s_num, s_den = ((1, 1) if d <= n else
                        (n*(n+1), d*(d+1)) if d <= cap else (0, 1))
        y = d - 1
        if n <= y < cap:
            q_num, q_den = 2*n*(n+1), y*(y+1)*(y+2)
        elif y == cap:
            q_num, q_den = n*(n+1), cap*(cap+1)
        else:
            q_num, q_den = 0, 1
        den = s_den*q_den*RECIPROCAL_SCALE
        head = mu[d]*s_num*q_den*RECIPROCAL_SCALE
        correction = d*q_num*s_den
        lo = (head-correction*m_hi)*scale // den
        hi = ceil_ratio((head-correction*m_lo)*scale, den)
        center = (hi+lo) // 2
        a.append(center)
        error += max(hi-center,center-lo)*((stop-1)//d)
        m_lo += mu[d]*RECIPROCAL_SCALE // d
        m_hi += ceil_ratio(mu[d]*RECIPROCAL_SCALE, d)
    return a, error


def certificate(n, mu, power):
    scale = COEFFICIENT_SCALE
    stop = n**power
    a, error = coefficients(n, mu, stop)
    # This bounds every partially accumulated divisor sum, in any order.
    if sum(abs(v) for v in a) > INT64_LIMIT:
        raise ArithmeticError("coefficient accumulator exceeds signed 64-bit range")
    nonzero = [(d, v) for d, v in enumerate(a, 1) if v]
    # The first n physical rows are exactly fitted. The integer midpoint
    # of the enclosure is accumulated from site 1 to test all later sites.
    peak, site, previous = 0, n + 1, 0
    for first in range(1, stop, 1 << 18):
        last = min(stop, first + (1 << 18))
        jumps = np.zeros(last - first, dtype=np.int64)
        for d, v in nonzero:
            jumps[(-first) % d::d] += v
        largest_jump = max(abs(int(jumps.min())), abs(int(jumps.max())))
        if abs(previous) + len(jumps)*largest_jump + scale > INT64_LIMIT:
            raise ArithmeticError("partial sums exceed signed 64-bit range")
        readings = np.cumsum(jumps, dtype=np.int64) + previous
        previous = int(readings[-1])
        start = max(0, n + 1 - first)
        if start < len(readings):
            defect = np.abs(scale - readings[start:])
            idx = int(defect.argmax())
            if int(defect[idx]) > peak:
                peak, site = int(defect[idx]), first + start + idx
    bound = peak + error
    return bound*bound <= (n+1)*scale*scale, bound, site


def positive_ratio(text):
    try:
        value = Fraction(text)
    except (ValueError, ZeroDivisionError) as error:
        raise argparse.ArgumentTypeError("expected a positive rational number") from error
    if value <= 0:
        raise argparse.ArgumentTypeError("expected a positive rational number")
    return value


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("n", type=int, nargs="*", help="positive cutoffs to test")
    p.add_argument("--through", type=int, help="test every cutoff from 2 through this number")
    p.add_argument("--square", action="store_true", help="stop at N squared instead of N cubed")
    p.add_argument("--below", type=positive_ratio, metavar="A/B",
                   help="require every squared ratio to be strictly below this rational bound")
    args = p.parse_args()
    values = sorted(set(args.n) | (set(range(2, args.through+1)) if args.through else set()))
    if not values or min(values) < 2:
        p.error("supply cutoffs of at least two or use --through N")
    mu = mobius(values[-1]**2+1)
    certified = []
    worst = None
    for n in values:
        ok, bound, site = certificate(n, mu, 2 if args.square else 3)
        # Compare ratios by cross multiplication; printing the ceiling is cosmetic.
        ratio = (bound*bound, (n+1)*COEFFICIENT_SCALE**2)
        if args.below is not None:
            ok = ratio[0] * args.below.denominator < ratio[1] * args.below.numerator
        if worst is None or ratio[0]*worst[1] > worst[0]*ratio[1]:
            worst = (*ratio, n, site)
        if not ok:
            print(f"N = {n}: the enclosure did not certify the requested strike")
        else:
            certified.append(n)
    print(f"Certified {len(certified)} of {len(values)} cutoffs on the {'square' if args.square else 'cubic'} interior")
    num, den, n, site = worst
    print(f"Largest squared ratio upper bound: {num}/{den} at N = {n}; midpoint peak site {site}")
    if len(certified) != len(values):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
```

## check_peak_site.py

```python
"""Enclose the full cubic trial at the first tested cutoff exceeding the 3/4 ratio."""
from fractions import Fraction

from verify_cubic_stop_loss import COEFFICIENT_SCALE, coefficients, mobius

n, site = 320, 28_853_797
scale = COEFFICIENT_SCALE
centers, error = coefficients(n, mobius(n**2 + 1), n**3)
reading = sum(center * (site // d) for d, center in enumerate(centers, 1))
defect = abs(scale - reading)
denominator = (n + 1) * scale**2
lower = Fraction(max(0, defect - error)**2, denominator)
upper = Fraction((defect + error)**2, denominator)
if not (n**2 < site < n**3 and Fraction(3, 4) < lower <= upper < 1):
    raise ArithmeticError("the site failed to separate the two squared-ratio thresholds")
print("Squared defect / (N+1) at N=320, j=28,853,797:", lower, upper)
```

## verify_mod_four_height_six.py

```python
#!/usr/bin/env python3
"""Check the |Im(s)| <= 6 conductor-four rectangles by integer interval arithmetic.

The finite arithmetic note defines the alternating midpoint head H_n and
states the paired tail bound used here. For a midpoint z and displacement
h, expand each exponential to order one. When |h| log(2n+1) <= 1 the
remainder satisfies |exp(u)-1-u| <= |u|^2 for |u| <= 1. The calculation
certifies the entire rectangle using a constant term, a linear term, and the
sum of absolute quadratic errors. The conjugate rectangle has the same bounds.
"""
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from math import factorial

PRECISION = 72
SCALE = 1 << PRECISION


def ceiling_ratio(numerator, denominator):
    return -(-numerator // denominator)


@dataclass(frozen=True, slots=True)
class Interval:
    """Closed interval with endpoints expressed as integers divided by SCALE."""

    lower: int
    upper: int

    def __post_init__(self):
        if self.lower > self.upper:
            raise ValueError("reversed interval")

    @classmethod
    def rational(cls, value):
        value = Fraction(value)
        numerator = value.numerator * SCALE
        return cls(numerator // value.denominator,
                   ceiling_ratio(numerator, value.denominator))

    def __add__(self, other):
        return Interval(self.lower + other.lower, self.upper + other.upper)

    def __neg__(self):
        return Interval(-self.upper, -self.lower)

    def __sub__(self, other):
        return self + -other

    def __mul__(self, other):
        corners = [self.lower * other.lower, self.lower * other.upper,
                   self.upper * other.lower, self.upper * other.upper]
        return Interval(min(corners) // SCALE, ceiling_ratio(max(corners), SCALE))

    def divide_int(self, denominator):
        if denominator <= 0:
            raise ValueError("expected a positive integer")
        return Interval(self.lower // denominator,
                        ceiling_ratio(self.upper, denominator))

    def absolute_lower(self):
        return max(0, self.lower, -self.upper)

    def absolute_upper(self):
        return max(abs(self.lower), abs(self.upper))


ZERO = Interval.rational(0)
ONE = Interval.rational(1)


@dataclass(frozen=True, slots=True)
class ComplexInterval:
    real: Interval
    imag: Interval

    def __add__(self, other):
        return ComplexInterval(self.real + other.real, self.imag + other.imag)

    def __mul__(self, other):
        return ComplexInterval(self.real * other.real - self.imag * other.imag,
                               self.real * other.imag + self.imag * other.real)

    def scale(self, factor):
        return ComplexInterval(self.real * factor, self.imag * factor)

    def divide_int(self, denominator):
        return ComplexInterval(self.real.divide_int(denominator),
                               self.imag.divide_int(denominator))


CZERO = ComplexInterval(ZERO, ZERO)
CONE = ComplexInterval(ONE, ZERO)


def complex_exp(argument):
    """First 25 Taylor terms on the unit disk, followed by exact doubling."""
    halvings = 0
    while argument.real.absolute_upper() + argument.imag.absolute_upper() > SCALE:
        argument = argument.divide_int(2)
        halvings += 1
    total = CONE
    for k in range(24, 0, -1):
        total = CONE + (argument * total).divide_int(k)
    # The norm of the omitted series is bounded by e / 25! < 3 / 25!.
    if 3 * SCALE >= factorial(25):
        raise ArithmeticError("exponential remainder exceeds one grid unit")
    error = Interval(-1, 1)
    total = ComplexInterval(total.real + error, total.imag + error)
    for _ in range(halvings):
        total = total * total
    return total


def log_via_atanh(numerator, denominator):
    """Enclose 2*atanh(y) for rational y in [0,1/3]."""
    if numerator < 0 or 3 * numerator > denominator:
        raise ValueError("atanh argument outside [0,1/3]")
    y = Interval.rational(Fraction(numerator, denominator))
    square = y * y
    term = y
    total = ZERO
    for k in range(25):
        total = total + term.divide_int(2 * k + 1)
        term = term * square
    # 2 sum_{k>=25} y^(2k+1)/(2k+1) <= 4 / 3^51 < 1/SCALE.
    if 4 * SCALE >= 3 ** 51:
        raise ArithmeticError("logarithm remainder exceeds one grid unit")
    return total + total + Interval(0, 1)


LOG_TWO = log_via_atanh(1, 3)


@lru_cache(None)
def log_integer(d):
    if d < 1:
        raise ValueError("expected a positive integer")
    power = d.bit_length() - 1
    base = 1 << power
    return (Interval.rational(power) * LOG_TWO
            + log_via_atanh(d - base, d + base))


@lru_cache(None)
def amplitude(d, sigma):
    return complex_exp(ComplexInterval(
        -Interval.rational(sigma) * log_integer(d), ZERO)).real


@lru_cache(None)
def phase(d, height):
    return complex_exp(ComplexInterval(
        ZERO, -Interval.rational(height) * log_integer(d)))


@lru_cache(None)
def evaluate_head(n, sigma, height):
    """Enclose H_n, H'_n, and the absolute second-order majorant."""
    value = CZERO
    derivative = CZERO
    quadratic = ZERO
    for k in range(n + 1):
        d = 2 * k + 1
        coefficient = Fraction((-1) ** k, 2 if k == n else 1)
        mass = amplitude(d, sigma)
        term = phase(d, height).scale(mass * Interval.rational(coefficient))
        value = value + term
        derivative = derivative + term.scale(-log_integer(d))
        quadratic = quadratic + (Interval.rational(abs(coefficient)) * mass
                                 * log_integer(d) * log_integer(d))
    return value, derivative, quadratic


def verify_box(sigma_lo, sigma_hi, height_lo, height_hi, report, skip=None):
    if skip is not None and skip(sigma_lo, sigma_hi, height_lo, height_hi):
        return
    sigma = (sigma_lo + sigma_hi) / 2
    height = (height_lo + height_hi) / 2
    radius = (sigma_hi - sigma_lo + height_hi - height_lo) / 2
    radius_interval = Interval.rational(radius)
    for n in (4, 8, 16, 32, 64, 128, 256):
        if (radius_interval * log_integer(2*n+1)).upper > SCALE:
            break
        value, derivative, quadratic = evaluate_head(n, sigma, height)
        modulus = max(value.real.absolute_lower(), value.imag.absolute_lower())
        derivative_bound = Interval(0, derivative.real.absolute_upper()
                                    + derivative.imag.absolute_upper())
        variation = (radius_interval * derivative_bound
                     + radius_interval * radius_interval * quadratic)
        # |s(s+1)| <= (sigma_hi+height_hi)*(sigma_hi+1+height_hi).
        multiplier = ((sigma_hi + height_hi) * (sigma_hi + 1 + height_hi)
                      / (2 * (sigma_lo + 1)))
        tail = Interval.rational(multiplier) * amplitude(2*n-3, sigma_lo+1)
        margin = modulus - variation.upper - tail.upper
        if margin > 0:
            report.append((sigma_lo, sigma_hi, height_lo, height_hi, n, margin))
            return
        if skip is None and variation.upper > 2 * modulus and n >= 8:
            break
    # A box is accepted only by the strict interval comparison above. The
    # cutoff below makes a failed proof explicit and prevents infinite splitting.
    if radius < Fraction(1, 2**20):
        raise ArithmeticError(f"unresolved rectangle {(sigma_lo,sigma_hi,height_lo,height_hi)}")
    if sigma_hi - sigma_lo >= height_hi - height_lo:
        verify_box(sigma_lo, sigma, height_lo, height_hi, report, skip)
        verify_box(sigma, sigma_hi, height_lo, height_hi, report, skip)
    else:
        verify_box(sigma_lo, sigma_hi, height_lo, height, report, skip)
        verify_box(sigma_lo, sigma_hi, height, height_hi, report, skip)


if __name__ == "__main__":
    boxes = []
    verify_box(Fraction(1, 2), Fraction(1), Fraction(0), Fraction(6), boxes)
    area = sum((right-left)*(top-bottom) for left,right,bottom,top,_,_ in boxes)
    if area != 3:
        raise ArithmeticError("incomplete rectangle cover")
    margin = min(row[5] for row in boxes)
    print("All conductor-four rectangles passed.")
    print("Number of rectangles =", len(boxes))
    print("Maximum odd physical cutoff =", max(2 * row[4] + 1 for row in boxes))
    print("Minimum certified strict margin =", Fraction(margin, SCALE))
```

## verify_mod_four_first_zero.py

```python
#!/usr/bin/env python3
"""Rouché isolation and exterior rectangle checks for the first positive beta zero.

The affine comparison on the circle is H'_n(a)*(s-a). The beta function is
analytic there and its derivative is not needed. A strict Rouché inequality
gives one interior zero counted with multiplicity. Reflection preserves the
disk, so the unique zero has real part 1/2.
"""
from fractions import Fraction

from verify_mod_four_height_six import (
    CZERO, SCALE, ZERO, Interval, amplitude, evaluate_head, log_integer,
    phase, verify_box,
)


CENTER_SIGMA = Fraction(1, 2)
CENTER_HEIGHT = Fraction(6021, 1000)
RADIUS = Fraction(1, 128)


def circle_bounds(r, n=256):
    radius = Interval.rational(r)
    if (radius * log_integer(2*n+1)).upper > SCALE:
        raise ArithmeticError("Taylor disk too large")
    value, slope, _ = evaluate_head(n, CENTER_SIGMA, CENTER_HEIGHT)
    second = CZERO
    third = ZERO
    for k in range(n+1):
        d = 2*k+1
        sign = Fraction((-1)**k, 2 if k == n else 1)
        mass = amplitude(d, CENTER_SIGMA)
        log_d = log_integer(d)
        term = phase(d, CENTER_HEIGHT).scale(mass * Interval.rational(sign))
        second = second + term.scale(log_d*log_d)
        third = third + Interval.rational(abs(sign))*mass*log_d*log_d*log_d
    abs_value = Interval(0, value.real.absolute_upper()+value.imag.absolute_upper())
    abs_slope = Interval(max(slope.real.absolute_lower(), slope.imag.absolute_lower()),
                         slope.real.absolute_upper()+slope.imag.absolute_upper())
    abs_second = Interval(0, second.real.absolute_upper()+second.imag.absolute_upper())
    # For |u| <= 1, the sum of terms after u^2/2 is bounded by |u|^3/2.
    # Indeed (k+3)! >= 6*2^k, and the sum of 1/(6*2^k) is 1/3.
    tmax = CENTER_HEIGHT + r
    xmax = CENTER_SIGMA + r
    xmin = CENTER_SIGMA - r
    tail_factor = (xmax+tmax)*(xmax+1+tmax)/(2*(xmin+1))
    tail = Interval.rational(tail_factor)*amplitude(2*n-3,xmin+1)
    discrepancy = (tail+abs_value+(radius*radius*abs_second).divide_int(2)
                   +(radius*radius*radius*third).divide_int(2))
    margin = (radius*abs_slope).lower-discrepancy.upper
    if margin <= 0:
        raise ArithmeticError("failed Rouché inequality")
    return (Fraction(margin, SCALE), Fraction(discrepancy.upper, SCALE),
            Fraction(abs_slope.lower, SCALE))


if __name__ == "__main__":
    margin, inner_error, slope = circle_bounds(RADIUS)
    _, outer_error, _ = circle_bounds(2*RADIUS)
    if (slope <= Fraction(129, 100) or inner_error >= Fraction(1, 400)
            or outer_error >= Fraction(7, 1000)):
        raise ArithmeticError("the disk bounds failed the reported rational margins")
    if 2*inner_error >= RADIUS*slope or outer_error/RADIUS >= slope:
        raise ArithmeticError("the disk bounds failed the affine comparison")
    outside = []
    inside = []

    def in_disk(x0, x1, y0, y1):
        dx = max(abs(x0-CENTER_SIGMA), abs(x1-CENTER_SIGMA))
        dy = max(abs(y0-CENTER_HEIGHT), abs(y1-CENTER_HEIGHT))
        if dx*dx + dy*dy > RADIUS*RADIUS:
            return False
        inside.append((x1-x0)*(y1-y0))
        return True

    verify_box(CENTER_SIGMA, Fraction(1), Fraction(0), Fraction(10), outside, in_disk)
    area = sum((x1-x0)*(y1-y0) for x0,x1,y0,y1,_,_ in outside)
    if area + sum(inside) != 5:
        raise ArithmeticError("incomplete exterior and disk cover")
    print("One positive simple beta zero through height 10.")
    print("Center =", CENTER_SIGMA, "+ i*", CENTER_HEIGHT, "and radius =", RADIUS)
    print("Rouche margin =", margin)
    print("Inner affine error <", Fraction(1,400), "and outer error <", Fraction(7,1000))
    print("Affine slope norm >", Fraction(129,100))
    print("Zero-free exterior rectangles =", len(outside))
    print("Rectangles in the isolation disk =", len(inside))
    print("Maximum exterior odd cutoff =", max(2*row[4]+1 for row in outside))
    print("Minimum exterior margin =", Fraction(min(row[5] for row in outside),SCALE))
```
