# A rational certificate at center 225 and order 100

With $s=225$ and $k=100$, the center-adapted cutoff is
$$
X=101\bigl(1+\lfloor225^{100}/223^{100}\rfloor\bigr)=303.
$$
The integers through 303 include 62 ordinary primes and 79 distinct prime powers. Define
$$
H=1-224^{101}\sum_{p^j\le303}
  \frac{\log p\,(\log(p^j))^{100}}{100!\,(p^j)^{225}},
$$
where $p$ is prime and $j\ge1$. Define $P$ by the same expression with $j=1$. For the full von Mangoldt coefficient, use $A=224^{101}\alpha_{100}(225)$. Each of $A$, $H$ and $P$ belongs to the exact rational interval
$$
\left[\frac{999960493483}{10^{12}},\frac{999960493484}{10^{12}}\right].
$$

The signed prime-power tail bound gives
$$
0\le H-A\le\frac{224^{101}\cdot101}{303\cdot304^{222}}<10^{-300}.
$$
This example certifies one derivative order. The RH criterion requires uniform bounds across all derivative orders. [Tail theorem](FactorialPrimeMomentTail.lean)

The tilted tail bound also certifies the same twelve-decimal interval for $A$ from the single prime $2$. Take $a=92$ and $X=2$. The resulting normalized error is at most
$$
\frac{224^{101}\cdot101}{92^{101}\cdot2\cdot3^{131}}<2\cdot10^{-22}.
$$
[Integer-tilt bound](ScaledFactorialPrimeCutoff.lean)

## Verifying the interval

For an integer $n\ge2$, let $d=\lfloor\log_2n\rfloor$ and $y=(n-2^d)/(n+2^d)$. Then
$$
\log n=d\log2+2\sum_{j=0}^{M-1}\frac{y^{2j+1}}{2j+1}+E_M,
\qquad 0\le E_M\le\frac{2y^{2M+1}}{(2M+1)(1-y^2)}.
$$
The same formula for $\log2$ uses $y=1/3$. Integrating the geometric series for $2/(1-y^2)$ gives the identity and the remainder bound. The calculation below takes $M=100$, rounds logarithm endpoints outward to a grid of spacing $10^{-70}$, and rounds each nonnegative term outward on that grid before summing. Only integer operations and exact fractions enter the calculation.

```python
from fractions import Fraction
from functools import cache
from math import factorial

CENTER = 225
ORDER = 100
CUTOFF = (ORDER + 1) * (1 + CENTER**ORDER // (CENTER - 2)**ORDER)
SCALE = 10**70
TERMS = 100

def floor_fraction(value):
    return value.numerator // value.denominator

def ceil_fraction(value):
    return -floor_fraction(-value)

def log_series_bounds(y):
    lower = sum((2 * y**(2*j + 1) / (2*j + 1) for j in range(TERMS)), Fraction(0))
    tail = 2 * y**(2*TERMS + 1) / ((2*TERMS + 1) * (1 - y*y))
    return lower, lower + tail

LOG_TWO = log_series_bounds(Fraction(1, 3))

@cache
def scaled_log_bounds(n):
    d = n.bit_length() - 1
    y = Fraction(n - 2**d, n + 2**d)
    lower, upper = log_series_bounds(y)
    lower_integer = floor_fraction(SCALE * (d * LOG_TWO[0] + lower))
    upper_integer = ceil_fraction(SCALE * (d * LOG_TWO[1] + upper))
    return lower_integer, upper_integer

def prime_power(n):
    p = next(q for q in range(2, n + 1) if n % q == 0)
    exponent = 0
    remainder = n
    while remainder % p == 0:
        remainder //= p
        exponent += 1
    return (p, exponent) if remainder == 1 else None

head = [0, 0]
first_prime = [0, 0]
pure_head = [0, 0]
count_power = count_prime = 0

for n in range(2, CUTOFF + 1):
    base = prime_power(n)
    if base is None:
        continue
    p, exponent = base
    lo_p, hi_p = scaled_log_bounds(p)
    lo_n, hi_n = scaled_log_bounds(n)
    denominator = SCALE**ORDER * factorial(ORDER) * n**CENTER
    numerator = (CENTER - 1)**(ORDER + 1)
    lower = numerator * lo_p * lo_n**ORDER // denominator
    upper = ceil_fraction(Fraction(numerator * hi_p * hi_n**ORDER, denominator))
    if n == 2:
        first_prime = [lower, upper]
    head[0] += lower
    head[1] += upper
    count_power += 1
    if exponent == 1:
        pure_head[0] += lower
        pure_head[1] += upper
        count_prime += 1

tail_numerator = (CENTER - 1)**(ORDER + 1) * (ORDER + 1)
tail = Fraction(tail_numerator, CUTOFF * (CUTOFF + 1)**(CENTER - 3))
assert (CUTOFF, count_prime, count_power) == (303, 62, 79)
assert tail < Fraction(1, 10**300)
tilting_exponent = 92
single_prime_denominator = tilting_exponent**(ORDER + 1) * 2 * 3**(CENTER - tilting_exponent - 2)
single_prime_tail = Fraction(tail_numerator, single_prime_denominator)
assert single_prime_tail < Fraction(2, 10**22)
expected = (999960493483, 999960493484)

def twelfth_place(mass, tail_allowance=0):
    lower = SCALE - mass[1] - tail_allowance
    upper = SCALE - mass[0]
    lower_integer = floor_fraction(Fraction(lower * 10**12, SCALE))
    upper_integer = ceil_fraction(Fraction(upper * 10**12, SCALE))
    return lower_integer, upper_integer

for label, bounds in [
    ("infinite coefficient using only prime 2",
     twelfth_place(first_prime, ceil_fraction(SCALE * single_prime_tail))),
    ("infinite von Mangoldt coefficient", twelfth_place(head, ceil_fraction(SCALE * tail))),
    ("finite prime-power coefficient", twelfth_place(head)),
    ("finite ordinary-prime coefficient", twelfth_place(pure_head)),
]:
    assert bounds == expected
    print(label, bounds, "/ 10^12")
```
