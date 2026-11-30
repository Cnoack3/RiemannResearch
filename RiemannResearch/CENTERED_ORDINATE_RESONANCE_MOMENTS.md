# Centered moments at actual zero ordinates

For the discrete Pareto mass $p_n=1/[n(n+1)]$, let $q_r=(I-P_{V_r})e_1$ and $a_n=p_nq_r(n)$. Take the centered physical head
$$
X_{r,m}(t)=\sum_{n=2}^{m+1}a_n\cos(t\log n),\qquad
D_{r,m}=\tfrac12\sum_{n=2}^{m+1}a_n^2 .
$$
Centering here removes the exact zero Fourier coefficient $a_1=\|q_r\|^2$. It gives the limiting empirical centering at fixed rank and cutoff. Every zero occurrence is counted with its analytic multiplicity. $D_{r,m}$ is the limiting variance of this head.

## Exact arithmetic for all fixed moments

Put $\mu_0(x)=\mathbf 1_{x=1}$ for $x\in\mathbb Q_{>0}$, and iterate
$$
\mu_{k+1}(x)=\tfrac12\sum_{n=2}^{m+1} a_n
     [\mu_k(nx)+\mu_k(x/n)].
$$
The frequency variable in Lean is $u=\log x$. The fixed-frequency cosine trace at the actual ordinates tends to one at zero and zero elsewhere. The product-to-sum identity therefore gives
$$
\lim_{T\to\infty}\frac1{N(T)}\sum_{0<\gamma\le T}
    \cos(\gamma\log x) X_{r,m}(\gamma)^k=\mu_k(x).
$$
This retains every multiplicative relation with its sign. In particular $M_{2k}=\mu_{2k}(1)=\sum_x\mu_k(x)^2$, by symmetry under inversion and convolution. The last equality is also the integration formula on the independent prime-phase torus. For numerical work it needs only half as many convolutions. The Lean declarations are `centeredHead_moment_tendsto`, `residual_resonance_two`, `centeredHead_residual_sq_le`, `residual_resonance_even_le`, and `rh_of_resonance_moment_lower` in [ParetoOrdinateResonanceMoments.lean](RH/ParetoOrdinateResonanceMoments.lean).

The finite-height error in the unprobed moment admits a direct paper bound. At a nonempty height let $\eta$ be the maximum absolute normalized cosine trace at nonzero frequencies $\log(A/B)$, with $1\le A,B\le(m+1)^k$. Expanding all sign choices gives an error at most $\eta(\sum_n |a_n|)^k$, where the sum covers the chosen head. Exact resonances have trace one at every such height. Equidistribution at fixed $k,m$ supplies no rate uniform in those parameters.

## Testing the Gaussian lower moment

For a centered Gaussian with variance $D$, the $2k$-th moment is $(2k-1)!!D^k$. The actual centered marks obey $|X_{r,m}|\le1/4$. Indeed Cauchy–Schwarz on sites $n\ge2$ bounds their squares by
$$
(\tfrac12-1/(m+2))(\delta_r-2\delta_r^2)
\le \delta_r(\tfrac12-\delta_r)\le1/16,\qquad \delta_r=\|q_r\|^2.
$$
Hence $M_{2k}\le(1/16)^k$. It would suffice to find cofinal ranks $r_j$, orders $k_j\ge1$, and gains $g_j\to\infty$ with
$$
(g_j D_{r_j,r_j})^{k_j}\le M_{2k_j}(r_j,r_j).
$$
The inequality implies $D_{r_j,r_j}\le1/(16g_j)$. The existing finite-Gram theorem identifies its limit with the centered first-site variance, whose vanishing is equivalent to RH. Matching or exceeding the Gaussian moment on such a sequence with $k_j\to\infty$ is sufficient because $((2k_j-1)!!)^{1/k_j}\to\infty$. Establishing a growing gain for the actual inverse-Gram coefficients remains open.

The freedom to select the order gives a second, equivalent description of the growing-gain premise for heads with positive variance. For each fixed head the continuous prime-torus polynomial has Haar measure of full support, so $M_{2k}^{1/k}\to\|X_{r,r}\|_\infty^2$. Consequently an unbounded ratio $\|X_{r,r}\|_\infty^2/D_{r,r}$ along cofinal ranks suffices and is necessary for that premise along positive-variance heads. A lower bound from one explicit arithmetic phase at each such rank would suffice. A cofinal sequence of identically zero heads already forces RH by the variance criterion.

One explicit phase can be tested without optimizing. Take $z_p=-1$ for every prime, so $z(n)=\lambda(n)=(-1)^{\Omega(n)}$, the Liouville function. Put
$
H_r=\frac{(\sum_{n=2}^{r+1}p_nq_r(n)\lambda(n))^2}{D_{r,r}}
$
when $D_{r,r}>0$. The certificate below gives the following strict rational bounds.

| Rank $r$ | Lower bound on $H_r$ | Upper bound on $H_r$ |
| ---: | ---: | ---: |
| 8 | 8 | 9 |
| 9 | 12 | 13 |
| 15 | 16 | 17 |
| 30 | 20 | 21 |
| 40 | 21 | 22 |

Unbounded $H_r$ on a cofinal sequence would imply RH by the support bound. The fixed phase incorporates all composite signs; the finite enclosures give no proof of unbounded growth.

## What one finite rank excludes

**Finite-rank bound.** Put $\delta_r=\|q_r\|_P^2$ and set $H_r=0$ when the diagonal vanishes. At every rank,
$$
\delta_r\le \frac{2}{4+\sqrt{H_r}}.
$$
The theorem `finiteResidual_sq_le_signedHeadGain` proves the bound for every real test with absolute value at most one. `finiteResidual_sq_le_liouvilleHeadGain` specializes it to the Liouville function. [Lean proof](RH/ParetoFiniteLiouvilleWitness.lean)

For the following argument take $r\ge2$, $D_{r,r}>0$, and $H_r>0$. Abbreviate $\delta=\delta_r$, $H=H_r$, $D=D_{r,r}$. Projection gives $a_1=\langle e_1,q_r\rangle_P=\delta$. The nonconstant sites have total residual energy $E=\delta-2\delta^2$, since $p_1=1/2$. Our hypotheses imply $E>0$. By Cauchy–Schwarz,
$$
HD\le\left(\sum_{n=2}^{r+1}|a_n|\right)^2
\le \left(\tfrac12-\frac1{r+2}\right)E \le E/2,\qquad H\le 2r.
$$
The conductor-two residue is proportional to the indicator of the odd sites. Orthogonality therefore gives the signed equality $\sum_{n\ge3,\ n\ {\rm odd}}a_n=-\delta$. For each integer $m\ge1$ with $2m\le r+1$, split this sum after $2m$. The first part has $m-1$ sites, and the squared coefficients there sum to at most $2D$. On the remaining odd sites the Pareto mass is at most
$$
\sum_{j\ge m}\frac1{(2j+1)(2j+2)}
\le\frac14\sum_{j\ge m}\left(\frac1j-\frac1{j+1}\right)=\frac1{4m}.
$$
Using $E$ as the upper bound on the remaining residual energy gives
$$
\frac{\delta}{\sqrt E}
 \le \sqrt{\frac{m-1}{H}}+\frac1{2\sqrt m}.
$$
Choose $m=\lceil\sqrt H/2\rceil$. This is admissible because $H\le2r\le r^2$. Each term on the right is at most $1/(\sqrt2 H^{1/4})$. Squaring and substituting $E=\delta(1-2\delta)$ gives the stated finite-rank bound.

**One zero and one witness.** For a hypothetical nontrivial right-hand zero $s=\beta+i\gamma$, let
$$
d(s)=(2\beta-1)\frac{|1-2^{-s}|^2}{|s|^2}>0 .
$$
At every rank $d(s)\le\delta_r$ by the finite Mellin vacancy theorem in the physical normalization. Thus a single rank with $2/(4+\sqrt{H_r})<d(s)$ rules out that location. Directly establishing $\delta_r<d(s)$ also suffices. Proving the existence of such a witness for an **arbitrary** hypothetical right-hand zero would imply RH by reflection. A high finite Gaussian moment concerns a centered observation averaged over all zero occurrences. It does not identify a particular off-line zero. As $\beta\downarrow 1/2$ or $|\gamma|\to\infty$ the floor can approach zero, so this argument gives no fixed universal finite threshold for every location. [Finite Mellin vacancy theorem](RH/IntegerDPPMellinObstruction.lean)

For $0<d(s)\le 1/2$, a witness is equivalent to $H_r>(2/d(s)-4)^2$. A right-hand zero therefore bounds $H_r$ at every rank. As a concrete direct witness, the rank-59 rational trial certifies $\delta_{59}\le1/25$, excluding any location with $d(s)>1/25$. The theorem `rh_iff_finiteResidual_mellin_witness` identifies RH with the existence of a direct certificate at every point of the open right half-strip. **Open arithmetic step.** Prove that each hypothetical right-hand zero has a Liouville witness, or establish unboundedness of the actual gains. [Threshold and rank-59 theorems](RH/ParetoFiniteLiouvilleWitness.lean)

## An unconditional lower bound from the prime coefficients

Let $z_p$ be independent uniform unit phases and $z(n)=\prod_p z_p^{v_p(n)}$. The moment $M_{2k}$ equals the Haar integral of $|F(z)|^{2k}$ for $F(z)=\sum_n a_n\operatorname{Re}z(n)$. Applying the common rotation $z_p\mapsto e^{i\theta}z_p$ and taking the first Fourier coefficient in $\theta$ gives $\frac12\sum_p a_p z_p$. Indeed its analytic term for $n$ has rotation degree $\Omega(n)$, and its conjugate has degree $-\Omega(n)$. Jensen's inequality and invariance of product Haar give
$
M_{2k}\ \ge\ 4^{-k}\,\mathbb E\left|\sum_p a_p z_p\right|^{2k}
\ \ge\ 4^{-k}(k!)^2\, e_k((a_p^2)_p).
$
Here $e_k$ is the elementary symmetric polynomial, and the primes run over the chosen head. The second inequality keeps precisely those multinomial terms with $k$ different primes. All omitted terms in this particular expansion are nonnegative. Composite terms were removed by a norm contraction before this expansion.

For $S=\sum_p a_p^2$ and $b=\max_p a_p^2$, each successive draw of a new prime leaves weight at least $S-jb$ after $j$ draws. If $(k-1)b\le S/2$, this gives
$
M_{2k}\ge k!(S/8)^k.
$
Thus a fixed positive fraction of the head variance on primes and a vanishing maximal share $b/S$ along cofinal ranks suffice for growing gain. This is a paper deduction. Whether the actual first-site Gram coefficients have these properties is open. In fact $\sum_n|a_n|\le1/4$ also gives $S\le\sqrt b/4$, so sufficiently diffuse prime mass with that variance fraction would already force the variance to zero. The moment bound identifies exactly what the independent-prime part contributes.

## Finite certified comparisons

The table bounds $M_{2k}/((2k-1)!! D_{r,r}^k)$. Each entry is a strict rational enclosure; the decimal endpoints terminate exactly.

| Rank | Order | Lower | Upper |
| ---: | ---: | ---: | ---: |
| 8 | 4 | 0.900 | 0.905 |
| 9 | 4 | 1.146 | 1.165 |
| 9 | 6 | 1.245 | 1.278 |
| 9 | 8 | 1.219 | 1.262 |
| 9 | 10 | 1.062 | 1.111 |
| 9 | 12 | 0.825 | 0.871 |

The self-contained Python certificate below runs with Python 3.10 or later. It encloses the **complete** Gram matrix of the residue columns $n\bmod d$, with $2\le d\le r+1$, using the joint period of each pair of columns. Each load equals $1/2$. On the progression tail beginning at $x$ with common difference $b$, monotonicity of $f(t)=1/[t(t+1)]$ gives the enclosure
$$
\frac1{b(x+1)}\le\sum_{j\ge0} f(x+jb)\le \frac1{bx}+f(x).
$$
It follows by comparing the sum with the integral of $f$ and using $1/(x+1)\le\log(1+1/x)\le1/x$. For higher precision the script applies the trapezoidal correction to each progression. Convexity gives a nonnegative correction to the half-endpoint rule bounded by $b|f'(x)|/8$, as follows by integrating the trapezoidal remainder with $f''$ on each interval. Alternating Taylor bounds enclose the logarithm. A midpoint inverse and a certified norm contraction bound the error in the Gram solution. The signed convolutions and all remaining divisions use outward-rounded dyadic intervals. The script checks the displayed bounds with integer inequalities. The table is an external exact-arithmetic certificate.

The rank-nine result gives lower comparisons through order ten and an upper comparison at order twelve. Increasing the order at a single nonzero rank eventually makes the Gaussian comparison fail because the centered head is bounded. The research question is whether the admissible orders, or more generally the achievable gains, grow along the actual projection tower.

## Reproducible exact-arithmetic certificate

```python
"""Certify centered Pareto head moments and Liouville phase tests using integer arithmetic.

The columns are n % d, d = 2,...,r+1. The Gram matrix uses the full Pareto
law, while the centered Fourier polynomial uses the physical sites 2,...,r+1.
Coordinates of each interval below are integers in units of 2**-200.
Run with Python 3.10+; no external packages are required.
"""
from dataclasses import dataclass
from functools import lru_cache
from fractions import Fraction
from math import lcm


SCALE = 2**200


@dataclass(frozen=True)
class Interval:
    lower: int
    upper: int

    def __add__(self, other):
        return Interval(self.lower + other.lower, self.upper + other.upper)

    def __sub__(self, other):
        return Interval(self.lower - other.upper, self.upper - other.lower)

    def __mul__(self, other):
        products = [a * b for a in (self.lower, self.upper)
                    for b in (other.lower, other.upper)]
        return Interval(min(products) // SCALE, -(-max(products) // SCALE))

    def __truediv__(self, other):
        if other.lower <= 0 <= other.upper:
            raise ArithmeticError("division by an interval containing zero")
        return self * Interval(SCALE**2 // other.upper, -((-SCALE**2) // other.lower))

    def square(self):
        lower = 0 if self.lower <= 0 <= self.upper else min(self.lower**2, self.upper**2)
        upper = max(self.lower**2, self.upper**2)
        return Interval(lower // SCALE, -(-upper // SCALE))


def ratio(a, b=1):
    return Interval((a * SCALE) // b, -((-a * SCALE) // b))


ZERO = ratio(0)
ONE = ratio(1)
HALF = ratio(1, 2)


weight_floors = [0]


@lru_cache(maxsize=None)
def progression_masses(period):
    # For f(t)=1/[t(t+1)], the trapezoidal remainder on each interval
    # [u,u+b] is (1/2) times the integral of (t-u)(u+b-t) f''(t).
    # Since f'' >= 0, summing and dividing by b bounds the remainder
    # by b*abs(f'(x))/8. The integral from x is log(1+1/x).
    blocks = 480
    limit = period * blocks
    weight_floors.extend(SCALE // (n * (n + 1)) for n in range(len(weight_floors), limit + 1))
    masses = []
    for j in range(1, period + 1):
        x = j + blocks * period
        lower = sum(weight_floors[j:x:period])
        leading = Interval(lower, lower + blocks)
        endpoint = ratio(1, 2 * x * (x + 1))
        integral_lower = ratio(1, period * x) - ratio(1, 2 * period * x**2)
        integral_correction = ratio(1, 3 * period * x**3)
        derivative = ratio(1, x**2) - ratio(1, (x + 1)**2)
        upper = integral_lower + integral_correction + ratio(period, 8) * derivative
        masses.append(leading + endpoint + Interval(integral_lower.lower, upper.upper))
    return masses


def residual_coefficients(rank):
    sites = range(2, rank + 2)
    gram = [[ZERO for _ in sites] for _ in sites]
    for i, d in enumerate(sites):
        for k, e in enumerate(sites):
            if k > i:
                break
            weights = progression_masses(lcm(d, e))
            entry = sum((w * ratio((j % d) * (j % e)) for j, w in enumerate(weights, 1)), ZERO)
            gram[i][k] = gram[k][i] = entry

    # Invert the dyadic midpoint matrix. Interval row operations enclose its exact inverse.
    mid = [[(v.lower + v.upper) // 2 for v in row] for row in gram]
    matrix = [[Interval(v, v) for v in row] + [ratio(int(i == k)) for k in range(rank)]
              for i, row in enumerate(mid)]
    for i in range(rank):
        pivot = matrix[i][i]
        if pivot.lower <= 0:
            raise ArithmeticError("unresolved midpoint Gram pivot")
        tail = [entry / pivot for entry in matrix[i][i + 1:]]
        for j in range(rank):
            if j != i:
                multiplier = matrix[j][i]
                for k, entry in enumerate(tail, i + 1):
                    matrix[j][k] -= multiplier * entry
                matrix[j][i] = ZERO
        matrix[i][i:] = [ONE] + tail

    inverse = [row[rank:] for row in matrix]
    fit = [HALF * sum(row, ZERO) for row in inverse]
    norm_inverse = max(sum(max(abs(v.lower), abs(v.upper)) for v in row) for row in inverse)
    norm_error = max(sum(v.upper - w for v, w in zip(row, center))
                     for row, center in zip(gram, mid))
    contraction = Interval(0, norm_inverse) * Interval(0, norm_error)
    if contraction.upper >= SCALE:
        raise ArithmeticError("Gram uncertainty too large for inversion")
    # G=M+E, so the correction is bounded by q/(1-q) times the midpoint fit norm.
    radius = contraction / (ONE - contraction)
    radius *= Interval(0, max(max(abs(v.lower), abs(v.upper)) for v in fit))
    fit = [v + Interval(-radius.upper, radius.upper) for v in fit]
    return {n: ratio(-1, n * (n + 1)) *
            sum((c * ratio(n % d) for d, c in zip(sites, fit)), ZERO)
            for n in sites}


def liouville(n):
    sign = 1
    divisor = 2
    while divisor * divisor <= n:
        while n % divisor == 0:
            n //= divisor
            sign = -sign
        divisor += 1
    return -sign if n > 1 else sign


def gaussian_ratios(coefficients, variance, max_half_order):
    # The coefficient at rational q represents exp(i*t*log(q)).
    # Parseval gives moment 2k as the sum of squares after k convolutions.
    spectrum = {Fraction(1): ONE}
    gaussian_moment = ONE
    for k in range(1, max_half_order + 1):
        updated = {}
        for q, amplitude in spectrum.items():
            for n, coefficient in coefficients.items():
                increment = HALF * amplitude * coefficient
                for frequency in (q * n, q / n):
                    updated[frequency] = updated.get(frequency, ZERO) + increment
        spectrum = updated
        moment = sum((amplitude.square() for amplitude in spectrum.values()), ZERO)
        gaussian_moment = gaussian_moment * ratio(2 * k - 1) * variance
        yield 2 * k, moment / gaussian_moment


if __name__ == "__main__":
    # Strict rational brackets in thousandths, after outward rounding.
    brackets = {
        8: {4: (900, 905)},
        9: {4: (1146, 1165), 6: (1245, 1278), 8: (1219, 1262),
            10: (1062, 1111), 12: (825, 871)},
    }
    phase_bounds = {8: (8, 9), 9: (12, 13), 15: (16, 17), 30: (20, 21), 40: (21, 22)}
    for rank, (left, right) in phase_bounds.items():
        checks = brackets.get(rank, {})
        coefficients = residual_coefficients(rank)
        variance = HALF * sum((value.square() for value in coefficients.values()), ZERO)
        if variance.lower <= 0:
            raise ArithmeticError("unresolved head variance")
        peak = sum((value * ratio(liouville(n)) for n, value in coefficients.items()), ZERO)
        liouville_ratio = peak.square() / variance
        if not (left * SCALE < liouville_ratio.lower <= liouville_ratio.upper < right * SCALE):
            raise ArithmeticError(f"unresolved Liouville ratio at rank {rank}")
        print(f"rank {rank}: {left} < squared Liouville mark / variance < {right}")
        for order, result in gaussian_ratios(coefficients, variance, max(checks, default=0) // 2):
            if order in checks:
                low, high = checks[order]
                if not (low * SCALE < 1000 * result.lower <= 1000 * result.upper < high * SCALE):
                    raise ArithmeticError(f"unresolved bracket at rank {rank}, order {order}")
                print(f"rank {rank}, moment {order}: {low}/1000 < ratio < {high}/1000")
```
