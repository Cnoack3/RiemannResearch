# Numerical checks for the direct GUE criteria

This appendix accompanies the [pair and first-gap analysis](DIRECT_GUE_GAP_RIGIDITY.md). It records the algorithm used for the tables so that the mathematical comparisons and numerical conventions can be checked together. The appendix is separate from the Lean build.

Copy the Python block into `gue_gap_resolvent.py` and run `python gue_gap_resolvent.py` with mpmath, NumPy and SciPy. The reported run used mpmath 1.3.0, NumPy 2.3.5 and SciPy 1.17.0. The option `--max-power 5` restricts the run to the first 33 ordinates. The default uses 513. The numerical reference in the first table is the polynomial in the paper. In the second table it is the Nyström approximation of the first forward gap under the reduced Palm kernel. Both tables include a sensitivity check with an artificial tie.

```python
"""Finite checks for RiemannResearch/DIRECT_GUE_GAP_RIGIDITY.md.

Run with python, mpmath, NumPy and SciPy. Zeta ordinates and Fredholm
quadratures are floating-point estimates. No zero counts or bounds are
certified. The numerical model uses the first *consecutive* sine-Palm gap.
"""

import argparse

import mpmath as mp
import numpy as np
from scipy.special import roots_legendre


def ordinates(n):
    """Differences of Riemann-Siegel theta/pi at the first n+1 ordinates."""
    heights, gaps = [], []
    with mp.workdps(24):
        prev = None
        for j in range(1, n + 2):
            height = mp.im(mp.zetazero(j))
            heights.append(float(height))
            x = mp.siegeltheta(height) / mp.pi
            if prev is not None:
                gaps.append(float(x - prev))
            prev = x
    return np.array(heights), np.array(gaps)


def density(q, order):
    """First forward point density from a bordered Nystrom determinant.

    The reduced Palm kernel on (0,x) is S(t-u)-S(t)S(u). Appending the
    column K(.,x) produces the Janossy density with no points in (0,x).
    This avoids inversion of an almost singular void matrix in the tail.
    """
    v, w = roots_legendre(order)
    p = []
    for x in q:
        t = np.append(x * (v + 1) / 2, x)
        k = np.sinc(t[:, None] - t[None, :]) - np.outer(np.sinc(t), np.sinc(t))
        matrix = np.eye(order + 1)
        matrix[:, -1] = k[:, -1]
        matrix[:, :-1] -= k[:, :-1] * (w * x / 2)[None, :]
        p.append(np.linalg.det(matrix))
    return np.array(p)


def band(n, gaps):
    """Evaluate B(sqrt(3*n)*g) continuously at a tie."""
    z = n * gaps**2
    mask = z < 1e-4
    out = np.empty_like(z, dtype=float)
    h = z[mask]
    out[mask] = 1 - (2 / 5) * h + (3 / 35) * h**2 - (2 / 175) * h**3
    h = z[~mask]
    out[~mask] = (1 - np.sinc(np.sqrt(3 * h) / np.pi) ** 2) / h
    return out


def means(order, outer, rmax, sizes):
    v, w = roots_legendre(outer)
    q = rmax * (v + 1) / 2
    p = density(q, order) * (w * rmax / 2)
    if not np.allclose([p.sum(), p @ q], [1, 1], atol=1e-9, rtol=0):
        raise ArithmeticError("The Palm mass and mean checks failed")
    return np.array([
        (n * (p @ (1 / (1 + n * q**2))), n * (p @ band(n, q)))
        for n in sizes
    ])


def report(gaps, sizes):
    coarse = means(32, 460, 6, sizes)
    fine = means(52, 720, 7, sizes)
    print(f"Max reference change on refinement = {np.max(abs(coarse - fine)):.2e}")
    if not np.allclose(coarse, fine, atol=1e-9, rtol=0):
        raise ArithmeticError("Reference quadratures disagree")
    print("n  rational  rational_ref  band  band_ref  band_excess  with_first_gap_tied")
    for (a, b), n in zip(fine, sizes):
        g = gaps[:n]
        w = band(n, g)
        raw = 1 / (1 + n * g**2)
        if np.any(w < raw - 1e-12) or np.any(w > 1 + 1e-12):
            raise ArithmeticError("Band comparison failed")
        # Replace the first ordinate by the second, leaving every later gap unchanged.
        # This is only a sensitivity check on an artificial point sequence.
        tied = w.sum() - b + 1 - w[0]
        print(f"{n} {raw.sum():.8f} {a:.8f} {w.sum():.8f} {b:.8f} "
              f"{w.sum() - b:.8f} {tied:.8f}")


def dyadic_pairs(heights, gaps, sizes):
    """Time average of the finite step function using the inclusion time of each pair."""
    x = np.r_[0, np.cumsum(gaps)]
    print("n  T  R  mean_pairs  mean_ref  error  artificial_error")
    for n in sizes:
        # The upper endpoint 2*T is between the nth and (n+1)st heights.
        t = (heights[n-1] + heights[n]) / 4
        r = np.cbrt(n)
        ref = 1 / (6 * r**3) - 1 / (20 * r**4)
        i, j = np.triu_indices(n, 1)

        def costs(h, y):
            weights = np.clip(2 - h[:n] / t, 0, 1)
            k = np.sinc(r * (y[i] - y[j]))**4
            return 2 * (k @ weights[j]), ref * weights.sum()

        pairs, model = costs(heights, x)
        # Independently integrate the prefix step function at its change points.
        endpoints = np.r_[t, heights[(t < heights) & (heights < 2*t)], 2*t]
        mid = (endpoints[1:] + endpoints[:-1]) / 2
        count = np.searchsorted(heights, mid)
        added = np.bincount(j, weights=2 * np.sinc(r * (x[i] - x[j]))**4, minlength=n)
        prefix = np.r_[0, np.cumsum(added)]
        time_avg = (np.diff(endpoints) @ (prefix[count] - ref * count)) / t
        np.testing.assert_allclose(time_avg, pairs - model, rtol=0, atol=1e-12)

        # The artificial tie represents distinct roots at one ordinate, so that
        # each individual root still has analytic multiplicity one in this test.
        h, y = heights.copy(), x.copy()
        h[0], y[0] = h[1], y[1]
        artificial, test_model = costs(h, y)
        if h[1] <= t:
            assert artificial - test_model > 11 / 6
        print(f"{n} {t:.6f} {r:.6f} {pairs:.8f} {model:.8f} "
              f"{pairs-model:.8f} {artificial-test_model:.8f}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-power", type=int, default=9, choices=range(3, 10),
                        help="use prefix lengths from 8 up to 2**max_power")
    args = parser.parse_args()
    sizes = [2**j for j in range(3, args.max_power + 1)]
    assert band(8, np.zeros(1))[0] == 1
    heights, gaps = ordinates(sizes[-1])
    dyadic_pairs(heights, gaps, sizes)
    report(gaps, sizes)


if __name__ == "__main__":
    main()
```
