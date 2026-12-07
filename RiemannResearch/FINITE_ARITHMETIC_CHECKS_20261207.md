# Finite arithmetic checks for the cubic Möbius trial and Dirichlet beta

These computations use outward integer or rational enclosures. The ranges are finite. The uniform and cofinal estimates used by the RH and GRH programs remain open. [Programs and replay commands](FINITE_ARITHMETIC_REPRODUCTION.md)

## Cubic physical sites

Let `v_N(j)` be the row average for the cubic trial. Write `m_y = sum_{k≤y} μ(k)/k`. The row cutoff law has survival probability `S_d=1` through `N`, then `S_d=N(N+1)/(d(d+1))` through `N²`, and zero thereafter. With `p_y=S_y−S_{y+1}` on the row support, the floor coefficient and adjacent increment are

    a_d = μ(d) S_d − d m_{d−1} p_{d−1},
    v_N(j) = Σ_d a_d floor(j/d),
    v_N(j) − v_N(j−1) = Σ_{d | j} a_d.

Both sums include the terminal coefficient at d=N²+1. Enclose each reciprocal increment μ(d)/d outwards on the grid 2^(−70). Compute the resulting coefficient bounds with exact integers, rounded outward on the grid 2^(−34). If the coefficient midpoint is c_d and its enclosure radius is e_d, every site j<U has error at most Σ_d e_d floor((U−1)/d). Sieve the midpoint increments on blocks of 2¹⁸ consecutive sites, accumulate each block's prefix, and compare each midpoint defect plus the total enclosure error against the chosen strike. Absolute sums of integer coefficients bound each divisor sum. A separate block-length times maximum-increment bound guards every signed 64-bit prefix operation.

| Cutoffs | Checked physical sites | Upper bound on the maximum of squared defect divided by N+1 |
| --- | --- | --- |
| All integers 2 to 256 | N<j<N³, totaling 1,082,113,665 sites | 38283402471772348034881 / 51946031311566097350656 < 3/4 |
| 320, 384, 448, 512 | N<j<N³ | 80032294743752495727025 / 94742477562572257099776 < 1 |
| All integers 2 to 512 | N<j<N² | 75511666980883977642436 / 147869100494855765753856 < 0.511 |
| All integers 513 to 1024 | N<j<N² | 160684461237672592345225 / 280980805730743890214912 < 0.572 |
| 512, 768, 1024, 1536, 2048 | N<j<N² | 375993702853580933147664 / 604758057712493940178944 < 5/8 |

For N=320 and j=28,853,797, the squared ratio is at least 79818661925130898794025 / 94742477562572257099776 > 3/4. This explicit site rules out extending the first row's bound to every full cubic window. It lies outside the square window.

## Primitive character of conductor four

For the Dirichlet beta function use the finite head

    H_n(s) = Σ_{k<n} (−1)^k (2k+1)^(−s) + (−1)^n (2n+1)^(−s)/2.

Pair successive midpoint corrections and bound the resulting second difference by the supremum of the second derivative of x^(−s). Summing over steps of four by backward integral comparison gives, for n≥2 and 0<σ=Re(s)<1,

    |β(s)−H_n(s)| ≤ |s(s+1)| / [2(σ+1)(2n−3)^(σ+1)].

Lean proves the exact odd-sum formula and this tail estimate at every cutoff in the stated range. The finite rectangle and disk comparisons below use separate Python interval calculations. [Paired Mellin tail](Analysis/ModFourAcceleratedTail.lean)

On a rectangle centered at a, expand each finite summand to first order. Keep the complex derivative sum before bounding its norm. Bound the quadratic remainder termwise with |s−a|≤ the sum of the two half-widths. A rectangle is zero-free if the lower bound for |H_n(a)| exceeds the sum of the derivative, remainder and tail error bounds. Bisect the longest side of any unresolved rectangle. Logs and exponentials use radius reductions and Taylor series with explicit remainders, with 72 fractional bits and outward rounding.

There were 113 zero-free rectangles on the right half of the strip through height six. The least positive margin was 50008584368004273 / 590295810358705651712. Through positive height ten, 324 zero-free exterior rectangles and six rectangles inside the disk |s−(1/2+6.021i)|≤1/128 cover the same half-strip. A Rouché comparison with the affine function H′₂₅₆(a)(s−a) on the disk boundary gave margin 571337333004813011 / 73786976294838206464. The disk consequently contains one zero counted with multiplicity. Reflection s↦1−conj(s) preserves both the zero set and the disk, so its unique zero is simple and lies on the critical line. This is a finite computer-assisted verification of the conductor-four example.

For extensive prior finite-height verification across conductors, see [Platt, Numerical Computations Concerning the GRH](https://arxiv.org/abs/1305.3087).
