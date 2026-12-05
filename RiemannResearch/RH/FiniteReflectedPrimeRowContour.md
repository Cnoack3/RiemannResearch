# The finite right edge of the signed prime-row comparison

Let $A>0$ have no positive-height zeros through $A$. Write $R(A,H,u)$ for the complete signed Landau rectangle and $R_X(A,H,u)$ for its version with the upward vertical prime-power series cut at the integer $X$. The left vertical edge and the bottom and top edges are identical in the two readings. For $A\le H$ their difference is

$$R-R_X=-\frac{e^{3u/2}}{2\pi}\sum_{k>X}\frac{\Lambda(k)}{k^2}\int_A^H e^{it(u-\log k)}\,dt.$$

This identity retains the sign from the upward edge. The integral is an oscillatory kernel. For $Q\ge2$, $X\ge Q^2$ and $u\le\log Q$, each omitted $k$ has $\log k-u\ge\log Q$. Its integral is bounded in modulus by $2/\log Q$ independently of both heights. The Chebyshev bound gives $\sum_{k>X}\Lambda(k)/k^2\le 2(\log4+4)/X$. This summable bound gives continuity of the tail in the upper height. The right-regularized prefix therefore has the same signed error, including when $H$ is itself a zero ordinate. Both prefixes are zero below $A$. For a regular $H\ge A$ the right-regularized finite value equals the actual truncated rectangle at $H$.

## One cutoff for the whole array

Let $n$ be the number of rows, $m=n^3$, and $Q$ the last of the first $3nm$ primes. In each row evaluate the real part of the arithmetic prefix at $u=\log p$ for each of its middle $m$ cells and average. Use $X=Q^2$ for every cell. The signed error in this row mean is exactly the average of the real parts of the omitted terms. Its absolute value is at most

$$r_n=\frac{2(\log4+4)}{\pi\sqrt Q\,\log Q}.$$

Indeed $e^{3u/2}\le Q^{3/2}$. No factor of the row size or the zero count enters the average. The bound is uniform in all heights and rows, and $r_n\to0$. It also applies at zero frequency. The bounds can be used when the prefix height varies with the row count.

For a fixed $H$, simultaneous upper bounds on the finite row readings at arbitrarily large row counts are equivalent to criticality of every positive zero through $H$. For an unbounded set of heights this is equivalent to RH. The height is fixed before choosing the bound and the row counts. The lower edge can be fixed at $A=1$. Through $H=1007/50$ each finite row mean is at most $N(H)+r_n$ unconditionally by the certified local window.

## One finite table at each level

At level $K$ take $n=2^K$ rows and the upper heights $H=2^k$ for $0\le k\le K$. From each row reading subtract the real zero-frequency prefix at the same height, using $X=Q^2$ in both readings. The difference from the complete residual is at most $2r_n$. For any fixed $\varepsilon>0$, the existence of arbitrarily large levels at which **every** residual is at most $\varepsilon$ is equivalent to RH. A certificate can also use the explicit allowance $2r_n$ at its own level. Under RH every level passes with this shrinking allowance, and an unbounded sequence of passing levels implies RH. The known low-height result controls finitely many columns of this table.

**What remains open** is the simultaneous signed upper bound at arbitrarily large levels. Each entry has a finite right-edge prime sum. The remaining three exact edges and the inclusive upper-endpoint limit still require evaluation. The kernel estimate controls the truncation error, and leaves the cancellations between the retained edges open.

## Source modules

- [PrimeRectangleTruncation](../Analysis/PrimeRectangleTruncation.lean) and [OscillatoryPrimeRectangleTail](../Analysis/OscillatoryPrimeRectangleTail.lean) give the exact omitted series and the Chebyshev estimate.
- [FiniteMarkedPrimePrefix](../Analysis/FiniteMarkedPrimePrefix.lean) gives the inclusive signed tail identity and the norm bound at $Q^2$.
- [FiniteReflectedPrimeRowContour](../Analysis/FiniteReflectedPrimeRowContour.lean) gives the exact row remainder, its uniform modulus, and the local and global criteria.
- [FiniteReflectedRowTable](../Analysis/FiniteReflectedRowTable.lean) gives the simultaneous table with the common finite right-edge cutoff.
- [Ford–Zaharescu, Lemma 1](https://ford126.web.illinois.edu/wwwpapers/fz.pdf#page=7) gives the uniform Landau setting. The arithmetic truncation here concerns the exact rectangular decomposition.
