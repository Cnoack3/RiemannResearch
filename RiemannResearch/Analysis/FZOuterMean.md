# Outer frequencies and exceptional scales

The normalization is that of [Ford–Soundararajan–Zaharescu](https://arxiv.org/abs/0805.2745), Conjecture 1. Put $L=\log T$, $a=2\pi|\alpha|>0$, $D_T(j)$ equal to the centered ordinate mode minus the arithmetic limit at frequency $\pm a(j+1)$, $j\ge0$. Multiplicities are retained.

## Prescribed scale, under RH

The Lean development in the GrowingBand namespace uses the earlier two-term estimate. For $R(T)\to\infty$ and $w(T)\to\infty$, if
$$
aN\le \min(2L,2L-4\log L+2\log R-w),
$$
then $\sum_{j<N}|D_T(j)|=o(R)$. The first geometric sum costs $O_a(1)$ and the second, measured backwards from the last term, costs $O_a(R e^{-w/2})$. Take $R=\sqrt L$ and square. On every subset of the range $aN\le2L-3\log L-w$ the sum of squares is $o(L)$. For weights bounded by $K/L$ take $R=L$ to reach $2L-2\log L-w$ with a vanishing weighted error. In particular this controls the outer part of the Selberg weights starting at any index $\ge cL$ for fixed $c>0$. The preceding inner range can be covered by the earlier growing theorem by choosing $0<c<2/a$.

The leading endpoint $2/a$ remains. For prescribed $\alpha$ the mean square to $AL$ with arbitrary $A>2/a$ is not obtained here.

## Common full-measure set (Lean)

The unconditional theorem ae_outer uses the repository's ae_sharp_power bound and integration by parts via primitive_wave. For almost every positive scale there is a common estimate $|D_T(j)|\ll (j+1)L/T^{1/32}$ for all nonnegative integers $j$ at all sufficiently large real heights. Taking the fixed-mode limit first identifies the main modes as zero there. The mean square through $AL$ divided by $L$ therefore tends to zero simultaneously for all fixed $A>0$. The zero-based index in Lean corresponds to frequency $j+1$. This is separate from the prescribed-scale RH estimate and does not require RH.

## Exceptional-set refinement (paper proof)

There is a set $E\subset\mathbb R$ of Hausdorff dimension zero such that for **every** $\alpha\notin E$, every $B,D>0$ and all large real $T$,
$$
\max_{1\le j\le (\log T)^B} T^{-1}
\left|\sum_{0<\gamma\le T} e^{2\pi i j\alpha\gamma}\right|
\ll_{\alpha,B,D}(\log T)^{-D}.
$$
In particular the outer mean square holds simultaneously for all fixed $A$, and the FSZ sharp interval error is smaller than every inverse power of $\log T$ outside $E$. This part uses only the classical zero count with its $O(\log T)$ remainder. It does not require RH.

### Proof

Fix positive integers $B,D,M$. Write $X=2^k$ and $S(t,j,\alpha)$ for the sum above with cutoff $t$. All constants below may depend on these three integers. Uniformly for $X\le t\le2X$ and integers $j\ge1$,
$$
\int_{-M-1}^{M+1}|S(t,j,\alpha)|^2\,d\alpha \ll X k^3 .
$$
Indeed expand the square. For each fixed occurrence, at most $O(k)$ other occurrences have distance less than one, including ties. In each distance shell $r\le|\gamma-\gamma'|<r+1$ for integer $r\ge1$ there are again $O(k)$ occurrences by the zero count in unit intervals. Integration costs $O_M(1)$ in the first case and $O(1/r)$ in the second. Sum over $O(Xk)$ occurrences and $r\le 2X$.

Use a height grid of mesh at most $X/k^{D+3}$ with $O(k^{D+3})$ points, including both endpoints. Changing to the nearest grid height changes the sum by $O(X/k^{D+2}+k)$, uniformly in $\alpha,j$, by the same zero count. For $1\le j\le (2k)^B$, differentiation in $\alpha$ gives
$|\partial_\alpha S|\ll X^2 k^{B+1}$. Partition the line into cells of length
$\delta_k=X^{-1}k^{-(B+D+3)}$. For each grid height and frequency mark all cells meeting $[-M,M]$ where the modulus exceeds $X/k^D$ at some point of the cell. For all large $k$ it then exceeds $X/(2k^D)$ throughout that cell. All such cells lie in $[-M-1,M+1]$. The integral bound shows that their number for that pair is
$$
\ll Xk^3\,k^{2D}/(X^2\delta_k)= k^{B+3D+6}.
$$
Thus at most $O(k^{2B+4D+9})$ cells per dyadic block suffice. For every $s>0$ the series $\sum_k k^{2B+4D+9}\delta_k^s$ converges. The limsup set has zero $s$-dimensional Hausdorff measure by covering it with the tails. Outside it the grid and interpolation estimates give the displayed uniform assertion. Take a countable union over $B,D,M$, and add zero and the countable prime-power resonances. Rounding exponents upwards handles arbitrary positive real $B,D$.

For the concluding assertion, the arithmetic density vanishes off these resonances. The sum of squared normalized modes through $AL$ is $O_{\alpha,A,D}(L^{1-2D})$. For intervals use the Erdős–Turán inequality with $H=\lfloor L^{P+2}\rfloor$, $D>P+2$. After division by $T$ its two contributions are $O(L/H)$ and $O(L^{-D}\log(2H))$. This proves $O_{\alpha,P}(L^{-P})$ uniformly over intervals for every $P>0$. Endpoint conventions are harmless by approximation of finite atomic counts by half-open arcs.

This argument does not identify a particular nonzero scale outside the limsup. A set of dimension zero can contain every prescribed countable family. There is no inference from the exceptional-set bound to the prime-resonance cases.
