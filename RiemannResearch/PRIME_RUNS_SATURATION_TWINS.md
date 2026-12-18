# What exact Gaussian saturation tells us about twins

## Saturation under RH

Use the [Gaussian prime sum](PrimeRuns.md) at center $h>0$ and slope $j\ge4$.
Put $a=h/j$ and write

$$
 K_h(n)=\frac{\exp(-(\log n-h)^2/a)}{\sqrt{\pi a}},\quad
 X_h=\lfloor e^{2h}\rfloor,\quad P_h=\sum_{p\le X_h}(\log p)K_h(p),
 \quad E_h=e^{h+a/4},\quad Z_h=e^{h/2+a/16}.
$$

The subscript $j$ is suppressed. Under RH the fixed-slope limit is
$(E_h-P_h)/Z_h\to1/2$. Thus for $c>-1/2$ the flag of $P_h>E_h+cZ_h$
eventually vanishes on every fixed progression. For jumps the even-index
reading and its following slope-four reading both converge to $1/2$. Their difference is eventually
below every threshold $\exp(hb)$ with $b\ge0$.
Each fixed row already attains the maximum saving, with no optimization loss.

For every integer $M\ge4$ and every nonnegative schedule $d$ on $[M,M^2]$,

$$
 \mathcal P_M(c)=S_M(d)=\frac{M^2-M+1}{2}.
$$

The upper bound $c<1/2$ in the earlier comparison is unnecessary in this
direction. See [RunPrimeBandSaving](Analysis/RunPrimeBandSaving.lean),
in particular `rowSaving_of_RH`, `saturation_of_RH` and `exact_saturation`.

## What the statistic loses

Discard 2 and move each prime $p\equiv3\bmod 4$ to $p+1$, leaving primes
$p\equiv1\bmod4$ in place. The resulting infinite set has support only in
residues 0 and 1 modulo 4. No two elements differ by two. The map is
injective on the odd primes.

At the new sites recompute the cutoff, logarithms and Gaussian weights.
Write $\widetilde P_h$ for this sum. At $h\ge j\ge4$,

$$
 |\widetilde P_h-P_h|\le (1+4hj)\,2h+4h .
$$

Indeed the logarithm changes by at most $1/p$. On the retained sites the
exponent changes by at most $2j/p$, and the exponential is 1-Lipschitz on
the negative half-line. Sum the errors using $\sum_{2\le n\le X_h}1/n\le2h$.
The endpoint and the discarded prime cost at most $2h$ each.
Division by $Z_h$ makes the polynomial error tend to zero. Thus RH gives the same limiting
readings, vanishing flags and saturated scores for this twin-free set.

This shows that even the collection of fixed-slope limits cannot force
twins for general sets of integers. It leaves open implications using
further arithmetic properties of the actual primes. See
[RunRelocatedSaturation](Analysis/RunRelocatedSaturation.lean).

## Shifting by two integers

The Gaussian jumps compare observations at successive centers.
Twins involve a shift of the integer argument. To measure that shift put

$$
 A(n)=\mathbf{1}_{\mathbb P}(n)\log n\,K_h(n),\qquad
 L(n)=\mathbf{1}_{n\equiv2\pmod3}\,A(n),\qquad
 T_h=\sum_{2\le n\le X_h}\min\{A(n),L(n-2)\}.
$$

Take all site weights to be zero below 2. The sum includes the upper
endpoint. Every twin with lower prime $p>3$ has $p\equiv2\bmod 3$.
The pair $(3,5)$ is excluded. The mask also excludes all squares.

For an exact test, take $A(n)=[2\Lambda(n)-\log n]_+K_h(n)$ for $n\ge2$.
This gives the same function, since $2\Lambda(q^k)\le\log(q^k)$
for prime $q$ and $k\ge2$. With $D_h=\sum_{2\le n\le X_h}[A(n)-L(n-2)]_+$,
the identity $x-[x-y]_+=\min(x,y)$ gives

$$
 P_h-D_h=T_h.
$$

Fix integers $j\ge4$ and $v\ge0$, and a constant $C>0$. Use the progression

$$
 s_v=\mathrm{stride}(v)=2^{v+1}\left(1+\frac{\sqrt2}{v+2}\right),
 \qquad h_r=s_v(r+1/2),\quad r=0,1,\ldots
$$

Then, without RH,

$$
 \text{infinitely many twin primes}\quad\Longleftrightarrow\quad
 P_{h_r}-D_{h_r}>C\quad\text{for arbitrarily large }r.
$$

With finitely many twins the overlap tends to zero, by bounding it
by a finite sum of logarithms divided by $\sqrt{\pi h/j}$. In the other
direction choose $r=\lceil\log(p+2)/s_v\rceil$ for each
large twin. Both logarithms lie within $B=2+2s_v$ below
$h_r$. A single pair then contributes at least

$$
 F_{j,v}(h_r)=
 \frac{(h_r-B)\exp(-jB^2/h_r)}{\sqrt{\pi h_r/j}}
 \sim\sqrt{j h_r/\pi}.
$$

The bound holds for $h_r\ge B$. It tends to infinity, so the same
equivalence holds with $P_{h_r}-D_{h_r}\ge F_{j,v}(h_r)$ in place
of the fixed threshold. Lean proves the explicit inequality and divergence.
The displayed asymptotic also follows by dividing by $\sqrt{j h_r/\pi}$.
No lower density of pairs is needed. See
[RunTwinHeat](Analysis/RunTwinHeat.lean), `clipped_balance`,
`frequent_pulse`, `twins_iff_pulse` and `twins_iff_clipped`.

## A sufficient inequality using von Mangoldt weights

Drop the clipping and set

$$
 U(n)=\mathbf{1}_{n\text{ nonsquare}}\Lambda(n)K_h(n),\qquad
 W(n)=\mathbf{1}_{n\equiv2\pmod3}\Lambda(n)K_h(n),\qquad
 V_h=\sum_{2\le n\le X_h}[U(n)-W(n-2)]_+ .
$$

The signed correction is
$\Delta_n=[U(n)-W(n-2)]_+-[A(n)-L(n-2)]_+$. Exactly,

$$
 V_h+T_h=P_h+\sum_{2\le n\le X_h}\Delta_n .
$$

Writing $O(n)=U(n)-A(n)$ for the nonnegative weight of higher odd
powers gives $-O(n-2)\le\Delta_n\le O(n)$. Thus **one** copy of the
total odd-power bound controls either sign, including the endpoints.
For $a\ge4$, `variation_exponential` bounds the absolute normalized
correction by $(\sum_n\mathrm{oddCost}(n))e^{-h/10-9a/400}$.

Under RH, for fixed $j\ge4$, $(E_h-V_h-T_h)/Z_h\to1/2$.
For $4\le j\le85$ and $a\ge4$ the ordinate bound $\gamma^2>34$
allows the cancellation exponent $j/10$. Put
$C_j=\mathrm{cancellationCost}(j/10)+\sum_n\mathrm{oddCost}(n)$.
Then

$$
 \left|\frac{E_h-V_h}{Z_h}-\frac{T_h}{Z_h}-\frac12\right|
 \le C_j e^{-h/10}.
$$

In particular it suffices for one such $j$ that, at arbitrarily large $h$,

$$
 \frac{E_h-V_h}{Z_h}\ \ge\ \frac12+(C_j+1)e^{-h/10}.
$$

Indeed this forces $T_h\ge e^{2h/5+a/16}$ there. See
[RunTwinHeatRate](Analysis/RunTwinHeatRate.lean), `variation_rate`,
`overlap_exponential` and `twins_of_exponential_gap`.

**Open step.** Saturation supplies the single-prime baseline. The
inequality above needs a gain in the variation at distance two.
It is a sufficient condition stronger in scale than the exact clipped
test. Neither gain has been deduced for the primes here. The result is
a reduction of the twin-prime problem with an explicit error bound.
