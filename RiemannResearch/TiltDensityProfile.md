# A sharper displacement bound up to twice the logarithmic tilt

**Paper deduction, 12 December 2026.** Use $X=|\beta-1/2|$ on the positive-height occurrences through $T$, or any of the reflected readings $0\le X\le|\beta-1/2|$ in [the passage note](REFLECTED_PASSAGE_TILT.md). Write $L=\log T$ and
$$
 M_T(v)=\frac{\sum X e^{vX}}{\sum e^{vX}},\qquad v\ge0 .
$$
All bounds below are uniform over the readings, with no rate condition on the number of rows. The [checked Ingham profile](Analysis/ReflectedPassageProfile.lean) is the starting point. The improvements using the other density estimates are paper arguments.

## Result

Put $b_0=20/13$ and $b_1=3712/1989$. If $\limsup v/L\le B<2$, then

$$
 \limsup M_T(v)\le
 \begin{cases}
 0 & 0\le B\le4/3,\\
 3/2-2/B & 4/3<B\le b_0,\\
 (40-11B-\sqrt{(40-11B)^2-160B})/(20B)& b_0<B<b_1,\\
 9/32 & b_1\le B<2 .
 \end{cases}
$$

The bound $9/32$ still holds at the endpoint, and even throughout
$$
 0\le v\le 2L+\frac{1}{14}(L/\log L)^{1/3}
$$
for all sufficiently large heights. The conclusion here is a limsup bound. An arbitrary positive $o(L)$ perturbation of $2L$ is outside this last assertion.

| Slope $B$ | Ingham alone | Combined upper bound |
| --- | --- | --- |
| $3/2$ | $1/6$ | $1/6$ |
| $8/5$ | $1/4$ | $(7-2\sqrt6)/10$ |
| $12/7$ | $1/3$ | $7/30$ |
| $9/5$ | $7/18$ | $(101-\sqrt{3001})/180$ |
| $2$ | $1/2$ | $9/32$ |

## Why the estimates fit together

Let $x=\sigma-1/2$. A bound $N(\sigma,T)\le T^{A(\sigma)(1-\sigma)+o(1)}$ gives the proportion estimate $\Pr(X\ge x)\le T^{-q(x)+o(1)}$ for each fixed $x>0$, with $q=1-A(\sigma)(1-\sigma)$. This uses reflection and the Riemann–von Mangoldt count. A compact interval on which $q(x)>Bx$ contributes $o(1)$ to the normalized tilted numerator. Indeed each point has a neighborhood with a lower endpoint $s$ and upper endpoint $t$ such that $q(s)>Bt$ by continuity of the applicable bound. A finite subcover suffices, with a small slope margin to absorb the limsup. This argument uses only finitely many fixed-abscissa estimates. Dividing by the tilted denominator can only decrease this contribution since the weights are at least one.

The two exponents needed through $x=9/32$ are

$$
 q_I(x)=\frac{4x}{3-2x},\qquad
 q_G(x)=\frac{40x-4}{11+10x}.
$$

They come from Ingham and Guth–Maynard, respectively. They agree at $1/5$. Use the first below $1/5$ and the second above. Their ratios to $x$ are increasing throughout their respective intervals. For the second, the derivative has the sign of $11+20x-100x^2$. Solving for $q(x)/x=B$ gives the first three branches above. The limiting values at $1/5$ and $9/32$ are $b_0$ and $b_1$. At any stated boundary exclude the exterior starting a fixed $\varepsilon$ farther out and then send $\varepsilon$ to zero. At a junction one may continue the preceding or succeeding formula a small distance whenever it has strict slack.

For every fixed $25/32<\sigma<1$ one has a strict improvement over the density exponent 2. On $(25/32,4/5]$ the improved Bourgain estimate gives $A(\sigma)\le9/[8(2\sigma-1)]<2$. From $4/5$ onward Heath-Brown gives $A(\sigma)\le9/(7\sigma-1)<2$. Thus $q(x)>2x$ on every compact interval inside $(9/32,1/2)$. This part uses the quantitative bounds, since equality at exponent 2 would lose the strict margin at the endpoint.

## The end next to the line of absolute convergence

For $B<2$ the last short interval is harmless even with a fixed cutoff sufficiently close to 1. At $B=2$, use Bellotti's two near-unity estimates. Choose a small fixed $\eta>0$ with $\eta<0.02$ and $57.8875\sqrt\eta\le 1/100$. Put $y=1-\sigma$. Uniformly for $0<y\le\eta$,
$$
 N(1-y,T)\ll L^{10393/900}\exp(57.8875\,y^{3/2} L).
$$
There are no zeros for
$$
 y<y_0=\frac{1}{55 L^{2/3}(\log L)^{1/3}}
$$
once $T$ is large. The low finite prefix is absorbed since it has positive distance to the line $\Re s=1$. Reflection permits use of the same bound on the left.

Partition $[y_0,\eta]$ into geometric bins $[y, \min(2y,\eta)]$. Each contributes to the uniform expectation of $e^{vX}$ on the extreme tail at most a fixed power of $L$ times
$$
 \exp\!\left(-2yL+\frac1{28}(L/\log L)^{1/3}
                  +\frac{2yL}{100}\right).
$$
Indeed, the largest weight occurs at the smaller endpoint and the count uses the larger endpoint. For readings below the absolute displacement this remains an upper bound on the contribution from the corresponding actual zeros. Since $1.98/55>1/28$, the total over $O(\log L)$ bins tends to zero. Compact intervals for $x\in[9/32+\varepsilon,1/2-\eta]$ were handled above. Finally split the mean at $9/32+\varepsilon$ to prove the stated bound.

## Scope and references

This bounds a tilted mean. It leaves the supremum $D$ unconstrained beyond the classical strip, because recovering $D$ via the entropy bound uses tilt divided by log N tending to infinity. In particular doubling the logarithmic slope cannot be iterated with the same proof.

* Chourasiya and Simonič, [Theorem 1](https://arxiv.org/abs/2507.15184), and Guth and Maynard, [Theorem 1.2](https://arxiv.org/pdf/2405.20552#page=2).
* The Analytic Number Theory Exponent Database [blueprint, Chapter 11, Theorems 11.18 and 11.22](https://teorth.github.io/expdb/blueprint.pdf#page=90), formulas as consulted on 12 December 2026. The second formula is used only for $\sigma>25/32>38/49$.
* Bellotti, [Explicit zero density estimate near unity, Theorem 1.2](https://arxiv.org/pdf/2311.05136#page=3) and [Explicit bounds for the Riemann zeta function and a new zero-free region](https://doi.org/10.1016/j.jmaa.2024.128249). The proof weakens the zero-free constant to 55.
