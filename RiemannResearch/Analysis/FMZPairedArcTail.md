# Pairing the wider filter's omitted modes

Keep the signed filter and normalization of [FMZDyadicArcCost.md](FMZDyadicArcCost.md).
Write $t=19\pi/100$, $a=(\sin t/t)^4$, $j=2n+5$,
$G_n=g(j)/j^2$ and $R_n=(1-9/j^2)\sin^4(tj)$.
The competing mass is $D=\sum G_n R_n/(8t^4)$.
The old certificate used $R_n\le1$ individually for $n\ge49$.

## A uniform pair saving

Let $y=x+2t$, $c=\cos(y-x)=\sin(3\pi/25)$ and $z=\cos(x+y)$.
The exact identity
$$
 \sin^4 x+\sin^4 y=1-c^2/2-cz+(c^2-1/2)z^2
$$
and $|c|\le19/50$ give an upper bound of $26/25$ by completing the square.
Thus consecutive modes save at least $24/25$ before weighting.
Since $g(j)\ge1$ and both savings are nonnegative, the pairs starting at
$j=103+4k$ save at least
$$
 \frac{24}{25(105+4k)^2}
 \ge \frac6{25}\left(\frac1{105+4k}-\frac1{109+4k}\right).
$$
The induction in **tail_credit** applies to arbitrary lengths. Taking 20000
pairs and ignoring later savings earns at least $0.00224$ after division
by the rational lower bound for $8t^4$ in the original upper certificate.
This subtraction takes place inside the old upper estimate.

## Consequences and scope

**paired_caps** proves $D<0.044$ and $a-D>0.73874$ unconditionally for the
arithmetic series. **paired_every_block** uses the same analytic inputs as
**wider_every_block**. With $M$ the normalized signed minor integral,
the fixed-shift upper factor $24/7$ and the major limit give
$$
 \liminf M \ge -a-\frac{17}7 D > -0.89321.
$$
These inputs remain paper estimates. RH transfers the signed sum to
the masked ordinate readings by [FMZSignedArcTransfer.lean](FMZSignedArcTransfer.lean).
This improvement uses the oscillation of the negative coefficients themselves.
It does not prove cancellation between actual prime rows at different gaps.

The requested sufficient target is still $\limsup M\ge-0.7365$.
By **wider_twin_price**, the signed identity, nonnegative costs and major
limit would then imply infinitely many blocks with normalized twin count
above $0.00284$, since $0.73874-0.7365>0.78635\cdot0.00284$.
A hypothetical zero competing cost still leaves this positive threshold.
An independent lower bound for the signed prime statistic remains necessary.
