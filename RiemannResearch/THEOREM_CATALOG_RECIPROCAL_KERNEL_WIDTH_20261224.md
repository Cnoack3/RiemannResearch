# Reciprocal trial widths

[Lean module](Analysis/ReciprocalKernelWidth.lean) in
`RiemannResearch.Analysis.ReciprocalKernelWidth`.
The theorem `chord_square` gives the exact gap $t(1-t)(a-b)^2$.
For $0\le t\le1$ and $z\ge0$ with $z^2=(1-t)a^2+tb^2$,
`endpoint` bounds $u|z^2-p|+v|z^2-q|-ez$ by its maximum at $a,b$
for nonnegative $u,v,e$. Both scalar results are independent of RH.

For $g(x)=(1-ε)x-cx/(c+tx)$ defined by `loss`, the exact signed
remainder `loss_chord` at $v=(1-w)a+wb$ is
$$
(1-w)g(a)+wg(b)-g(v)
=\frac{c^2tw(1-w)(a-b)^2}{(c+ta)(c+tb)(c+tv)}.
$$
The companion `loss_difference` gives
$g(a)-g(v)=(v-a)(ε+(c^2-D)/D)$ with $D=(c+ta)(c+tv)$.
Both identities require only that the displayed denominator factors
are nonzero. For a negative shift the second uses no upper endpoint.

The full recursion, zeta kernel transfer and an independent estimate along
unbounded heights remain open.
