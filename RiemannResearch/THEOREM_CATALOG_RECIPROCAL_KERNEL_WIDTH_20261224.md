# Reciprocal trial widths

[Lean module](Analysis/ReciprocalKernelWidth.lean) in
`RiemannResearch.Analysis.ReciprocalKernelWidth`.
The theorem `chord_square` gives the exact gap $t(1-t)(a-b)^2$.
For $0\le t\le1$ and $z\ge0$ with $z^2=(1-t)a^2+tb^2$,
`endpoint` bounds $u|z^2-p|+v|z^2-q|-ez$ by its maximum at $a,b$
for nonnegative $u,v,e$. Both scalar results are independent of RH.

The full recursion, zeta kernel transfer and an independent estimate along
unbounded heights remain open.
