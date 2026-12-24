# Finite enclosures from inverse samples

[Lean module](Analysis/ClippedKernelSamples.lean) in
`RiemannResearch.Analysis.ClippedKernelSamples`. For two vectors of weights
and certified masses, `width_balance` identifies the exact slack as
$\sum_{i<n}(\eta-(u_i-v_i))l_i$. The signed term $YG$ is retained.
With $l_i\ge0$ and $u_i-v_i\le\eta$ for every $i<n$, `width_le`
bounds the width by $\eta\sum_{i<n}l_i+YG$. No RH is needed.

For the centered samples of ZS-02 paper-819, `centered_slacks` expands
the exact lower and upper slacks under $S=L-P-X-U$. If $L\le L^+$,
$Y\ge1/2$, $K\ge0$, $0\le U\le Y(2L-q)$ and $X^2\le(2L-q)K$,
`centered_enclosure` gives $L^+-P-C-Y(2L^+-q)\le S\le L^+-P+C$
with $C=\sqrt{(2L^+-q)K}$. Both results are finite real algebra.

The application to the clipped kernel still requires the two zeta moment
identities, certified inverse samples and a cofinal bound on the signed
deficit. These analytic obligations remain open.
