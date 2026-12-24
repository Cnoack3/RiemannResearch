# Finite enclosures from inverse samples

[Lean module](Analysis/ClippedKernelSamples.lean) in
`RiemannResearch.Analysis.ClippedKernelSamples`. For two vectors of weights
and certified masses, `width_balance` identifies the exact slack as
$\sum_{i<n}(\eta-(u_i-v_i))l_i$. The signed term $YG$ is retained.
With $l_i\ge0$ and $u_i-v_i\le\eta$ for every $i<n$, `width_le`
bounds the width by $\eta\sum_{i<n}l_i+YG$. No RH is needed.

The application to the clipped kernel still requires the two zeta moment
identities, certified inverse samples and a cofinal bound on the signed
deficit. These analytic obligations remain open.
