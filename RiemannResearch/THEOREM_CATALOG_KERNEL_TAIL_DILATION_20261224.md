# Positive dilation of the unresolved kernel tail

[Lean module](Analysis/KernelTailDilation.lean) in
`RiemannResearch.Analysis.KernelTailDilation`. For real R, R₀, b and
positive η and μ with R − R₀ > bη, `realize` gives the positive scale
r = ((R − R₀)/η − b)/μ and the exact identity R₀ + η(b + rμ) = R.

This is the scalar step in matching a tail of squared mass η after b to a
prescribed first moment. No RH is used. The profile construction, inverse
moment identities and cofinal multiplicity estimate remain open in Lean.

## Tail mass floor (ZS-02 paper-966)

For arbitrary real s, b, η, δ and T, `tail_floor_gap` splits the shifted
tail cost above (s+b)δ into (s+b)(η−δ) and T−bη. With 0 ≤ s+b, δ ≤ η and
bη < T, `tail_floor_lt` gives (s+b)δ < sη+T. This scalar step uses no RH.
Open inputs include the tail moment hypotheses for the kernel and the
independent cofinal estimate retaining every occurrence.
