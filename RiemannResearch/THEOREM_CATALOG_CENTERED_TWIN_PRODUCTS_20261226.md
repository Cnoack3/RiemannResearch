# Polarization and centered errors for two-site products

[CenteredTwinProducts](Analysis/CenteredTwinProducts.lean) gives the
finite coefficient identity `polarization_and_centers`, retaining the
three signed terms from undoing the centers. The pointwise estimate
`centered_product_error` assumes both original factors lie in `[0,1]`,
both centers have absolute value at most `B`, and both readings differ
from their target factors by at most `e`. The centered product error is
bounded by `2e(1+B)+e²`.

These lemmas give finite support for paper-221. The Haar orthogonality
specialization, weighted block estimate and threshold remain open.
An independent strict lower bound on unbounded arithmetic blocks remains open.
