# Gaussian pencil and complementary determinant

## Finite algebra

`PrimeAiryZS05.pencil_complement` in `Analysis/GaussianPencilComplement.lean`
factors det(G + Xᵀ V X) as det G times det(I + V) times
det(I − T (I − X C Xᵀ)) for finite real matrices, assuming only G C = I
and (I + V) T = V. The argument uses Sylvester's determinant identity.

## Open applications

The contraction bound for the last factor in the Gram case, passage to
the infinite labelled matrix, and the independent Gaussian excess estimate
remain separate formalization and research obligations.
