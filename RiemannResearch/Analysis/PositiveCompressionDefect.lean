import RiemannResearch.Analysis.SpectralProjectionCompressionAlgebra
import Mathlib.Tactic.NoncommRing

/-!
# Compression defect with intrinsic occupation noise

Source: the exact compression/leakage algebra, extended from a projection
to an arbitrary self-adjoint ambient operator. For a self-adjoint idempotent
window `M`, the compressed defect splits into the compression of `A - A²`
and the squared leakage. No idempotence of `A` is assumed.

This is a ring identity. Positivity, trace identities, and a DPP variance
interpretation require their separate operator and probability hypotheses.
-/

namespace RiemannResearch.Analysis.SpectralProjectionCompressionAlgebra

variable {R : Type*} [Ring R] [StarRing R]

/-- Intrinsic occupation defect and spatial leakage both contribute to the
compressed defect; the ambient operator need not be a projection. -/
theorem compression_defect_with_intrinsic (M A : R)
    (hM : M * M = M) (hMstar : star M = M) (hAstar : star A = A) :
    compression M A - compression M A * compression M A =
      M * (A - A * A) * M + star (leakage M A) * leakage M A := by
  have hComplement : (1 - M) * (1 - M) = 1 - M := by
    calc
      (1 - M) * (1 - M) = 1 - M - M + M * M := by noncomm_ring
      _ = 1 - M := by rw [hM]; noncomm_ring
  have hCompression : (M * A * M) * (M * A * M) = M * A * M * A * M := by
    calc
      (M * A * M) * (M * A * M) = M * A * (M * M) * A * M := by
        noncomm_ring
      _ = M * A * M * A * M := by rw [hM]
  have hLeakage : star (leakage M A) * leakage M A = M * A * (1 - M) * A * M := by
    calc
      star (leakage M A) * leakage M A =
          (M * (A * (1 - M))) * ((1 - M) * A * M) := by
        simp only [leakage, star_mul, star_sub, star_one, hMstar, hAstar]
      _ = M * A * ((1 - M) * (1 - M)) * A * M := by noncomm_ring
      _ = M * A * (1 - M) * A * M := by rw [hComplement]
  change M * A * M - (M * A * M) * (M * A * M) =
    M * (A - A * A) * M + star (leakage M A) * leakage M A
  rw [hCompression, hLeakage]
  noncomm_ring

/-- A commuting window removes leakage but does not remove the intrinsic
defect of a nonprojection occupation operator. -/
theorem compression_defect_of_commute_with_intrinsic (M A : R)
    (hM : M * M = M) (hMstar : star M = M) (hAstar : star A = A)
    (hComm : Commute M A) :
    compression M A - compression M A * compression M A = M * (A - A * A) * M := by
  have hLeakage : leakage M A = 0 := by
    change (1 - M) * A * M = 0
    calc
      (1 - M) * A * M = (1 - M) * (A * M) := mul_assoc _ _ _
      _ = (1 - M) * (M * A) := by rw [← hComm.eq]
      _ = ((1 - M) * M) * A := (mul_assoc _ _ _).symm
      _ = 0 := by rw [sub_mul, one_mul, hM, sub_self, zero_mul]
  rw [compression_defect_with_intrinsic M A hM hMstar hAstar,
    hLeakage, star_zero, mul_zero, add_zero]

end RiemannResearch.Analysis.SpectralProjectionCompressionAlgebra
