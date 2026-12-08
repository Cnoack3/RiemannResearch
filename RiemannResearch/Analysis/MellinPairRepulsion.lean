/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ComplexKernelPairCorrelation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring

/-!
# The Gram wedge bound with a Mellin envelope

The [DPP Atlas](https://chatgpt.com/space/page_fd7d258027408191ad7289cbddd922bd)
uses the squared Gram wedge to bound pair intensity in small windows. The
identity retains the subtracted inner-product square and the bound retains
both endpoint powers of the envelope.
-/

noncomputable section

namespace RiemannResearch.Analysis.ComplexKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem inner_self_ofReal_norm_sq (a : E) :
    inner ℂ a a = ((‖a‖ ^ 2 : ℝ) : ℂ) :=
  (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) a).trans (Complex.ofReal_pow _ _).symm

/-- Subtracting the first feature row preserves the entire two-row Gram determinant. -/
theorem gramPair_sub_feature (a b : E) :
    ‖a‖ ^ 2 * ‖b‖ ^ 2 - ‖inner ℂ a b‖ ^ 2 =
      ‖a‖ ^ 2 * ‖b - a‖ ^ 2 - ‖inner ℂ a (b - a)‖ ^ 2 := by
  have hnorm := norm_sub_sq (𝕜 := ℂ) b a
  rw [inner_re_symm (𝕜 := ℂ) b a] at hnorm
  change ‖b - a‖ ^ 2 = ‖b‖ ^ 2 - 2 * (inner ℂ a b).re + ‖a‖ ^ 2 at hnorm
  have hinner : ‖inner ℂ a (b - a)‖ ^ 2 =
      ‖inner ℂ a b‖ ^ 2 - 2 * ‖a‖ ^ 2 * (inner ℂ a b).re + ‖a‖ ^ 4 := by
    rw [inner_sub_right, inner_self_ofReal_norm_sq]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    ring
  rw [hnorm, hinner]
  ring

/-- A Lipschitz feature bound can be applied after factoring out both endpoint envelopes. -/
theorem envelope_gramPairDensity_le {X : Type*} (Z : X → ℂ) (F : X → E) (x y : X) :
    pairDensity (envelopeKernel Z (fun a b => inner ℂ (F a) (F b))) x y ≤
      (‖Z x‖ ^ 2 * ‖Z y‖ ^ 2) * (‖F x‖ ^ 2 * ‖F y - F x‖ ^ 2) := by
  rw [envelope_pairDensity]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  unfold pairDensity
  simp only [inner_self_ofReal_norm_sq, Complex.ofReal_re]
  rw [gramPair_sub_feature]
  exact sub_le_self _ (sq_nonneg _)

end RiemannResearch.Analysis.ComplexKernel
