import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Topology.Order.OrderClosed

/-!
# Generalized Hermitian residuals with the physical Gram energy

The exact imaginary identity is followed by the inverse-free estimate (R4)
from the spectral-projection research agenda. This formulation does not
assume invertibility of the Gram map. The detecting vector must have positive
Gram energy before division is used.
-/

noncomputable section

open Filter
open scoped Topology

namespace RiemannResearch.Analysis.SpectralResidual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Exact imaginary identity for a generalized residual, at the level of
three vectors. It applies even when the Gram form is degenerate. -/
theorem inner_gram_residual_im_eq (c h g : E) (z : ℂ)
    (hh : (inner ℂ c h).im = 0) (hg : (inner ℂ c g).im = 0) :
    (inner ℂ c (h - z • g)).im = -z.im * (inner ℂ c g).re := by
  rw [inner_sub_right, inner_smul_right]
  simp [Complex.mul_im, hh, hg]

/-- Inverse-free Gram residual bound, retaining the physical energy. -/
theorem abs_im_mul_gramEnergy_le (c h g : E) (z : ℂ)
    (hh : (inner ℂ c h).im = 0) (hg : (inner ℂ c g).im = 0)
    (henergy : 0 ≤ (inner ℂ c g).re) :
    |z.im| * (inner ℂ c g).re ≤ ‖c‖ * ‖h - z • g‖ := by
  calc
    |z.im| * (inner ℂ c g).re = |(inner ℂ c (h - z • g)).im| := by
      rw [inner_gram_residual_im_eq c h g z hh hg]
      simp [abs_mul, abs_of_nonneg henergy]
    _ ≤ ‖inner ℂ c (h - z • g)‖ := Complex.abs_im_le_norm _
    _ ≤ ‖c‖ * ‖h - z • g‖ := norm_inner_le_norm c _

/-- The normalized inverse-free bound. A positive denominator is explicit. -/
theorem abs_im_le_gram_residual_ratio (H G : E →ₗ[ℂ] E)
    (hH : H.IsSymmetric) (hG : G.IsSymmetric) (c : E) (z : ℂ)
    (henergy : 0 < (inner ℂ c (G c)).re) :
    |z.im| ≤ ‖c‖ * ‖H c - z • G c‖ / (inner ℂ c (G c)).re := by
  apply (le_div_iff₀ henergy).mpr
  apply abs_im_mul_gramEnergy_le c (H c) (G c) z _ _ henergy.le
  · simpa using hH.im_inner_self_apply c
  · simpa using hG.im_inner_self_apply c

/-- The full Gram cost, rather than an unnormalized coefficient residual,
is what must tend to zero. No uniform lower bound on the energy is imposed. -/
theorem im_eq_zero_of_gram_residual_ratio_tendsto
    {F : ℕ → Type*} [∀ n, NormedAddCommGroup (F n)]
    [∀ n, InnerProductSpace ℂ (F n)]
    (H G : ∀ n, F n →ₗ[ℂ] F n)
    (hH : ∀ n, (H n).IsSymmetric) (hG : ∀ n, (G n).IsSymmetric)
    (c : ∀ n, F n) (z : ℂ)
    (henergy : ∀ n, 0 < (inner ℂ (c n) (G n (c n))).re)
    (hlim : Tendsto (fun n =>
      ‖c n‖ * ‖H n (c n) - z • G n (c n)‖ /
        (inner ℂ (c n) (G n (c n))).re) atTop (𝓝 0)) : z.im = 0 := by
  have habs : |z.im| ≤ 0 := by
    apply ge_of_tendsto' hlim
    intro n
    exact abs_im_le_gram_residual_ratio (H n) (G n) (hH n) (hG n)
      (c n) z (henergy n)
  exact abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))

end RiemannResearch.Analysis.SpectralResidual
