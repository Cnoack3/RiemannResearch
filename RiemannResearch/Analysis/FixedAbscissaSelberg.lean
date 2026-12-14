import RiemannResearch.Analysis.ActualZeroSelbergDensity
import RiemannResearch.Analysis.ActualZeroTailReflection
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixed-abscissa linear counts from a positive Selberg slope

Source: Ford--Zaharescu, Lemma 2,
https://ford126.web.illinois.edu/wwwpapers/fz.pdf, for the density formulation.
The elementary deduction below uses log T ≤ T^d / d at the fixed positive
d = a * (σ - 1/2). At σ = 3/4 the coefficient is exactly 4*C/a.
This is the sole fixed-strip count needed by the averaged horizontal argument.
The density premise remains explicit; no limiting slope is used.
-/
noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- A finite-height estimate retaining the density constant and distance
of the fixed abscissa from the critical line. -/
theorem SelbergDensityBound.fixed_abscissa_linear
    {T C a σ : ℝ} (hD : SelbergDensityBound T C a)
    (hT : 0 < T) (hC : 0 ≤ C) (ha : 0 < a)
    (hσ : 1 / 2 < σ) (hσ' : σ ≤ 1) :
    rightInclusiveCount T σ ≤ (C / (a * (σ - 1 / 2))) * T := by
  have hδ : 0 < a * (σ - 1 / 2) := mul_pos ha (sub_pos.mpr hσ)
  have hl := Real.log_le_rpow_div hT.le hδ
  calc
    _ ≤ C * T ^ (1 - a * (σ - 1 / 2)) * Real.log T :=
      hD σ ⟨hσ.le, hσ'⟩
    _ ≤ C * T ^ (1 - a * (σ - 1 / 2)) *
        (T ^ (a * (σ - 1 / 2)) / (a * (σ - 1 / 2))) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = C * (T ^ (1 - a * (σ - 1 / 2)) * T ^ (a * (σ - 1 / 2))) /
        (a * (σ - 1 / 2)) := by ring
    _ = (C / (a * (σ - 1 / 2))) * T := by
      rw [← Real.rpow_add hT, sub_add_cancel, Real.rpow_one]
      ring

/-- A single eventual linear constant for each fixed abscissa strictly
right of the critical line. No uniformity as σ tends to 1/2 is asserted. -/
theorem UniformSelbergDensity.fixed_abscissa_linear
    {a σ : ℝ} (hD : UniformSelbergDensity a) (ha : 0 < a)
    (hσ : 1 / 2 < σ) (hσ' : σ ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop,
      rightInclusiveCount T σ ≤ B * T := by
  obtain ⟨C,H,hC,hH,h⟩ := hD
  have hδ : 0 < a * (σ - 1 / 2) := mul_pos ha (sub_pos.mpr hσ)
  refine ⟨C / (a * (σ - 1 / 2)) + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop H] with T hT
  have hp : 0 < T := zero_lt_one.trans (hH.trans_le hT)
  exact (SelbergDensityBound.fixed_abscissa_linear (h T hT) hp hC ha hσ hσ').trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hp.le)


#print axioms SelbergDensityBound.fixed_abscissa_linear
#print axioms UniformSelbergDensity.fixed_abscissa_linear
end RiemannResearch.Analysis.ActualZeroOrdinate
