import RiemannResearch.Analysis.FejerGridInterpolation
import RiemannResearch.Analysis.FejerFrequencyGrid
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.OrdinateCollisionCertificate
import RiemannResearch.Analysis.MontgomeryCauchyGram
import RiemannResearch.Analysis.MontgomeryFormFactor
import RiemannResearch.Analysis.MontgomeryIntervalIdentity
import RiemannResearch.Analysis.MontgomeryLocalMass
import RiemannResearch.Analysis.MontgomeryFejerArithmeticGrid
import RiemannResearch.Analysis.MontgomeryFejerDensity
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fejér error using the zero-frequency value

Source: user-provided grid problem and §8 of RH_MELLIN_FEJER_GRID.md.
The same weighted sum of gaps controls the mesh error and the interpolation
error. Its value is obtained from the count and the central frequency.
-/

noncomputable section
open Zeta23
namespace RiemannResearch.Analysis.MontgomeryFormFactor
open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open MontgomeryPoisson MontgomeryLocalMass FejerFrequencyGrid

/-- Equal heights cost zero, while a nonzero gap d costs d²/(4+d²). -/
def fejerGapMass (T : ℝ) : ℝ :=
  kernelEnergy (copyOrdinate T) (fun d => 1 - cauchyWeight d)

theorem fejerGapMass_eq (T : ℝ) :
    fejerGapMass T = (Ncount 0 T : ℝ) ^ 2 - (pairSum (copyOrdinate T) 0).re := by
  rw [pairSum_re_cos]
  simp only [fejerGapMass, kernelEnergy, zero_mul, Real.cos_zero, mul_one,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_copies,
    nsmul_eq_mul, pow_two]

private theorem weight_gap (d : ℝ) :
    cauchyWeight d * d ^ 2 = 4 * (1 - cauchyWeight d) := by
  unfold cauchyWeight
  field_simp
  ring

theorem fejerGapMass_nonneg (T : ℝ) : 0 ≤ fejerGapMass T := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  have hp (d : ℝ) : 0 ≤ 1 - cauchyWeight d := by
    linarith only [weight_gap d, mul_nonneg (cauchyWeight_nonneg d) (sq_nonneg d)]
  exact hp _

theorem fejerGapMass_le (T : ℝ) :
    fejerGapMass T ≤ (Ncount 0 T : ℝ) ^ 2 - (actualCollision T : ℝ) := by
  rw [fejerGapMass_eq, pairSum_re_cos]
  apply sub_le_sub_left
  simp only [zero_mul, Real.cos_zero, mul_one]
  exact collision_le_kernelEnergy (copyOrdinate T) cauchyWeight cauchyWeight_nonneg
    (by norm_num [cauchyWeight])

/-- A refinement of the absolute mesh bound, valid at every positive radius. -/
theorem grid_surplus_le_gapMass {T R : ℝ} (hT : 1 < T) (hR : 0 < R)
    {M : ℕ} (hM : 0 < M) :
    let Δ := fejerArithmeticGridEnergy T R M -
      (T * Real.log T / (2 * Real.pi)) * fejerFormFactor T R
    0 ≤ Δ ∧ Δ ≤ (fejerArithmeticGridStep T R M) ^ 2 / 3 * fejerGapMass T := by
  refine ⟨(fejerArithmeticGridEnergy_surplus hT hR hM).1, ?_⟩
  have hm : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  let h := fejerArithmeticGridStep T R M
  have hpair (d : ℝ) : cauchyWeight d *
      (gridKernel M (h * d / 2) - sincSquared R (Real.log T * d)) ≤
      h ^ 2 / 3 * (1 - cauchyWeight d) := by
    have hk := (gridKernel_sub_sinc_sq_bounds M hM (h * d / 2)).2
    rw [show (M : ℝ) * (h * d / 2) = R * (Real.log T * d) / 2 by
      dsimp [h, fejerArithmeticGridStep]; field_simp [hm] <;> ring] at hk
    refine (mul_le_mul_of_nonneg_left hk (cauchyWeight_nonneg d)).trans_eq ?_
    linear_combination (h ^ 2 / 12) * weight_gap d
  rw [fejerArithmeticGridEnergy_surplus_eq hT hR, fejerGapMass]
  simp only [kernelEnergy, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair _

private theorem weighted_grid_chord {M : ℕ} (hM : 0 < M)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (x y d : ℝ) :
    let g := fun v : ℝ => cauchyWeight d * gridKernel M (v / (M : ℝ) * d / 2)
    a * g x + b * g y ≤ g (a * x + b * y) + a * b * (x - y) ^ 2 / 3 * (1 - cauchyWeight d) := by
  let u := x / (M : ℝ) * d / 2
  let v := y / (M : ℝ) * d / 2
  have hm : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hw := cauchyWeight_nonneg d
  have hc := mul_le_mul_of_nonneg_left (gridKernel_chord hM ha hb hab u v) hw
  have he : cauchyWeight d * (a * b * (u - v) ^ 2 * (M : ℝ) ^ 2 / 3) =
      a * b * (x - y) ^ 2 / 3 * (1 - cauchyWeight d) := by
    calc
      _ = (a * b * (x - y) ^ 2 / 12) * (cauchyWeight d * d ^ 2) := by
        dsimp [u, v]
        field_simp [hm]
        <;> ring
      _ = _ := by rw [weight_gap]; ring
  have hz : 0 ≤ cauchyWeight d * (a * b * (u - v) ^ 2 / 3) := by positivity
  dsimp only
  rw [show (a * x + b * y) / (M : ℝ) * d / 2 = a * u + b * v by dsimp [u, v]; ring]
  change a * (cauchyWeight d * gridKernel M u) + b * (cauchyWeight d * gridKernel M v) ≤ _
  linarith only [hc, he, hz]

/-- The full discrete energy has a one-sided interpolation error of order
the square of the physical bandwidth spacing, uniformly in the mesh. -/
theorem physical_grid_chord {T : ℝ} (hT : 1 < T) {M : ℕ} (hM : 0 < M)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (x y : ℝ) :
    let Y := fun v : ℝ => fejerArithmeticGridEnergy T (v / Real.log T) M
    a * Y x + b * Y y ≤ Y (a * x + b * y) + a * b * (x - y) ^ 2 / 3 * fejerGapMass T := by
  have hl := (Real.log_pos hT).ne'
  simp only [fejerArithmeticGridEnergy_eq_kernelEnergy, fejerArithmeticGridStep,
    div_mul_cancel₀ _ hl, fejerGapMass, kernelEnergy, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    weighted_grid_chord hM ha hb hab x y _

end RiemannResearch.Analysis.MontgomeryFormFactor
