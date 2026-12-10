import RiemannResearch.Analysis.ParetoCoreNativeBudget
import RiemannResearch.RH.MellinOccupationCompression
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Actual occupation compressions in affine GUE-scale windows

The physical window is `(c + 2πa/log T, c + 2πb/log T]`. Its exact angular
frequency mass is `(b-a)/log T`, independently of the center. At heights
tending to infinity, both the harmonic occupation operator and the native
unit-prefix budget operator have nuclear compression norm tending to zero.
The native prefix still contains every coefficient needed for exact prime
recovery. These are empty-limit obstructions for the actual operators, not
positive assertions of a sine or Airy particle limit.

Source: the affine-window geometry of `MellinExponentialHeightEmptyLimit`
and the positive-occupation local trace identities. The final independent
lemma records only a necessary lower rank-growth exponent for unit diagonal
intensity; no sharpness or sufficiency claim is made.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace RiemannResearch.RH.Pareto.MellinOccupations
open MellinFrequency PositiveOccupations
open RiemannResearch.Analysis
open RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open RiemannResearch.Analysis.PrimePhasePassage.ParetoCore

def affineWindow (c T a b : ℝ) : Set ℝ :=
  Set.Ioc (c + 2 * Real.pi * a / Real.log T)
    (c + 2 * Real.pi * b / Real.log T)

private theorem affineWindow_order (c : ℝ) {T a b : ℝ} (hT : 1 < T) (hab : a ≤ b) :
    c + 2 * Real.pi * a / Real.log T ≤ c + 2 * Real.pi * b / Real.log T := by
  simpa only [add_comm] using add_le_add_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hab (show (0 : ℝ) ≤ 2 * Real.pi by positivity))
      (Real.log_pos hT).le) c

theorem affineWindow_finite (c T a b : ℝ) : frequencyMeasure (affineWindow c T a b) < ⊤ := by
  rw [frequencyMeasure, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (by simp [affineWindow, Real.volume_Ioc])

theorem affineWindow_isFinite (c T a b : ℝ) :
    IsFiniteMeasure (frequencyMeasure.restrict (affineWindow c T a b)) :=
  ⟨by simpa only [Measure.restrict_apply_univ] using affineWindow_finite c T a b⟩

/-- Exact angular frequency mass, including the factor `1/(2π)`. -/
theorem affineWindow_measure (c T : ℝ) {a b : ℝ} (hT : 1 < T) (hab : a ≤ b) :
    frequencyMeasure.real (affineWindow c T a b) = (b - a) / Real.log T := by
  change (frequencyMeasure (affineWindow c T a b)).toReal = _
  rw [frequencyMeasure, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (2 * Real.pi))]
  rw [affineWindow, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (affineWindow_order c hT hab))]
  field_simp [(Real.log_pos hT).ne',
    (ne_of_gt (by positivity) : (2 * Real.pi : ℝ) ≠ 0)] <;> ring

theorem affineWindow_measure_tendsto_zero (height center : ℕ → ℝ)
    (hheight : Tendsto height atTop atTop) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun k => frequencyMeasure.real (affineWindow (center k) (height k) a b))
      atTop (𝓝 0) := by
  have h : Tendsto (fun k => (b - a) / Real.log (height k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hheight)
  apply h.congr'
  filter_upwards [hheight.eventually_gt_atTop 1] with k hk
  exact (affineWindow_measure (center k) (height k) hk hab).symm

theorem harmonicCompression_affine_traceNorm_tendsto_zero (height center : ℕ → ℝ)
    (hheight : Tendsto height atTop atTop) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun k => HilbertNuclear.traceNorm
      (harmonicCompression (affineWindow (center k) (height k) a b))) atTop (𝓝 0) :=
  harmonicCompression_traceNorm_tendsto_zero
    (fun k => affineWindow (center k) (height k) a b)
    (fun k => affineWindow_isFinite (center k) (height k) a b)
    (affineWindow_measure_tendsto_zero height center hheight hab)

/-- A unit head covering the entire actual prime array still empties at
GUE scale on every fixed interval and at arbitrary moving centers. -/
theorem nativePrefixBudgetCompression_affine_traceNorm_tendsto_zero
    (height center : ℕ → ℝ) (hheight : Tendsto height atTop atTop)
    {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun k => HilbertNuclear.traceNorm
      (prefixBudgetCompression (nativePrefixRank (rows (height k)) (mesh (height k)))
        (affineWindow (center k) (height k) a b))) atTop (𝓝 0) := by
  have hbudget := nativePrefixBudget_mass_budget_tendsto_zero height hheight
    (fun k => affineWindow (center k) (height k) a b) (sub_nonneg.mpr hab) (by
      filter_upwards [hheight.eventually_gt_atTop 1] with k hk
      exact le_of_eq (affineWindow_measure (center k) (height k) hk hab))
  exact prefixBudgetCompression_traceNorm_tendsto_zero
    (fun k => nativePrefixRank (rows (height k)) (mesh (height k)))
    (fun k => affineWindow (center k) (height k) a b)
    (fun k => affineWindow_isFinite (center k) (height k) a b) hbudget

/-- Necessary only: unit unfolded diagonal intensity forces logarithmic
rank growth at least one quarter under the proved upper constant four. -/
theorem quarter_le_log_rank_of_unit_diagonal (N : ℝ → ℕ) (center : ℝ → ℝ) (α : ℝ)
    (hrank : Tendsto (fun T => Real.log ((N T : ℝ) + 1) / Real.log T) atTop (𝓝 α))
    (hdiagonal : Tendsto (fun T => prefixBudgetDiagonal (N T) (center T) / Real.log T)
      atTop (𝓝 1)) : (1 / 4 : ℝ) ≤ α := by
  have hc : Tendsto (fun T : ℝ => (258 : ℝ) / Real.log T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hu : Tendsto (fun T => (4 * Real.log ((N T : ℝ) + 1) + 258) / Real.log T)
      atTop (𝓝 (4 * α)) := by
    simpa only [add_div, mul_div_assoc, add_zero] using (hrank.const_mul 4).add hc
  have hle : (1 : ℝ) ≤ 4 * α := le_of_tendsto_of_tendsto hdiagonal hu (by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 0] with T hT
    exact div_le_div_of_nonneg_right (prefixBudgetDiagonal_le (N T) (center T)) hT)
  linarith

end RiemannResearch.RH.Pareto.MellinOccupations
