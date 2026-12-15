import RiemannResearch.Analysis.PalmFejerInterpolation
import RiemannResearch.Analysis.DyadicDilationLaw
import RiemannResearch.Analysis.PalmDilation
import RiemannResearch.Analysis.FejerFrequencyGrid
import RiemannResearch.Analysis.ParetoGapJoint
import RiemannResearch.Analysis.ParetoGapWasserstein
import RiemannResearch.Analysis.DyadicParetoGap
import RiemannResearch.Analysis.InfiniteDyadicPrimePath
import RiemannResearch.Analysis.UniformLabelLimits
import RiemannResearch.Analysis.ActualOrdinatePathLaw
import RiemannResearch.Analysis.DyadicGapCoordinates
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-prime positive tests on all actual signed gap blocks

Source: user-provided argument, *Inverse Mellin coordinates after Palm
conditioning*, §4. Mean convergence alone pays for interpolation. The
arithmetic upper comparisons on the positive averages remain open.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ParetoGap
open ActualOrdinatePath MontgomeryPositiveGap PalmFejer PalmDilation
open InfiniteDyadicPrimePath (count count_atTop)

def orders (p : Nat.Primes) (T q : ℝ) := q * Real.log T / Real.log (p:ℕ)

def physicalBlock {d : ℕ} (r : Fin d → ℤ) (T : ℝ) (j : ℕ) :=
  projection r (fun _ => 1) (edgeGap T j)

def positiveAverage (p : Nat.Primes) {d : ℕ} (r : Fin d → ℤ) (T q : ℝ) :=
  mean T fun j => interpolant ⌊orders p T q⌋₊ (orders p T q - ⌊orders p T q⌋₊)
    (Real.log (p:ℕ) * physicalBlock r T j)

theorem physical_rescale {d : ℕ} (r : Fin d → ℤ) (T : ℝ) (j : ℕ) :
    projection r (fun _ => 1) (realGap T j) = unfoldingScale T * physicalBlock r T j := by
  simp [physicalBlock, projection, realGap, Finset.mul_sum]

theorem err_bound (p : Nat.Primes) {d : ℕ} (r : Fin d → ℤ) {T q : ℝ}
    (ht : 1 < T) (hc : 0 < count T) (ho : 1 ≤ orders p T q) :
    |positiveAverage p r T q - profile (projectedLaw r (actualLaw T)) q| ≤
      Real.log (p:ℕ) / unfoldingScale T *
        mean T (fun j => projection r (fun _ => 1) (realGap T j)) := by
  have hm := (projection_cont r (fun _ => 1)).measurable
  have hp : 0 < Real.log (p:ℕ) := Real.log_pos (by exact_mod_cast p.property.one_lt)
  have hl := positive_scale ht
  let n := ⌊orders p T q⌋₊
  let t := orders p T q - n
  have hn : 0 < n := Nat.floor_pos.mpr ho
  have h₁ : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le (by linarith))
  have h₂ : t ≤ 1 := by unfold t n; linarith [Nat.lt_floor_add_one (orders p T q)]
  have hh : (n:ℝ) + t = orders p T q := by unfold t; ring
  have hm' : Measurable (fun y => sample y q) := by unfold sample; fun_prop
  have hcomp : Measurable (fun x => sample (projection r (fun _ => 1) x) q) := hm'.comp hm
  rw [positiveAverage,profile,projectedLaw,ProbabilityMeasure.toMeasure_map,
    integral_map hm.aemeasurable hm'.aestronglyMeasurable,actualLaw,
    UniformLabels.integral_law _ hc _ _ hcomp,← mean_mul]
  unfold mean
  rw [← sub_div,abs_div,abs_of_pos (Nat.cast_pos.mpr hc : 0 < (count T:ℝ)),← Finset.sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  let x := Real.log (p:ℕ) * physicalBlock r T j
  have hx : 0 ≤ x := mul_nonneg hp.le (projection_nn r (fun _ => zero_le_one)
    (fun _ => edgeGap_nonneg _ _ _))
  have he := (fejer_error hn h₁ h₂ x).trans (min_le_right _ _)
  rw [hh,abs_of_nonneg hx] at he
  have heq : orders p T q * x / 2 = Real.pi * (projection r (fun _ => 1) (realGap T j) * q) := by
    rw [physical_rescale]
    unfold orders x unfoldingScale
    field_simp [hp.ne',Real.pi_ne_zero]
  have heq' : Real.log (p:ℕ)/unfoldingScale T *
      projection r (fun _ => 1) (realGap T j) = x := by
    rw [physical_rescale,← mul_assoc,div_mul_cancel₀ _ hl.ne']
  rw [heq] at he
  rw [heq']
  exact he

theorem positiveAverage_error (p : Nat.Primes) {d : ℕ} (r : Fin d → ℤ) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun T => positiveAverage p r T q - profile (projectedLaw r (actualLaw T)) q)
      atTop (𝓝 0) := by
  have hp : 0 < Real.log (p:ℕ) := Real.log_pos (by exact_mod_cast p.property.one_lt)
  have ho : Tendsto (fun T => orders p T q) atTop atTop :=
    (Real.tendsto_log_atTop.const_mul_atTop hq).atTop_div_const hp
  have he := ((tendsto_const_nhds (x := Real.log (p:ℕ))).div_atTop scale_limit).mul
    (mean_projection r (fun _ => 1))
  rw [zero_mul] at he
  apply squeeze_zero_norm' _ he
  filter_upwards [eventually_gt_atTop (1:ℝ), count_atTop.eventually_gt_atTop 0,
    ho.eventually_ge_atTop 1] with T ht hc hn
  exact (Real.norm_eq_abs _).le.trans (err_bound p r ht hc hn)

theorem law_iff_positiveAverage (p : Nat.Primes) {Q : ProbabilityMeasure Path} (hq : UnitGaps Q) :
    Tendsto actualLaw atTop (𝓝 Q) ↔ ∀ (d : ℕ) (r : Fin d → ℤ) (q : ℚ), 0 < q →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
        positiveAverage p r T q ≤ profile (projectedLaw r Q) q + ε := by
  rw [← dilationUpper_iff_law hq]
  constructor
  · intro h d r q hq' ε he
    filter_upwards [h d r q hq' _ (half_pos he),
      (positiveAverage_error p r (q := q) (by exact_mod_cast hq')).eventually_lt_const
        (half_pos he)] with T hu hv
    linarith
  · intro h d r q hq' ε he
    filter_upwards [h d r q hq' _ (half_pos he),
      (positiveAverage_error p r (q := q) (by exact_mod_cast hq')).eventually_const_lt
        (neg_lt_zero.mpr (half_pos he))] with T hu hv
    linarith

end RiemannResearch.Analysis.ParetoGap
