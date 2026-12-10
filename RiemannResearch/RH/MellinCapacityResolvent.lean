import RiemannResearch.RH.MellinOccupationResolvent
import RiemannResearch.RH.MellinFrequencyMeasure
import RiemannResearch.RH.MellinModeOrthonormality
import RiemannResearch.RH.ParetoMellinIsometry
import RiemannResearch.RH.ParetoBoundedMellin
import RiemannResearch.RH.ResidueOrthonormalCoordinates
import RiemannResearch.RH.ThresholdHilbertMean
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The actual Mellin target and its regularized residue capacity

Source: the exact Pareto cross-Plancherel identity in `ParetoMellinIsometry`,
the existing residue coefficients in `ResidueOrthonormalCoordinates`, and
the actual ambient resolvent in `MellinOccupationResolvent`.

The distinguished vector is the angular-frequency Mellin transform of
`hilbertOne`, represented by `1 / (1/2 + I*t)` in L²(dt/(2π)). Its coefficients
against the actual `MellinOccupations.vector` are proved equal to `modeAlpha`;
no identification of the angular modes with Fourier modes is assumed.

The exact resolvent deficit is `limitEnergy` plus the complete regularization
series. No epsilon-limit estimate or capacity saturation is established;
the final RH implication retains saturation as an explicit hypothesis.
Strict positivity of the occupations is not needed for these
identities; zero occupations retain their full coefficient cost.
-/

noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology

namespace RiemannResearch.RH.Pareto.MellinOccupations
open MellinFrequency CoefficientStabilization

private theorem one_sequence_bound (k : ℕ) : |hilbertSequence hilbertOne k| ≤ 1 := by
  rw [hilbertOne_sequence]
  by_cases hk : k = 0 <;> simp [zeroAnchor, hk]

/-- Cross-Plancherel in the actual angular measure, for bounded Pareto vectors. -/
private theorem frequency_cross_of_bounded (f g : ThresholdHilbert)
    {Cf Cg : ℝ} (hf : ∀ k, |hilbertSequence f k| ≤ Cf)
    (hg : ∀ k, |hilbertSequence g k| ≤ Cg) :
    (∫ t, star (paretoMellin f (criticalPoint t)) *
      paretoMellin g (criticalPoint t) ∂frequencyMeasure) = (inner ℝ f g : ℂ) := by
  have hFourier : (∫ ξ, star (paretoMellin f (criticalPoint (2 * Real.pi * ξ))) *
      paretoMellin g (criticalPoint (2 * Real.pi * ξ))) = (inner ℝ f g : ℂ) := by
    rw [← paretoMellinLogFourier_inner f g, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [paretoMellinLogFourier_ae_eq_of_bounded f hf,
      paretoMellinLogFourier_ae_eq_of_bounded g hg] with ξ hξf hξg
    rw [hξf, hξg]
    simp [RCLike.inner_apply, mul_comm]
  rw [frequencyMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (2 * Real.pi))]
  have hs := Measure.integral_comp_mul_left
    (fun t => star (paretoMellin f (criticalPoint t)) *
      paretoMellin g (criticalPoint t)) (2 * Real.pi)
  have hpi : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  rw [abs_of_pos (inv_pos.mpr hpi)] at hs
  simpa only [one_div] using hs.symm.trans hFourier

/-- The pointwise Mellin transform of the distinguished constant target. -/
def capacityTargetFeature (t : ℝ) : ℂ := 1 / criticalPoint t

theorem capacityTargetFeature_eq_mellin (t : ℝ) :
    capacityTargetFeature t = paretoMellin hilbertOne (criticalPoint t) := by
  symm
  exact paretoMellin_one_of_pos _ (by norm_num)

theorem capacityTargetFeature_continuous : Continuous capacityTargetFeature := by
  apply continuous_const.div ?_ criticalPoint_ne_zero
  unfold criticalPoint
  fun_prop

theorem capacityTargetFeature_self_integral :
    (∫ t, star (capacityTargetFeature t) * capacityTargetFeature t
      ∂frequencyMeasure) = (1 : ℂ) := by
  have h := frequency_cross_of_bounded hilbertOne hilbertOne
    one_sequence_bound one_sequence_bound
  simpa only [← capacityTargetFeature_eq_mellin, real_inner_self_eq_norm_sq,
    hilbertOne_norm_sq, Complex.ofReal_one] using h

private theorem capacityTargetFeature_self_integrable :
    Integrable (fun t => star (capacityTargetFeature t) * capacityTargetFeature t)
      frequencyMeasure := by
  by_contra hn
  have h := capacityTargetFeature_self_integral
  rw [integral_undef hn] at h
  norm_num at h

theorem capacityTargetFeature_memLp : MemLp capacityTargetFeature 2 frequencyMeasure := by
  apply (memLp_two_iff_integrable_sq_norm
    capacityTargetFeature_continuous.measurable.aestronglyMeasurable).mpr
  convert capacityTargetFeature_self_integrable.re using 1
  funext t
  simp [Complex.sq_norm, Complex.normSq_apply]

/-- The actual ambient L² vector, including the angular-frequency normalization. -/
def capacityTarget : Space := capacityTargetFeature_memLp.toLp capacityTargetFeature

theorem capacityTarget_ae :
    (capacityTarget : ℝ → ℂ) =ᵐ[frequencyMeasure] capacityTargetFeature :=
  capacityTargetFeature_memLp.coeFn_toLp

theorem capacityTarget_norm_sq : ‖capacityTarget‖ ^ 2 = 1 := by
  have h : inner ℂ capacityTarget capacityTarget = (1 : ℂ) := by
    rw [L2.inner_def]
    calc
      _ = ∫ t, star (capacityTargetFeature t) * capacityTargetFeature t
          ∂frequencyMeasure := by
        apply integral_congr_ae
        filter_upwards [capacityTarget_ae] with t ht
        rw [ht]
        change capacityTargetFeature t * star (capacityTargetFeature t) =
          star (capacityTargetFeature t) * capacityTargetFeature t
        exact mul_comm _ _
      _ = 1 := capacityTargetFeature_self_integral
  rw [inner_self_eq_norm_sq_to_K] at h
  change (‖capacityTarget‖ : ℂ) ^ 2 = (1 : ℂ) at h
  have hcast : ((‖capacityTarget‖ ^ 2 : ℝ) : ℂ) = (1 : ℂ) := by
    simpa only [Complex.ofReal_pow] using h
  simpa only [Complex.ofReal_re, Complex.one_re] using congrArg Complex.re hcast

/-- Exact arithmetic coefficients against the actual angular-frequency modes. -/
theorem capacityTarget_coefficient (j : ℕ) :
    inner ℂ (vector j) capacityTarget = (modeAlpha j : ℂ) := by
  rw [L2.inner_def]
  calc
    _ = ∫ t, star (modeFeature j t) * capacityTargetFeature t ∂frequencyMeasure := by
      apply integral_congr_ae
      filter_upwards [vector_ae j, capacityTarget_ae] with t hj ht
      rw [hj, ht]
      simp [RCLike.inner_apply, mul_comm]
    _ = (modeAlpha j : ℂ) := by
      obtain ⟨C, hC⟩ := residueMode_sequence_bounded j
      have h := frequency_cross_of_bounded (residueMode j) hilbertOne hC one_sequence_bound
      simpa only [modeFeature, capacityTargetFeature_eq_mellin, modeAlpha] using h

theorem capacityTarget_series_summable (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (ε : ℝ) (hε : 0 < ε) :
    Summable (fun j => (θ j / (θ j + ε)) * (modeAlpha j) ^ 2) := by
  simpa only [capacityTarget_coefficient, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    capacityFilter_series_summable θ hθ0 ε hε capacityTarget

theorem capacityTarget_filter (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (ε : ℝ) (hε : 0 < ε) :
    (inner ℂ capacityTarget (capacityFilter θ hθ0 ε hε capacityTarget)).re =
      ∑' j, (θ j / (θ j + ε)) * (modeAlpha j) ^ 2 := by
  simpa only [capacityTarget_coefficient, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    capacityFilter_quadratic θ hθ0 ε hε capacityTarget

/-- The resolvent capacity is the complete regularized arithmetic coefficient sum. -/
theorem capacityTarget_resolvent (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (hθ1 : ∀ j, θ j ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    (inner ℂ capacityTarget (((operator θ hθ0 hθ1).comp
      (regularizedInverse θ hθ0 ε hε)) capacityTarget)).re =
      ∑' j, (θ j / (θ j + ε)) * (modeAlpha j) ^ 2 := by
  rw [operator_comp_regularizedInverse]
  exact capacityTarget_filter θ hθ0 ε hε

/-- The whole regularization series is summable, with its exact residual value. -/
theorem capacityTarget_regularization_hasSum (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (ε : ℝ) (hε : 0 < ε) :
    HasSum (fun j => (ε / (θ j + ε)) * (modeAlpha j) ^ 2)
      ((1 - limitEnergy) -
        (inner ℂ capacityTarget (capacityFilter θ hθ0 ε hε capacityTarget)).re) := by
  have hs := modeAlpha_sq_hasSum.sub (capacityTarget_series_summable θ hθ0 ε hε).hasSum
  rw [capacityTarget_filter]
  have hterm (j : ℕ) : (modeAlpha j) ^ 2 -
      (θ j / (θ j + ε)) * (modeAlpha j) ^ 2 =
        (ε / (θ j + ε)) * (modeAlpha j) ^ 2 := by
    have hd : θ j + ε ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos (hθ0 j) hε)
    field_simp [hd]
    ring
  simpa only [hterm] using hs

/-- Exact defect: the arithmetic limiting residual and every regularization cost survive. -/
theorem capacityTarget_defect (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (ε : ℝ) (hε : 0 < ε) :
    1 - (inner ℂ capacityTarget (capacityFilter θ hθ0 ε hε capacityTarget)).re =
      limitEnergy + ∑' j, (ε / (θ j + ε)) * (modeAlpha j) ^ 2 := by
  have h := (capacityTarget_regularization_hasSum θ hθ0 ε hε).tsum_eq
  linarith

theorem capacityTarget_resolvent_defect (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (hθ1 : ∀ j, θ j ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    1 - (inner ℂ capacityTarget (((operator θ hθ0 hθ1).comp
      (regularizedInverse θ hθ0 ε hε)) capacityTarget)).re =
      limitEnergy + ∑' j, (ε / (θ j + ε)) * (modeAlpha j) ^ 2 := by
  rw [operator_comp_regularizedInverse]
  exact capacityTarget_defect θ hθ0 ε hε

/-- Conditional arithmetic endpoint: saturation of the actual resolvent
capacity forces the existing residue Parseval criterion. The saturation
estimate is an explicit hypothesis, not a consequence of regularization. -/
theorem riemannHypothesis_of_capacityTarget_resolvent_tendsto
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hcapacity : Tendsto (fun n =>
      (inner ℂ capacityTarget (((operator θ hθ0 hθ1).comp
        (regularizedInverse θ hθ0 (ε n) (hε n))) capacityTarget)).re)
      atTop (𝓝 1)) : RiemannHypothesis := by
  have hupper (n : ℕ) :
      (inner ℂ capacityTarget (((operator θ hθ0 hθ1).comp
        (regularizedInverse θ hθ0 (ε n) (hε n))) capacityTarget)).re ≤
        1 - limitEnergy := by
    have hd := capacityTarget_resolvent_defect θ hθ0 hθ1 (ε n) (hε n)
    have hnonneg : 0 ≤ ∑' j, (ε n / (θ j + ε n)) * (modeAlpha j) ^ 2 :=
      tsum_nonneg (fun j => mul_nonneg
        (div_nonneg (hε n).le (add_nonneg (hθ0 j) (hε n).le)) (sq_nonneg _))
    linarith
  have hle : (1 : ℝ) ≤ 1 - limitEnergy := le_of_tendsto' hcapacity hupper
  have hnonneg : 0 ≤ limitEnergy := sq_nonneg _
  have hz : limitEnergy = 0 := by linarith
  apply riemannHypothesis_of_mode_parseval
  rw [modeAlpha_sq_tsum, hz, sub_zero]

end RiemannResearch.RH.Pareto.MellinOccupations
