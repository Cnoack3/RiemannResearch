/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ThreePrimeGapConvergence
import RiemannResearch.Analysis.CriticalPrimeGapEnergy
import RiemannResearch.Analysis.ActualThreePrimeAdjacentGaps
import RiemannResearch.Analysis.ThreePrimeGapParseval
import RiemannResearch.Analysis.MarkedIntegralCauchy
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Weak convergence from a single physical smoothing error

Source: the Compact Orbit question on identifying the two-gap law.
The probe is specified by its frequency profile. The choice of frequency
coordinates can include the conventional map taking t to -2π times t.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualInfinitePrimeTorus
open ActualZeroOrdinate ZeroOrdinate

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem measurable_rounded_pair (T : ℝ) (p q r : Nat.Primes) :
    Measurable fun t : Plane => roundedThreePrimeSample T p q r (t 0) (t 1) := by
  let g : ℤ × ℤ → ℂ := fun z => resonantThreePrimeSample T p q r z.1 z.2
  have hg : Measurable g := measurable_of_countable g
  apply hg.comp (f := fun t : Plane =>
    (roundedOrder (logPrimeStep p q) (t 0 * (Real.log T / (2 * Real.pi))),
     roundedOrder (logPrimeStep q r) (t 1 * (Real.log T / (2 * Real.pi)))))
  unfold roundedOrder
  fun_prop

set_option maxHeartbeats 800000 in
private theorem probe_weighted_test (p q r : ℝ → Nat.Primes)
    (hp : ∀ᶠ T in atTop, NextPrime (p T) (q T))
    (hq : ∀ᶠ T in atTop, NextPrime (q T) (r T)) (μ : ProbabilityMeasure Plane)
    (L : Plane ≃ₜ Plane) (G : Lp (α := Plane) ℂ 2) (hG : ∀ᵐ t, G t ≠ 0) :
    Tendsto (fun T => unfoldedBlockLaw T 2) atTop (𝓝 μ) ↔
      Tendsto (fun T => ∫ t : Plane, ‖G t‖ ^ 2 *
        ‖roundedThreePrimeSample T (p T) (q T) (r T) (L t 0) (L t 1) -
          charFun (μ : Measure Plane) (L t)‖ ^ 2) atTop (𝓝 0) := by
  let ρ := (volume : Measure Plane).map L
  let w := fun t => ‖G (L.symm t)‖ ^ 2
  have hL : MeasurableEmbedding L := L.isClosedEmbedding.measurableEmbedding
  letI : ρ.IsOpenPosMeasure := L.continuous.isOpenPosMeasure_map L.surjective
  have hw : Integrable w ρ := by
    apply hL.integrable_map_iff.mpr
    simpa only [w, Function.comp_def, Homeomorph.symm_apply_apply] using
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable G)).mp (Lp.memLp G)
  have hpos : ∀ᵐ t ∂ρ, 0 < w t := by
    apply hL.ae_map_iff.mpr
    filter_upwards [hG] with t ht
    simpa only [w, Homeomorph.symm_apply_apply] using pow_pos (norm_pos_iff.mpr ht) 2
  have hB := tendsto_height_div_zero_count.const_mul (Real.log 2)
  rw [mul_zero] at hB
  have h := gap_pair_weak_iff_weighted hw hpos
    (fun T t => roundedThreePrimeSample T (p T) (q T) (r T) (t 0) (t 1))
    (fun _ => measurable_rounded_pair _ _ _ _) hB (by
      filter_upwards [hp, hq, eventually_ge_atTop (0 : ℝ)] with T h₁ h₂ hT t
      exact roundedThreePrimeSample_error_consecutive hT h₁ h₂ _ _) μ
  simpa only [ρ, hL.integral_map, w, Homeomorph.symm_apply_apply] using h

set_option maxHeartbeats 800000 in
/-- Choose one profile G in L², nonzero almost everywhere. The inverse
Fourier error for this one probe tends to zero in norm exactly when the
two-gap laws converge weakly. The target law is arbitrary. -/
theorem threePrime_gap_weak_iff_probe (p q r : ℝ → Nat.Primes)
    (hp : ∀ᶠ T in atTop, NextPrime (p T) (q T))
    (hq : ∀ᶠ T in atTop, NextPrime (q T) (r T)) (μ : ProbabilityMeasure Plane)
    (L : Plane ≃ₜ Plane) (G : Lp (α := Plane) ℂ 2) (hG : ∀ᵐ t, G t ≠ 0) :
    let D := fun (T : ℝ) (t : Plane) =>
      roundedThreePrimeSample T (p T) (q T) (r T) (L t 0) (L t 1) -
        charFun (μ : Measure Plane) (L t)
    ∃ e : ℝ → Lp (α := Plane) ℂ 2,
      (∀ T, ∀ᵐ t : Plane, Lp.fourierTransformₗᵢ Plane ℂ (e T) t = G t * D T t) ∧
      (∀ T, ‖e T‖ ^ 2 = ∫ t : Plane, ‖G t‖ ^ 2 * ‖D T t‖ ^ 2) ∧
      (Tendsto (fun T => unfoldedBlockLaw T 2) atTop (𝓝 μ) ↔ Tendsto e atTop (𝓝 0)) := by
  intro D
  let F := Lp.fourierTransformₗᵢ Plane ℂ
  let g := fun T (t : Plane) => G t * D T t
  have hg (T : ℝ) : MemLp (g T) 2 volume := by
    have hm : Measurable (D T) :=
      ((measurable_rounded_pair T (p T) (q T) (r T)).sub measurable_charFun).comp L.measurable
    apply MemLp.of_le_mul (c := 2) (Lp.memLp G)
      ((Lp.aestronglyMeasurable G).mul hm.aestronglyMeasurable)
    filter_upwards with t
    change ‖G t * D T t‖ ≤ 2 * ‖G t‖
    rw [norm_mul, mul_comm (2 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    unfold D roundedThreePrimeSample
    rw [resonantThreePrimeSample_eq]
    exact (norm_sub_le _ _).trans ((add_le_add (markedAdjacentGapMean_norm_le_one _ _ _ _)
      (norm_charFun_le_one _)).trans (by norm_num))
  let e := fun T => F.symm ((hg T).toLp (g T))
  have he (T : ℝ) : ‖e T‖ ^ 2 = ∫ t : Plane, ‖G t‖ ^ 2 * ‖D T t‖ ^ 2 := by
    unfold e
    rw [F.symm.norm_map, ← MarkedIntegralCauchy.integral_norm_sq_eq_toLp_norm_sq (hg T)]
    simp only [g, norm_mul, mul_pow]
  refine ⟨e, ?_, he, ?_⟩
  · intro T
    change ∀ᵐ t : Plane, F (F.symm ((hg T).toLp (g T))) t = g T t
    rw [F.apply_symm_apply]
    exact (hg T).coeFn_toLp
  rw [probe_weighted_test p q r hp hq μ L G hG]
  change Tendsto (fun T => ∫ t : Plane, ‖G t‖ ^ 2 * ‖D T t‖ ^ 2) atTop (𝓝 0) ↔ _
  simp_rw [← he]
  constructor
  · intro hz
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hz
  · intro hz
    simpa using hz.norm.pow 2

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.threePrime_gap_weak_iff_probe'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms threePrime_gap_weak_iff_probe

end RiemannResearch.Analysis.ActualInfinitePrimeTorus
