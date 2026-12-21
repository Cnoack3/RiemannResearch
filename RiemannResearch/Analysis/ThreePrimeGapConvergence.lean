/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.CriticalThreePrimeLimits
import RiemannResearch.Analysis.UnfoldedBlockCompactness
import RiemannResearch.Analysis.CriticalPrimeGapEnergy
import RiemannResearch.Analysis.ActualThreePrimeAdjacentGaps
import RiemannResearch.Analysis.ThreePrimeGapParseval
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! # One integrated test determines the actual neighboring-gap law

Source: the Compact Orbit question on Gaussian smoothing. Tightness of the
actual two-gap laws lets us test every cluster law by a single real number.
The frequency measure may even be discrete with dense support. The two
omitted starts are accounted for in `unfolded_pair_limit`.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualInfinitePrimeTorus
open ActualZeroOrdinate ZeroOrdinate

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem markedAdjacentGapMean_norm_le_one (T h u v : ℝ) :
    ‖markedAdjacentGapMean T h u v‖ ≤ 1 := by
  unfold markedAdjacentGapMean
  rw [norm_div, Complex.norm_natCast]
  by_cases hN : Ncount 0 T = 0
  · simp [hN]
  apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hN : (0 : ℝ) < Ncount 0 T)).mpr
  refine (_root_.norm_sum_le _ _).trans ?_
  simp only [norm_mul, phase_norm, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]
  exact_mod_cast Nat.sub_le (Ncount 0 T) 2

private theorem gapPairVector_eta (t : Plane) : gapPairVector (t 0) (t 1) = t := by
  ext i
  fin_cases i <;> simp [gapPairVector]

private theorem weighted_charFun_identifies {ρ : Measure Plane} [ρ.IsOpenPosMeasure]
    {w : Plane → ℝ} (hw : Integrable w ρ) (hpos : ∀ᵐ t ∂ρ, 0 < w t)
    (ν μ : ProbabilityMeasure Plane)
    (hz : (∫ t, w t * ‖charFun (ν : Measure Plane) t - charFun (μ : Measure Plane) t‖ ^ 2 ∂ρ) = 0) :
    ν = μ := by
  let d := fun t => charFun (ν : Measure Plane) t - charFun (μ : Measure Plane) t
  have hd : Continuous d := continuous_charFun.sub continuous_charFun
  have hi : Integrable (fun t => w t * ‖d t‖ ^ 2) ρ := by
    apply (hw.norm.mul_const 4).mono'
      (hw.aestronglyMeasurable.mul (hd.norm.pow 2).aestronglyMeasurable)
    filter_upwards with t
    change ‖w t * ‖d t‖ ^ 2‖ ≤ ‖w t‖ * 4
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have h : ‖d t‖ ≤ 1 + 1 := (norm_sub_le _ _).trans
      (add_le_add (norm_charFun_le_one _) (norm_charFun_le_one _))
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by norm_num)
  have hnn : 0 ≤ᵐ[ρ] (fun t => w t * ‖d t‖ ^ 2) :=
    hpos.mono fun t ht => mul_nonneg ht.le (sq_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hi).mp hz
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_charFun
  apply Measure.eq_of_ae_eq (μ := ρ) _ continuous_charFun continuous_charFun
  filter_upwards [hae, hpos] with t ht hp
  have he : ‖d t‖ ^ 2 = 0 := (mul_eq_zero.mp ht).resolve_left hp.ne'
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))

/-- The integrated error against any target converges to the exact energy
of the limiting law, along every weakly convergent sequence of heights. -/
theorem gap_pair_weighted_limit {ρ : Measure Plane} {w : Plane → ℝ} (hw : Integrable w ρ)
    (F : ℝ → Plane → ℂ) (hm : ∀ T, Measurable (F T))
    {B : ℝ → ℝ} (hB : Tendsto B atTop (𝓝 0))
    (he : ∀ᶠ T in atTop, ∀ t : Plane,
      ‖F T t - unfoldedAdjacentGapTransform T (t 0) (t 1)‖ ≤ B T)
    {S : ℕ → ℝ} (hs : Tendsto S atTop atTop)
    {ν : ProbabilityMeasure Plane} (hν : Tendsto (fun n => unfoldedBlockLaw (S n) 2) atTop (𝓝 ν))
    (μ : ProbabilityMeasure Plane) :
    Tendsto (fun n => ∫ t, w t * ‖F (S n) t - charFun (μ : Measure Plane) t‖ ^ 2 ∂ρ)
      atTop (𝓝 (∫ t, w t *
        ‖charFun (ν : Measure Plane) t - charFun (μ : Measure Plane) t‖ ^ 2 ∂ρ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖w t‖ * 9)
  · exact Eventually.of_forall fun n =>
      hw.aestronglyMeasurable.mul (((hm (S n)).sub measurable_charFun).norm.pow_const
        (2 : ℕ)).aestronglyMeasurable
  · filter_upwards [hs.eventually he, hs.eventually (hB.eventually (gt_mem_nhds zero_lt_one))]
      with n hn hb
    filter_upwards with t
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    let u := unfoldedAdjacentGapTransform (S n) (t 0) (t 1)
    have hu : ‖u‖ ≤ 1 := markedAdjacentGapMean_norm_le_one _ _ _ _
    have hft : ‖F (S n) t‖ ≤ 2 := by
      have h' := norm_add_le (F (S n) t - u) u
      rw [sub_add_cancel] at h'
      exact h'.trans ((add_le_add (hn t) hu).trans (by linarith))
    exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add hft (norm_charFun_le_one _))) 2).trans (by norm_num)
  · exact hw.norm.mul_const _
  · filter_upwards with t
    have hd : Tendsto (fun n => F (S n) t - unfoldedAdjacentGapTransform (S n) (t 0) (t 1))
        atTop (𝓝 0) :=
      squeeze_zero_norm' ((hs.eventually he).mono fun _ h => h t) (hB.comp hs)
    have h := hd.add (unfolded_pair_limit hs hν (t 0) (t 1))
    simp only [sub_add_cancel, gapPairVector_eta, zero_add] at h
    exact ((h.sub_const _).norm.pow 2).const_mul _

/-- A necessary and sufficient single-test criterion. It also applies to
the unfolded transform itself by taking the error budget identically zero. -/
theorem gap_pair_weak_iff_weighted {ρ : Measure Plane} [ρ.IsOpenPosMeasure]
    {w : Plane → ℝ} (hw : Integrable w ρ) (hpos : ∀ᵐ t ∂ρ, 0 < w t)
    (F : ℝ → Plane → ℂ) (hm : ∀ T, Measurable (F T))
    {B : ℝ → ℝ} (hB : Tendsto B atTop (𝓝 0))
    (he : ∀ᶠ T in atTop, ∀ t : Plane,
      ‖F T t - unfoldedAdjacentGapTransform T (t 0) (t 1)‖ ≤ B T)
    (μ : ProbabilityMeasure Plane) :
    Tendsto (fun T => unfoldedBlockLaw T 2) atTop (𝓝 μ) ↔
      Tendsto (fun T => ∫ t, w t * ‖F T t - charFun (μ : Measure Plane) t‖ ^ 2 ∂ρ)
        atTop (𝓝 0) := by
  constructor
  · intro h
    apply Filter.tendsto_iff_seq_tendsto.mpr
    intro S hs
    simpa [Function.comp_def] using gap_pair_weighted_limit hw F hm hB he hs (h.comp hs) μ
  · intro h
    apply Filter.tendsto_of_subseq_tendsto
    intro S hs
    obtain ⟨ν, φ, hφ, hν⟩ := unfoldedBlockLaw_subseq 2 S hs
    have ht := hs.comp hφ.tendsto_atTop
    have hz := tendsto_nhds_unique (gap_pair_weighted_limit hw F hm hB he ht hν μ) (h.comp ht)
    have e := weighted_charFun_identifies hw hpos ν μ hz
    exact ⟨φ, e ▸ hν⟩

/-- For the original rounded orders, one Gaussian integral suffices even
when the consecutive primes vary with height. No order-injectivity condition. -/
theorem threePrime_gap_weak_iff_gaussian (p q r : ℝ → Nat.Primes)
    (hp : ∀ᶠ T in atTop, NextPrime (p T) (q T))
    (hq : ∀ᶠ T in atTop, NextPrime (q T) (r T)) (μ : ProbabilityMeasure Plane) :
    Tendsto (fun T => unfoldedBlockLaw T 2) atTop (𝓝 μ) ↔
      Tendsto (fun T => ∫ t : Plane, Real.exp (-‖t‖ ^ 2) *
        ‖roundedThreePrimeSample T (p T) (q T) (r T) (t 0) (t 1) -
          charFun (μ : Measure Plane) t‖ ^ 2) atTop (𝓝 0) := by
  have hw : Integrable (fun t : Plane => Real.exp (-‖t‖ ^ 2)) := by
    have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := (1 : ℂ)) (by simp) 0 (0 : Plane)).norm
    simpa [Complex.norm_exp, ← Complex.ofReal_pow] using h
  have hB := tendsto_height_div_zero_count.const_mul (Real.log 2)
  rw [mul_zero] at hB
  refine gap_pair_weak_iff_weighted hw (ae_of_all _ fun _ => Real.exp_pos _)
    (fun T t => roundedThreePrimeSample T (p T) (q T) (r T) (t 0) (t 1)) ?_ hB ?_ μ
  · intro T
    have h := measurable_gap_reconstruction_error T (p T) (q T) (r T)
      (ξ := fun t : Plane => t 0) (η := fun t : Plane => t 1) (by fun_prop) (by fun_prop)
    have hu : Measurable (fun t : Plane => unfoldedAdjacentGapTransform T (t 0) (t 1)) := by
      unfold unfoldedAdjacentGapTransform markedAdjacentGapMean phase
      fun_prop
    have hadd := h.add hu
    convert! hadd using 1
    funext t
    simp only [Pi.add_apply, sub_add_cancel]
  · filter_upwards [hp, hq, eventually_ge_atTop (0 : ℝ)] with T h₁ h₂ hT t
    exact roundedThreePrimeSample_error_consecutive hT h₁ h₂ _ _

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.gap_pair_weak_iff_weighted'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gap_pair_weak_iff_weighted

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.threePrime_gap_weak_iff_gaussian'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms threePrime_gap_weak_iff_gaussian

end RiemannResearch.Analysis.ActualInfinitePrimeTorus
