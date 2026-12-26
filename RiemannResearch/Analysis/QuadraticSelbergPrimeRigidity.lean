/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.OrdinateMellinRigidity
import RiemannResearch.RH.WeightedDensityFourierUniqueness
import Lean.Util.CollectAxioms

/-!
# Rigidity of a compact real signal sampled at logarithms of primes

Push the measure forward by the signal. The Fourier transform of the coordinate
density has exponential type by compactness. Vanishing at all logarithms of primes
forces this entire transform to vanish identically, hence the coordinate density
vanishes almost everywhere. No independence of frequencies is needed.
-/

noncomputable section

open MeasureTheory
open RiemannResearch.RH.Pareto.SpectralObstruction

namespace RiemannResearch.Analysis.QuadraticSelbergWindow

/-- The logarithmic prime samples detect every nonzero compact real signal up to
almost everywhere equality. -/
theorem log_prime_rigidity_ae {K : Type} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    (x : K → ℝ) (hx : Continuous x)
    (hp : ∀ p : ℕ, p.Prime →
      (∫ t, (x t : ℂ) * Complex.exp ((Real.log (p : ℝ) : ℂ) * (x t : ℂ) * Complex.I) ∂μ) = 0) :
    x =ᵐ[μ] 0 := by
  let ν := μ.map x
  let b : ℝ → ℂ := Complex.ofReal
  let F : ℂ → ℂ := fun z => densityFourier ν b (-z)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hx.continuousOn
  let T := max B 0
  have hT : 0 ≤ T := le_max_right _ _
  have hsupp : ∀ᵐ u ∂ν, |u| ≤ T := by
    apply (ae_map_iff hx.measurable.aemeasurable
      (show MeasurableSet {u : ℝ | |u| ≤ T} from
        measurableSet_le measurable_id.abs measurable_const)).mpr
    exact Filter.Eventually.of_forall fun t => by
      simpa only [Real.norm_eq_abs] using (hB t (Set.mem_univ t)).trans (le_max_left B 0)
  have hb : Integrable b ν := by
    refine (integrable_const T).mono' Complex.continuous_ofReal.aestronglyMeasurable ?_
    filter_upwards [hsupp] with u hu
    simpa only [b, Complex.norm_real, Real.norm_eq_abs] using hu
  have he : EntireExponentialType F := by
    refine ⟨(densityFourier_differentiable T hT ν b hb hsupp).comp
      differentiable_id.neg, max 1 (∫ u, ‖b u‖ ∂ν), T, lt_of_lt_of_le zero_lt_one
        (le_max_left _ _), hT, ?_⟩
    intro z
    have h := densityFourier_norm_le_exp T ν b hb hsupp (-z)
    rw [norm_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  have hz : ∀ p : ℕ, p.Prime → F (Real.log (p : ℝ)) = 0 := by
    intro p hprime
    unfold F densityFourier ν
    rw [integral_map hx.measurable.aemeasurable (by unfold b; fun_prop), ← hp p hprime]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    change (x t : ℂ) * _ = _
    congr 2
    ring
  have hzero : b =ᵐ[ν] 0 := by
    apply densityFourier_zero_implies_density_zero ν b hb
    intro u
    simpa only [F, neg_neg] using log_primes_unique F he hz (-(u : ℂ))
  have ha : ∀ᵐ t ∂μ, b (x t) = 0 := ae_of_ae_map hx.measurable.aemeasurable hzero
  filter_upwards [ha] with t ht
  exact Complex.ofReal_eq_zero.mp ht

/-- In particular the signal has zero second moment. -/
theorem log_prime_rigidity {K : Type} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    (x : K → ℝ) (hx : Continuous x)
    (hp : ∀ p : ℕ, p.Prime →
      (∫ t, (x t : ℂ) * Complex.exp ((Real.log (p : ℝ) : ℂ) * (x t : ℂ) * Complex.I) ∂μ) = 0) :
    (∫ t, (x t)^2 ∂μ) = 0 := by
  have h : (fun t => (x t)^2) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
    filter_upwards [log_prime_rigidity_ae μ x hx hp] with t ht
    simp [ht]
  rw [integral_congr_ae h, integral_zero]

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.log_prime_rigidity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms log_prime_rigidity

end RiemannResearch.Analysis.QuadraticSelbergWindow
