import RiemannResearch.Analysis.MellinBandDefs
import RiemannResearch.Analysis.MellinBandTrace
import RiemannResearch.Analysis.MellinBandSigned
import RiemannResearch.Analysis.MellinSampleHeightHole
import RiemannResearch.Analysis.MellinSampleHeightLabels
import RiemannResearch.Analysis.MellinSampleTails
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount

/-!
# The signed statistic over copied ordinates

The Cauchy envelope gives absolute summability on all analytic copies.
This justifies grouping into the multiplicity-weighted statistic.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open LiCriterion (NontrivialZero)
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open AriasRodgersHeight MontgomeryPositiveGap PoissonWindow

theorem continuous_profile : Continuous profile := by
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun z b : ℝ => hat b * Real.cos (b*z)) (μ := volume) (a₀ := 0)
    (s := fun _ => 1) (by unfold Function.uncurry hat; fun_prop) continuous_const

theorem measurable_profile : Measurable profile := continuous_profile.measurable

theorem measurable_signed_statistic (L : ℝ) : Measurable (statisticAt profile L) := by
  unfold statisticAt
  exact Measurable.tsum fun ρ => measurable_const.mul
    (measurable_profile.comp (measurable_const.mul (measurable_const.sub measurable_id)))

private theorem sum_copies (rh : RiemannHypothesis) {L : ℝ} (hL : 0 < L) (t : ℝ) :
    (∑' j : HeightCopy, profile (L * (j.1.val.im - t))) = statisticAt profile L t := by
  let f (j : HeightCopy) := profile (L * (j.1.val.im - t))
  have hs : Summable f := by
    apply summable_norm_iff.mp
    apply (summable_sigma_of_nonneg (f := fun j => ‖f j‖) (fun _ => norm_nonneg _)).mpr
    refine ⟨fun ρ => (hasSum_fintype _).summable, ?_⟩
    simp only [tsum_fintype, f, Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Real.norm_eq_abs]
    refine Summable.of_nonneg_of_le (fun _ => ?_) ?_ ((summable_poisson_band rh hL t).mul_left 514)
    · positivity
    intro ρ
    rw [mul_left_comm (514:ℝ), ← mul_div_assoc (514:ℝ),mul_one]
    exact mul_le_mul_of_nonneg_left (profile_bound _) (by positivity)
  change (∑' j, f j) = _
  rw [hs.tsum_sigma]
  simp only [tsum_fintype,f, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    statisticAt]

theorem signed_copies (rh : RiemannHypothesis) :
    ∃ g : ℝ → ℝ, (∀ x, 0 ≤ g x) ∧ ∀ (T d : ℝ), 1 < T → 0 < d →
      (MellinSampleTails.statistic (unshifted T) g d = statisticAt profile (Real.log T/d)) ∧
      Measurable (statisticAt profile (Real.log T/d)) := by
  obtain ⟨g,hg,he,_⟩ := signed_profile
  refine ⟨g,hg,?_⟩
  intro T d ht hd
  refine ⟨?_,measurable_signed_statistic _⟩
  funext t
  rw [← sum_copies rh (div_pos (Real.log_pos ht) hd) t]
  unfold MellinSampleTails.statistic
  apply tsum_congr
  intro j
  rw [← he]
  congr 1
  change 2 * Real.pi * (unfoldingScale T * (j.1.val.im - t) / d) = _
  unfold unfoldingScale
  field_simp

end RiemannResearch.Analysis.UnitProbe.MellinSampling
