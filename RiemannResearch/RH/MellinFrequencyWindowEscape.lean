import RiemannResearch.RH.MellinFrequencyRankGrowth
import RiemannResearch.RH.MellinWindowCount
import RiemannResearch.RH.CompactCriticalMixtureAtoms

/-!
# Fixed unscaled windows fill under the legal Mellin frequency law

The reference measure is dt/(2π). On every fixed measurable window of
positive measure the expected count tends to infinity. The probability of
any fixed upper bound on that count tends to zero. The count estimate uses
the finite determinantal Bernoulli formula of Hough, Krishnapur, Peres and
Virág, Theorem 7, https://arxiv.org/abs/math/0503110, as implemented by
the actual window-count law. These frequency samples are auxiliary to any
claim about the local law of actual zero ordinates.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators ENNReal

namespace RiemannResearch.RH.Pareto.MellinFrequency
open ProbabilityTheory

private theorem zeta_ne_zero_ae :
    ∀ᵐ t ∂frequencyMeasure, riemannZeta (criticalPoint t) ≠ 0 := by
  have hc : Set.Countable {t | riemannZeta (criticalPoint t) = 0} := by
    apply (Set.countable_iUnion (fun n : ℕ =>
      (SpectralObstruction.criticalZeroBand_finite (n:ℝ)).countable)).mono
    intro t ht
    obtain ⟨n,hn⟩ := exists_nat_ge |t|
    exact Set.mem_iUnion.mpr ⟨n,hn,ht⟩
  have hμ : frequencyMeasure {t | riemannZeta (criticalPoint t) = 0} = 0 := by
    simp [frequencyMeasure, Measure.smul_apply, hc.measure_zero volume]
  simpa only [ae_iff, not_not] using hμ

private theorem diagonal_integrable (n : ℕ) : Integrable (fun t => (kernel n t t).re)
    frequencyMeasure := by
  rw [← angularFeatures_kernel]
  exact (ContinuousProjectionDPP.kernel_diagonal_integrable
    (angularFeatures n) (fun i => modeFeature_memLp i.val)).re

theorem unscaled_window_trace_atTop {I : Set ℝ} (hi : frequencyMeasure I ≠ 0) :
    Tendsto (fun n => ∫ t in I, (kernel n t t).re ∂frequencyMeasure) atTop atTop := by
  let ν := frequencyMeasure.restrict I
  let F := fun (n : ℕ) (t : ℝ) => ENNReal.ofReal (kernel n t t).re
  have hF (n : ℕ) : Measurable (F n) := by
    apply ENNReal.measurable_ofReal.comp
    simp only [diagonal_eq_sum_norm_sq]
    exact (continuous_finsetSum Finset.univ fun (i : Fin n) _ =>
      (modeFeature_continuous i.val).norm.pow 2).measurable
  have hm (t : ℝ) : Monotone fun n => F n t :=
    fun _ _ h => ENNReal.ofReal_le_ofReal (diagonal_rank_mono t h)
  have hsup : (fun t => ⨆ n, F n t) =ᵐ[ν] fun _ => ∞ := by
    filter_upwards [ae_restrict_of_ae (s := I) zeta_ne_zero_ae] with t ht
    exact tendsto_nhds_unique (tendsto_atTop_iSup (hm t))
      (ENNReal.tendsto_ofReal_atTop.comp (legal_diagonal_atTop_of_nonzero ht))
  have hval : (⨆ n, ∫⁻ t, F n t ∂ν) = ∞ := by
    rw [← lintegral_iSup_ae hF (fun n => Filter.Eventually.of_forall
      (fun t => hm t (Nat.le_succ n))), lintegral_congr_ae hsup, lintegral_const]
    simp [ν, hi]
  have hlim := tendsto_atTop_iSup (show Monotone (fun n => ∫⁻ t, F n t ∂ν) from
    fun _ _ h => lintegral_mono (fun t => hm t h))
  rw [hval] at hlim
  apply ENNReal.tendsto_ofReal_nhds_top.mp
  have he (n : ℕ) : ENNReal.ofReal (∫ t in I, (kernel n t t).re ∂frequencyMeasure) =
      ∫⁻ t, F n t ∂ν := by
    apply ofReal_integral_eq_lintegral_ofReal (diagonal_integrable n).integrableOn
    exact Filter.Eventually.of_forall fun t => by
      change 0 ≤ (kernel n t t).re
      rw [diagonal_eq_sum_norm_sq]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  simpa only [he] using hlim

theorem unscaled_window_mean_atTop {I : Set ℝ} (hI : MeasurableSet I)
    (hi : frequencyMeasure I ≠ 0) :
    Tendsto (fun n => ∫ x, (mellinWindowCount n I x : ℝ) ∂mellinLaw n) atTop atTop := by
  simpa only [mellinWindowCount_expectation_kernel _ hI] using
    (unscaled_window_trace_atTop hi)

theorem unscaled_bounded_count_tendsto_zero {I : Set ℝ} (hI : MeasurableSet I)
    (hi : frequencyMeasure I ≠ 0) (a : ℝ) :
    Tendsto (fun n => (mellinLaw n).real {x | (mellinWindowCount n I x : ℝ) ≤ a})
      atTop (𝓝 0) := by
  let T := fun n => ∫ x, (mellinWindowCount n I x : ℝ) ∂mellinLaw n
  have hT : Tendsto (fun n => T n / 2) atTop atTop :=
    (unscaled_window_mean_atTop hI hi).atTop_div_const (by norm_num)
  have he : Tendsto (fun n => Real.exp (Real.log 2*a)*Real.exp (-(T n/2))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hT).const_mul (Real.exp (Real.log 2*a))
  apply squeeze_zero (fun _ => measureReal_nonneg) _ he
  intro n
  have h0 := mellinWindowCount_lower_tail n hI a (Real.log 2) (Real.log_nonneg (by norm_num))
  calc
    _ ≤ _ := h0
    _ ≤ Real.exp (Real.log 2*a) * ∏ i, Real.exp (-(mellinWindowEigenvalues n I i / 2)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]
      apply Finset.prod_le_prod
      · intro i _
        have h := mellinWindowEigenvalues_mem_Icc n hI i
        linarith only [h.1,h.2]
      · intro i _
        linarith only [Real.add_one_le_exp (-(mellinWindowEigenvalues n I i/2))]
    _ = _ := by
      rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_div,
        ← (mellinWindowCount_moments n hI).1]

/-- The finite spectral Fredholm gap products tend to zero on the unscaled window. -/
theorem unscaled_window_gap_product {I : Set ℝ} (hI : MeasurableSet I)
    (hi : frequencyMeasure I ≠ 0) :
    Tendsto (fun n => ∏ i, (1-mellinWindowEigenvalues n I i)) atTop (𝓝 0) := by
  have he : Tendsto (fun n => Real.exp (-(∫ t in I, (kernel n t t).re ∂frequencyMeasure)))
      atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp (unscaled_window_trace_atTop hi)
  apply squeeze_zero _ _ he
  · exact fun n => Finset.prod_nonneg fun i _ =>
      sub_nonneg.mpr (mellinWindowEigenvalues_mem_Icc n hI i).2
  · intro n
    rw [← mellinWindowCount_hole n hI]
    exact mellinWindowCount_hole_le_exp n hI

end RiemannResearch.RH.Pareto.MellinFrequency

/--
info: 'RiemannResearch.RH.Pareto.MellinFrequency.unscaled_window_mean_atTop'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  RiemannResearch.RH.Pareto.MellinFrequency.unscaled_window_mean_atTop

/--
info: 'RiemannResearch.RH.Pareto.MellinFrequency.unscaled_bounded_count_tendsto_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  RiemannResearch.RH.Pareto.MellinFrequency.unscaled_bounded_count_tendsto_zero

/--
info: 'RiemannResearch.RH.Pareto.MellinFrequency.unscaled_window_gap_product'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  RiemannResearch.RH.Pareto.MellinFrequency.unscaled_window_gap_product
