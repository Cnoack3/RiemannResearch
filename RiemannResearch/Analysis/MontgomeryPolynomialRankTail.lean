import RiemannResearch.Analysis.MicroscopicFiniteRankVariance
import RiemannResearch.Analysis.MontgomeryMellinMovingPair
import RiemannResearch.Analysis.MicroscopicSquareTailCriteria

/-! # Polynomial control of the neighbor ranks in actual positive pair counts

For fixed Q, a translated count moment of order p+2 at width 2Q bounds the
omitted mass by C/(Q J^p), simultaneously at all smaller widths and all
positive ranks. Arias de Reyna and Rodgers, *On convergence of points to
limiting processes, with an application to zeta zeros*, Corollary 35,
supplies the fixed-width moment on paper (via dyadic summation).
The arithmetic of the retained ranks is a separate condition.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MicroscopicRankCover
open ActualZeroOrdinate ActualZeroWindowVariance OrdinateWindowVariance
open ZeroDPPCorrelation ZeroDPPCollisionLoss ZeroDPPVacancyDensity

/-- Normalized translated occurrence moment, measured with the full prefix
and its analytic multiplicities. -/
def BoundedRankWindowMoment (r : ℝ) (p : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
    (∫ t : ℝ, (actualWindowCount T (r / (Real.log T / (2*Real.pi))) t)^(p+2)) / T ≤ C

theorem actual_window_pow_add_two_integrable (T H : ℝ) (p : ℕ) :
    Integrable (fun t => (actualWindowCount T H t) ^ (p+2)) := by
  let K := actualWindowCount T H
  let n : ℝ := Fintype.card (Copies T)
  have hK (t : ℝ) : 0 ≤ K t := actual_window_nonneg T H t
  have hb (t : ℝ) : K t ≤ n := by
    rw [show K t = (translatedWindowCard T H t : ℝ) by exact actualWindowCount_eq_card T H t]
    dsimp only [n]
    exact_mod_cast (show translatedWindowCard T H t ≤ Fintype.card (Copies T) from
      (Finset.card_filter_le _ _).trans_eq Finset.card_univ)
  have hi : Integrable K := windowCount_integrable _ _ _ _
  have hi2 : Integrable (fun t => K t ^ 2) := windowCount_sq_integrable _ _ _ _
  refine (hi2.const_mul (n^p)).mono' (hi.aestronglyMeasurable.pow (p+2))
    (ae_of_all _ fun t => ?_)
  change ‖K t ^ (p+2)‖ ≤ n^p * (K t)^2
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hK t) _), pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hK t) (hb t) p) (sq_nonneg _)

/-- The whole rank tail, including same-height labels, has a uniform
polynomial bound supplied by one ordinary translated window moment. -/
theorem eventually_rankTail_le_power {Q : ℝ} (hQ : 0 < Q) (p : ℕ)
    (hm : BoundedRankWindowMoment (2*Q) p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ J : ℕ, 0 < J →
      actualRankTail T Q J ≤ C / (Q * (J : ℝ)^p) := by
  obtain ⟨C,hC,hbound⟩ := hm
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_actual_cover hQ, hbound, eventually_gt_atTop (1:ℝ)]
    with T hcov hm hT
  intro J hJ
  let H := 2*Q / (Real.log T/(2*Real.pi))
  let K := actualWindowCount T H
  have hj : (0:ℝ) < J := by exact_mod_cast hJ
  have hjp : 0 < (J:ℝ)^p := pow_pos hj p
  have ht : 0<T := zero_lt_one.trans hT
  have hmajor (t : ℝ) :
      crowdedSquare J (K t) ≤ ((J : ℝ)^p)⁻¹ * (K t)^(p+2) := by
    by_cases hk : (J : ℝ) < K t
    · rw [crowdedSquare, if_pos hk, ← div_eq_inv_mul, le_div_iff₀ hjp, pow_add, mul_comm ((K t)^2)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hj.le hk.le p) (sq_nonneg _)
    · rw [crowdedSquare, if_neg hk]
      exact mul_nonneg (inv_nonneg.mpr hjp.le) (pow_nonneg (actual_window_nonneg T H t) _)
  have h := hcov J (fun t => ((J : ℝ)^p)⁻¹ * (K t)^(p+2))
    ((actual_window_pow_add_two_integrable T H p).const_mul _) hmajor
  rw [integral_const_mul] at h
  change (∫ t, (K t)^(p+2)) / T ≤ C at hm
  calc
    actualRankTail T Q J ≤ _ := h
    _ = ((∫ t, (K t)^(p+2))/T) / (Q*(J:ℝ)^p) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hm (mul_pos hQ hjp).le

end RiemannResearch.Analysis.MicroscopicRankCover

namespace RiemannResearch.Analysis.MontgomeryPositiveGap
open MicroscopicRankCover ZeroDPPVacancyDensity
open RiemannResearch.RH.Pareto.ResidueMellin

/-- One height threshold works for every positive rank cutoff and every
requested width up to Q. The exact positive statistic drops all tied gaps. -/
theorem eventually_positiveGap_rank_truncation_power {Q : ℝ} (hQ : 0<Q) (p : ℕ)
    (hm : BoundedRankWindowMoment (2*Q) p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ J : ℕ, 0<J → ∀ q : ℝ, q ≤ Q →
      |positiveGapMass T q - finiteIndexGapMass T q J| ≤ C / (Q * (J : ℝ)^p) := by
  obtain ⟨C,hC,h⟩ := eventually_rankTail_le_power hQ p hm
  refine ⟨C,hC,?_⟩
  filter_upwards [h, eventually_gt_atTop (1:ℝ)] with T ht hT
  intro J hJ q hq
  exact (positiveGapMass_sub_finiteIndexGapMass_le hT q J).trans
    (((rankTail_width_mono hT J) hq).trans (ht J hJ))

/-- One may compare the finite moving Mellin kernel with any prescribed
diverging rank cutoff for each rational width. The existing weak square-tail
criterion suffices without a rate of convergence for any fixed rank. -/
theorem positiveGapPCC_iff_movingFiniteRankMellin {J : ℚ → ℝ → ℕ}
    (hJ : ∀ q : ℚ, 0<q → Tendsto (J q) atTop atTop)
    (htail : ∀ q : ℚ, 0<q → MicroscopicSquareTailCriteria.VanishingTranslatedSquareTail (2*(q:ℝ)))
    (m : ℝ → ℕ) (hm : Tendsto m atTop atTop) (c : ℕ → ℝ)
    (hc : ∀ᶠ M : ℕ in atTop, (M:ℝ)+1 ≤ c M ∧ c M ≤ 2*((M:ℝ)+1)) :
    PositiveGapPCC ↔ ∀ q : ℚ, 0<q →
      Tendsto (fun T : ℝ => finiteIndexGapMass T q (J q T) -
        ∫ x in (0:ℝ)..(q:ℝ), squarePeriodPair (m T) (c (m T)) x) atTop (𝓝 0) := by
  rw [MicroscopicSquareTailCriteria.positiveGapPCC_iff_movingRank hJ htail]
  have hmodel (q : ℚ) (hq : 0<q) :
      Tendsto (fun T : ℝ => ∫ x in (0:ℝ)..(q:ℝ), squarePeriodPair (m T) (c (m T)) x)
        atTop (𝓝 (sineGapMass q)) :=
    (squarePeriod_pair_integral_tendsto c hc (q := (q:ℝ)) (by exact_mod_cast hq.le)).comp hm
  constructor
  · intro h q hq
    simpa only [sub_self] using (h q hq).sub (hmodel q hq)
  · intro h q hq
    simpa only [zero_add, sub_add_cancel] using (h q hq).add (hmodel q hq)

end RiemannResearch.Analysis.MontgomeryPositiveGap
