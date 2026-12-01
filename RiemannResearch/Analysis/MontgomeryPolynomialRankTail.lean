import RiemannResearch.Analysis.MicroscopicFiniteRankVariance
import RiemannResearch.Analysis.MicroscopicRankBinomialCover
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import RiemannResearch.Analysis.MontgomeryMellinMovingPair
import RiemannResearch.Analysis.MicroscopicSquareTailCriteria

/-! # Polynomial control of the neighbor ranks in actual positive pair counts

For fixed Q, a translated count moment of order p+2 at width 2Q bounds the
omitted mass by C/(Q J^p), simultaneously at all smaller widths and all
positive ranks. Arias de Reyna and Rodgers, *On convergence of points to
limiting processes, with an application to zeta zeros*, Corollary 35,
supplies the fixed-width moment on paper (via dyadic summation).
Corollary 35 uses Fujii's estimate for increments of S(t) (Section 5.3,
https://arxiv.org/abs/2311.13441). The exact binomial cover below yields
a coefficient of 1/32 for a fourth moment and also admits a centered
moment on the physical translation interval. The retained ranks still
require an arithmetic comparison with the moving Mellin model.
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

/-- The normalized moment may use any real exponent at least two. -/
theorem actual_window_rpow_add_two_integrable (T H : ℝ) {p : ℝ} (hp : 0 ≤ p) :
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
  have hcont := Real.continuous_rpow_const (show 0 ≤ p+2 by linarith)
  refine (hi2.const_mul (n^p)).mono'
    (hcont.comp_aestronglyMeasurable hi.aestronglyMeasurable) (ae_of_all _ fun t => ?_)
  change ‖K t ^ (p+2)‖ ≤ n^p * (K t)^2
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hK t) _),
    Real.rpow_add_of_nonneg (hK t) hp (by norm_num : (0:ℝ) ≤ 2), Real.rpow_two]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hK t) (hb t) hp) (sq_nonneg _)

/-- The exact binomial cover transfers a single explicit real moment bound
to the full omitted-rank count simultaneously for all positive cutoffs. -/
theorem eventually_rankTail_le_sharp_rpow {Q p C : ℝ} (hQ : 0 < Q) (hp : 0 < p)
    (hm : ∀ᶠ T : ℝ in atTop,
      (∫ t : ℝ, (actualWindowCount T (2*Q/(Real.log T/(2*Real.pi))) t)^(p+2))/T ≤ C) :
    ∀ᶠ T : ℝ in atTop, ∀ J : ℕ, 0 < J →
      actualRankTail T Q J ≤ (2*p^p/(p+2)^(p+2))*C / (Q*(J:ℝ)^p) := by
  filter_upwards [eventually_actual_binomial_cover hQ, hm, eventually_gt_atTop (0:ℝ)]
    with T hcov hmoment ht
  intro J hJ
  let H := 2*Q/(Real.log T/(2*Real.pi))
  let K := actualWindowCount T H
  let a := 2*p^p/(p+2)^(p+2)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hj : (0:ℝ) < J := by exact_mod_cast hJ
  have hjp := Real.rpow_pos_of_pos hj p
  have hmajor (t : ℝ) :
      ((translatedWindowCard T H t - J).choose 2 : ℝ) ≤ a/(J:ℝ)^p * (K t)^(p+2) := by
    calc
      _ ≤ a * (translatedWindowCard T H t : ℝ)^(p+2) / (J:ℝ)^p :=
        rankBinomial_le_rpow (translatedWindowCard T H t) J hp hJ
      _ = _ := by rw [show K t = (translatedWindowCard T H t : ℝ) from actualWindowCount_eq_card T H t]; ring
  have h := hcov J (fun t => a/(J:ℝ)^p * (K t)^(p+2))
    ((actual_window_rpow_add_two_integrable T H hp.le).const_mul _) hmajor
  rw [integral_const_mul] at h
  change (∫ t : ℝ, (K t)^(p+2))/T ≤ C at hmoment
  calc
    actualRankTail T Q J ≤ _ := h
    _ = (a/(Q*(J:ℝ)^p)) * ((∫ t : ℝ, (K t)^(p+2))/T) := by
      field_simp [ht.ne',hQ.ne',hjp.ne'] <;> ring
    _ ≤ (a/(Q*(J:ℝ)^p)) * C :=
      mul_le_mul_of_nonneg_left hmoment (div_nonneg ha (mul_pos hQ hjp).le)
    _ = _ := by dsimp only [a]; ring

private theorem nonnegative_centered_fourth_le (k m : ℝ) (hk : 0 ≤ k) (hm : 0 ≤ m) :
    |k-m|^4 ≤ k^4 + m^4 := by
  rcases le_total k m with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    exact (pow_le_pow_left₀ (by linarith) (by linarith : -(k-m) ≤ m) 4).trans
      (le_add_of_nonneg_left (by positivity))
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (pow_le_pow_left₀ (sub_nonneg.mpr h) (by linarith : k-m ≤ k) 4).trans
      (le_add_of_nonneg_right (by positivity))

private theorem supported_centered_fourth_majorized (T H m t : ℝ) (hm : 0 ≤ m) :
    (Ioc 0 T).indicator (fun u => |actualWindowCount T H u - m|^4) t ≤
      actualWindowCount T H t ^ 4 + m^4 * pulse 0 T t := by
  by_cases h : t ∈ Ioc 0 T
  · simpa [pulse, Set.indicator_of_mem h] using
      nonnegative_centered_fourth_le (actualWindowCount T H t) m
        (actual_window_nonneg T H t) hm
  · simp [pulse, Set.indicator_of_notMem h, pow_nonneg (actual_window_nonneg T H t)]

private theorem supported_centered_fourth_integrable (T H m : ℝ) (hm : 0 ≤ m) :
    Integrable ((Ioc 0 T).indicator (fun t => |actualWindowCount T H t - m|^4)) := by
  have h4 : Integrable (fun t => actualWindowCount T H t ^ 4) :=
    actual_window_pow_add_two_integrable T H 2
  have hmeas : AEStronglyMeasurable
      ((Ioc 0 T).indicator (fun t => |actualWindowCount T H t - m|^4)) volume := by
    refine (Measurable.indicator ?_ measurableSet_Ioc).aestronglyMeasurable
    have hK := MicroscopicCountTail.actual_count_measurable T H
    fun_prop
  refine (h4.add ((pulse_integrable 0 T).const_mul (m^4))).mono' hmeas
    (ae_of_all _ fun t => ?_)
  have hnon : 0 ≤ (Ioc 0 T).indicator (fun t => |actualWindowCount T H t - m|^4) t := by
    by_cases ht : t ∈ Ioc 0 T <;> simp [ht, abs_nonneg]
  rw [Real.norm_eq_abs, abs_of_nonneg hnon]
  exact supported_centered_fourth_majorized T H m t hm

/-- A raw normalized fourth moment also supplies a supported centered moment,
with additive cost at most the fourth power of the nonnegative center. -/
theorem supported_centered_fourth_le_raw {T : ℝ} (hT : 0 < T) (H m : ℝ) (hm : 0 ≤ m) :
    (∫ t in Ioc (0 : ℝ) T, |actualWindowCount T H t - m|^4) / T ≤
      (∫ t : ℝ, actualWindowCount T H t ^ 4) / T + m^4 := by
  have h4 : Integrable (fun t => actualWindowCount T H t ^ 4) :=
    actual_window_pow_add_two_integrable T H 2
  have h := integral_mono (supported_centered_fourth_integrable T H m hm)
    (h4.add ((pulse_integrable 0 T).const_mul (m^4)))
    (fun t => supported_centered_fourth_majorized T H m t hm)
  change (∫ t, (Ioc 0 T).indicator (fun u => |actualWindowCount T H u - m|^4) t) ≤
    ∫ t, actualWindowCount T H t ^ 4 + m^4 * pulse 0 T t at h
  rw [integral_indicator measurableSet_Ioc, integral_add h4 ((pulse_integrable 0 T).const_mul _),
    integral_const_mul, integral_pulse, sub_zero, max_eq_left hT.le] at h
  calc
    _ ≤ ((∫ t : ℝ, actualWindowCount T H t ^ 4) + m^4 * T) / T :=
      div_le_div_of_nonneg_right h hT.le
    _ = _ := by field_simp

/-- Sharp fourth-moment rank control for a fixed nonnegative center. The source
moment is taken only on the physical translation interval. -/
theorem eventually_rankTail_le_centered_fourth {Q m C : ℝ} (hQ : 0 < Q) (hm : 0 ≤ m)
    (hbound : ∀ᶠ T : ℝ in atTop,
      (∫ t in Ioc (0 : ℝ) T, |actualWindowCount T (2*Q / (Real.log T / (2*Real.pi))) t - m|^4)
        / T ≤ C) :
    ∀ᶠ T : ℝ in atTop, ∀ J : ℕ, m < (J : ℝ) →
      actualRankTail T Q J ≤ C / (32 * Q * ((J : ℝ)-m)^2) := by
  filter_upwards [eventually_actual_binomial_cover hQ, hbound, eventually_gt_atTop (0:ℝ)]
    with T hcov hmoment hT
  intro J hJ
  let H := 2*Q / (Real.log T / (2*Real.pi))
  let f := (Ioc 0 T).indicator (fun t => |actualWindowCount T H t - m|^4)
  let d := 32 * ((J:ℝ)-m)^2
  have hd : 0 < d := mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hJ))
  have hmajor (t : ℝ) : ((translatedWindowCard T H t - J).choose 2 : ℝ) ≤ d⁻¹ * f t := by
    by_cases ht : t ∈ Ioc 0 T
    · simpa only [f, Set.indicator_of_mem ht, d, div_eq_inv_mul, actualWindowCount_eq_card] using
        rankBinomial_le_centered_fourth (translatedWindowCard T H t) J hJ
    · have hzero : actualWindowCount T H t = 0 := by
        have h := windowCount_mul_support (Finset.univ : Finset (Copies T)) (fun c => c.1.1.im) T H t
        simpa [actualWindowCount, pulse, Set.indicator_of_notMem ht] using h.symm
      rw [actualWindowCount_eq_card] at hzero
      have hnat : translatedWindowCard T H t = 0 := by exact_mod_cast hzero
      simp [hnat, f, ht]
  have h := hcov J (fun t => d⁻¹ * f t)
    ((supported_centered_fourth_integrable T H m hm).const_mul _) hmajor
  rw [integral_const_mul] at h
  have hmf : (∫ t, f t) / T ≤ C := by
    simpa only [f, H, integral_indicator measurableSet_Ioc] using hmoment
  calc
    actualRankTail T Q J ≤ _ := h
    _ = ((∫ t, f t)/T) / (Q*d) := by field_simp
    _ ≤ C / (Q*d) := div_le_div_of_nonneg_right hmf (mul_pos hQ hd).le
    _ = _ := by dsimp only [d]; ring

/-- The same normalized raw fourth-moment constant as in the hypothesis
gives the coefficient C / (32 Q J²). -/
theorem eventually_rankTail_le_fourth {Q C : ℝ} (hQ : 0 < Q)
    (hbound : ∀ᶠ T : ℝ in atTop,
      (∫ t : ℝ, actualWindowCount T (2*Q / (Real.log T / (2*Real.pi))) t ^ 4) / T ≤ C) :
    ∀ᶠ T : ℝ in atTop, ∀ J : ℕ, 0 < J →
      actualRankTail T Q J ≤ C / (32 * Q * (J : ℝ)^2) := by
  have hc := eventually_rankTail_le_centered_fourth (m := 0) hQ le_rfl (C := C) (by
    filter_upwards [hbound, eventually_gt_atTop (0 : ℝ)] with T hb hT
    exact (supported_centered_fourth_le_raw hT _ 0 le_rfl).trans (by simpa using hb))
  filter_upwards [hc] with T ht
  intro J hJ
  simpa using ht J (by exact_mod_cast hJ)

end RiemannResearch.Analysis.MicroscopicRankCover

namespace RiemannResearch.Analysis.MontgomeryPositiveGap
open MicroscopicRankCover ZeroDPPVacancyDensity ActualZeroWindowVariance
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

/-- One count-moment bound at width 2Q bounds the strict positive-gap
truncation error for all widths at most Q and all positive rank cutoffs. -/
theorem eventually_positiveGap_rank_truncation_sharp_rpow {Q p C : ℝ}
    (hQ : 0 < Q) (hp : 0 < p)
    (hm : ∀ᶠ T : ℝ in atTop,
      (∫ t : ℝ, (actualWindowCount T (2*Q/(Real.log T/(2*Real.pi))) t)^(p+2))/T ≤ C) :
    ∀ᶠ T : ℝ in atTop, ∀ J : ℕ, 0 < J → ∀ q : ℝ, q ≤ Q →
      |positiveGapMass T q - finiteIndexGapMass T q J| ≤
        (2*p^p/(p+2)^(p+2))*C / (Q*(J:ℝ)^p) := by
  filter_upwards [eventually_rankTail_le_sharp_rpow hQ hp hm, eventually_gt_atTop (1:ℝ)]
    with T htail hT
  intro J hJ q hq
  exact (positiveGapMass_sub_finiteIndexGapMass_le hT q J).trans
    (((rankTail_width_mono hT J) hq).trans (htail J hJ))

theorem eventually_positiveGap_rank_truncation_centered_fourth {Q m C : ℝ}
    (hQ : 0 < Q) (hm : 0 ≤ m)
    (hbound : ∀ᶠ T : ℝ in atTop,
      (∫ t in Ioc (0 : ℝ) T, |actualWindowCount T (2*Q / (Real.log T / (2*Real.pi))) t - m|^4)
        / T ≤ C) :
    ∀ᶠ T : ℝ in atTop, ∀ J : ℕ, m < (J : ℝ) → ∀ q : ℝ, q ≤ Q →
      |positiveGapMass T q - finiteIndexGapMass T q J| ≤ C / (32 * Q * ((J:ℝ)-m)^2) := by
  filter_upwards [eventually_rankTail_le_centered_fourth hQ hm hbound,
    eventually_gt_atTop (1 : ℝ)] with T ht hT
  intro J hJ q hq
  exact (positiveGapMass_sub_finiteIndexGapMass_le hT q J).trans
    (((rankTail_width_mono hT J) hq).trans (ht J hJ))

/-- The coefficient is uniform at every smaller width for the exact statistic
that discards ties. The covering tail itself is allowed to include ties. -/
theorem eventually_positiveGap_rank_truncation_fourth {Q C : ℝ} (hQ : 0 < Q)
    (hbound : ∀ᶠ T : ℝ in atTop,
      (∫ t : ℝ, actualWindowCount T (2*Q / (Real.log T / (2*Real.pi))) t ^ 4) / T ≤ C) :
    ∀ᶠ T : ℝ in atTop, ∀ J : ℕ, 0 < J → ∀ q : ℝ, q ≤ Q →
      |positiveGapMass T q - finiteIndexGapMass T q J| ≤
        C / (32 * Q * (J : ℝ)^2) := by
  filter_upwards [eventually_rankTail_le_fourth hQ hbound, eventually_gt_atTop (1:ℝ)] with T ht hT
  intro J hJ q hq
  exact (positiveGapMass_sub_finiteIndexGapMass_le hT q J).trans
    (((rankTail_width_mono hT J) hq).trans (ht J hJ))

/-- Exponential count exceedances on the doubled window control all smaller
strict positive-gap masses simultaneously. See Simonič, Trudgian and
Turnage-Butterbaugh, arXiv:2010.10675, Lemma 8, for the argument input. -/
theorem eventually_positiveGap_rank_truncation_exp {Q : ℝ} (hQ : 0 < Q)
    (hcounts : MicroscopicCountTail.ExpTranslatedCountTail (2 * Q)) :
    ∃ A c : ℝ, 0 ≤ A ∧ 0 < c ∧ ∀ᶠ T : ℝ in atTop, ∀ J : ℕ, ∀ q : ℝ, q ≤ Q →
      0 ≤ positiveGapMass T q - finiteIndexGapMass T q J ∧
      positiveGapMass T q - finiteIndexGapMass T q J ≤ A * Real.exp (-(c * (J : ℝ))) := by
  obtain ⟨A, c, hA, hc, htail⟩ := eventually_rankTail_le_exp hQ
    (MicroscopicCountTail.expTranslatedSquareTail_of_exceedances hcounts)
  refine ⟨A, c, hA, hc, ?_⟩
  filter_upwards [htail, eventually_gt_atTop (1 : ℝ)] with T ht hT
  intro J q hq
  exact ⟨sub_nonneg.mpr (finiteIndexGapMass_le_positiveGapMass hT q J),
    (le_abs_self _).trans ((positiveGapMass_sub_finiteIndexGapMass_le hT q J).trans
      (((rankTail_width_mono hT J) hq).trans (ht J)))⟩

end RiemannResearch.Analysis.MontgomeryPositiveGap
