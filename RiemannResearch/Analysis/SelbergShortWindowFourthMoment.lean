import RiemannResearch.Analysis.SelbergPrimeCubeIncrement
import RiemannResearch.Analysis.ActualZeroWindowDiscrepancy
import RiemannResearch.Analysis.MontgomeryPolynomialRankTail

/-! # Unshifted fourth approximation moment and actual rank windows

Goldston, *Notes on pair correlation of zeros and prime numbers*, Theorem 8
(10.5), states Selberg's unshifted approximation for every integer moment
index. At index two the cutoff on the enclosing interval is √(2T). -/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPositiveGap
open RiemannResearch.HighMomentTransfer ActualZeroDiscrepancy
open ActualZeroWindowVariance OrdinateWindowVariance MicroscopicRankCover
open MicroscopicSelbergPrimeTrace

/-- Goldston (10.5) at k=2 in the exact gamma discrepancy convention. -/
def UnshiftedSelbergFourthMoment : Prop :=
  ∃ V : ℝ, ∀ᶠ T : ℝ in atTop,
    evenMoment (fun t => discrepancy t - polynomial (primeCutoff (Real.sqrt (2 * T))) t)
      2 0 (2 * T) ≤ T * V

private theorem discrepancy_fourth_of_unshifted (f : ℝ → ℝ) (hf : Continuous f)
    {T h U V : ℝ} (hh : 0 ≤ h) (hhT : h ≤ T)
    (hp : evenMoment (fun t => f (t + h) - f t) 2 0 T ≤ T * U)
    (he : evenMoment (fun t => discrepancy t - f t) 2 0 (2 * T) ≤ T * V) :
    evenMoment (fun t => discrepancy (t + h) - discrepancy t) 2 0 T ≤ 27 * T * (U + 2 * V) := by
  have hT := hh.trans hhT
  let g := fun t : ℝ => ‖discrepancy t - f t‖ ^ (2 * 2 : ℕ)
  have hi : IntervalIntegrable g volume 0 (2 * T) := by
    simpa [g] using discrepancy_sub_continuous_shift_pow_intervalIntegrable f hf 0 0 (2 * T) 4
  have shift (s : ℝ) (hs : 0 ≤ s) (hsT : s ≤ T) :
      evenMoment (fun t => discrepancy (t + s) - f (t + s)) 2 0 T ≤ T * V := by
    apply le_trans _ he
    change (∫ t in (0 : ℝ)..T, g (t + s)) ≤ ∫ t in (0 : ℝ)..(2 * T), g t
    rw [intervalIntegral.integral_comp_add_right, zero_add]
    exact intervalIntegral.integral_mono_interval hs (by linarith) (by linarith)
      (Eventually.of_forall fun t => by dsimp [g]; positivity) hi
  have hs := shift h hh hhT
  have h0 := shift 0 le_rfl hT
  simp only [add_zero] at h0
  have h3 := increment_evenMoment_le_continuous_approximation f hf h 0 T hT 2 (by decide)
  norm_num only at h3
  linarith only [h3, hp, hs, h0]

private theorem eventually_smooth_window_bounded {r : ℝ} (hr : 0 ≤ r) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ T : ℝ in atTop, ∀ t ∈ Ioc (0 : ℝ) T,
      |∫ u in t..(t + r / (Real.log T / (2 * Real.pi))), mu u| ≤ D := by
  obtain ⟨C, hC, hmu⟩ := RvM.mu_le_log gammaFacts
  obtain ⟨v, _, hv⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) 1).Nonempty from ⟨0, le_rfl, zero_le_one⟩)
    (RvM.mu_continuous gammaFacts).abs.continuousOn
  let M := |mu v| + 2 * C
  refine ⟨M * (2 * Real.pi * r), by dsimp [M]; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (2 * Real.pi * r))] with T hT hlog
  intro t ht
  let h := r / (Real.log T / (2 * Real.pi))
  have hl : 1 ≤ Real.log T := (le_max_left _ _).trans hlog
  have hl0 : 0 < Real.log T := by linarith
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have he : h * Real.log T = 2 * Real.pi * r := by
    dsimp [h]; field_simp [hl0.ne', Real.pi_ne_zero]
  have hh1 : h ≤ 1 := by
    apply (le_of_mul_le_mul_right ?_ hl0)
    rw [he, one_mul]
    exact (le_max_right _ _).trans hlog
  have hp (u : ℝ) (hu : u ∈ uIoc t (t + h)) : ‖mu u‖ ≤ M * Real.log T := by
    rw [uIoc_of_le (by linarith : t ≤ t + h)] at hu
    rw [Real.norm_eq_abs]
    by_cases hu1 : 1 ≤ u
    · have hlu : Real.log (u + 3) ≤ 2 * Real.log T := by
        calc
          _ ≤ Real.log (T * T) := Real.log_le_log (by linarith) (by
            nlinarith [ht.2, hu.2, hh1, mul_nonneg (sub_nonneg.mpr hT) (by linarith : 0 ≤ T)])
          _ = _ := by rw [Real.log_mul (by linarith) (by linarith)]; ring
      exact (hmu u hu1).trans ((mul_le_mul_of_nonneg_left hlu hC.le).trans
        (by dsimp [M]; nlinarith only [mul_nonneg (abs_nonneg (mu v)) hl0.le]))
    · have hmax := isMaxOn_iff.mp hv u ⟨ht.1.le.trans hu.1.le, (lt_of_not_ge hu1).le⟩
      refine hmax.trans ?_
      dsimp [M]
      nlinarith only [mul_nonneg (abs_nonneg (mu v)) (sub_nonneg.mpr hl),
        mul_nonneg hC.le hl0.le]
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const hp
  rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hh] at bound
  exact bound.trans_eq (by rw [mul_assoc, mul_comm (Real.log T) h, he])

/-- The top observation cutoff only removes occurrences. The uniform smooth
increment bound applies to the full interval, including its initial heights. -/
private theorem actual_window_fourth_of_discrepancy {T h D : ℝ}
    (hT : 0 ≤ T) (hh : 0 ≤ h) (hD : 0 ≤ D)
    (hd : ∀ t ∈ Ioc (0 : ℝ) T, |∫ u in t..(t + h), mu u| ≤ D) :
    (∫ t : ℝ, actualWindowCount T h t ^ 4) ≤
      27 * (evenMoment (fun t => discrepancy (t + h) - discrepancy t) 2 0 T + T * D ^ 4) := by
  let d := fun t : ℝ => ‖discrepancy (t + h) - discrepancy t‖ ^ 4
  let g := fun t : ℝ => 27 * (d t + D ^ 4)
  have hi : IntervalIntegrable d volume 0 T := discrepancy_increment_pow_intervalIntegrable h 0 T 4
  have hg : IntervalIntegrable g volume 0 T := (hi.add intervalIntegrable_const).const_mul _
  have hg' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hg
  have hbound : ∀ᵐ t : ℝ, actualWindowCount T h t ^ 4 ≤ (Ioc (0 : ℝ) T).indicator g t := by
    filter_upwards [ae_actualWindowCount_eq_count_min T h] with t ht
    by_cases hm : t ∈ Ioc (0 : ℝ) T
    · rw [indicator_of_mem hm, ht hm]
      have hN : (Ncount t (min T (t + h)) : ℝ) ≤ (Ncount t (t + h) : ℝ) := by
        exact_mod_cast Ncount_mono (a := t) (b := min T (t + h)) (c := t) (d := t + h)
          le_rfl (min_le_right _ _)
      have hdec := discrepancy_increment hm.1.le hh
      have htri : (Ncount t (t + h) : ℝ) ≤ ‖discrepancy (t + h) - discrepancy t‖ + D := by
        rw [Real.norm_eq_abs]
        linarith only [hdec, le_abs_self (discrepancy (t + h) - discrepancy t),
          le_abs_self (∫ u in t..(t + h), mu u), hd t hm]
      apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (hN.trans htri) 4).trans
      change _ ≤ 27 * (‖discrepancy (t + h) - discrepancy t‖ ^ 4 + D ^ 4)
      have H := three_add_pow_le (norm_nonneg (discrepancy (t + h) - discrepancy t)) hD
          (le_refl (0 : ℝ)) 4 (by decide)
      norm_num at H
      exact H
    · have hs : actualWindowCount T h t * pulse 0 T t = actualWindowCount T h t :=
        windowCount_mul_support _ _ _ _ _
      have hz : actualWindowCount T h t = 0 := by simpa [pulse, hm] using hs.symm
      simp [hm, hz]
  have hx : Integrable (fun t => actualWindowCount T h t ^ 4) :=
    actual_window_pow_add_two_integrable T h 2
  calc
    _ ≤ ∫ t : ℝ, (Ioc (0 : ℝ) T).indicator g t :=
      integral_mono_ae hx (hg'.integrable_indicator measurableSet_Ioc) hbound
    _ = ∫ t in (0 : ℝ)..T, g t := by rw [integral_indicator measurableSet_Ioc,
      intervalIntegral.integral_of_le hT]
    _ = _ := by
      simp only [g, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add hi intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      rfl

/-- At every fixed unfolded width, the unshifted Selberg approximation of order four
supplies the actual multiplicity-weighted rank-window moment. -/
theorem boundedRankWindowMoment_of_unshifted_fourth {r : ℝ} (hr : 0 ≤ r)
    (hs : UnshiftedSelbergFourthMoment) :
    BoundedRankWindowMoment r 2 := by
  obtain ⟨V, hV⟩ := hs
  obtain ⟨U, hU⟩ := eventually_prime_increment_fourth hr
  obtain ⟨D, hD, hd⟩ := eventually_smooth_window_bounded hr
  let C := 27 * (27 * (U + 2 * V) + D ^ 4)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  filter_upwards [hV, hU, hd, eventually_ge_atTop (max 2 r),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * Real.pi)] with T hV hU hd hT hl
  let h := r / (Real.log T / (2 * Real.pi))
  let f := polynomial (primeCutoff (Real.sqrt (2 * T)))
  have hTp : 0 < T := by linarith only [(le_max_left 2 r).trans hT]
  have hL : 1 ≤ Real.log T / (2 * Real.pi) := (le_div_iff₀ (by positivity)).mpr (by simpa using hl)
  have hh : 0 ≤ h := div_nonneg hr (zero_le_one.trans hL)
  have hhT : h ≤ T := (div_le_self hr hL).trans ((le_max_right _ _).trans hT)
  have hf : Continuous f := by unfold f polynomial; fun_prop
  have H := discrepancy_fourth_of_unshifted f hf hh hhT
    (by simpa only [evenMoment, Real.norm_eq_abs, Nat.reduceMul] using hU) hV
  have K := actual_window_fourth_of_discrepancy hTp.le hh hD hd
  apply le_trans _ (le_max_left C 0)
  apply (div_le_iff₀ hTp).mpr
  change (∫ t : ℝ, actualWindowCount T h t ^ 4) ≤ C * T
  dsimp only [C]
  linarith only [H, K]

/-- At each fixed positive width, the unshifted Selberg approximation at
index two suffices for a rank tail uniform over all smaller gap widths. -/
theorem eventually_positiveGap_rank_truncation_of_unshifted_fourth
    (hs : UnshiftedSelbergFourthMoment) {Q : ℝ} (hQ : 0 < Q) :
    ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ᶠ T : ℝ in atTop, ∀ J : ℕ, 0 < J → ∀ q : ℝ, q ≤ Q →
      |positiveGapMass T q - finiteIndexGapMass T q J| ≤ C₄ / (32 * Q * (J : ℝ)^2) := by
  obtain ⟨C₄, hC, hmoment⟩ := boundedRankWindowMoment_of_unshifted_fourth
    (r := 2 * Q) (by positivity) hs
  exact ⟨C₄, hC, eventually_positiveGap_rank_truncation_fourth hQ hmoment⟩

end RiemannResearch.Analysis.MontgomeryPositiveGap
