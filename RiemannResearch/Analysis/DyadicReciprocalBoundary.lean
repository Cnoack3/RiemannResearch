import RiemannResearch.Analysis.DyadicReciprocalRightEdge
import RiemannResearch.Analysis.ReciprocalMellinAbelRight
import RiemannResearch.Analysis.ReciprocalMellinDescent
import RiemannResearch.Analysis.XiEvenGridZeroWindow

/-! # Signed left and horizontal Mellin boundary after dyadic right-edge evaluation
All three remaining sides keep their orientations and their contribution to
the unmarked count. The arithmetic estimate needed at unbounded heights is
a one-sided comparison with the explicit fixed Euler endpoint constant.
-/
noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.DyadicReciprocalMellin
open LowFrequencyMellinPrimeDetector ReciprocalMellinSides ActualZeroOrdinate

def boundaryScore (T : ℝ) := T ^ 2 * boundaryDefect 1 T T⁻¹

private theorem score_split_ae (w : ℝ → ℝ) {Y : ℝ} (hY : 1 ≤ Y) :
    ∀ᵐ s : ℝ, s ∈ (uIoc (1 : ℝ) 2) →
      w s * score (Y * s) = w s * rightScore (Y * s) + w s * boundaryScore (Y * s) := by
  have hy : 0 < Y := by linarith
  filter_upwards [regular_ae hy] with s hreg hm
  have hs : s ∈ Ioc (1 : ℝ) 2 := by simpa [uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hm
  have hT : 1 ≤ Y * s := by nlinarith [mul_nonneg hy.le (sub_nonneg.mpr hs.1.le)]
  unfold score rightScore boundaryScore
  rw [contourResidual_eq_right_add_boundary (by norm_num) hT
    ActualZeroReciprocalConstant.cutoff_one_empty (hreg ⟨hs.1.le, hs.2⟩)]
  ring

theorem boundaryScore_integrable {w : ℝ → ℝ} (hw : Continuous w) {Y : ℝ} (hY : 1 ≤ Y) :
    IntervalIntegrable (fun s => w s * boundaryScore (Y * s)) volume 1 2 := by
  have hy : 0 < Y := by linarith
  apply ((score_integrable hw hY).sub (rightScore_integrable hw hy)).congr_ae
  change ∀ᵐ s ∂volume.restrict (uIoc (1 : ℝ) 2),
    w s * score (Y * s) - w s * rightScore (Y * s) = w s * boundaryScore (Y * s)
  rw [ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [score_split_ae w hY] with s h hs
  linarith only [h hs]

theorem average_eq_right_add_boundary {w : ℝ → ℝ} (hw : Continuous w) {Y : ℝ} (hY : 1 ≤ Y) :
    average w score Y = average w rightScore Y + average w boundaryScore Y := by
  have hy : 0 < Y := by linarith
  unfold average
  rw [← intervalIntegral.integral_add (rightScore_integrable hw hy) (boundaryScore_integrable hw hY)]
  exact intervalIntegral.integral_congr_ae (score_split_ae w hY)

/-- Cofinal one-sided cancellation by the remaining three sides is exactly RH. -/
theorem cofinal_boundary_iff_RH {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hl : w 1 = 0) (hr : w 2 = 0) (hn : ∀ s ∈ Icc (1 : ℝ) 2, 0 ≤ w s)
    (hu : (∫ s in (1 : ℝ)..2, w s) = 1) :
    (∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ Y : ℝ, B ≤ Y ∧ 1 ≤ Y ∧
      average w boundaryScore Y < -rightConstant + ε) ↔ RiemannHypothesis := by
  rw [← cofinal_average_iff_RH hw.continuous hn hu]
  have hlim := average_rightScore_tendsto hw hl hr hu
  constructor
  · intro h ε hε B
    obtain ⟨b, hb⟩ := eventually_atTop.mp (hlim.eventually
      (gt_mem_nhds (by linarith : rightConstant < rightConstant + ε / 2)))
    obtain ⟨Y, hY, hY1, hbound⟩ := h (ε / 2) (half_pos hε) (max B b)
    refine ⟨Y, (le_max_left _ _).trans hY, hY1,?_⟩
    rw [average_eq_right_add_boundary hw.continuous hY1]
    linarith only [hb Y ((le_max_right _ _).trans hY), hbound]
  · intro h ε hε B
    obtain ⟨b, hb⟩ := eventually_atTop.mp (hlim.eventually
      (lt_mem_nhds (by linarith : rightConstant - ε / 2 < rightConstant)))
    obtain ⟨Y, hY, hY1, hfull⟩ := h (ε / 2) (half_pos hε) (max B b)
    refine ⟨Y, (le_max_left _ _).trans hY, hY1,?_⟩
    rw [average_eq_right_add_boundary hw.continuous hY1] at hfull
    linarith only [hb Y ((le_max_right _ _).trans hY), hfull]

/-- Every fixed horizontal-energy witness persists in the averaged left and
horizontal sides, after subtracting the explicit right-endpoint constant. -/
theorem eventually_boundary_gt_of_prefix {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hl : w 1 = 0) (hr : w 2 = 0) (hn : ∀ s ∈ Icc (1 : ℝ) 2, 0 ≤ w s)
    (hu : (∫ s in (1 : ℝ)..2, w s) = 1) {H b : ℝ}
    (hb : b < horizontalEnergy H / 2 - rightConstant) :
    ∀ᶠ Y : ℝ in atTop, b < average w boundaryScore Y := by
  obtain ⟨c, hbc, hc⟩ := exists_between (show b + rightConstant < horizontalEnergy H / 2 by linarith)
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    (eventually_prefixWitness_lt_scaled_contourResidual (A := 1) (by norm_num)
      ActualZeroReciprocalConstant.cutoff_one_empty hc)
  have hrsmall := (average_rightScore_tendsto hw hl hr hu).eventually
    (gt_mem_nhds (show rightConstant < c - b by linarith))
  filter_upwards [eventually_ge_atTop (max 1 B), hrsmall] with Y hY hright
  have hy := (le_max_left _ _).trans hY
  have hyp : 0 < Y := by linarith
  have hm : (fun s => w s * c) ≤ᵐ[volume.restrict (Icc (1 : ℝ) 2)] (fun s => w s * score (Y * s)) := by
    change ∀ᵐ s ∂volume.restrict (Icc (1 : ℝ) 2), w s * c ≤ w s * score (Y * s)
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [regular_ae hyp] with s hg hs
    have hstep : Y ≤ Y * s := by nlinarith [mul_nonneg hyp.le (sub_nonneg.mpr hs.1)]
    exact mul_le_mul_of_nonneg_left (hB _ ((le_max_right _ _).trans (hY.trans hstep)) (hg hs)).le (hn s hs)
  have hi := intervalIntegral.integral_mono_ae_restrict (by norm_num : (1 : ℝ) ≤ 2)
    ((hw.continuous.mul continuous_const).intervalIntegrable _ _) (score_integrable hw.continuous hy) hm
  change (∫ s in (1 : ℝ)..2, w s * c) ≤ average w score Y at hi
  rw [intervalIntegral.integral_mul_const, hu, one_mul] at hi
  rw [average_eq_right_add_boundary hw.continuous hy] at hi
  linarith only [hright, hi]

/-- Every regular fixed-height score is a lower bound on every later normalized window. -/
theorem fixed_score_le_average {w : ℝ → ℝ} (hw : Continuous w)
    (hn : ∀ s ∈ Icc (1 : ℝ) 2, 0 ≤ w s) (hu : (∫ s in (1 : ℝ)..2, w s) = 1)
    {S Y : ℝ} (hS : 1 ≤ S) (hSY : S ≤ Y)
    (hs : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ S) : score S ≤ average w score Y := by
  have hY := hS.trans hSY
  have hy : 0 < Y := by linarith
  have hm : (fun s => w s * score S) ≤ᵐ[volume.restrict (Icc (1 : ℝ) 2)]
      (fun s => w s * score (Y * s)) := by
    change ∀ᵐ s ∂volume.restrict (Icc (1 : ℝ) 2), w s * score S ≤ w s * score (Y * s)
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [regular_ae hy] with s hr hwin
    have ht : S ≤ Y * s := hSY.trans (by nlinarith [mul_nonneg hy.le (sub_nonneg.mpr hwin.1)])
    exact mul_le_mul_of_nonneg_left (scaled_contourResidual_descent
      (by norm_num : (0 : ℝ) < 1) hS ht ActualZeroReciprocalConstant.cutoff_one_empty hs
      (hr hwin)).2.1 (hn s hwin)
  have hi := intervalIntegral.integral_mono_ae_restrict (by norm_num : (1 : ℝ) ≤ 2)
    ((hw.mul continuous_const).intervalIntegrable _ _) (score_integrable hw hY) hm
  change (∫ s in (1 : ℝ)..2, w s * score S) ≤ average w score Y at hi
  rwa [intervalIntegral.integral_mul_const, hu, one_mul] at hi

/-- A global horizontal-energy upper bound controls every normalized dyadic detector. -/
theorem average_score_le_energyBound {w : ℝ → ℝ} (hw : Continuous w)
    (hn : ∀ s ∈ Icc (1 : ℝ) 2, 0 ≤ w s) (hu : (∫ s in (1 : ℝ)..2, w s) = 1)
    {Y L : ℝ} (hY : 1 ≤ Y) (hL : L ∈ upperBounds (Set.range horizontalEnergy)) :
    average w score Y ≤ L / 2 := by
  have hy : 0 < Y := by linarith
  have hm : (fun s => w s * score (Y * s)) ≤ᵐ[volume.restrict (Icc (1 : ℝ) 2)]
      (fun s => w s * (L / 2)) := by
    change ∀ᵐ s ∂volume.restrict (Icc (1 : ℝ) 2), w s * score (Y * s) ≤ w s * (L / 2)
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [regular_ae hy] with s hr hwin
    have ht : 1 ≤ Y * s := hY.trans (by nlinarith [mul_nonneg hy.le (sub_nonneg.mpr hwin.1)])
    have he := (scaled_contourResidual_descent (by norm_num : (0 : ℝ) < 1) ht le_rfl
      ActualZeroReciprocalConstant.cutoff_one_empty (hr hwin) (hr hwin)).2.2
    have hsup := hL (Set.mem_range_self (Y * s))
    exact mul_le_mul_of_nonneg_left (he.trans (by linarith)) (hn s hwin)
  have hi := intervalIntegral.integral_mono_ae_restrict (by norm_num : (1 : ℝ) ≤ 2)
    (score_integrable hw hY) ((hw.mul continuous_const).intervalIntegrable _ _) hm
  change average w score Y ≤ (∫ s in (1 : ℝ)..2, w s * (L / 2)) at hi
  rwa [intervalIntegral.integral_mul_const, hu, one_mul] at hi

/-- The signed boundary has a limit determined by the full horizontal energy when finite. -/
theorem average_boundary_tendsto_of_isLUB {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hl : w 1 = 0) (hr : w 2 = 0) (hn : ∀ s ∈ Icc (1 : ℝ) 2, 0 ≤ w s)
    (hu : (∫ s in (1 : ℝ)..2, w s) = 1) {L : ℝ} (hL : IsLUB (Set.range horizontalEnergy) L) :
    Tendsto (average w boundaryScore) atTop (𝓝 (L / 2 - rightConstant)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have h : ∃ H : ℝ, b < horizontalEnergy H / 2 - rightConstant := by
      by_contra! hc
      have hub : 2 * (b + rightConstant) ∈ upperBounds (Set.range horizontalEnergy) := by
        rintro _ ⟨H, rfl⟩
        linarith only [hc H]
      linarith only [hL.2 hub, hb]
    obtain ⟨H, hH⟩ := h
    exact eventually_boundary_gt_of_prefix hw hl hr hn hu hH
  · intro b hb
    have ht := (average_rightScore_tendsto hw hl hr hu).eventually
      (lt_mem_nhds (show L / 2 - b < rightConstant by linarith))
    filter_upwards [eventually_ge_atTop (1 : ℝ), ht] with Y hY hright
    have he := average_score_le_energyBound hw.continuous hn hu hY hL.1
    rw [average_eq_right_add_boundary hw.continuous hY] at he
    linarith only [hright, he]

theorem average_boundary_tendsto_of_unbounded {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hl : w 1 = 0) (hr : w 2 = 0) (hn : ∀ s ∈ Icc (1 : ℝ) 2, 0 ≤ w s)
    (hu : (∫ s in (1 : ℝ)..2, w s) = 1) (hU : ¬ BddAbove (Set.range horizontalEnergy)) :
    Tendsto (average w boundaryScore) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  have h : ∃ H : ℝ, b < horizontalEnergy H / 2 - rightConstant := by
    by_contra! hc
    apply hU
    refine ⟨2 * (b + rightConstant), ?_⟩
    rintro _ ⟨H, rfl⟩
    linarith only [hc H]
  obtain ⟨H, hH⟩ := h
  exact (eventually_boundary_gt_of_prefix hw hl hr hn hu hH).mono fun _ h => h.le

/-- The known prime certificate through 20.14 gives exact signed compensation
on every complete dyadic interval inside that range. -/
theorem boundary_eq_neg_right_through_1007_div_100 {w : ℝ → ℝ} (hw : Continuous w)
    {Y : ℝ} (hY : 1 ≤ Y) (hmax : Y ≤ 1007 / 100) :
    average w boundaryScore Y = - average w rightScore Y := by
  have hy : 0 < Y := by linarith
  have hfull : average w score Y = 0 := by
    unfold average
    calc
      _ = ∫ _ in (1 : ℝ)..2, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [regular_ae hy] with s hreg hm
        have hs : s ∈ Ioc (1 : ℝ) 2 := by simpa [uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hm
        have hT : 1 ≤ Y * s := by nlinarith [mul_nonneg hy.le (sub_nonneg.mpr hs.1.le)]
        have htop : Y * s ≤ 1007 / 50 := by nlinarith [mul_nonneg hy.le (sub_nonneg.mpr hs.2)]
        have hz : contourResidual 1 (Y * s) (Y * s)⁻¹ = 0 := by
          rw [contourResidual_eq (by norm_num) hT ActualZeroReciprocalConstant.cutoff_one_empty
            (hreg ⟨hs.1.le, hs.2⟩), realSum]
          refine Finset.sum_eq_zero fun ρ hρ => ?_
          obtain ⟨hz, hp, ht⟩ := mem_cutoff.mp hρ
          have hc := (XiEvenGridZeroWindow.simple_critical_through_1007_div_50 ⟨ρ, hz⟩
            (by simpa [abs_of_pos hp] using ht.trans htop)).2
          simp [show ρ.re = 1 / 2 from hc]
        simp only [score, hz, mul_zero]
      _ = 0 := by simp
  rw [average_eq_right_add_boundary hw hY] at hfull
  linarith

/-- An explicit normalized polynomial test on the integration interval [1,2]. -/
def quarticWindow (s : ℝ) : ℝ := 30 * ((s - 1) * (2 - s)) ^ 2

theorem quarticWindow_mass : (∫ s in (1 : ℝ)..2, quarticWindow s) = 1 := by
  let F := fun s : ℝ => 10 * (s - 1) ^ 3 - 15 * (s - 1) ^ 4 + 6 * (s - 1) ^ 5
  have hd (s : ℝ) : HasDerivAt F (quarticWindow s) s := by
    have h : HasDerivAt (fun t : ℝ => t - 1) 1 s := (hasDerivAt_id s).sub_const 1
    have hF := (((h.pow 3).const_mul 10).sub ((h.pow 4).const_mul 15)).add ((h.pow 5).const_mul 6)
    change HasDerivAt F _ s at hF
    convert hF using 1
    norm_num [quarticWindow] <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous quarticWindow by unfold quarticWindow; fun_prop).intervalIntegrable _ _)]
  norm_num [F]

theorem quartic_boundary_iff_RH :
    (∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ Y : ℝ, B ≤ Y ∧ 1 ≤ Y ∧
      average quarticWindow boundaryScore Y < -rightConstant + ε) ↔ RiemannHypothesis :=
  cofinal_boundary_iff_RH (by unfold quarticWindow;fun_prop)
    (by norm_num [quarticWindow]) (by norm_num [quarticWindow])
    (fun _ _ => by unfold quarticWindow;positivity) quarticWindow_mass

#print axioms fixed_score_le_average
#print axioms average_boundary_tendsto_of_isLUB
#print axioms average_boundary_tendsto_of_unbounded
#print axioms cofinal_boundary_iff_RH
#print axioms eventually_boundary_gt_of_prefix
#print axioms boundary_eq_neg_right_through_1007_div_100
end RiemannResearch.Analysis.DyadicReciprocalMellin
