import RiemannResearch.Analysis.MicroscopicSelbergDiagonal
import RiemannResearch.Analysis.ActualZeroWindowDiscrepancy
import RiemannResearch.Analysis.ActualZeroWindowCrossTerm
import RiemannResearch.Analysis.MontgomeryWindowVarianceCriterion
import RiemannResearch.Analysis.SelbergPrimeCubeIncrement
import RiemannResearch.RH.WeilExplicitFormula.Chebyshev

/-! # The endpoint and the gamma contribution to Selberg covariance

We keep the right-continuous count convention and the signed error from
the upper observation boundary. The monotonicity of the exact gamma drift
gives cancellation against the full Selberg polynomial. See the mixed
term in `RIEMANN_MICROSCOPIC_SELBERG_TRACE_20261125.md`.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
open ActualZeroOrdinate ActualZeroDiscrepancy ActualZeroWindowVariance OrdinateWindowVariance

private theorem poly_cont (s : Finset ℕ) : Continuous (polynomial s) := by
  unfold polynomial
  fun_prop

theorem abs_polynomial_le {Y : ℝ} (hY : 0 ≤ Y) (t : ℝ) :
    |polynomial (primeCutoff Y) t| ≤ 2 * Real.sqrt Y := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ n ∈ primeCutoff Y, (1 : ℝ) / Real.sqrt n := by
      apply Finset.sum_le_sum
      intro n hn
      rw [abs_mul, abs_neg, abs_inv, abs_of_nonneg (by positivity : 0 ≤ Real.pi * Real.sqrt n)]
      apply (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity :
        0 ≤ (Real.pi * Real.sqrt (n : ℝ))⁻¹)).trans
      rw [mul_one, one_div]
      have hn' : 0 < (n : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hn).2.pos
      rw [← one_div, ← one_div (Real.sqrt (n : ℝ))]
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn')
        (le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three]))
    _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊Y⌋₊, (1 : ℝ) / Real.sqrt n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ 2 * Real.sqrt ⌊Y⌋₊ := Cheb.sum_one_div_sqrt_le _
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le hY)) (by norm_num)

private theorem complete_pairing {T h : ℝ} (hT : 0 ≤ T) (hh : 0 ≤ h)
    (hlow : ∀ c : Copies T, h ≤ c.1.1.im) (s : Finset ℕ) :
    completeWindows T h s = (∫ t in (0 : ℝ)..T,
      actualWindowCount T h t * (polynomial s (t+h) - polynomial s t)) / T := by
  let f := fun t => polynomial s (t+h) - polynomial s t
  have hf : Continuous f := ((poly_cont s).comp (continuous_id.add continuous_const)).sub
    (poly_cont s)
  unfold completeWindows
  apply congrArg (fun z : ℝ => z / T)
  simp only [actualWindowCount, windowCount, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro c hc
    have hm := (actual_window_support T h hlow c hc).2
    have hl := sub_nonneg.mpr (hlow c)
    have he : Ioc 0 T ∩ Ioc (c.1.1.im - h) c.1.1.im = Ioc (c.1.1.im - h) c.1.1.im :=
      inter_eq_right.mpr (Ioc_subset_Ioc hl hm)
    rw [windowPulse, max_eq_right hl, min_eq_right hm, intervalIntegral.integral_of_le hT,
      intervalIntegral.integral_of_le (sub_le_self _ hh)]
    have hm' (t : ℝ) : pulse (c.1.1.im - h) c.1.1.im t * f t =
        (Ioc (c.1.1.im - h) c.1.1.im).indicator f t := by
      by_cases ht : t ∈ Ioc (c.1.1.im - h) c.1.1.im <;> simp [pulse, ht]
    change (∫ t in Ioc (c.1.1.im-h) c.1.1.im, f t) =
      ∫ t in Ioc 0 T, pulse (c.1.1.im - h) c.1.1.im t * f t
    simp_rw [hm']
    rw [setIntegral_indicator measurableSet_Ioc, he]
  · intro c _
    exact (windowPulse_integrable _ _ _).intervalIntegrable.mul_continuousOn hf.continuousOn

/-- Excess of the forward count over the count clipped at the top height. -/
def spill (T h t : ℝ) : ℝ :=
  (Ncount 0 (t+h) : ℝ) - (Ncount 0 (min T (t+h)) : ℝ)

private theorem spill_int (T h a b : ℝ) : IntervalIntegrable (spill T h) volume a b := by
  have h1 : Monotone (fun t : ℝ => (Ncount 0 (t+h) : ℝ)) :=
    count_monotone.comp (monotone_id.add_const h)
  have h2 : Monotone (fun t : ℝ => (Ncount 0 (min T (t+h)) : ℝ)) :=
    count_monotone.comp (monotone_const.min (monotone_id.add_const h))
  exact h1.intervalIntegrable.sub h2.intervalIntegrable

/-- The signed upper strip and the exact smooth increment are the only
differences between the mixed prime pairing and the complete windows. -/
theorem covariance_sub_complete {T h : ℝ} (hT : 0 ≤ T) (hh : 0 ≤ h) (hhT : h ≤ T)
    (hlow : ∀ c : Copies T, h ≤ c.1.1.im) (s : Finset ℕ) :
    incrementCovariance T h discrepancy (polynomial s) - completeWindows T h s =
      ((∫ t in T-h..T, spill T h t * (polynomial s (t+h) - polynomial s t)) -
       ∫ t in (0 : ℝ)..T, (polynomial s (t+h) - polynomial s t) *
        (smoothCount (t+h) - smoothCount t)) / T := by
  let f := fun t => polynomial s (t+h) - polynomial s t
  let g := fun t => smoothCount (t+h) - smoothCount t
  have hf : Continuous f := ((poly_cont s).comp (continuous_id.add continuous_const)).sub
    (poly_cont s)
  have hg : Continuous g := (smoothCount_continuous.comp
    (continuous_id.add continuous_const)).sub smoothCount_continuous
  have hi (a b : ℝ) := (spill_int T h a b).mul_continuousOn hf.continuousOn
  have h0 : (∫ t in (0 : ℝ)..T-h, spill T h t * f t) = 0 := by
    refine Eq.trans ?_ (intervalIntegral.integral_zero (a := (0 : ℝ)) (b := T-h) (μ := volume))
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (sub_nonneg.mpr hhT)] at ht
    simp [spill, min_eq_right (show t+h ≤ T by linarith [ht.2])]
  have he : (∫ t in (0 : ℝ)..T, spill T h t * f t) =
      ∫ t in T-h..T, spill T h t * f t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (T-h)) (hi (T-h) T), h0,
      zero_add]
  have hd : IntervalIntegrable (fun t : ℝ => discrepancy (t+h) - discrepancy t)
      volume 0 T :=
    (show IntervalIntegrable (fun t : ℝ => discrepancy (t+h)) volume 0 T by
      simpa only [sub_self, add_sub_cancel_right] using
        (discrepancy_intervalIntegrable h (T+h)).comp_add_right h).sub
        (discrepancy_intervalIntegrable 0 T)
  have hw : IntervalIntegrable (actualWindowCount T h) volume 0 T :=
    (windowCount_integrable _ _ _ _).intervalIntegrable
  have hfg : IntervalIntegrable (fun t => f t * g t) volume 0 T :=
    (hf.mul hg).intervalIntegrable _ _
  rw [complete_pairing hT hh hlow, incrementCovariance, ← sub_div, ← he,
    ← intervalIntegral.integral_sub (hd.mul_continuousOn hf.continuousOn)
      (hw.mul_continuousOn hf.continuousOn),
    ← intervalIntegral.integral_sub (hi 0 T) hfg]
  apply congrArg (fun z : ℝ => z / T)
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
  apply integral_congr_ae
  refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
  filter_upwards [ae_actualWindowCount_eq_count_min T h] with t hcount ht
  have hm : t ≤ min T (t+h) := le_min ht.2 (by linarith)
  have heq : (Ncount 0 (min T (t+h)) : ℝ) = (Ncount 0 t : ℝ) +
      (Ncount t (min T (t+h)) : ℝ) := by exact_mod_cast Ncount_add ht.1.le hm
  dsimp only [f, g, discrepancy, spill]
  rw [hcount ht, heq]
  ring

private theorem smooth_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
      ∀ t ∈ Icc 0 T, |smoothCount (t+h) - smoothCount t| ≤ C * Real.log T := by
  obtain ⟨K, hK, hk⟩ := RvM.mu_le_log gammaFacts
  let C := max 1 (2 * K)
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with T hT hlog
  intro h hh hh1 t ht
  have hs : Real.log (T + 4) ≤ 2 * Real.log T := by
    rw [two_mul, ← Real.log_mul (by linarith : T ≠ 0) (by linarith : T ≠ 0)]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have hg := gammaWindowDrift_monotoneOn hh 0
  simp only [sub_zero] at hg
  have ha : -h ≤ ∫ u in (0 : ℝ)..h, mu u := by
    have hle := intervalIntegral.integral_mono_on (μ := volume) hh
      (f := fun _ : ℝ => -1) intervalIntegrable_const
      ((RvM.mu_continuous gammaFacts).intervalIntegrable 0 h)
      (fun u _ => MuFields.neg_one_lt_mu_zero.le.trans (MuFields.mu_zero_le u))
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_neg_one] using hle
  have hupper : |∫ u in T..T + h, mu u| ≤ K * Real.log (T + 4) * h := by
    have he := intervalIntegral.norm_integral_le_of_norm_le_const (a := T) (b := T + h)
      (f := mu) (C := K * Real.log (T + 4)) (fun u hu => by
        rw [uIoc_of_le (by linarith : T ≤ T + h)] at hu
        rw [Real.norm_eq_abs]
        exact (hk u (by linarith [hu.1])).trans
          (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith [hu.1])
            (by linarith [hu.2])) (by linarith)))
    simpa only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hh] using he
  rw [smoothCount_sub, abs_le]
  constructor
  · have hlo := hg (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr ht.1) ht.1
    simp only [zero_add] at hlo
    linarith only [ha, hlo, hh1, one_le_mul_of_one_le_of_one_le hC hlog]
  · apply (hg (mem_Ici.mpr ht.1) (mem_Ici.mpr (ht.1.trans ht.2)) ht.2).trans
    apply (abs_le.mp hupper).2.trans
    calc
      _ ≤ K * (2 * Real.log T) * 1 := by
        have := Real.log_nonneg (show 1 ≤ T + 4 by linarith)
        gcongr
      _ = (2 * K) * Real.log T := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

private theorem spill_bound :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ T : ℝ, 4 ≤ T → ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
      ∀ t ∈ Icc (T-h) T, |spill T h t| ≤ A * Real.log T := by
  obtain ⟨A, hA, ha⟩ := local_zero_count
  refine ⟨2*A, by linarith, ?_⟩
  intro T hT h hh hh1 t ht
  have ht0 : 0 ≤ T := by linarith
  have ht1 : T ≤ t+h := by linarith [ht.1]
  have he : (Ncount 0 (t+h) : ℝ) = (Ncount 0 T : ℝ) + (Ncount T (t+h) : ℝ) := by
    exact_mod_cast Ncount_add ht0 ht1
  rw [spill, min_eq_left ht1, he, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg _)]
  have hs : Real.log (T + 3) ≤ 2 * Real.log T := by
    rw [two_mul, ← Real.log_mul (by linarith : T ≠ 0) (by linarith : T ≠ 0)]
    exact Real.log_le_log (by linarith) (by nlinarith)
  calc
    _ ≤ (Ncount T (T+1) : ℝ) := by
      exact_mod_cast Ncount_mono (a := T) (c := T) (b := t+h) (d := T+1) le_rfl
        (by linarith [ht.2])
    _ ≤ A * Real.log (T + 3) := by simpa [abs_of_nonneg ht0] using ha T
    _ ≤ A * (2 * Real.log T) := mul_le_mul_of_nonneg_left hs (by linarith)
    _ = _ := by ring

/-- One threshold in T works for every cutoff and all widths with sufficiently
small physical shift. Neither D nor the permitted shift depends on q. -/
theorem covariance_endpoint_uniform :
    ∃ D > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ T : ℝ in atTop,
      ∀ q : ℝ, 0 < q → shift T q ≤ δ → ∀ Y : ℝ, 0 ≤ Y → Y ≤ 2*T →
      |incrementCovariance T (shift T q) discrepancy (polynomial (primeCutoff Y)) -
        completeWindows T (shift T q) (primeCutoff Y)| ≤ D * q / Real.sqrt T := by
  obtain ⟨A, hA, hspill⟩ := spill_bound
  obtain ⟨K, hK, hsm⟩ := smooth_bound
  obtain ⟨d, hd, hlow⟩ := MontgomeryPositiveGap.exists_ordinate_floor
  let D := (4*A + 8*K) * Real.sqrt 2 * (2 * Real.pi)
  have ha := zero_lt_one.trans_le hA
  have hk := zero_lt_one.trans_le hK
  refine ⟨D, by dsimp [D]; positivity, min d 1, lt_min hd zero_lt_one, ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℝ), hsm] with T hT hsmT
  intro q hq hqδ Y hY hYT
  obtain ⟨hfloor, h1⟩ := le_min_iff.mp hqδ
  let h := shift T q
  let s := primeCutoff Y
  have ht : 0 < T := by linarith
  have hl := Real.log_pos (show 1 < T by linarith)
  have hh : 0 ≤ h := by dsimp [h, shift]; positivity
  have hh1 : h ≤ 1 := h1
  have hhT : h ≤ T := hh1.trans (by linarith)
  let M := 2 * Real.sqrt (2*T)
  have hM (t : ℝ) : |polynomial s t| ≤ M :=
    (abs_polynomial_le hY t).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt hYT) (by norm_num))
  let g := fun t => smoothCount (t+h) - smoothCount t
  have hg : Continuous g := (smoothCount_continuous.comp
    (continuous_id.add continuous_const)).sub smoothCount_continuous
  have hmono : MonotoneOn g (Icc 0 T) := by
    have hm := gammaWindowDrift_monotoneOn hh 0
    simp only [sub_zero, ← smoothCount_sub] at hm
    exact hm.mono (fun _ hmem => hmem.1)
  have hg' := abs_integral_increment_mul_le (polynomial s) g hh hhT
    (fun a b => (poly_cont s).intervalIntegrable a b) hg hmono
    (fun t _ => hM t) (hsmT h hh hh1)
  have hb : |∫ t in T-h..T, spill T h t * (polynomial s (t+h) - polynomial s t)| ≤
      A * Real.log T * (M+M) * h := by
    have hv := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := T-h) (b := T) (C := A * Real.log T * (M+M))
      (f := fun t => spill T h t * (polynomial s (t+h) - polynomial s t)) (by
        intro t hu
        rw [uIoc_of_le (sub_le_self T hh)] at hu
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hspill T hT h hh hh1 t ⟨hu.1.le, hu.2⟩)
          ((abs_sub _ _).trans (add_le_add (hM _) (hM _))) (abs_nonneg _) (by positivity))
    simpa only [Real.norm_eq_abs, show T - (T - h) = h by ring, abs_of_nonneg hh] using hv
  rw [covariance_sub_complete ht.le hh hhT (fun c => hfloor.trans (hlow T c)), abs_div,
    abs_of_pos ht]
  apply (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hb hg')) ht.le).trans_eq
  have hs := Real.sq_sqrt ht.le
  have hp := Real.sqrt_pos.mpr ht
  dsimp [M, h, shift, D]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [hl.ne', ht.ne', hp.ne', Real.pi_ne_zero]
  rw [hs]
  ring

/-- O(T^(-1/2)) control uniformly up to the full prime cutoff for each fixed width. -/
theorem covariance_endpoint_rate {q : ℝ} (hq : 0 < q) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ T : ℝ in atTop, ∀ Y : ℝ, 0 ≤ Y → Y ≤ 2*T →
      |incrementCovariance T (shift T q) discrepancy (polynomial (primeCutoff Y)) -
        completeWindows T (shift T q) (primeCutoff Y)| ≤ D / Real.sqrt T := by
  obtain ⟨D, hD, δ, hδ, hb⟩ := covariance_endpoint_uniform
  refine ⟨D*q, by positivity, ?_⟩
  filter_upwards [hb, (shift_tendsto_zero q).eventually (gt_mem_nhds hδ)] with T h hs
  exact h q hq hs.le

theorem covariance_endpoint_tendsto {Y : ℝ → ℝ}
    (hY : ∀ᶠ T : ℝ in atTop, 0 ≤ Y T ∧ Y T ≤ 2*T) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun T : ℝ => incrementCovariance T (shift T q) discrepancy
        (polynomial (primeCutoff (Y T))) - completeWindows T (shift T q) (primeCutoff (Y T)))
      atTop (𝓝 0) := by
  obtain ⟨D, _, h⟩ := covariance_endpoint_rate hq
  apply squeeze_zero_norm' _ (Real.tendsto_sqrt_atTop.const_div_atTop D)
  filter_upwards [h, hY] with T ht hy
  rw [Real.norm_eq_abs]
  exact ht (Y T) hy.1 hy.2

theorem full_covariance_endpoint_tendsto {q : ℝ} (hq : 0 < q) :
    Tendsto (fun T : ℝ => incrementCovariance T (shift T q) discrepancy
        (polynomial (primeCutoff (2*T))) - completeWindows T (shift T q) (primeCutoff (2*T)))
      atTop (𝓝 0) := by
  apply covariance_endpoint_tendsto (Y := fun T => 2*T) _ hq
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  exact ⟨by linarith, le_rfl⟩

end RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
