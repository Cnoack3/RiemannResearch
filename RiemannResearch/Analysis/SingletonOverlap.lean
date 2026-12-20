import RiemannResearch.Analysis.CentralStripWindowCrowding

/-! # Exactly one occurrence in a translated zeta window

The window uses the full positive zero multiset. The convention for a pulse is
open on the left and closed on the right in the starting height. The other
half-open convention changes the indicator on a finite set.
-/
noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.SingletonOverlap
open ActualZeroOrdinate ActualZeroWindowVariance OrdinateWindowVariance
open ActualZeroCollisionCertificate OrdinateCollisionCertificate
open MontgomeryPositiveGap MicroscopicCountTail ZeroDPPCorrelation PrimeCountingWindow

def starts (T h : ℝ) : Set ℝ := {t | actualWindowCount T h t = 1}

def probability (T : ℝ) : ℝ :=
  volume.real (starts T (1 / unfoldingScale T)) / T

theorem starts_measurable (T h : ℝ) : MeasurableSet (starts T h) := by
  have hm : Measurable (actualWindowCount T h) := by
    apply Finset.measurable_sum
    intro i _
    exact measurable_const.indicator measurableSet_Ioc
  exact measurableSet_eq_fun hm measurable_const

theorem starts_subset (T h : ℝ) : starts T h ⊆ Ioc 0 T := by
  intro t ht
  by_contra hn
  have H := windowCount_mul_support (Finset.univ : Finset (Copies T)) (copyOrdinate T) T h t
  rw [pulse, Set.indicator_of_notMem hn, mul_zero] at H
  change actualWindowCount T h t = 1 at ht
  change 0 = actualWindowCount T h t at H
  exact zero_ne_one (H.trans ht)

theorem starts_integrable (T h : ℝ) :
    Integrable ((starts T h).indicator (fun _ : ℝ => (1:ℝ))) := by
  apply (integrable_indicator_iff (starts_measurable T h)).2
  exact integrableOn_const (ne_top_of_le_ne_top
    (measure_Ioc_lt_top : volume (Ioc 0 T) < ⊤).ne (measure_mono (starts_subset T h)))

/-- The exact nonnegative correction is zero on counts zero, one, and two. -/
def surplus (T h t : ℝ) : ℝ :=
  (starts T h).indicator (fun _ => (1:ℝ)) t -
  (2 * actualWindowCount T h t - actualWindowCount T h t ^ 2)

theorem surplus_nonneg (T h t : ℝ) : 0 ≤ surplus T h t := by
  unfold surplus
  by_cases ht : t ∈ starts T h
  · rw [Set.indicator_of_mem ht, show actualWindowCount T h t = 1 from ht]
    norm_num
  rw [Set.indicator_of_notMem ht, actualWindowCount_eq_card]
  have hn : translatedWindowCard T h t ≠ 1 := by
    intro he
    apply ht
    change actualWindowCount T h t = 1
    rw [actualWindowCount_eq_card, he, Nat.cast_one]
  rcases Nat.eq_zero_or_pos (translatedWindowCard T h t) with h0 | hpos
  · simp [h0]
  have hlo : (2:ℝ) ≤ translatedWindowCard T h t := by
    exact_mod_cast (show 2 ≤ translatedWindowCard T h t by omega)
  nlinarith only [hlo]

theorem surplus_integrable (T h : ℝ) : Integrable (surplus T h) := by
  have h1 : Integrable (actualWindowCount T h) := windowCount_integrable _ _ _ _
  have h2 : Integrable (fun t => actualWindowCount T h t ^ 2) := windowCount_sq_integrable _ _ _ _
  exact (starts_integrable T h).sub ((h1.const_mul 2).sub h2)

theorem exact_overlap (T h : ℝ) (hh : 0 ≤ h)
    (hb : ∀ c : Copies T, h ≤ c.1.1.im) :
    volume.real (starts T h) =
      2 * ((Ncount 0 T : ℝ) * h) -
      (∑ i : Copies T, ∑ j : Copies T, max (h - |i.1.1.im - j.1.1.im|) 0) +
      ∫ t, surplus T h t := by
  have h1 : Integrable (actualWindowCount T h) := windowCount_integrable _ _ _ _
  have h2 : Integrable (fun t => actualWindowCount T h t ^ 2) := windowCount_sq_integrable _ _ _ _
  unfold surplus
  have hdiff : Integrable (fun t => 2 * actualWindowCount T h t - actualWindowCount T h t ^ 2) :=
    (h1.const_mul 2).sub h2
  rw [integral_sub (starts_integrable T h) hdiff,
      integral_sub (h1.const_mul 2) h2, integral_const_mul,
      integral_indicator_const _ (starts_measurable T h), smul_eq_mul, mul_one,
      integral_actualWindowCount T h hh hb, integral_actualWindowCount_sq T h hb]
  ring

/-- Sum over *all* ordered labels, including the self-pairs. Use the usual
Montgomery weight and normalize by the Riemann--von Mangoldt main term. -/
def reading (F : ℝ → ℝ) (T : ℝ) : ℝ :=
  (∑ i : Copies T, ∑ j : Copies T,
    let d := i.1.1.im - j.1.1.im
    4 / (4 + d^2) * F (unfoldingScale T * d)) / (T * unfoldingScale T)

theorem triangle_term {F : ℝ → ℝ} (hf : ∀ x, max (1 - |x|) 0 ≤ F x)
    {L : ℝ} (hl : 0 < L) (d : ℝ) :
    max (1 / L - |d|) 0 * L ≤
      (1 + (1 / L)^2 / 4) * (4 / (4 + d^2) * F (L*d)) := by
  have hp := (le_max_right _ _).trans (hf (L*d))
  have hc : 0 < 4 + d^2 := by positivity
  rcases le_total (1/L) |d| with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), zero_mul]
    positivity
  have hf' := (le_max_left _ _).trans (hf (L*d))
  rw [abs_mul, abs_of_pos hl] at hf'
  have hs : d^2 ≤ (1/L)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg d) h 2
  have hw : 1 ≤ (1 + (1/L)^2/4) * (4 / (4+d^2)) := by
    rw [← mul_div_assoc, le_div_iff₀ hc]
    linarith
  rw [max_eq_left (sub_nonneg.mpr h), sub_mul, div_mul_cancel₀ _ hl.ne', mul_comm |d|,
    ← mul_assoc]
  exact hf'.trans (le_mul_of_one_le_left hp hw)

theorem lower_reading {F : ℝ → ℝ} (hf : ∀ x, max (1 - |x|) 0 ≤ F x) :
    ∀ᶠ T : ℝ in atTop,
      2 * ((Ncount 0 T : ℝ) / (T * unfoldingScale T)) -
        (1 + (1 / unfoldingScale T)^2 / 4) * reading F T ≤ probability T := by
  filter_upwards [eventually_supported_width 1, eventually_gt_atTop (1 : ℝ)] with T hw hT
  have h0 := zero_lt_one.trans hT
  have hl : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  obtain ⟨hh,hb⟩ := hw 1 zero_le_one le_rfl
  change 0 ≤ 1 / unfoldingScale T at hh
  change ∀ c : Copies T, 1 / unfoldingScale T ≤ c.1.1.im at hb
  unfold probability
  rw [exact_overlap _ _ hh hb]
  have hs : 0 ≤ ∫ t, surplus T (1 / unfoldingScale T) t :=
    integral_nonneg (fun t => surplus_nonneg _ _ t)
  have ht :
      (∑ i : Copies T, ∑ j : Copies T,
        max (1 / unfoldingScale T - |i.1.1.im - j.1.1.im|) 0) / T ≤
        (1 + (1 / unfoldingScale T)^2 / 4) * reading F T := by
    unfold reading
    rw [← mul_div_assoc, div_le_div_iff₀ h0 (mul_pos h0 hl)]
    rw [mul_comm T (unfoldingScale T), ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ h0.le
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => triangle_term hf hl _
  rw [add_div, sub_div, show 2 * ((Ncount 0 T : ℝ) * (1 / unfoldingScale T)) / T =
    2 * ((Ncount 0 T : ℝ) / (T * unfoldingScale T)) by field_simp]
  linarith only [ht,div_nonneg hs h0.le]

/-- Only a one-sided asymptotic estimate is needed. -/
def ReadingUpper (F : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ B : ℝ, C < B → ∀ᶠ T : ℝ in atTop, reading F T ≤ B

theorem reading_upper_of_limit {F : ℝ → ℝ} {C : ℝ}
    (hm : Tendsto (reading F) atTop (𝓝 C)) : ReadingUpper F C :=
  fun _ h => (hm.eventually (gt_mem_nhds h)).mono fun _ h' => le_of_lt h'

theorem singleton_liminf_of_upper {F : ℝ → ℝ} {C : ℝ}
    (hf : ∀ x, max (1 - |x|) 0 ≤ F x)
    (hm : ReadingUpper F C) :
    2 - C ≤ liminf probability atTop := by
  have hcount : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / (T * unfoldingScale T)) atTop
      (𝓝 1) := by
    simpa only [unfoldingScale, mul_div_assoc] using tendsto_count_div_mainTerm
  have hs : Tendsto (fun T : ℝ => 1 / unfoldingScale T) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.atTop_div_const (by positivity))
  have hu : ∀ᶠ T : ℝ in atTop, probability T ≤ 1 := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    apply (div_le_one hT).2
    have he := ENNReal.toReal_mono (measure_Ioc_lt_top : volume (Ioc 0 T) < ⊤).ne
      (measure_mono (starts_subset T (1 / unfoldingScale T)))
    change volume.real _ ≤ volume.real (Ioc 0 T) at he
    rwa [Real.volume_real_Ioc,sub_zero,max_eq_left hT.le] at he
  have hd : IsBoundedUnder (· ≥ ·) atTop probability := by
    apply isBoundedUnder_of_eventually_ge (a := (0:ℝ))
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    exact div_nonneg ENNReal.toReal_nonneg hT.le
  apply (le_liminf_iff (isCoboundedUnder_ge_of_eventually_le atTop hu) hd).2
  intro y hy
  obtain ⟨B,hB,hBy⟩ := exists_between (show C < 2 - y by linarith)
  have hconv := (hcount.const_mul 2).sub
    (((tendsto_const_nhds (x := (1:ℝ))).add ((hs.pow 2).div_const 4)).mul
      (tendsto_const_nhds (x := B)))
  simp only [mul_one, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero, one_mul] at hconv
  have hy' : y < 2 - B := by linarith
  filter_upwards [lower_reading hf, hconv.eventually (lt_mem_nhds hy'), hm B hB] with T hp hl hu'
  apply lt_of_lt_of_le _ hp
  exact lt_of_lt_of_le hl (sub_le_sub_left (mul_le_mul_of_nonneg_left hu'
    (show 0 ≤ 1 + (1 / unfoldingScale T)^2 / 4 by positivity)) _)

theorem singleton_liminf {F : ℝ → ℝ} {C : ℝ}
    (hf : ∀ x, max (1 - |x|) 0 ≤ F x)
    (hm : Tendsto (reading F) atTop (𝓝 C)) :
    2 - C ≤ liminf probability atTop :=
  singleton_liminf_of_upper hf (reading_upper_of_limit hm)

end RiemannResearch.Analysis.SingletonOverlap
