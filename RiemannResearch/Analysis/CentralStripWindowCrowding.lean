import RiemannResearch.Analysis.InghamCollisionStrip
import RiemannResearch.Analysis.SelbergPackedFourthMoment
import RiemannResearch.Analysis.StripWindowTies
import RiemannResearch.Analysis.ActualZeroCollisionDensity
import Mathlib.Order.LiminfLimsup

/-! # Short windows containing two actual central-strip occurrences

The probability is Lebesgue measure of the admissible starting heights divided
by the cutoff. Copies of a zero are counted separately. The prime counting
window of `LandauPrimeCountingWindow` gives an exact representation after
subtracting exterior occurrences. Goldston--Lee--Schettler--Suriajaya,
https://arxiv.org/abs/2503.15449, Section 7, supplies the HMH terminology.
Arias de Reyna--Rodgers, https://arxiv.org/abs/2311.13441, Corollary 35,
records the published microscopic moment bound. -/

noncomputable section

open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimeCountingWindow

open ActualZeroOrdinate ActualZeroWindowVariance OrdinateWindowVariance
open ActualZeroCollisionCertificate OrdinateCollisionCertificate
open MontgomeryPositiveGap MicroscopicCountTail ZeroDPPCorrelation

/-- Starting heights whose window contains at least two occurrence labels in S. -/
def crowdedStarts (T h : ℝ) (S : Finset (Copies T)) : Set ℝ :=
  {t | 1 < windowCount S (copyOrdinate T) T h t}

/-- The physical width is s mean spacings. The central strip has half-width
3 log log T / log T in the real coordinate. -/
def centralCrowdingProbability (T s : ℝ) : ℝ :=
  volume.real (crowdedStarts T (s / unfoldingScale T)
    (centralStrip T (3 * Real.log (Real.log T)))) / T

private theorem strip_count_bounds (T h t : ℝ) (S : Finset (Copies T)) :
    0 ≤ windowCount S (copyOrdinate T) T h t ∧
    windowCount S (copyOrdinate T) T h t ≤ actualWindowCount T h t := by
  classical
  have hp (c : Copies T) : 0 ≤ windowPulse T h (copyOrdinate T c) t := by
    unfold windowPulse pulse Set.indicator
    split_ifs <;> norm_num
  exact ⟨Finset.sum_nonneg (fun i _ => hp i),
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => hp i)⟩

private theorem crowdedStarts_measurable (T h : ℝ) (S : Finset (Copies T)) :
    MeasurableSet (crowdedStarts T h S) := by
  apply measurableSet_lt measurable_const
  apply Finset.measurable_sum
  intro i _
  exact measurable_const.indicator measurableSet_Ioc

theorem crowdedStarts_subset (T h : ℝ) (S : Finset (Copies T)) :
    crowdedStarts T h S ⊆ Ioc 0 T := by
  intro t ht
  by_contra hn
  have hs := windowCount_mul_support S (copyOrdinate T) T h t
  rw [pulse, Set.indicator_of_notMem hn, mul_zero] at hs
  change 1 < windowCount S (copyOrdinate T) T h t at ht
  linarith

private theorem crowdedIndicator_integrable (T h : ℝ) (S : Finset (Copies T)) :
    Integrable ((crowdedStarts T h S).indicator (fun _ : ℝ => (1 : ℝ))) := by
  apply (integrable_indicator_iff (crowdedStarts_measurable T h S)).2
  exact integrableOn_const (ne_top_of_le_ne_top
    (measure_Ioc_lt_top : volume (Ioc 0 T) < ⊤).ne (measure_mono (crowdedStarts_subset T h S)))

/-- The complete prime-contour count retains the self pairs, close pairs and
tied pairs alike. Subtracting the complementary window selects exactly S. -/
theorem restricted_window_eq_prime_sub_exterior_ae {A : ℝ} (hA : 0 < A)
    (hbase : cutoff A = ∅) (T : ℝ) {h : ℝ} (hh : 0 ≤ h) (S : Finset (Copies T)) :
    ∀ᵐ t : ℝ, windowCount S (copyOrdinate T) T h t =
      primeWindow A T h t - windowCount (Finset.univ \ S) (copyOrdinate T) T h t := by
  classical
  filter_upwards [primeWindow_eq_actual_ae hA hbase T hh] with t he
  rw [he]
  have hs := Finset.sum_sdiff (f := fun i : Copies T => windowPulse T h (copyOrdinate T i) t)
    (Finset.subset_univ S)
  change _ = (∑ i : Copies T, windowPulse T h (copyOrdinate T i) t) - _
  unfold windowCount
  linarith only [hs]

/-- Two labels consume at least two units of window mass. -/
theorem twice_crowded_mass_le_count_width (T h : ℝ) (S : Finset (Copies T))
    (hh : 0 ≤ h) (hbelow : ∀ c : Copies T, h ≤ c.1.1.im) :
    2 * volume.real (crowdedStarts T h S) ≤ (S.card : ℝ) * h := by
  classical
  let U := crowdedStarts T h S
  let W := windowCount S (copyOrdinate T) T h
  have hsmall (t : ℝ) : 2 * U.indicator (fun _ : ℝ => (1 : ℝ)) t ≤ W t := by
    by_cases ht : t ∈ U
    · rw [Set.indicator_of_mem ht, mul_one]
      let cards := S.filter fun i =>
        t ∈ Ioc (max 0 (copyOrdinate T i - h)) (min T (copyOrdinate T i))
      have hw : W t = (cards.card : ℝ) := by
        simp [W, cards, windowCount, windowPulse, pulse, Set.indicator, Finset.sum_boole]
      change 1 < W t at ht
      rw [hw] at ht ⊢
      exact_mod_cast (show 2 ≤ cards.card by exact_mod_cast ht)
    · rw [Set.indicator_of_notMem ht, mul_zero]
      exact (strip_count_bounds T h t S).1
  have hi := integral_mono ((crowdedIndicator_integrable T h S).const_mul 2)
    (windowCount_integrable S (copyOrdinate T) T h) hsmall
  change (∫ t : ℝ, 2 * (crowdedStarts T h S).indicator (fun _ : ℝ => (1 : ℝ)) t) ≤
    ∫ t : ℝ, windowCount S (copyOrdinate T) T h t at hi
  rw [integral_const_mul, integral_indicator_const (1 : ℝ) (crowdedStarts_measurable T h S),
    smul_eq_mul, mul_one, integral_windowCount_of_supported S (copyOrdinate T) T h hh
      (fun i _ => ⟨hbelow i, (mem_cutoff.mp i.1.2).2.2⟩)] at hi
  exact hi

/-- Any crowded subwindow consumes at least two ordered distinct-label pairs
in the complete window. This counts tied and unequal locations. -/
theorem twice_crowded_mass_le_factorial_integral (T h : ℝ) (S : Finset (Copies T)) :
    2 * volume.real (crowdedStarts T h S) ≤
      (∫ t : ℝ, actualWindowCount T h t ^ 2) - ∫ t : ℝ, actualWindowCount T h t := by
  let U := crowdedStarts T h S
  let K := actualWindowCount T h
  have hp (t : ℝ) : 2 * U.indicator (fun _ : ℝ => (1 : ℝ)) t ≤ K t ^ 2 - K t := by
    have hk : K t = (translatedWindowCard T h t : ℝ) := actualWindowCount_eq_card T h t
    by_cases ht : t ∈ U
    · rw [Set.indicator_of_mem ht, mul_one]
      have hgt : 1 < K t := lt_of_lt_of_le ht (strip_count_bounds T h t S).2
      have hn : 1 < translatedWindowCard T h t := by exact_mod_cast hk ▸ hgt
      have htwo : 2 ≤ K t := hk ▸ (by exact_mod_cast (show 2 ≤ translatedWindowCard T h t from hn))
      nlinarith [mul_nonneg (sub_nonneg.mpr htwo) (by linarith : 0 ≤ K t + 1)]
    · rw [Set.indicator_of_notMem ht, mul_zero, hk]
      rcases Nat.eq_zero_or_pos (translatedWindowCard T h t) with hz | hz
      · simp [hz]
      · have hn : (1 : ℝ) ≤ translatedWindowCard T h t := by exact_mod_cast hz
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ translatedWindowCard T h t)
          (sub_nonneg.mpr hn)]
  have h1 : Integrable K := windowCount_integrable _ _ _ _
  have h2 : Integrable (fun t => K t ^ 2) := windowCount_sq_integrable _ _ _ _
  have hi := integral_mono ((crowdedIndicator_integrable T h S).const_mul 2) (h2.sub h1) hp
  change (∫ t : ℝ, 2 * U.indicator (fun _ : ℝ => (1 : ℝ)) t) ≤ ∫ t : ℝ, K t ^ 2 - K t at hi
  dsimp only [U] at hi
  rw [integral_const_mul, integral_indicator_const (1 : ℝ) (crowdedStarts_measurable T h S),
    smul_eq_mul, mul_one, integral_sub h2 h1] at hi
  exact hi

/-- The parameterized second/fourth moment comparison is valid at the physical
cutoff, before any asymptotic estimate. -/
theorem restricted_factorial_le_fourth_and_crowding (T h : ℝ) (S : Finset (Copies T))
    {a : ℝ} (ha : 0 ≤ a) :
    (2 * a) * (∫ t : ℝ, let W := windowCount S (copyOrdinate T) T h t; W * (W - 1)) ≤
      a^2 * (∫ t : ℝ, actualWindowCount T h t ^ 4) + volume.real (crowdedStarts T h S) := by
  let W := windowCount S (copyOrdinate T) T h
  let U := crowdedStarts T h S
  let K := actualWindowCount T h
  have hf : Integrable (fun t : ℝ => W t * (W t - 1)) := by
    have h1 := windowCount_integrable S (copyOrdinate T) T h
    have h2 := windowCount_sq_integrable S (copyOrdinate T) T h
    convert h2.sub h1 using 1
    funext t
    dsimp [W, Pi.sub_apply]
    ring
  have hk := actual_fourth_integrable T h
  have hu := crowdedIndicator_integrable T h S
  have H := integral_mono (hf.const_mul (2*a)) ((hk.const_mul (a^2)).add hu) (fun t => by
    change (2*a) * (W t * (W t - 1)) ≤ a^2 * (K t)^4 + U.indicator (fun _ => (1:ℝ)) t
    have hb := strip_count_bounds T h t S
    change 0 ≤ W t ∧ W t ≤ K t at hb
    by_cases ht : t ∈ U
    · rw [Set.indicator_of_mem ht]
      have hsq := mul_self_le_mul_self hb.1 hb.2
      have hfact : W t * (W t - 1) ≤ (K t)^2 := by nlinarith only [hsq, hb.1]
      have hlin := mul_le_mul_of_nonneg_left hfact (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha)
      nlinarith only [hlin, sq_nonneg (a*(K t)^2-1)]
    · rw [Set.indicator_of_notMem ht, add_zero]
      change ¬ 1 < W t at ht
      have hneg := mul_nonpos_of_nonneg_of_nonpos hb.1 (sub_nonpos.mpr (le_of_not_gt ht))
      exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) ha) hneg).trans
        (mul_nonneg (sq_nonneg _) (by positivity)))
  change (∫ t : ℝ, (2*a) * (W t*(W t-1))) ≤
    ∫ t : ℝ, a^2*(K t)^4 + U.indicator (fun _ => (1:ℝ)) t at H
  rw [integral_const_mul, integral_add (hk.const_mul (a^2)) hu, integral_const_mul,
    integral_indicator_const (1 : ℝ) (crowdedStarts_measurable T h S), smul_eq_mul,
    mul_one] at H
  exact H

theorem eventually_central_crowding_first_moment :
    ∀ᶠ T : ℝ in atTop, ∀ s : ℝ, 0 < s → s ≤ 1 →
      centralCrowdingProbability T s ≤ (s/2) * ((Ncount 0 T : ℝ) / (T * unfoldingScale T)) := by
  filter_upwards [eventually_supported_width 1, eventually_gt_atTop (1 : ℝ)]
    with T hwidth hT s hs hs1
  let S := centralStrip T (3 * Real.log (Real.log T))
  have hL : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  have ht : 0 < T := zero_lt_one.trans hT
  obtain ⟨hh, hb⟩ := hwidth s hs.le hs1
  have h := twice_crowded_mass_le_count_width T _ S hh hb
  have hc : (S.card : ℝ) ≤ (Ncount 0 T : ℝ) := by
    exact_mod_cast ((Finset.card_le_univ S).trans_eq (card_copies T))
  have H := h.trans (mul_le_mul_of_nonneg_right hc hh)
  change 2 * volume.real (crowdedStarts T (s / unfoldingScale T) S) ≤
    (Ncount 0 T : ℝ) * (s / unfoldingScale T) at H
  change volume.real (crowdedStarts T (s / unfoldingScale T) S) / T ≤ _
  apply (div_le_iff₀ ht).2
  calc
    _ ≤ ((Ncount 0 T : ℝ) * (s / unfoldingScale T))/2 := by linarith only [H]
    _ = (s/2) * ((Ncount 0 T : ℝ)/(T*unfoldingScale T)) * T := by
      field_simp [hL.ne', ht.ne']

private theorem count_ratio_tendsto :
    Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / (T * unfoldingScale T)) atTop (𝓝 1) := by
  simpa only [unfoldingScale, mul_div_assoc] using tendsto_count_div_mainTerm

private theorem central_probability_bounds (T s : ℝ) (hT : 0 < T) :
    0 ≤ centralCrowdingProbability T s ∧ centralCrowdingProbability T s ≤ 1 := by
  let S := centralStrip T (3 * Real.log (Real.log T))
  let h := s / unfoldingScale T
  have hfin := (measure_Ioc_lt_top : volume (Ioc 0 T) < ⊤).ne
  have hle := ENNReal.toReal_mono hfin (measure_mono (crowdedStarts_subset T h S))
  change volume.real (crowdedStarts T h S) ≤ volume.real (Ioc 0 T) at hle
  rw [Real.volume_real_Ioc, sub_zero, max_eq_left hT.le] at hle
  exact ⟨div_nonneg ENNReal.toReal_nonneg hT.le, (div_le_one hT).2 hle⟩

private theorem central_probability_bounded (s : ℝ) :
    IsBoundedUnder (· ≤ ·) atTop (fun T : ℝ => centralCrowdingProbability T s) := by
  apply isBoundedUnder_of_eventually_le (a := (1:ℝ))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  exact (central_probability_bounds T s hT).2

/-- The unconditional crowding probability has upper slope at most one half. -/
theorem central_crowding_limsup_le_half {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    limsup (fun T : ℝ => centralCrowdingProbability T s) atTop ≤ s / 2 := by
  have hlow : ∀ᶠ T : ℝ in atTop, 0 ≤ centralCrowdingProbability T s := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    exact (central_probability_bounds T s hT).1
  apply (limsup_le_iff (isCoboundedUnder_le_of_eventually_le atTop hlow)
    (central_probability_bounded s)).2
  intro y hy
  have hconv : Tendsto (fun T : ℝ => (s/2) * ((Ncount 0 T : ℝ) / (T * unfoldingScale T)))
      atTop (𝓝 (s/2)) := by simpa only [mul_one] using count_ratio_tendsto.const_mul (s/2)
  filter_upwards [eventually_central_crowding_first_moment, (tendsto_order.1 hconv).2 y hy]
    with T hT h
  exact (hT s hs hs1).trans_lt h

/-- The unproved arithmetic input concerns actual central-strip occurrences.
The large-height limsup is taken before the width tends to zero from above. -/
def CentralCrowdingSublinear : Prop :=
  Tendsto (fun s : ℝ => limsup (fun T : ℝ => centralCrowdingProbability T s) atTop / s)
    (𝓝[>] (0:ℝ)) (𝓝 0)

/-- A sine-scale quartic upper bound for actual strip crowding would supply
the arithmetic input. Domination of these count probabilities suffices. -/
theorem centralCrowdingSublinear_of_quartic_bound {B : ℝ}
    (hcmp : ∀ s : ℝ, 0 < s → s ≤ 1 →
      limsup (fun T : ℝ => centralCrowdingProbability T s) atTop ≤ B * s^4) :
    CentralCrowdingSublinear := by
  have hnonneg (s : ℝ) : 0 ≤ limsup (fun T : ℝ => centralCrowdingProbability T s) atTop := by
    by_contra! h
    have hneg := eventually_lt_of_limsup_lt h (central_probability_bounded s)
    obtain ⟨T, hbad, hT⟩ := (hneg.and (eventually_gt_atTop (0:ℝ))).exists
    exact hbad.not_ge (central_probability_bounds T s hT).1
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have he : Tendsto (fun s : ℝ => B * s^3) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (hid.pow 3).const_mul B
  have hp : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  have h1 : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), s < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · filter_upwards [hp] with s hs
    exact div_nonneg (hnonneg s) hs.le
  · filter_upwards [hp, h1] with s hs hs1
    apply (div_le_iff₀ hs).2
    simpa only [pow_succ s 3, mul_assoc] using hcmp s hs hs1.le

private theorem small_crowding_width (h : CentralCrowdingSublinear) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧
      ∀ᶠ T : ℝ in atTop, centralCrowdingProbability T s < δ * s := by
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  have hone : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), s < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))
  have hwidth : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), 0 < s ∧ s ≤ 1 ∧
      limsup (fun T : ℝ => centralCrowdingProbability T s) atTop / s < δ := by
    filter_upwards [hpos, hone, (tendsto_order.1 h).2 δ hδ] with s hs h1 hx
    exact ⟨hs, h1.le, hx⟩
  obtain ⟨s, hs, h1, hx⟩ := hwidth.exists
  exact ⟨s, hs, h1, eventually_lt_of_limsup_lt ((div_lt_iff₀ hs).1 hx)
    (central_probability_bounded s)⟩

private theorem tiesOn_nonnegative (T : ℝ) (S : Finset (Copies T)) :
    0 ≤ normalizedTiesOn T S := by
  classical
  apply Finset.sum_nonneg
  intro e _
  unfold tieWeight
  split_ifs <;> positivity

/-- Uniformly for all short widths, the strip tie mass is bounded in terms
of actual crowding and a fourth moment at one mean spacing. -/
theorem eventually_central_ties_crowding (hsb : UnshiftedSelbergFourthMoment) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ s : ℝ, 0 < s → s ≤ 1 →
      ∀ a : ℝ, 0 ≤ a →
      a * normalizedTiesOn T (centralStrip T (3 * Real.log (Real.log T))) ≤
        a^2 * C + centralCrowdingProbability T s / s := by
  obtain ⟨C, hC, hpacked⟩ := eventually_packed_fourth_of_selberg hsb
  refine ⟨C, hC, ?_⟩
  have hn := (tendsto_order.1 count_ratio_tendsto).1 (1/2) (by norm_num)
  filter_upwards [hpacked, eventually_supported_width 1, eventually_gt_atTop (1:ℝ), hn]
    with T hfourth hwidth hT hN s hs hs1 a ha
  let L := unfoldingScale T
  let S := centralStrip T (3 * Real.log (Real.log T))
  let h := s / L
  let Y := normalizedTiesOn T S
  let V := volume.real (crowdedStarts T h S)
  have ht : 0 < T := zero_lt_one.trans hT
  have hL : 0 < L := div_pos (Real.log_pos hT) (by positivity)
  have hh : 0 ≤ h := div_nonneg hs.le hL.le
  have hbelow : ∀ c : Copies T, h ≤ c.1.1.im := (hwidth s hs.le hs1).2
  have hn' : (1/2:ℝ) * (T*L) ≤ (Ncount 0 T : ℝ) :=
    ((lt_div_iff₀ (mul_pos ht hL)).1 hN).le
  have hscale : s*T ≤ 2*h*(Ncount 0 T : ℝ) := calc
    _ = (2*h) * ((1/2:ℝ) * (T*L)) := by dsimp [h]; field_simp [hL.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn' (mul_nonneg (by norm_num) hh)
  have hfactor := strip_ties_le_factorial_window S hh hbelow
  have hcmp := restricted_factorial_le_fourth_and_crowding T h S ha
  have hfa := (mul_le_mul_of_nonneg_left hfactor
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha)).trans hcmp
  have hm := hfa.trans (add_le_add
    (mul_le_mul_of_nonneg_left (hfourth s hs hs1) (sq_nonneg a)) (le_refl V))
  have hY : 0 ≤ Y := tiesOn_nonnegative T S
  have hprod : (a*Y) * (s*T) ≤ a^2*(C*s*T)+V := calc
    _ ≤ (a*Y) * (2*h*(Ncount 0 T : ℝ)) :=
      mul_le_mul_of_nonneg_left hscale (mul_nonneg ha hY)
    _ = (2*a) * (h*(Ncount 0 T : ℝ)*Y) := by ring
    _ ≤ _ := hm
  change a*Y ≤ a^2*C + (V/T)/s
  calc
    _ ≤ (a^2*(C*s*T)+V)/(s*T) := (le_div_iff₀ (mul_pos hs ht)).2 hprod
    _ = _ := by field_simp [hs.ne', ht.ne'] <;> ring

/-- A sublinear central-strip crowding probability yields the Horizontal
Multiplicity Hypothesis with the published Selberg input and no PCC or RH. -/
theorem hmh_of_central_crowding_sublinear (hSelberg : UnshiftedSelbergFourthMoment)
    (hsmall : CentralCrowdingSublinear) :
    Tendsto (fun T : ℝ => (occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ))
      atTop (𝓝 0) := by
  apply (collision_density_iff_ingham_loglog_strip (b := 3) (by norm_num)).2
  obtain ⟨C,hC,hbound⟩ := eventually_central_ties_crowding hSelberg
  apply tendsto_order.2
  constructor
  · intro v hv
    exact Eventually.of_forall fun T => hv.trans_le (tiesOn_nonnegative T _)
  · intro ε hε
    let a := ε / (2*(C+1))
    have hC1 : 0 < C+1 := by linarith
    have ha : 0 < a := div_pos hε (mul_pos (by norm_num) hC1)
    have hac : a * (C+1) = ε/2 := by dsimp [a]; field_simp [hC1.ne'] <;> ring
    have haC : a*C ≤ ε/2 := by linarith only [hac, ha]
    have hδ : 0 < a*(ε/2) := mul_pos ha (half_pos hε)
    obtain ⟨s, hs, hs1, hp⟩ := small_crowding_width hsmall hδ
    filter_upwards [hbound, hp] with T hT hprob
    have H := hT s hs hs1 a ha.le
    have hfrac : centralCrowdingProbability T s / s < a*(ε/2) := (div_lt_iff₀ hs).2 hprob
    have hadd := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left haC ha.le) hfrac
    by_contra! hcontra
    have hge := mul_le_mul_of_nonneg_left hcontra ha.le
    nlinarith only [H, hadd, hge]

/-- The density-one conclusion for the original zeros on the critical line,
expressed directly in terms of the normalized ordered excess. -/
theorem simpleCritical_density_one_of_hmh
    (hHMH : Tendsto (fun T : ℝ => (occurrenceExcess (copyOrdinate T) : ℝ) /
      (Ncount 0 T : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  let D := fun T : ℝ => T * Real.log T / (2 * Real.pi)
  have hN := tendsto_count_div_mainTerm
  have hprod : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ)/D T +
      ((occurrenceExcess (copyOrdinate T) : ℝ)/(Ncount 0 T : ℝ)) *
        ((Ncount 0 T : ℝ)/D T)) atTop (𝓝 1) := by
    simpa only [zero_mul, add_zero] using hN.add (hHMH.mul hN)
  apply (density_one_of_collision_limit ?_).1
  apply hprod.congr'
  filter_upwards [eventually_count_pos, eventually_gt_atTop (1:ℝ)] with T hn hT
  have hn' : (Ncount 0 T : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hd : T * Real.log T / (2 * Real.pi) ≠ 0 :=
    (div_pos (mul_pos (zero_lt_one.trans hT) (Real.log_pos hT)) (by positivity)).ne'
  have he : actualCollision T = Ncount 0 T + occurrenceExcess (copyOrdinate T) := by
    simpa only [actualCollision, card_copies] using
      occurrenceCollision_eq_card_add_excess (copyOrdinate T)
  rw [he, Nat.cast_add, add_div]
  dsimp only [D]
  field_simp [hn', hd]

end RiemannResearch.Analysis.PrimeCountingWindow
