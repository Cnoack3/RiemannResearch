import RiemannResearch.Analysis.CentralStripWindowCrowding
import RiemannResearch.Analysis.ActualZeroWindowVariance
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.LandauPrimeCountingWindow
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import RiemannResearch.Analysis.ZeroDPPWindowLattice
import RiemannResearch.Analysis.MontgomeryWindowVarianceCriterion
import RiemannResearch.Analysis.SineGaussianMoment
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed unfolded widths in the prime-contour crowding test

The right-continuous signed rectangle supplies both endpoints of the count.
After subtracting its first moment, division by width gives a sum of
nonnegative triangular weights on distinct labels. Each tied pair has
weight one at every width. Each unequal pair has weight increasing with
width. This permits a single fixed unfolded width at each error tolerance.

Goldston, Lee, Schettler and Suriajaya, §§5–8, https://doi.org/10.1112/mtk.70127,
supply the short-window and horizontal multiplicity conventions. The fixed-width
prime estimate below is an open arithmetic hypothesis.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate ActualZeroWindowVariance OrdinateCollisionCertificate
open MontgomeryPositiveGap ZeroDPPCorrelation

/-- Width-normalized factorial mass is increasing while widths stay below
the first ordinate. The tie contribution is constant, even at a multiple root. -/
theorem primeWindowFactorial_mono_width {A T h k : ℝ} (hA : 0 < A)
    (hbase : cutoff A = ∅) (hh : 0 < h) (hhk : h ≤ k) (hkA : k ≤ A) :
    primeWindowFactorial A T h ≤ primeWindowFactorial A T k := by
  classical
  have hk := hh.trans_le hhk
  rw [primeWindowFactorial_eq hA hbase hh (hhk.trans hkA),
    primeWindowFactorial_eq hA hbase hk hkA]
  apply add_le_add_right
  simp only [unequalTriangle, Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  split_ifs with he
  · simp
  · let d := |copyOrdinate T i - copyOrdinate T j|
    change max (h - d) 0 / h ≤ max (k - d) 0 / k
    by_cases hd : d ≤ h
    · rw [max_eq_left (sub_nonneg.mpr hd), max_eq_left (sub_nonneg.mpr (hd.trans hhk))]
      apply (div_le_div_iff₀ hh hk).2
      have hd0 : 0 ≤ d := abs_nonneg _
      nlinarith only [mul_nonneg hd0 (sub_nonneg.mpr hhk)]
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hd)), zero_div]
      exact div_nonneg (le_max_right _ _) hk.le

/-- For any target tolerance choose one positive unfolded width independent
of height. The required estimate uses only the prime rectangle and T log(T)/(2π). -/
def FixedWidthPrimeFactorialUpper (A : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ v : ℝ, 0 < v ∧ ∀ᶠ T : ℝ in atTop,
    primeWindowFactorial A T (v / unfoldingScale T) ≤ ε * (T * unfoldingScale T)

private theorem eventually_width_le_base {A : ℝ} (hA : 0 < A) (v : ℝ) :
    ∀ᶠ T : ℝ in atTop, 0 < unfoldingScale T ∧ v / unfoldingScale T ≤ A := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop ((v / A) * (2 * Real.pi))] with T hT hL
  have hpi : 0 < 2 * Real.pi := by positivity
  have hpos : 0 < unfoldingScale T := div_pos (Real.log_pos hT) hpi
  have hx : v / A ≤ unfoldingScale T := (le_div_iff₀ hpi).2 hL
  exact ⟨hpos, (div_le_iff₀ hpos).2 (by linarith only [(div_le_iff₀ hA).1 hx])⟩

/-- A larger fixed unfolded width bounds the crowding probability per unit
width at every smaller scale, uniformly at a given height. -/
theorem central_crowding_le_primeFactorial {A T s v : ℝ} (hA : 0 < A)
    (hbase : cutoff A = ∅) (hT : 1 < T) (hs : 0 < s) (hsv : s ≤ v)
    (hv : v / unfoldingScale T ≤ A) :
    centralCrowdingProbability T s ≤
      (s / 2) * (primeWindowFactorial A T (v / unfoldingScale T) / (T * unfoldingScale T)) := by
  have hL : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  have ht : 0 < T := zero_lt_one.trans hT
  let h := s / unfoldingScale T
  have hh : 0 < h := div_pos hs hL
  let S := centralStrip T (3 * Real.log (Real.log T))
  have he := primeWindow_eq_actual_ae hA hbase T hh.le
  have hsquare : (∫ t : ℝ, primeWindow A T h t ^ 2) = ∫ t : ℝ, actualWindowCount T h t ^ 2 :=
    integral_congr_ae (he.mono fun _ e => congrArg (fun k : ℝ => k ^ 2) e)
  have hfirst := integral_congr_ae he
  have hmass := twice_crowded_mass_le_factorial_integral T h S
  have hid : primeWindowFactorial A T h * h =
      (∫ t : ℝ, actualWindowCount T h t ^ 2) - ∫ t : ℝ, actualWindowCount T h t := by
    rw [primeWindowFactorial, hsquare, hfirst, div_mul_cancel₀ _ hh.ne']
  rw [← hid] at hmass
  have hmono := primeWindowFactorial_mono_width (T := T) hA hbase hh
    (div_le_div_of_nonneg_right hsv hL.le) hv
  have H := hmass.trans (mul_le_mul_of_nonneg_right hmono hh.le)
  change volume.real (crowdedStarts T h S) / T ≤ _
  apply (div_le_iff₀ ht).2
  calc
    _ ≤ primeWindowFactorial A T (v / unfoldingScale T) * h / 2 := by linarith only [H]
    _ = _ := by dsimp [h]; field_simp [ht.ne', hL.ne']

private theorem crowding_limsup_le {s C : ℝ}
    (hu : ∀ᶠ T : ℝ in atTop, centralCrowdingProbability T s ≤ C) :
    limsup (fun T : ℝ => centralCrowdingProbability T s) atTop ≤ C := by
  have hl : ∀ᶠ T : ℝ in atTop, 0 ≤ centralCrowdingProbability T s := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
    exact div_nonneg ENNReal.toReal_nonneg ht.le
  apply (limsup_le_iff (isCoboundedUnder_le_of_eventually_le atTop hl)
    (isBoundedUnder_of_eventually_le hu)).2
  exact fun y hy => hu.mono fun _ h => h.trans_lt hy

/-- The fixed-width prime test controls the height limsup first and then the
right-hand width limit. No fourth-moment input enters this implication. -/
theorem centralCrowdingSublinear_of_primeFactorial {A : ℝ} (hA : 0 < A)
    (hbase : cutoff A = ∅) (hp : FixedWidthPrimeFactorialUpper A) : CentralCrowdingSublinear := by
  apply tendsto_order.2
  constructor
  · intro b hb
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with s hs
    have hl : ∀ᶠ T : ℝ in atTop, 0 ≤ centralCrowdingProbability T s := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
      exact div_nonneg ENNReal.toReal_nonneg ht.le
    have hbnd : IsBoundedUnder (· ≤ ·) atTop (fun T : ℝ => centralCrowdingProbability T s) := by
      apply isBoundedUnder_of_eventually_le (a := 1)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
      apply (div_le_one ht).2
      have h := measureReal_mono (μ := (volume : Measure ℝ))
        (crowdedStarts_subset T (s / unfoldingScale T) (centralStrip T (3 * Real.log (Real.log T))))
        measure_Ioc_lt_top.ne
      simpa [Real.volume_real_Ioc, ht.le] using h
    have hnon : 0 ≤ limsup (fun T : ℝ => centralCrowdingProbability T s) atTop := by
      by_contra! h
      obtain ⟨T, hn, hz⟩ := ((eventually_lt_of_limsup_lt h hbnd).and hl).exists
      exact hn.not_ge hz
    exact hb.trans_le (div_nonneg hnon (show 0 < s from hs).le)
  · intro ε hε
    obtain ⟨v, hv, hprime⟩ := hp ε hε
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hv)] with s hs hsv
    have hsp : 0 < s := hs
    have hq : limsup (fun T : ℝ => centralCrowdingProbability T s) atTop ≤ (s / 2) * ε := by
      apply crowding_limsup_le
      filter_upwards [hprime, eventually_width_le_base hA v, eventually_gt_atTop (1 : ℝ)]
        with T h hb ht
      exact (central_crowding_le_primeFactorial hA hbase ht hsp (le_of_lt hsv) hb.2).trans
        (mul_le_mul_of_nonneg_left ((div_le_iff₀ (mul_pos (zero_lt_one.trans ht) hb.1)).2 h)
          (half_pos hsp).le)
    apply (div_lt_iff₀ hsp).2
    exact hq.trans_lt (by nlinarith only [mul_pos hsp hε])

/-- The prime test also bounds the actual tied-pair atom directly. -/
theorem hmh_of_fixedWidthPrimeFactorial {A : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅)
    (hp : FixedWidthPrimeFactorialUpper A) :
    Tendsto (fun T : ℝ => (occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ))
      atTop (𝓝 0) := by
  have hN : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / (T * unfoldingScale T)) atTop (𝓝 1) := by
    simpa only [unfoldingScale, mul_div_assoc] using tendsto_count_div_mainTerm
  apply tendsto_order.2
  constructor
  · intro b hb
    exact Eventually.of_forall fun _ => hb.trans_le (by positivity)
  · intro ε hε
    obtain ⟨v, hv, hprime⟩ := hp (ε/2) (half_pos hε)
    filter_upwards [hprime, eventually_width_le_base hA v, eventually_gt_atTop (1 : ℝ),
      (tendsto_order.1 hN).1 (1 / 2) (by norm_num)] with T hpT hw ht hn
    have hD := mul_pos (zero_lt_one.trans ht) hw.1
    have hlo := (lt_div_iff₀ hD).1 hn
    have hnpos : 0 < (Ncount 0 T : ℝ) := lt_trans (mul_pos (by norm_num) hD) hlo
    have he := (occurrenceExcess_isLeast_primeWindow hA hbase ht).2
      ⟨v / unfoldingScale T, ⟨div_pos hv hw.1, hw.2⟩, rfl⟩
    apply (div_lt_iff₀ hnpos).2
    exact (he.trans hpT).trans_lt (by linarith only [mul_lt_mul_of_pos_left hlo hε])

/-- Exact conversion between the arithmetic factorial slope and the unfolded
second moment after subtracting its finite-height mean. -/
theorem primeFactorialSlope_eq_window_excess {A T v : ℝ} (hA : 0 < A)
    (hbase : cutoff A = ∅) (hT : 1 < T) (hv : 0 < v) (hcut : v / unfoldingScale T ≤ A) :
    primeWindowFactorial A T (v / unfoldingScale T) / (T * unfoldingScale T) =
      (unfoldedWindowEnergy T v - unfoldedWindowMean T v) / v := by
  let h := v / unfoldingScale T
  have hL : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  have hh : 0 < h := div_pos hv hL
  have he := primeWindow_eq_actual_ae hA hbase T hh.le
  have h2 := integral_congr_ae (he.mono fun _ e => congrArg (fun k : ℝ => k ^ 2) e)
  have hb := width_below_copies (T := T) hbase hcut
  change (((∫ t : ℝ, primeWindow A T h t ^ 2) - ∫ t : ℝ, primeWindow A T h t) / h) /
    (T * unfoldingScale T) = (actualPhysicalTriangleEnergy T h - (Ncount 0 T : ℝ) * h / T) / v
  rw [h2, integral_congr_ae he, integral_actualWindowCount T h hh.le hb,
    integral_actualWindowCount_sq T h hb, actualPhysicalTriangleEnergy]
  dsimp [h]
  field_simp [hL.ne', hv.ne', (zero_lt_one.trans hT).ne']

/-- Exact splitting of the prime-contour slope into the mass at gap zero
and the triangular integral of strictly positive unfolded gaps. -/
theorem primeFactorialSlope_eq_ties_add_positiveGaps {A T v : ℝ} (hA : 0 < A)
    (hbase : cutoff A = ∅) (ht : 1 < T) (hv : 0 < v) (hcut : v / unfoldingScale T ≤ A) :
    primeWindowFactorial A T (v / unfoldingScale T) / (T * unfoldingScale T) =
      (occurrenceExcess (copyOrdinate T) : ℝ) / (T * unfoldingScale T) +
        (2 / v) * ∫ u in (0 : ℝ)..v, positiveGapMass T u := by
  have hc : ActualZeroCollisionCertificate.actualCollision T = Ncount 0 T +
      occurrenceExcess (copyOrdinate T) := by
    simpa only [ActualZeroCollisionCertificate.actualCollision, card_copies] using
      occurrenceCollision_eq_card_add_excess (copyOrdinate T)
  rw [primeFactorialSlope_eq_window_excess hA hbase ht hv hcut, unfoldedWindowEnergy,
    physicalTriangle_eq_collision_add_positive_gaps ht hv.le, hc, Nat.cast_add,
    unfoldedWindowMean, unfoldingScale]
  have hL := Real.log_pos ht
  field_simp [hv.ne', (zero_lt_one.trans ht).ne', hL.ne', Real.pi_ne_zero]
  ring

private theorem averaged_gap_bounds {T v : ℝ} (ht : 1 < T) (hv : 0 < v) :
    positiveGapMass T (v / 2) ≤ (2 / v) * (∫ u in (0 : ℝ)..v, positiveGapMass T u) ∧
      (2 / v) * (∫ u in (0 : ℝ)..v, positiveGapMass T u) ≤ 2 * positiveGapMass T v := by
  let p := positiveGapMass T
  have hm : Monotone p := positiveGapMass_mono ht
  have hhalf : 0 ≤ v / 2 := (half_pos hv).le
  have htop : v / 2 ≤ v := by linarith
  have hu := intervalIntegral.integral_mono_on (μ := volume) hv.le
    (hm.intervalIntegrable (a := 0) (b := v))
    (intervalIntegrable_const (c := p v)) (fun u hu => hm hu.2)
  have hl := intervalIntegral.integral_mono_on (μ := volume) htop
    (intervalIntegrable_const (c := p (v / 2))) hm.intervalIntegrable (fun u hu => hm hu.1)
  have hzero : 0 ≤ ∫ u in (0 : ℝ)..v / 2, p u :=
    intervalIntegral.integral_nonneg hhalf fun u _ => positiveGapMass_nonneg ht u
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (f := p)
    (a := 0) (b := v / 2) (c := v) hm.intervalIntegrable hm.intervalIntegrable
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hu hl
  change p (v / 2) ≤ (2 / v) * (∫ u in (0 : ℝ)..v, p u) ∧
    (2 / v) * (∫ u in (0 : ℝ)..v, p u) ≤ 2 * p v
  rw [div_mul_eq_mul_div]
  constructor
  · exact (le_div_iff₀ hv).2 (by linarith only [hzero, hl, hadd])
  · exact (div_le_iff₀ hv).2 (by linarith only [hu])

/-- The fixed-width contour upper estimate requires exactly the negligible
tied-label mass and absence of positive-gap concentration at zero. -/
theorem fixedWidthPrimeFactorialUpper_iff {A : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅) :
    FixedWidthPrimeFactorialUpper A ↔
      Tendsto (fun T : ℝ => (occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ))
        atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ v : ℝ, 0 < v ∧
        ∀ᶠ T : ℝ in atTop, positiveGapMass T v ≤ ε := by
  constructor
  · intro hp
    refine ⟨hmh_of_fixedWidthPrimeFactorial hA hbase hp, ?_⟩
    intro ε hε
    obtain ⟨v, hv, hb⟩ := hp ε hε
    refine ⟨v / 2, half_pos hv, ?_⟩
    filter_upwards [hb, eventually_width_le_base hA v, eventually_gt_atTop (1 : ℝ)]
      with T hb hw ht
    have hD := mul_pos (zero_lt_one.trans ht) hw.1
    have h := (div_le_iff₀ hD).2 hb
    rw [primeFactorialSlope_eq_ties_add_positiveGaps hA hbase ht hv hw.2] at h
    have he : 0 ≤ (occurrenceExcess (copyOrdinate T) : ℝ) / (T * unfoldingScale T) :=
      div_nonneg (Nat.cast_nonneg _) hD.le
    linarith only [h, he, (averaged_gap_bounds ht hv).1]
  · rintro ⟨hE, hP⟩ ε hε
    obtain ⟨v, hv, hb⟩ := hP (ε/4) (by linarith)
    refine ⟨v, hv, ?_⟩
    have hN : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / (T * unfoldingScale T)) atTop (𝓝 1) := by
      simpa only [unfoldingScale, mul_div_assoc] using tendsto_count_div_mainTerm
    have he : Tendsto (fun T : ℝ => (occurrenceExcess (copyOrdinate T) : ℝ) /
        (T * unfoldingScale T)) atTop (𝓝 0) := by
      have hh := hE.mul hN
      rw [zero_mul] at hh
      apply hh.congr'
      filter_upwards [eventually_count_pos] with T hn
      have hnp : (Ncount 0 T : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      change ((occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ)) *
        ((Ncount 0 T : ℝ) / (T * unfoldingScale T)) = _
      field_simp [hnp]
    filter_upwards [hb, (tendsto_order.1 he).2 (ε/2) (half_pos hε),
      eventually_width_le_base hA v, eventually_gt_atTop (1 : ℝ)] with T hb he hw ht
    apply (div_le_iff₀ (mul_pos (zero_lt_one.trans ht) hw.1)).1
    rw [primeFactorialSlope_eq_ties_add_positiveGaps hA hbase ht hv hw.2]
    linarith only [hb, he, (averaged_gap_bounds ht hv).2]

/-- The exact fixed-width sine moment transfers the sine pair integral to
an upper bound on the probability of crowding in the actual central strip. -/
theorem central_crowding_le_sine_pairs (hm : SineWindowMoment) {s : ℝ} (hs : 0 < s) :
    limsup (fun T : ℝ => centralCrowdingProbability T s) atTop ≤
      ∫ u in (0 : ℝ)..s, sineGapMass u := by
  obtain ⟨A, hA, _, hbase⟩ := exists_empty_lower_landau_cutoff
  have hlim : Tendsto (fun T => (unfoldedWindowEnergy T s - unfoldedWindowMean T s) / 2)
      atTop (𝓝 (∫ u in (0 : ℝ)..s, sineGapMass u)) := by
    convert ((hm s hs).sub (unfoldedWindowMean_tendsto s)).div_const 2 using 1
    congr 1
    unfold sineWindowEnergy
    ring
  by_contra! h
  obtain ⟨y, hlow, hhigh⟩ := exists_between h
  apply hhigh.not_ge
  apply crowding_limsup_le
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_width_le_base hA s,
    (tendsto_order.1 hlim).2 y hlow] with T ht hw hsmall
  have hcmp := central_crowding_le_primeFactorial hA hbase ht hs le_rfl hw.2
  rw [primeFactorialSlope_eq_window_excess hA hbase ht hs hw.2] at hcmp
  exact hcmp.trans (by
    rw [show (s / 2) * ((unfoldedWindowEnergy T s - unfoldedWindowMean T s) / s) =
      (unfoldedWindowEnergy T s - unfoldedWindowMean T s) / 2 by field_simp [hs.ne']]
    exact hsmall.le)

/-- Under the sine moment for actual windows the quartic bound has the
explicit coefficient π²/36. -/
theorem central_crowding_quartic_of_sineMoment (hm : SineWindowMoment) {s : ℝ} (hs : 0 < s) :
    limsup (fun T : ℝ => centralCrowdingProbability T s) atTop ≤ Real.pi ^ 2 * s ^ 4 / 36 := by
  have hgap (u : ℝ) (hu : 0 ≤ u) : sineGapMass u ≤ (Real.pi ^ 2 / 9) * u ^ 3 := by
    unfold sineGapMass
    have hc : Continuous (fun x : ℝ => 1 - Real.sinc (Real.pi * x) ^ 2) := by fun_prop
    have hp : Continuous (fun x : ℝ => (Real.pi ^ 2 / 3) * x ^ 2) := by fun_prop
    apply (intervalIntegral.integral_mono_on hu (hc.intervalIntegrable _ _)
      (hp.intervalIntegrable _ _) (fun x _ => (GaussianGapTests.one_sub_sinc_sq_le _).trans_eq
        (by ring : (Real.pi * x) ^ 2 / 3 = (Real.pi ^ 2 / 3) * x ^ 2))).trans_eq
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  apply (central_crowding_le_sine_pairs hm hs).trans
  have hp : Continuous (fun u : ℝ => (Real.pi ^ 2 / 9) * u ^ 3) := by fun_prop
  apply (intervalIntegral.integral_mono_on hs.le sineGapMass_mono.intervalIntegrable
    (hp.intervalIntegrable _ _) (fun u hu => hgap u hu.1)).trans_eq
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

/-- GLSS's positive-gap conjecture with the one-sided fixed-width moment
input supplies the explicit small-window bound for actual central-strip labels. -/
theorem central_crowding_quartic_of_positiveGapPCC (hp : PositiveGapPCC)
    (hu : ShortWindowSecondMomentUpper) {s : ℝ} (hs : 0 < s) :
    limsup (fun T : ℝ => centralCrowdingProbability T s) atTop ≤ Real.pi ^ 2 * s ^ 4 / 36 :=
  central_crowding_quartic_of_sineMoment (sineWindowMoment_of_positiveGapPCC hp hu) hs

theorem centralCrowdingSublinear_of_positiveGapPCC (hp : PositiveGapPCC)
    (hu : ShortWindowSecondMomentUpper) : CentralCrowdingSublinear := by
  apply centralCrowdingSublinear_of_quartic_bound (B := Real.pi ^ 2 / 36)
  intro s hs _
  exact (central_crowding_quartic_of_positiveGapPCC hp hu hs).trans_eq (by ring)

end RiemannResearch.Analysis.PrimeCountingWindow
