import RiemannResearch.Analysis.ActualConsecutiveTieDensity
import RiemannResearch.Analysis.ActualVoidGapShortfall
import RiemannResearch.Analysis.SineFredholmSmallWidth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Small gaps detected by the signed contour void

The signed prime void is expressed by an exact gap shortfall with both
endpoint terms. Comparing the shortfall with the stationary sine void at
arbitrarily small widths detects a zero-gap atom. All counts use the original
occurrence labels. The sine upper estimate remains an analytic premise.
-/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate ActualZeroCollisionCertificate MontgomeryPositiveGap
open RiemannResearch.ZeroOrdinateStopLoss

/-- The first signed-contour binomial moment already has the sine limit. -/
theorem windowBinomialMoment_one_tendsto_sine {A q : ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅) (hq : 0 < q) :
    Tendsto (fun T : ℝ => windowBinomialMoment T (q / unfoldingScale T) 1)
      atTop (𝓝 (sineWindowCoefficient q 1)) := by
  rw [sineWindowCoefficient_one hq.le]
  have hs : Tendsto unfoldingScale atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by positivity : 0 < 2 * Real.pi)
  have hw : Tendsto (fun T => q / unfoldingScale T) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hs).const_mul q
  have hn : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / (T * unfoldingScale T))
      atTop (𝓝 1) := by
    simpa only [unfoldingScale, mul_div_assoc] using tendsto_count_div_mainTerm
  have h := hn.const_mul q
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ), hw.eventually_lt_const hA] with T hT hh
  have hsT : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  rw [windowBinomialMoment_one_eq_height hA hb (div_nonneg hq.le hsT.le) hh.le]
  field_simp [hsT.ne', (zero_lt_one.trans hT).ne']

private theorem unfoldedInteriorGap_eq_augmented (T : ℝ) (i : ℕ) :
    unfoldedInteriorGap (fun x => unfoldingScale T * x) T i =
      unfoldedAugmentedGap T (i + 1) := by
  simp [unfoldedInteriorGap, unfoldedAugmentedGap, augmentedCutoffGap, augmentedGapStart,
    mul_sub]

/-- Every short adjacent gap contributes at least the difference of the
two widths to the signed-contour shortfall. -/
theorem firstGapCount_mul_le_genuineGapShortfall (T : ℝ) {r q : ℝ} :
    (q - r) * (firstGapCount (fun x => unfoldingScale T * x) T (Iic r) : ℝ) ≤
      genuineGapShortfall T q := by
  classical
  let I := Finset.range (Ncount 0 T - 1)
  let J := I.filter (fun i => unfoldedAugmentedGap T (i + 1) ≤ r)
  have hc : firstGapCount (fun x => unfoldingScale T * x) T (Iic r) = J.card := by
    simp [firstGapCount, I, J, unfoldedInteriorGap_eq_augmented]
  rw [hc]
  calc
    (q - r) * (J.card : ℝ) = ∑ _i ∈ J, (q - r) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ J, max (q - unfoldedAugmentedGap T (i + 1)) 0 := by
      apply Finset.sum_le_sum
      intro i hi
      exact (sub_le_sub_left (Finset.mem_filter.mp hi).2 q).trans (le_max_left _ _)
    _ ≤ genuineGapShortfall T q :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => le_max_right _ _)

/-- Finite-height small-gap bound with the two contour endpoints retained. -/
theorem firstGapCount_mul_le_signedVoid {A T r q : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hT : 1 < T) (hN : 0 < Ncount 0 T) (hq : 0 ≤ q) :
    (q - r) * (firstGapCount (fun x => unfoldingScale T * x) T (Iic r) : ℝ) +
        boundaryGapShortfall T q ≤
      (T * unfoldingScale T) * (unfoldedVoid A T q - 1) +
        ((Ncount 0 T : ℝ) + 1) * q := by
  have he := genuineGapShortfall_eq_void hA hb hT hN hq
  have h := firstGapCount_mul_le_genuineGapShortfall T (r := r) (q := q)
  linarith only [he, h]


/-- The nonnegative exact shortfall gives a one-sided comparison with the
intensity line at every fixed nonnegative width. -/
theorem eventually_unfoldedVoid_gt_linear {A q ε : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hq : 0 ≤ q) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, 1 - q - unfoldedVoid A T q < ε := by
  filter_upwards [(genuineGapShortfall_div_length_sub_void_tendsto hA hb hq).eventually_lt_const hε,
    eventually_gt_atTop (1 : ℝ)] with T ht hT
  have hsum : 0 ≤ genuineGapShortfall T q :=
    Finset.sum_nonneg (fun _ _ => le_max_right _ _)
  have hlen : 0 ≤ T * unfoldingScale T :=
    (mul_pos (zero_lt_one.trans hT) (div_pos (Real.log_pos hT) (by positivity))).le
  linarith only [ht, div_nonneg hsum hlen]

/-- The stationary sine void can exceed the signed contour void at small width
by at most the quartic model remainder and an eventual error. -/
theorem eventually_sineFredholmVoid_sub_unfoldedVoid_lt {A q ε : ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅) (hq : 0 < q) (hq₁ : q ≤ 1) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, sineFredholmVoid q - unfoldedVoid A T q <
      (Real.pi ^ 2 / 3) * Real.exp (Real.pi ^ 2 / 3) * q ^ 4 + ε := by
  have hmodel := (abs_le.mp (sineFredholmVoid_sub_linear_bound hq hq₁)).2
  filter_upwards [eventually_unfoldedVoid_gt_linear hA hb hq.le hε] with T ht
  linarith only [hmodel, ht]

private theorem length_div_count_tendsto_one :
    Tendsto (fun T : ℝ => (T * unfoldingScale T) / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  simpa only [unfoldingScale, mul_div_assoc, inv_div, inv_one] using
    tendsto_count_div_mainTerm.inv₀ (by norm_num : (1 : ℝ) ≠ 0)

private theorem inv_count_tendsto_zero :
    Tendsto (fun T : ℝ => (Ncount 0 T : ℝ)⁻¹) atTop (𝓝 0) := by
  have hs : Tendsto unfoldingScale atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by positivity : 0 < 2 * Real.pi)
  have hlen := tendsto_inv_atTop_zero.comp (tendsto_id.atTop_mul_atTop₀ hs)
  have h := length_div_count_tendsto_one.mul hlen
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  have hsT : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  change (T * unfoldingScale T) / (Ncount 0 T : ℝ) *
    (T * unfoldingScale T)⁻¹ = (Ncount 0 T : ℝ)⁻¹
  rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀
    (mul_pos (zero_lt_one.trans hT) hsT).ne', one_mul]

/-- An eventual void upper bound controls the cumulative small-gap mass,
including ties, at any strictly smaller unfolded width. -/
theorem eventually_firstGapFraction_lt_of_signedVoid_upper {A r q d b : ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅) (hq : 0 < q) (hrq : r < q)
    (hvoid : ∀ ε > 0, ∀ᶠ T : ℝ in atTop, unfoldedVoid A T q < 1 - q + d + ε)
    (hbnd : d < (q - r) * b) :
    ∀ᶠ T : ℝ in atTop,
      (firstGapCount (fun x => unfoldingScale T * x) T (Iic r) : ℝ) / (Ncount 0 T : ℝ) < b := by
  let ε := ((q - r) * b - d) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith only [hbnd]
  have hq' : 0 < q - r := sub_pos.mpr hrq
  have hlim : Tendsto (fun T : ℝ => ((T * unfoldingScale T) / (Ncount 0 T : ℝ)) *
      (-q + d + ε) + (1 + (Ncount 0 T : ℝ)⁻¹) * q) atTop (𝓝 (d + ε)) := by
    have h := (length_div_count_tendsto_one.mul_const (-q + d + ε)).add
      ((inv_count_tendsto_zero.const_add 1).mul_const q)
    simpa only [one_mul, add_zero, mul_one, show -q + d + ε + q = d + ε by ring] using h
  have htarget : d + ε < (q - r) * b := by dsimp [ε]; linarith only [hbnd]
  filter_upwards [hvoid ε hε, hlim.eventually_lt_const htarget,
    eventually_gt_atTop (1 : ℝ), eventually_count_pos] with T hv he hT hN
  have hn : 0 < (Ncount 0 T : ℝ) := Nat.cast_pos.mpr hN
  have hl : 0 ≤ T * unfoldingScale T :=
    (mul_pos (zero_lt_one.trans hT) (div_pos (Real.log_pos hT) (by positivity))).le
  have hbd := firstGapCount_mul_le_signedVoid (r := r) hA hb hT hN hq.le
  have hb0 := (boundaryGapShortfall_bounds hT hN hq.le).1
  have hmul := mul_le_mul_of_nonneg_left
    (show unfoldedVoid A T q - 1 ≤ -q + d + ε by linarith only [hv]) hl
  apply (mul_lt_mul_iff_right₀ hq').mp
  calc
    (q - r) * ((firstGapCount (fun x => unfoldingScale T * x) T (Iic r) : ℝ) /
        (Ncount 0 T : ℝ)) ≤
        ((T * unfoldingScale T) * (-q + d + ε) +
          ((Ncount 0 T : ℝ) + 1) * q) / (Ncount 0 T : ℝ) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [hbd, hb0, hmul]) hn.le
    _ = ((T * unfoldingScale T) / (Ncount 0 T : ℝ)) *
        (-q + d + ε) + (1 + (Ncount 0 T : ℝ)⁻¹) * q := by
      field_simp [hn.ne']
      <;> ring
    _ < (q - r) * b := he

/-- Upper comparison to the sine void at small rational widths alone forces
density one of simple critical zeros. No moment or spacing limit is required
as an additional premise. -/
theorem simpleCriticalDensity_of_smallRationalSineVoidUpper {A : ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅)
    (hvoid : ∀ δ : ℝ, 0 < δ → ∃ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) < δ ∧
      ∀ ε > 0, ∀ᶠ T : ℝ in atTop,
        unfoldedVoid A T (q : ℝ) < sineFredholmVoid (q : ℝ) + ε) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  apply zeroInteriorGapDensity_zero_iff_simpleCriticalDensity_one.mp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C := (Real.pi ^ 2 / 3) * Real.exp (Real.pi ^ 2 / 3)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨q, hq, hqsmall, hvq⟩ := hvoid (min 1 (ε / (C + 1)))
    (lt_min zero_lt_one (div_pos hε (by positivity)))
  have hq₁ : (q : ℝ) ≤ 1 := (hqsmall.trans_le (min_le_left _ _)).le
  have hδ : C * (q : ℝ) ^ 4 < (q : ℝ) * ε := by
    have hqC := (lt_div_iff₀ (show 0 < C + 1 by positivity)).mp
      (hqsmall.trans_le (min_le_right _ _))
    have hp : (q : ℝ) ^ 3 ≤ (q : ℝ) := by
      calc
        (q : ℝ) ^ 3 = (q : ℝ) ^ 2 * q := by ring
        _ ≤ 1 * (q : ℝ) := mul_le_mul_of_nonneg_right (pow_le_one₀ hq.le hq₁) hq.le
        _ = (q : ℝ) := one_mul _
    have he : C * (q : ℝ) ^ 3 < ε :=
      (mul_le_mul_of_nonneg_left hp hC).trans_lt (by nlinarith only [hqC, hq])
    calc
      _ = (C * (q : ℝ) ^ 3) * (q : ℝ) := by ring
      _ < ε * (q : ℝ) := mul_lt_mul_of_pos_right he hq
      _ = (q : ℝ) * ε := mul_comm _ _
  have hmodel := (abs_le.mp (sineFredholmVoid_sub_linear_bound hq hq₁)).2
  have hup : ∀ η > 0, ∀ᶠ T : ℝ in atTop,
      unfoldedVoid A T (q : ℝ) < 1 - (q : ℝ) + C * (q : ℝ) ^ 4 + η := by
    intro η hη
    filter_upwards [hvq η hη] with T ht
    dsimp [C]
    linarith only [ht, hmodel]
  have hsmall := eventually_firstGapFraction_lt_of_signedVoid_upper
    (r := 0) (b := ε) hA hb hq (by simpa using hq) hup (by simpa using hδ)
  filter_upwards [hsmall] with T ht
  have hle : (zeroInteriorGapCount T : ℝ) / (Ncount 0 T : ℝ) ≤
      (firstGapCount (fun x => unfoldingScale T * x) T (Iic 0) : ℝ) / (Ncount 0 T : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast
      zeroInteriorGapCount_le_firstGapCount (fun x => unfoldingScale T * x) T (by simp)) (by positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact hle.trans_lt ht

/-- The requested rational-width Fredholm convergence would in particular
settle density one of simple critical zeros via one-sided short-width tests. -/
theorem simpleCriticalDensity_of_rationalSineVoid {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (h : ∀ q : ℚ, 0 < q → Tendsto (fun T => unfoldedVoid A T (q : ℝ)) atTop
      (𝓝 (sineFredholmVoid (q : ℝ)))) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  apply simpleCriticalDensity_of_smallRationalSineVoidUpper hA hb
  intro δ hδ
  obtain ⟨q, hq, hqδ⟩ := exists_rat_btwn hδ
  refine ⟨q, hq, hqδ, fun ε hε => ?_⟩
  exact (h q (by exact_mod_cast hq)).eventually_lt_const (lt_add_of_pos_right _ hε)

/--
info: 'RiemannResearch.Analysis.PrimeCountingWindow.windowBinomialMoment_one_tendsto_sine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms windowBinomialMoment_one_tendsto_sine

/--
info: 'RiemannResearch.Analysis.PrimeCountingWindow.firstGapCount_mul_le_signedVoid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms firstGapCount_mul_le_signedVoid

/--
info: 'RiemannResearch.Analysis.PrimeCountingWindow.eventually_sineFredholmVoid_sub_unfoldedVoid_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eventually_sineFredholmVoid_sub_unfoldedVoid_lt

/--
info: 'RiemannResearch.Analysis.PrimeCountingWindow.simpleCriticalDensity_of_smallRationalSineVoidUpper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simpleCriticalDensity_of_smallRationalSineVoidUpper

end RiemannResearch.Analysis.PrimeCountingWindow
