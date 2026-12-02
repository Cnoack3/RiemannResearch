import RiemannResearch.Analysis.ActualPrimeContourVoidSlope
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Secants of the translated void and strict consecutive - gap tails

The strict tangent to each hinge works also at its kink. Removing the initial
and terminal labels gives the empirical gap tail with occurrence normalization.
For the sine process the differentiable limiting void is the Fredholm series
and its negative derivative is the Palm survival function (Gaudin–Mehta).
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate MontgomeryPositiveGap RiemannResearch.ZeroOrdinateStopLoss

def unfoldedVoid (A T q : ℝ) := primeVoidFraction A T (q / unfoldingScale T)

def unfoldedAugmentedGap (T : ℝ) (i : ℕ) := unfoldingScale T * augmentedCutoffGap T i

def strictCount (I : Finset ℕ) (g : ℕ → ℝ) (q : ℝ) : ℝ :=
  ∑ i ∈ I, if q < g i then (1 : ℝ) else 0

/-- Genuine successive occurrence labels divided by the inclusive count. -/
def consecutiveSurvival (T q : ℝ) : ℝ :=
  strictCount (Finset.range (Ncount 0 T - 1)) (fun i => unfoldedAugmentedGap T (i + 1)) q / (Ncount 0 T : ℝ)

def consecutiveTieFraction (T : ℝ) : ℝ :=
  (∑ i ∈ Finset.range (Ncount 0 T - 1),
    if augmentedCutoffGap T (i + 1) = 0 then (1 : ℝ) else 0) / (Ncount 0 T : ℝ)

def augmentedVoidSlope (T q : ℝ) : ℝ :=
  -(strictCount (Finset.range (Ncount 0 T + 1)) (unfoldedAugmentedGap T) q) / (T * unfoldingScale T)

private theorem scale_pos {T : ℝ} (hT : 1 < T) : 0 < unfoldingScale T :=
  div_pos (Real.log_pos hT) (by positivity)

theorem unfoldedVoid_eq_stopLoss {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hT : 1 < T) {z : ℝ} (hz : 0 ≤ z) :
    unfoldedVoid A T z = stopLossSum (Finset.range (Ncount 0 T + 1))
      (unfoldedAugmentedGap T) z / (T * unfoldingScale T) := by
  have hs := scale_pos hT
  rw [unfoldedVoid, primeVoidFraction_eq_augmented hA hb T (div_nonneg hz hs.le),
    volume_real_augmentedCutoffEmptyStarts T (div_nonneg hz hs.le)]
  unfold unfoldedAugmentedGap
  rw [stopLossSum_scale _ _ hs]
  field_simp [hs.ne', (zero_lt_one.trans hT).ne']

theorem unfoldedVoid_rightSlope {A T q : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hT : 1 < T) (hq : 0 ≤ q) :
    Tendsto (fun u => (unfoldedVoid A T u - unfoldedVoid A T q) / (u - q))
      (𝓝[>] q) (𝓝 (augmentedVoidSlope T q)) := by
  let I := Finset.range (Ncount 0 T + 1)
  have h := (stopLossSum_tendsto_right_slope I (unfoldedAugmentedGap T) q).div_const
    (T * unfoldingScale T)
  unfold augmentedVoidSlope strictCount
  rw [Finset.sum_boole]
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hqu : q < u := hu
  change ((stopLossSum I (unfoldedAugmentedGap T) u - stopLossSum I (unfoldedAugmentedGap T) q) /
    (u - q)) / (T * unfoldingScale T) = _
  rw [unfoldedVoid_eq_stopLoss hA hb hT hq,
    unfoldedVoid_eq_stopLoss hA hb hT (hq.trans hqu.le)]
  dsimp only [I]
  ring

private theorem void_support {A T q x : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hT : 1 < T) (hq : 0 ≤ q) (hx : 0 ≤ x) :
    unfoldedVoid A T q + augmentedVoidSlope T q * (x - q) ≤ unfoldedVoid A T x := by
  classical
  let I := Finset.range (Ncount 0 T + 1)
  have hs := scale_pos hT
  have hd : 0 < T * unfoldingScale T := mul_pos (zero_lt_one.trans hT) hs
  have row (i : ℕ) : max (unfoldedAugmentedGap T i - q) 0 -
      (if q < unfoldedAugmentedGap T i then (1 : ℝ) else 0) * (x - q) ≤ max (unfoldedAugmentedGap T i - x) 0 := by
    by_cases h : q < unfoldedAugmentedGap T i
    · rw [if_pos h, max_eq_left (sub_nonneg.mpr h.le), one_mul]
      linarith [le_max_left (unfoldedAugmentedGap T i - x) (0 : ℝ)]
    · simp [h, max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
  have h := Finset.sum_le_sum (s := I) (fun i _ => row i)
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h
  rw [unfoldedVoid_eq_stopLoss hA hb hT hq, unfoldedVoid_eq_stopLoss hA hb hT hx, augmentedVoidSlope]
  change stopLossSum I (unfoldedAugmentedGap T) q / _ + -strictCount I (unfoldedAugmentedGap T) q / _ * _ ≤ _
  rw [div_mul_eq_mul_div, ← add_div, div_le_div_iff_of_pos_right hd]
  simpa only [stopLossSum, strictCount, neg_mul, ← sub_eq_add_neg] using h

theorem unfoldedVoid_convexOn {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (hT : 1 < T) :
    ConvexOn ℝ (Ici 0) (unfoldedVoid A T) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb' hab
  simp only [smul_eq_mul]
  let z := a * x + b * y
  have hz : 0 ≤ z := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb' hy)
  have h := add_le_add
    (mul_le_mul_of_nonneg_left (void_support hA hb hT hz hx) ha)
    (mul_le_mul_of_nonneg_left (void_support hA hb hT hz hy) hb')
  change unfoldedVoid A T z ≤ _
  calc
    _ = a * (unfoldedVoid A T z + augmentedVoidSlope T z * (x - z)) +
        b * (unfoldedVoid A T z + augmentedVoidSlope T z * (y - z)) := by
          linear_combination (-(unfoldedVoid A T z) + augmentedVoidSlope T z * z) * hab
    _ ≤ _ := h

/-- The sharp finite comparison before normalization. -/
theorem unfoldedVoid_threePoint {A T q d ε ω v : ℝ} {D : ℝ → ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅) (hT : 1 < T) (hd : 0 < d) (hdq : d ≤ q)
    (hm : |unfoldedVoid A T (q - d) - D (q - d)| ≤ ε)
    (hc : |unfoldedVoid A T q - D q| ≤ ε)
    (hp : |unfoldedVoid A T (q + d) - D (q + d)| ≤ ε)
    (hl : v - ω ≤ (D q - D (q - d)) / d) (hr : (D (q + d) - D q) / d ≤ v + ω) :
    |augmentedVoidSlope T q - v| ≤ 2 * ε / d + ω := by
  have hq := hd.le.trans hdq
  have h₁ := void_support hA hb hT hq (sub_nonneg.mpr hdq)
  have h₂ := void_support hA hb hT hq (add_nonneg hq hd.le)
  change |augmentedVoidSlope T q - v| ≤ _
  rw [abs_le]
  obtain ⟨hm₁, hm₂⟩ := abs_le.mp hm
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
  obtain ⟨hp₁, hp₂⟩ := abs_le.mp hp
  have hL := (le_div_iff₀ hd).mp hl
  have hR := (div_le_iff₀ hd).mp hr
  constructor <;> field_simp [hd] <;> nlinarith

/-- A bound on the derivative oscillation on the strike interval supplies
both reference secants by the mean value theorem. -/
theorem unfoldedVoid_derivative_modulus {A T q d ε ω : ℝ} {D : ℝ → ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅) (hT : 1 < T) (hd : 0 < d) (hdq : d ≤ q)
    (hDiff : DifferentiableOn ℝ D (Icc (q - d) (q + d)))
    (hω : ∀ z ∈ Ioo (q - d) (q + d), |deriv D z - deriv D q| ≤ ω)
    (hm : |unfoldedVoid A T (q - d) - D (q - d)| ≤ ε)
    (hc : |unfoldedVoid A T q - D q| ≤ ε)
    (hp : |unfoldedVoid A T (q + d) - D (q + d)| ≤ ε) :
    |augmentedVoidSlope T q - deriv D q| ≤ 2 * ε / d + ω := by
  have h₁ : q - d < q := by linarith
  have h₂ : q < q + d := by linarith
  obtain ⟨l, hl, el⟩ := exists_deriv_eq_slope D h₁
    (hDiff.continuousOn.mono (Icc_subset_Icc le_rfl h₂.le))
    (hDiff.mono (fun z hz => ⟨hz.1.le, hz.2.le.trans h₂.le⟩))
  obtain ⟨r, hr, er⟩ := exists_deriv_eq_slope D h₂
    (hDiff.continuousOn.mono (Icc_subset_Icc h₁.le le_rfl))
    (hDiff.mono (fun z hz => ⟨h₁.le.trans hz.1.le, hz.2.le⟩))
  rw [show q - (q - d) = d by ring] at el
  rw [show q + d - q = d by ring] at er
  apply unfoldedVoid_threePoint hA hb hT hd hdq hm hc hp
  · rw [← el]; linarith [(abs_le.mp (hω l ⟨hl.1, hl.2.trans h₂⟩)).1]
  · rw [← er]; linarith [(abs_le.mp (hω r ⟨h₁.trans hr.1, hr.2⟩)).2]

private theorem tangent_limit {A q v : ℝ} {D : ℝ → ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hq : 0 < q) (hv : ∀ x, 0 < x → Tendsto (fun T => unfoldedVoid A T x) atTop (𝓝 (D x)))
    (hD : HasDerivAt D v q) : Tendsto (fun T => augmentedVoidSlope T q) atTop (𝓝 v) := by
  obtain ⟨hl, hr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hD
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨x,⟨hax, hx⟩, hx0⟩ := ((hl.eventually_const_lt ha).and
      (self_mem_nhdsWithin : ∀ᶠ x in 𝓝[<] q, x ∈ Iio q) |>.and
      ((eventually_gt_nhds hq).filter_mono nhdsWithin_le_nhds)).exists
    have hxq : x < q := hx
    rw [slope_def_field] at hax
    have hs := (((hv x hx0).sub (hv q hq)).div_const (x - q)).eventually_const_lt hax
    filter_upwards [hs, eventually_gt_atTop (1 : ℝ)] with T ht hT
    apply ht.trans_le
    exact (div_le_iff_of_neg (sub_neg.mpr hxq)).2 (by linarith [void_support hA hb hT hq.le hx0.le])
  · intro b hb'
    obtain ⟨y, hyb, hy⟩ := ((hr.eventually_lt_const hb').and
      (self_mem_nhdsWithin : ∀ᶠ y in 𝓝[>] q, y ∈ Ioi q)).exists
    have hqy : q < y := hy
    rw [slope_def_field] at hyb
    have hs := (((hv y (hq.trans hqy)).sub (hv q hq)).div_const (y - q)).eventually_lt_const hyb
    filter_upwards [hs, eventually_gt_atTop (1 : ℝ)] with T ht hT
    apply lt_of_le_of_lt _ ht
    exact (le_div_iff₀ (sub_pos.mpr hqy)).2 (by linarith [void_support hA hb hT hq.le (hq.trans hqy).le])

def boundaryGapCount (T q : ℝ) : ℝ :=
  (if q < unfoldedAugmentedGap T 0 then 1 else 0) + (if q < unfoldedAugmentedGap T (Ncount 0 T) then 1 else 0)

private theorem boundary_bounds (T q : ℝ) : 0 ≤ boundaryGapCount T q ∧ boundaryGapCount T q ≤ 2 := by
  unfold boundaryGapCount
  split_ifs <;> norm_num

theorem consecutiveSurvival_exact {T : ℝ} (hT : 1 < T) (hN : 0 < Ncount 0 T) (q : ℝ) :
    consecutiveSurvival T q * ((Ncount 0 T : ℝ) / (T * unfoldingScale T)) =
      -augmentedVoidSlope T q - boundaryGapCount T q / (T * unfoldingScale T) := by
  have hn : (Ncount 0 T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hd := (mul_pos (zero_lt_one.trans hT) (scale_pos hT)).ne'
  have hc : strictCount (Finset.range (Ncount 0 T + 1)) (unfoldedAugmentedGap T) q =
      strictCount (Finset.range (Ncount 0 T - 1)) (fun i => unfoldedAugmentedGap T (i + 1)) q + boundaryGapCount T q := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    unfold strictCount boundaryGapCount
    rw [hn, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.succ_sub_one]
    ring
  rw [consecutiveSurvival, augmentedVoidSlope, hc]
  field_simp [hn, hd] <;> ring

private theorem inv_length_limit : Tendsto (fun T : ℝ => (T * unfoldingScale T)⁻¹) atTop (𝓝 0) := by
  have hs : Tendsto unfoldingScale atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by positivity : 0 < 2 * Real.pi)
  exact tendsto_inv_atTop_zero.comp (tendsto_id.atTop_mul_atTop₀ hs)

theorem consecutiveSurvival_of_void {A q v : ℝ} {D : ℝ → ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hq : 0 < q) (hv : ∀ x, 0 < x → Tendsto (fun T => unfoldedVoid A T x) atTop (𝓝 (D x)))
    (hD : HasDerivAt D v q) : Tendsto (fun T => consecutiveSurvival T q) atTop (𝓝 (-v)) := by
  have he : Tendsto (fun T => boundaryGapCount T q / (T * unfoldingScale T)) atTop (𝓝 0) := by
    apply squeeze_zero' (g := fun T : ℝ => 2 * (T * unfoldingScale T)⁻¹) _ _
      (by simpa only [mul_zero] using inv_length_limit.const_mul 2)
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
      exact div_nonneg (boundary_bounds T q).1 ((mul_pos (zero_lt_one.trans hT) (scale_pos hT)).le)
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (boundary_bounds T q).2
        (inv_nonneg.mpr ((mul_pos (zero_lt_one.trans hT) (scale_pos hT)).le))
  have hn : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / (T * unfoldingScale T)) atTop (𝓝 1) := by
    simpa only [unfoldingScale, mul_div_assoc] using tendsto_count_div_mainTerm
  have h := (((tangent_limit hA hb hq hv hD).neg.sub he).div hn (by norm_num))
  simp only [sub_zero, div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_count_pos] with T hT hN
  change (-augmentedVoidSlope T q - boundaryGapCount T q / (T * unfoldingScale T)) /
    ((Ncount 0 T : ℝ) / (T * unfoldingScale T)) = consecutiveSurvival T q
  rw [← consecutiveSurvival_exact hT hN, mul_div_cancel_right₀ _ (div_ne_zero
    (Nat.cast_pos.mpr hN).ne' (mul_pos (zero_lt_one.trans hT) (scale_pos hT)).ne')]

theorem consecutiveTieFraction_of_positive_survivals {S : ℝ → ℝ}
    (hs : ∀ q, 0 < q → Tendsto (fun T => consecutiveSurvival T q) atTop (𝓝 (S q)))
    (h0 : Tendsto S (𝓝[>] 0) (𝓝 1)) : Tendsto consecutiveTieFraction atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun T => ha.trans_le (by unfold consecutiveTieFraction; positivity)
  · intro b hb
    obtain ⟨q, hq, hpos⟩ := ((h0.eventually_const_lt (by linarith : 1 - b < 1)).and
      (self_mem_nhdsWithin : ∀ᶠ q in 𝓝[>] (0 : ℝ), q ∈ Ioi 0)).exists
    filter_upwards [(hs q hpos).eventually_const_lt hq, eventually_count_pos] with T ht hn
    have hc : consecutiveTieFraction T + consecutiveSurvival T q ≤ 1 := by
      unfold consecutiveTieFraction consecutiveSurvival strictCount
      rw [← add_div, div_le_iff₀ (Nat.cast_pos.mpr hn), ← Finset.sum_add_distrib, one_mul]
      calc
        _ ≤ ∑ _i ∈ Finset.range (Ncount 0 T - 1), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          by_cases h : augmentedCutoffGap T (i + 1) = 0
          · simp [h, unfoldedAugmentedGap, not_lt_of_ge (show 0 ≤ q from hpos.le)]
          · simp [h]; split_ifs <;> norm_num
        _ ≤ _ := by simpa using (Nat.cast_le.mpr (Nat.sub_le (Ncount 0 T) 1) :
          ((Ncount 0 T - 1 : ℕ) : ℝ) ≤ (Ncount 0 T : ℝ))
    linarith

#print axioms unfoldedVoid_convexOn
#print axioms unfoldedVoid_threePoint
#print axioms consecutiveSurvival_of_void
#print axioms consecutiveTieFraction_of_positive_survivals
end RiemannResearch.Analysis.PrimeCountingWindow
