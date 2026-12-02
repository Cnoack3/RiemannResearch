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

theorem unfoldedVoid_rightSlope {A T q : ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅) (hT : 1 < T) (hq : 0 ≤ q) :
    Tendsto (fun u => (unfoldedVoid A T u - unfoldedVoid A T q) / (u - q))
      (𝓝[>] q) (𝓝 (augmentedVoidSlope T q)) := by
  have hs : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  have hu : Tendsto (fun u : ℝ => u / unfoldingScale T)
      (𝓝[>] q) (𝓝[>] (q / unfoldingScale T)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · exact ((tendsto_id : Tendsto (fun u : ℝ => u) (𝓝 q) (𝓝 q)).div_const
        (unfoldingScale T)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact (div_lt_div_iff_of_pos_right hs).mpr hu
  have hcset : (Finset.range (Ncount 0 T + 1)).filter
      (fun i => q / unfoldingScale T < augmentedCutoffGap T i) =
      (Finset.range (Ncount 0 T + 1)).filter
      (fun i => q < unfoldedAugmentedGap T i) := by
    ext i
    simp only [Finset.mem_filter, unfoldedAugmentedGap, div_lt_iff₀ hs, mul_comm]
  have hc : ((((Finset.range (Ncount 0 T + 1)).filter
      (fun i => q / unfoldingScale T < augmentedCutoffGap T i)).card : ℕ) : ℝ) =
      strictCount (Finset.range (Ncount 0 T + 1)) (unfoldedAugmentedGap T) q := by
    simp only [strictCount, Finset.sum_boole, hcset]
  have H := ((primeVoidFraction_rightSlope hA hb (zero_lt_one.trans hT)
    (div_nonneg hq hs.le)).comp hu).div_const (unfoldingScale T)
  rw [hc, div_div] at H
  apply H.congr'
  exact Eventually.of_forall fun u => by
    dsimp only [Function.comp_def, unfoldedVoid]
    rw [← sub_div, div_div, div_mul_cancel₀ _ hs.ne']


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

/-- Exact signed error, with occurrence normalization and both boundary gaps. -/
theorem consecutiveSurvival_error_identity {T : ℝ}
    (hT : 1 < T) (hN : 0 < Ncount 0 T) (q v : ℝ) :
    consecutiveSurvival T q + v =
      -(T * unfoldingScale T / (Ncount 0 T : ℝ)) * (augmentedVoidSlope T q - v) +
      (1 - T * unfoldingScale T / (Ncount 0 T : ℝ)) * v -
      boundaryGapCount T q / (Ncount 0 T : ℝ) := by
  have hn : (Ncount 0 T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hs : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  have hd : T * unfoldingScale T ≠ 0 := (mul_pos (zero_lt_one.trans hT) hs).ne'
  have he := consecutiveSurvival_exact hT hN q
  field_simp [hn, hd] at he ⊢
  nlinarith only [he]

/-- Transfer a slope error without replacing the boundary indicators by a bound. -/
theorem consecutiveSurvival_error_of_slope {T q v E : ℝ}
    (hT : 1 < T) (hN : 0 < Ncount 0 T)
    (hE : |augmentedVoidSlope T q - v| ≤ E) :
    |consecutiveSurvival T q + v| ≤
      (T * unfoldingScale T / (Ncount 0 T : ℝ)) * E +
      |T * unfoldingScale T / (Ncount 0 T : ℝ) - 1| * |v| +
      boundaryGapCount T q / (Ncount 0 T : ℝ) := by
  let R := T * unfoldingScale T / (Ncount 0 T : ℝ)
  have hs : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  have hR : 0 ≤ R := (div_pos (mul_pos (zero_lt_one.trans hT) hs) (Nat.cast_pos.mpr hN)).le
  have hb : 0 ≤ boundaryGapCount T q := by
    unfold boundaryGapCount
    split_ifs <;> norm_num
  have hbN : 0 ≤ boundaryGapCount T q / (Ncount 0 T : ℝ) :=
    div_nonneg hb (Nat.cast_nonneg _)
  rw [consecutiveSurvival_error_identity hT hN q v]
  change |(-R * (augmentedVoidSlope T q - v) + (1 - R) * v) -
      boundaryGapCount T q / (Ncount 0 T : ℝ)| ≤
      R * E + |R - 1| * |v| + boundaryGapCount T q / (Ncount 0 T : ℝ)
  calc
    _ ≤ |(-R * (augmentedVoidSlope T q - v) + (1 - R) * v)| +
        |boundaryGapCount T q / (Ncount 0 T : ℝ)| := abs_sub _ _
    _ ≤ |-R * (augmentedVoidSlope T q - v)| + |(1 - R) * v| +
        |boundaryGapCount T q / (Ncount 0 T : ℝ)| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ = R * |augmentedVoidSlope T q - v| + |R - 1| * |v| +
        boundaryGapCount T q / (Ncount 0 T : ℝ) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hR, abs_sub_comm 1 R, abs_of_nonneg hbN]
    _ ≤ _ := by
      gcongr

/-- The three-point derivative-modulus estimate with the exact count normalization. -/
theorem consecutiveSurvival_derivative_modulus
    {A T q d ε ω : ℝ} {D : ℝ → ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅) (hT : 1 < T) (hN : 0 < Ncount 0 T)
    (hd : 0 < d) (hdq : d ≤ q)
    (hDiff : DifferentiableOn ℝ D (Icc (q - d) (q + d)))
    (hω : ∀ z ∈ Ioo (q - d) (q + d), |deriv D z - deriv D q| ≤ ω)
    (hm : |unfoldedVoid A T (q - d) - D (q - d)| ≤ ε)
    (hc : |unfoldedVoid A T q - D q| ≤ ε)
    (hp : |unfoldedVoid A T (q + d) - D (q + d)| ≤ ε) :
    |consecutiveSurvival T q + deriv D q| ≤
      (T * unfoldingScale T / (Ncount 0 T : ℝ)) * (2 * ε / d + ω) +
      |T * unfoldingScale T / (Ncount 0 T : ℝ) - 1| * |deriv D q| +
      boundaryGapCount T q / (Ncount 0 T : ℝ) :=
  consecutiveSurvival_error_of_slope hT hN
    (unfoldedVoid_derivative_modulus hA hb hT hd hdq hDiff hω hm hc hp)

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

theorem unfoldedVoid_antitoneOn {A T : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (hT : 1 < T) :
    AntitoneOn (unfoldedVoid A T) (Ici 0) := by
  intro x hx y hy hxy
  rw [unfoldedVoid_eq_stopLoss hA hb hT hy,
    unfoldedVoid_eq_stopLoss hA hb hT hx]
  have hs : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  apply div_le_div_of_nonneg_right _ (mul_pos (zero_lt_one.trans hT) hs).le
  unfold RiemannResearch.ZeroOrdinateStopLoss.stopLossSum
  exact Finset.sum_le_sum fun i _ => max_le_max (sub_le_sub_left hxy _) le_rfl

/-- A countable family of positive-width void limits suffices. -/
theorem unfoldedVoid_tendsto_of_rational {A q : ℝ} {D : ℝ → ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅) (hq : 0 < q)
    (hD : ContinuousOn D (Ioi 0))
    (hv : ∀ r : ℚ, 0 < r → Tendsto (fun T => unfoldedVoid A T (r : ℝ))
      atTop (𝓝 (D (r : ℝ)))) :
    Tendsto (fun T => unfoldedVoid A T q) atTop (𝓝 (D q)) := by
  have hcont : ContinuousAt D q := hD.continuousAt (isOpen_Ioi.mem_nhds hq)
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont
      (D q - a) (sub_pos.mpr ha)
    obtain ⟨r, hqr, hrδ⟩ := exists_rat_btwn (show q < q + δ by linarith)
    have hrpos : 0 < (r : ℝ) := hq.trans hqr
    have hrpos' : 0 < r := by exact_mod_cast hrpos
    have hdist : dist (r : ℝ) q < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hqr)]
      linarith
    have H := hclose hdist
    rw [Real.dist_eq] at H
    have hDr : a < D (r : ℝ) := by linarith [(abs_lt.mp H).1]
    filter_upwards [(hv r hrpos').eventually_const_lt hDr,
      eventually_gt_atTop (1 : ℝ)] with T hTa hT
    exact hTa.trans_le (unfoldedVoid_antitoneOn hA hb hT hq.le hrpos.le hqr.le)
  · intro b hb'
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont
      (b - D q) (sub_pos.mpr hb')
    have hlo : max (0 : ℝ) (q - δ) < q := max_lt hq (by linarith)
    obtain ⟨r, hr, hrq⟩ := exists_rat_btwn hlo
    have hrpos : 0 < (r : ℝ) := (le_max_left 0 (q - δ)).trans_lt hr
    have hrpos' : 0 < r := by exact_mod_cast hrpos
    have hrδ : q - δ < (r : ℝ) := (le_max_right 0 (q - δ)).trans_lt hr
    have hdist : dist (r : ℝ) q < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hrq)]
      linarith
    have H := hclose hdist
    rw [Real.dist_eq] at H
    have hDr : D (r : ℝ) < b := by linarith [(abs_lt.mp H).2]
    filter_upwards [(hv r hrpos').eventually_lt_const hDr,
      eventually_gt_atTop (1 : ℝ)] with T hTb hT
    exact (unfoldedVoid_antitoneOn hA hb hT hrpos.le hq.le hrq.le).trans_lt hTb

/-- Rational void convergence gives the strict occurrence-normalized gap law. -/
theorem consecutiveSurvival_of_rational_void {A q v : ℝ} {D : ℝ → ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅) (hq : 0 < q)
    (hcont : ContinuousOn D (Ioi 0))
    (hv : ∀ r : ℚ, 0 < r → Tendsto (fun T => unfoldedVoid A T (r : ℝ))
      atTop (𝓝 (D (r : ℝ))))
    (hD : HasDerivAt D v q) :
    Tendsto (fun T => consecutiveSurvival T q) atTop (𝓝 (-v)) :=
  consecutiveSurvival_of_void hA hb hq
    (fun _ hx => unfoldedVoid_tendsto_of_rational hA hb hx hcont hv) hD

#print axioms unfoldedVoid_rightSlope
#print axioms consecutiveSurvival_error_identity
#print axioms consecutiveSurvival_error_of_slope
#print axioms consecutiveSurvival_derivative_modulus
#print axioms unfoldedVoid_tendsto_of_rational
#print axioms consecutiveSurvival_of_rational_void
#print axioms unfoldedVoid_convexOn
#print axioms unfoldedVoid_threePoint
#print axioms consecutiveSurvival_of_void
#print axioms consecutiveTieFraction_of_positive_survivals
end RiemannResearch.Analysis.PrimeCountingWindow
