import RiemannResearch.Analysis.ActualSelbergUnitBand
import RiemannResearch.Analysis.ActualZeroCriticalLineTailFraction

/-!
# The part of slope two that follows from critical-line density one

The off-line proportion supplies a one-log slope-two bound throughout a
microscopic band whose scaled width tends to infinity. The prefactor tends to
zero uniformly on strictly positive displacements in this band. No rate for
the critical-line proportion, and no positive fixed width, is assumed.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- Add a positive vanishing term so that the radius is defined even when
the off-line mass vanishes exactly. -/
def densityRadiusBudget (T : ℝ) : ℝ :=
  strictTail T 0 / (Ncount 0 T : ℝ) + T⁻¹

def densitySlopeTwoRadius (T : ℝ) : ℝ := -(Real.log (densityRadiusBudget T)) / 4

theorem densityRadiusBudget_tendsto
    (h : Tendsto (fun T : ℝ => (N0 0 T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1)) :
    Tendsto densityRadiusBudget atTop (𝓝 0) := by
  have hz := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  have htail : Tendsto (fun T : ℝ => strictTail T 0 / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
    simp only [sub_self] at hz
    apply hz.congr'
    filter_upwards [eventually_count_pos] with T hp
    have hN : (Ncount 0 T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
    have hsplit := strictTail_zero_add_onLineCount T
    field_simp [hN]
    all_goals linarith only [hsplit]
  change Tendsto (fun T : ℝ => strictTail T 0 / (Ncount 0 T : ℝ) + T⁻¹) atTop (𝓝 0)
  simpa only [add_zero] using htail.add
    (tendsto_inv_atTop_zero : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0))

private theorem densityRadiusBudget_pos {T : ℝ} (ht : 0 < T) : 0 < densityRadiusBudget T := by
  have hnon : 0 ≤ strictTail T 0 := by
    rw [strictTail_eq_realSum]
    apply realSum_nonneg
    intro ρ _
    split_ifs <;> norm_num
  exact add_pos_of_nonneg_of_pos (div_nonneg hnon (Nat.cast_nonneg _)) (inv_pos.mpr ht)

/-- Density one forces the explicit radius in units of 1/log T to diverge. -/
theorem densitySlopeTwoRadius_tendsto
    (h : Tendsto (fun T : ℝ => (N0 0 T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1)) :
    Tendsto densitySlopeTwoRadius atTop atTop := by
  apply tendsto_atTop.2
  intro B
  filter_upwards [(densityRadiusBudget_tendsto h).eventually_lt_const (Real.exp_pos (-4*B)),
    eventually_gt_atTop (0 : ℝ)] with T hs hT
  have hl := Real.log_lt_log (densityRadiusBudget_pos hT) hs
  rw [Real.log_exp] at hl
  unfold densitySlopeTwoRadius
  linarith only [hl]

/-- The radius and its vanishing prefactor come from the measured off-line
mass. This is uniform for all strictly positive d with d log T up to the
radius. In particular it does not use a prescribed polynomial rate. -/
theorem eventually_slopeTwo_on_densityRadius :
    ∀ᶠ T : ℝ in atTop, ∀ d : ℝ, 0 < d → d * Real.log T ≤ densitySlopeTwoRadius T →
      rightInclusiveCount T (1 / 2+d) ≤
        Real.exp (-(2 * densitySlopeTwoRadius T)) * (T ^ (1-2*d) * Real.log T) := by
  have hpi : 1 / (2 * Real.pi) < 1 :=
    (div_lt_one (by positivity)).2 (by linarith [Real.pi_gt_three])
  filter_upwards [eventually_count_le_log_of_lt hpi, eventually_count_pos,
    eventually_gt_atTop (1 : ℝ)] with T hupper hN hT d hd hw
  have hTp := zero_lt_one.trans hT
  have hNpos : 0 < (Ncount 0 T : ℝ) := Nat.cast_pos.mpr hN
  let r := densitySlopeTwoRadius T
  let q := densityRadiusBudget T
  have hq : 0 < q := densityRadiusBudget_pos hTp
  have ht : strictTail T 0 ≤ q * (Ncount 0 T : ℝ) := (div_le_iff₀ hNpos).mp
    (le_add_of_nonneg_right (inv_nonneg.mpr hTp.le))
  have hmass := twice_inclusive_count_le_off_line (show 1 / 2 < 1 / 2+d by linarith) T
  rw [rightBoundaryCount, ← onLineCount_eq_realSum] at hmass
  have hpartition := strictTail_zero_add_onLineCount T
  have hrhs := mul_le_mul_of_nonneg_left hupper hq.le
  have htot : rightInclusiveCount T (1 / 2+d) ≤ q * (T * Real.log T) := by
    have hinc := rightInclusiveCount_nonneg T (1 / 2+d)
    change q * (Ncount 0 T : ℝ) ≤ q * (1 * T * Real.log T) at hrhs
    rw [one_mul] at hrhs
    linarith only [hmass, hpartition, hinc, ht, hrhs]
  have hqexp : q = Real.exp (-(4*r)) := by
    have hr : -(4*r) = Real.log q := by
      dsimp [r, q, densitySlopeTwoRadius]
      ring
    rw [hr, Real.exp_log hq]
  have hscale := Real.exp_le_exp.mpr (show -(4*r) ≤ -(2*r) + -(2 * Real.log T) * d by
    change d * Real.log T ≤ r at hw
    linarith only [hw])
  have hpower := selberg_power_kernel_eq_exp T 2 (1 / 2+d) hTp
  rw [show 1 / 2+d-1 / 2 = d by ring] at hpower
  change rightInclusiveCount T (1 / 2+d) ≤ Real.exp (-(2*r)) * (T ^ (1-2*d) * Real.log T)
  rw [hpower]
  calc
    _ ≤ q * (T * Real.log T) := htot
    _ = Real.exp (-(4*r)) * (T * Real.log T) := by rw [hqexp]
    _ ≤ Real.exp (-(2*r) + -(2 * Real.log T) * d) * (T * Real.log T) :=
      mul_le_mul_of_nonneg_right hscale (mul_nonneg hTp.le (Real.log_pos hT).le)
    _ = _ := by rw [Real.exp_add]; ring

/-- Density one supplies a widening microscopic band with a vanishing
coefficient for slope two. Full-strip Selberg density is a different target. -/
theorem densityOne_slopeTwo_on_widening_band
    (h : Tendsto (fun T : ℝ => (N0 0 T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1)) :
    Tendsto densitySlopeTwoRadius atTop atTop ∧
      Tendsto (fun T => Real.exp (-(2 * densitySlopeTwoRadius T))) atTop (𝓝 0) ∧
      ∀ᶠ T : ℝ in atTop, ∀ d : ℝ, 0 < d → d * Real.log T ≤ densitySlopeTwoRadius T →
        rightInclusiveCount T (1 / 2+d) ≤
          Real.exp (-(2 * densitySlopeTwoRadius T)) * (T ^ (1-2*d) * Real.log T) := by
  have hr := densitySlopeTwoRadius_tendsto h
  have hc : Tendsto (fun T => Real.exp (-(2 * densitySlopeTwoRadius T))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Function.comp_def] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (hr.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  exact ⟨hr, hc, eventually_slopeTwo_on_densityRadius⟩

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.densityOne_slopeTwo_on_widening_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms densityOne_slopeTwo_on_widening_band

end RiemannResearch.Analysis.ActualZeroOrdinate
