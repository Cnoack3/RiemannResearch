import RiemannResearch.Analysis.FSZModes
import RiemannResearch.Analysis.FZMetricHeights
import RiemannResearch.Analysis.FZActualPrimitive
import RiemannResearch.Analysis.FZResonantPrimitive
import RiemannResearch.Analysis.FZWeakLimits
import RiemannResearch.Analysis.FZEndpointBudget
import RiemannResearch.Analysis.FZStripTransfer
import RiemannResearch.Analysis.FZGrowingBand

/-!
# A metric version of FSZ Conjecture 3 on expanding frequency lattices

Source for the exponential sum and target polynomial x-window: Ford,
Soundararajan and Zaharescu, arXiv:0805.2745v3, (1.5). Here the powers
are sampled at x = exp(2πkα). The permitted integer range grows like
T^(1/64). The null set of scales is independent of the harmonic and height.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate GeneralFrequencyFMZ

theorem mode_of_interval_bound {α T B : ℝ} (ha : 0 < α) (ht : 0 < T)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, |M α T t| ≤ B) {k : ℤ} (hk : k ≠ 0) :
    ‖ordinateSum T (omega α k)‖ / T ≤ 2 * π * |(k : ℝ)| * B := by
  have hu : omega α k ≠ 0 := by simp [omega, ha.ne', hk, Real.pi_ne_zero]
  have he := congrArg norm (primitive_wave α T k)
  rw [norm_mul,norm_neg,reading_wave ha,GrowingBand.mode_norm ht hu] at he
  have hp : ‖pair (M α T) (wave k)‖ ≤ B := by
    unfold pair
    refine (norm_integral_le_integral_norm _).trans ?_
    have hm := integral_mono_ae (int_cont_pair (int_M α T) (wave_cont k)).norm
      (integrable_const (μ:=unitMeasure) B)
      (show ∀ᵐ t ∂unitMeasure, ‖(M α T t : ℂ) * wave k t‖ ≤ B from by
        filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0 : ℝ)) (b:=1))]
          with t h
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,wave_norm,mul_one]
        exact hs t (Ioc_subset_Icc_self h))
    simpa [unitMeasure,Real.volume_real_Ioc] using hm
  rw [← he]
  refine (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans_eq ?_
  simp only [rate, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_intCast]

theorem ae_lattice_power :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ α : ℝ, 0 < α → ∀ᶠ T : ℝ in atTop,
      ∀ k : ℤ, k ≠ 0 → |(k : ℝ)| ≤ √(rootHeight T) →
        ‖ordinateSum T (omega α k)‖ / T ≤ C * Real.log T / √(rootHeight T) := by
  obtain ⟨C,hC,h⟩ := ae_sharp_power
  refine ⟨2 * π * C, by positivity, ?_⟩
  filter_upwards [h] with α hα
  intro ha
  filter_upwards [hα, eventually_gt_atTop (1 : ℝ)] with T hs hT
  have ht := zero_lt_one.trans hT
  have hr : 0 < rootHeight T := by unfold rootHeight; positivity
  have hsqrt := Real.sqrt_pos.mpr hr
  have hlog := Real.log_pos hT
  have hM : ∀ t ∈ Icc (0 : ℝ) 1, |M α T t| ≤ C * Real.log T / rootHeight T := by
    intro t ht'
    simpa only [sharp, (M_ends α T).1, sub_zero] using
      (hs 0 (left_mem_Icc.mpr zero_le_one) t ht').1
  intro k hk hk'
  refine (mode_of_interval_bound ha ht hM hk).trans ?_
  calc
    _ ≤ 2 * π * √(rootHeight T) * (C * Real.log T / rootHeight T) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk' (by positivity))
        (by positivity)
    _ = _ := by
      rw [← mul_div_assoc]
      apply (div_eq_div_iff hr.ne' hsqrt.ne').mpr
      calc
        _ = 2 * π * C * Real.log T * √(rootHeight T) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hr.le]

theorem log_sqrt_height :
    Tendsto (fun T => Real.log T / √(rootHeight T)) atTop (𝓝 0) := by
  have hu := Real.tendsto_sqrt_atTop.comp root_top
  have hlim := (Real.log_div_self_tendsto_zero.comp hu).const_mul 64
  rw [mul_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
  have hr : 0 < rootHeight T := by unfold rootHeight; positivity
  have heq := congrArg Real.log (root_identity ht)
  rw [Real.log_pow] at heq
  push_cast at heq
  change 64 * (Real.log (√(rootHeight T)) / √(rootHeight T)) = _
  rw [Real.log_sqrt hr.le, ← heq]
  ring

end RiemannResearch.Analysis.FZInterval

end

section
open Filter MeasureTheory
open scoped Real
namespace RiemannResearch.Analysis.FZInterval

/-- For a.e. positive scale the lattice restriction of Conjecture 3
holds unconditionally, simultaneously for all polynomial windows. -/
theorem ae_upperBand : ∀ᵐ α : ℝ, 0 < α → UpperBand α := by
  obtain ⟨C,hC,h⟩ := ae_lattice_power
  filter_upwards [h] with α hα
  intro ha A ε hA he
  have hA' : 0 < A := by linarith
  have hw : 0 < 2 * π * α := by positivity
  have h₁ := log_sqrt_height.const_mul A
  have h₂ := log_sqrt_height.const_mul C
  rw [mul_zero] at h₁ h₂
  have h₃ := Real.log_div_self_tendsto_zero.comp Real.tendsto_log_atTop
  filter_upwards [hα ha, h₁.eventually_lt_const hw, h₂.eventually_lt_const he,
    h₃.eventually_lt_const (show (0 : ℝ) < 1 / 5 by norm_num), eventually_gt_atTop (1 : ℝ)]
    with T ht hband hsmall hlow hT
  have hlog := Real.log_pos hT
  have hr : 0 < √(rootHeight T) := by unfold rootHeight; positivity
  change Real.log (Real.log T) / Real.log T < 1 / 5 at hlow
  rw [div_lt_iff₀ hlog] at hlow
  rw [← mul_div_assoc, div_lt_iff₀ hr] at hband
  intro k hk hk'
  have hv : |omega α k| = 2 * π * α * |(k : ℝ)| := by
    rw [show omega α k = 2 * π * α * (k : ℝ) by unfold omega; ring, abs_mul, abs_of_pos hw]
  have hn : k ≠ 0 := by
    intro heq
    rw [hv, heq, Int.cast_zero, abs_zero, mul_zero] at hk
    linarith
  rw [hv] at hk'
  apply (ht k hn ((mul_le_mul_iff_right₀ hw).mp (hk'.trans hband.le))).trans
  simpa only [mul_div_assoc] using hsmall.le

end RiemannResearch.Analysis.FZInterval

end
