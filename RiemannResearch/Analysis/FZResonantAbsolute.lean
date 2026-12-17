import RiemannResearch.Analysis.FZResonantPrimitive
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Lean.Util.CollectAxioms

/-!
# First absolute moment of the resonant primitive

Compact Orbit, discrepancy constants. The sign on the first half period
turns the absolute moment into the odd part of the dilogarithm series.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

private theorem wave_im_nat (j : ℕ) (x : ℝ) :
    (wave (j : ℤ) x).im = Real.sin (2 * Real.pi * j * x) := by
  rw [wave, fourier_coe_apply]
  have he : 2 * (Real.pi : ℂ) * Complex.I * (↑(j : ℤ) : ℂ) * ↑x / (↑(1 : ℝ) : ℂ) =
      ↑(2 * Real.pi * j * x) * Complex.I := by push_cast; ring
  rw [he]
  simp [Complex.exp_im]

theorem bias_first_half {r K x : ℝ} (hr : 0 ≤ r) (hl : r < 1) (hK : 0 ≤ K)
    (hx : x ∈ Icc (0 : ℝ) (1 / 2)) : |bias K r 1 x| = -bias K r 1 x := by
  apply abs_of_nonpos
  rw [bias, harmonicLog, Complex.log_im, Complex.arg, if_pos (disc_right hr hl _ _).le]
  apply mul_nonpos_of_nonneg_of_nonpos hK
  rw [← Real.arcsin_zero]
  apply Real.arcsin_le_arcsin
  apply div_nonpos_of_nonpos_of_nonneg _ (norm_nonneg _)
  rw [disc, Complex.sub_im, Complex.one_im, zero_sub, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, wave_im_nat, Nat.cast_one, mul_one]
  apply neg_nonpos.mpr
  exact mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg (by positivity) hx.1) (by nlinarith [Real.pi_pos, hx.2]))

theorem bias_stride_integral {r : ℝ} (hr : 0 ≤ r) (hl : r < 1) (K : ℝ)
    {q : ℕ} (hq : 0 < q) :
    (∫ x, |bias K r q x| ∂unitMeasure) =
      2 * ∫ x in (0 : ℝ)..1 / 2, |bias K r 1 x| := by
  let F := fun x => |bias K r 1 x|
  have hc : Continuous F := (smooth_bias hr hl K 1).continuous.abs
  have hp (j : ℕ) (x : ℝ) : F (x + j) = F x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, ← add_assoc, ← ih]
      simp [F, bias, harmonicLog, disc, wave]
  have hsum (n : ℕ) : (∫ x in (0 : ℝ)..(n : ℝ), F x) =
      n * ∫ x in (0 : ℝ)..1, F x := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := intervalIntegral.integral_comp_add_right (a := 0) (b := 1) F (n : ℝ)
      simp only [hp, zero_add, add_comm (1 : ℝ)] at h
      rw [Nat.cast_succ, ← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 (n : ℝ)) (hc.intervalIntegrable _ _), ih, ← h]
      ring
  have hcomp : (fun x => |bias K r q x|) = fun x => F ((q : ℝ) * x) := by
    funext x
    have hw : wave (q : ℤ) x = wave (1 : ℕ) ((q : ℝ) * x) := by
      rw [wave, wave, fourier_coe_apply, fourier_coe_apply]
      congr 1
      push_cast
      ring
    simp only [F, bias, harmonicLog, disc, hw]
  have hs := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1 / 2) F 1
  have hf (x : ℝ) : F (1 - x) = F x := by simp only [F, bias_odd hr hl, abs_neg]
  simp only [hf, sub_zero, show (1:ℝ) - 1 / 2 = 1 / 2 by norm_num] at hs
  have hq' : (q : ℝ) ≠ 0 := by positivity
  rw [hcomp]
  unfold unitMeasure
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_comp_mul_left F hq', mul_zero, mul_one, hsum, smul_eq_mul,
    inv_mul_cancel_left₀ hq', ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (1 / 2)) (hc.intervalIntegrable _ _), ← hs, two_mul]

private def sineTerm (K r : ℝ) (j : ℕ) (x : ℝ) :=
  K * r ^ j / j * Real.sin (2 * Real.pi * j * x)

private theorem sineTerm_half (K r : ℝ) (j : ℕ) :
    (∫ x in (0:ℝ)..1 / 2, sineTerm K r j x) =
      K * r ^ j / (2 * Real.pi * (j : ℝ) ^ 2) * (1 - (-1) ^ j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [sineTerm]
  have h : 2 * Real.pi * j ≠ 0 := by positivity
  unfold sineTerm
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left Real.sin h,
    smul_eq_mul, integral_sin, mul_zero, Real.cos_zero,
    show 2 * Real.pi * j * (1 / 2) = j * Real.pi by ring, Real.cos_nat_mul_pi]
  ring

theorem bias_absolute_series {r K : ℝ} (hr : 0 ≤ r) (hl : r < 1) (hK : 0 ≤ K)
    {q : ℕ} (hq : 0 < q) :
    HasSum (fun j : ℕ => K * r ^ j / (Real.pi * (j : ℝ) ^ 2) * (1 - (-1) ^ j))
      (∫ x, |bias K r q x| ∂unitMeasure) := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (1 / 2))
  have : IsFiniteMeasure μ := by unfold μ; infer_instance
  have hi (j : ℕ) : Integrable (sineTerm K r j) μ := by
    have hc : Continuous (sineTerm K r j) := by unfold sineTerm; fun_prop
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hs : Summable (fun j : ℕ => ∫ x, ‖sineTerm K r j x‖ ∂μ) := by
    refine ((summable_geometric_of_lt_one hr hl).mul_left K).of_nonneg_of_le
      (fun j => integral_nonneg (fun _ => norm_nonneg _)) fun j => ?_
    calc
      _ ≤ ∫ _ : ℝ, K * r ^ j ∂μ := by
        refine integral_mono (hi j).norm (integrable_const _) fun x => ?_
        rw [sineTerm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ K * r ^ j / j)]
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · simp [hK]
        exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
          (div_le_self (by positivity) (by exact_mod_cast hj))
      _ ≤ _ := by
        simp only [μ, integral_const, measureReal_restrict_apply_univ, Real.volume_real_Ioc,
          sub_zero, max_eq_left (by norm_num : (0:ℝ) ≤ 1 / 2), smul_eq_mul]
        nlinarith [show 0 ≤ K * r ^ j by positivity]
  have he (x : ℝ) : ∑' j, sineTerm K r j x = -bias K r 1 x := by
    have h := ((series_log hr hl 1 0 x).map Complex.imCLM.toAddMonoidHom
      Complex.imCLM.continuous).mul_left (-K)
    change HasSum (fun j => -K * (term r 1 0 j x).im) (-K * (harmonicLog r 1 x * wave 0 x).im) at h
    rw [wave_zero, mul_one] at h
    have hterm (j : ℕ) : sineTerm K r j x = -K * (term r 1 0 j x).im := by
      have hu : -((r : ℂ) ^ j) / (j : ℂ) = ((-(r ^ j) / (j : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [term, wave_zero, mul_one, mul_one, hu, Complex.mul_im, Complex.ofReal_im,
        Complex.ofReal_re, zero_mul, add_zero, wave_im_nat, sineTerm]
      ring
    simp_rw [hterm]
    rw [h.tsum_eq]
    simp [bias]
  have ht := (hasSum_integral_of_summable_integral_norm hi hs).mul_left 2
  have heq : (∫ x, ∑' j, sineTerm K r j x ∂μ) =
      ∫ x in (0:ℝ)..1 / 2, |bias K r 1 x| := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    unfold μ
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1 / 2))]
      with x hx
    rw [he, bias_first_half hr hl hK (Ioc_subset_Icc_self hx)]
  rw [bias_stride_integral hr hl K hq, ← heq]
  have hterm (j : ℕ) :
      2 * (∫ x, sineTerm K r j x ∂μ) =
        K * r ^ j / (Real.pi * (j : ℝ) ^ 2) * (1 - (-1) ^ j) := by
    unfold μ
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1 / 2), sineTerm_half]
    ring
  simp_rw [hterm] at ht
  exact ht

open Lean in
run_cmd do
  for decl in [``bias_absolute_series] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end RiemannResearch.Analysis.FZInterval
