import RiemannResearch.Analysis.FZResonantPrimitive
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Lean.Util.CollectAxioms

/-!
# Second moment of the Ford–Zaharescu resonant primitive

The Compact Orbit discrepancy constants entry asks for the L² constant.
Pair the absolutely convergent logarithm with its own imaginary part.
The frequency stride cancels, leaving the dilogarithm series.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

theorem bias_square_term {r : ℝ} (hr : 0 ≤ r) (hl : r < 1) (K : ℝ)
    {q : ℕ} (hq : 0 < q) (j : ℕ) :
    K * (∫ x, (bias K r q x : ℂ) * term r q 0 j x ∂unitMeasure).im =
      K ^ 2 / 2 * (r ^ 2) ^ j / (j : ℝ) ^ 2 := by
  have hpair : (∫ x, (bias K r q x : ℂ) * term r q 0 j x ∂unitMeasure) =
      (-((r : ℂ) ^ j) / (j : ℂ)) * pair (bias K r q) (wave ((j : ℤ) * q)) := by
    rw [pair, ← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simp only [term, wave_zero]
    ring
  rw [hpair]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  have h := bias_mode_mul hr hl K hq hj
  rw [rate] at h
  push_cast at h
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hj' : (j : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have he : pair (bias K r q) (wave ((j : ℤ) * q)) =
      -Complex.I * ((K * r ^ j / (2 * j) : ℝ) : ℂ) := by
    have hn : (2 : ℂ) * Real.pi * Complex.I * ((j : ℂ) * q) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero)
        (mul_ne_zero hj' hq')
    apply mul_left_cancel₀ hn
    rw [h]
    push_cast
    calc
      _ = -(Complex.I ^ 2) * Real.pi * q * K * (r : ℂ) ^ j *
          ((2 * (j : ℂ)) / (2 * (j : ℂ))) := by
        rw [div_self (mul_ne_zero (by norm_num) hj'), Complex.I_sq]
        ring
      _ = _ := by ring
  rw [he, show -((r : ℂ) ^ j) / (j : ℂ) = ((-(r ^ j) / (j : ℝ) : ℝ) : ℂ) by push_cast; rfl]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, add_zero, zero_add]
  rw [← pow_mul, mul_comm 2 j, pow_mul]
  ring

theorem bias_square_series {r : ℝ} (hr : 0 ≤ r) (hl : r < 1)
    {K : ℝ} (hK : 0 ≤ K) {q : ℕ} (hq : 0 < q) :
    HasSum (fun j : ℕ => K ^ 2 / 2 * (r ^ 2) ^ j / (j : ℝ) ^ 2)
      (∫ x, (bias K r q x) ^ 2 ∂unitMeasure) := by
  let F := fun (j : ℕ) (x : ℝ) => (bias K r q x : ℂ) * term r q 0 j x
  have hb : Continuous (fun x => (bias K r q x : ℂ)) :=
    Complex.continuous_ofReal.comp (smooth_bias hr hl K q).continuous
  have hi (j : ℕ) : Integrable (F j) unitMeasure :=
    on_unit (hb.mul (continuous_const.mul ((wave_cont _).mul (wave_cont _))))
  have hs : Summable (fun j : ℕ => ∫ x, ‖F j x‖ ∂unitMeasure) := by
    refine ((summable_geometric_of_lt_one hr hl).mul_left (K * Real.arcsin r)).of_nonneg_of_le
      (fun j => integral_nonneg (fun x => norm_nonneg _)) fun j => ?_
    calc
      _ ≤ ∫ _ : ℝ, K * Real.arcsin r * r ^ j ∂unitMeasure := by
        refine integral_mono (hi j).norm (integrable_const _) fun x => ?_
        unfold F
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul (bias_bound hr hl hK q x) ?_ (norm_nonneg _)
          ((abs_nonneg _).trans (bias_bound hr hl hK q x))
        simp only [term, norm_mul, norm_div, norm_neg, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hr, wave_norm, mul_one, Complex.norm_natCast]
        rcases Nat.eq_zero_or_pos j with rfl | h
        · simp
        exact div_le_self (by positivity) (by exact_mod_cast h)
      _ = _ := by simp [unitMeasure, Real.volume_real_Ioc]
  let G := fun x => (bias K r q x : ℂ) * harmonicLog r q x
  have ht := hasSum_integral_of_summable_integral_norm hi hs
  have hG : (fun x => ∑' j : ℕ, F j x) = G := by
    funext x
    simpa only [F, G, wave_zero, mul_one] using
      ((series_log hr hl q 0 x).mul_left (bias K r q x : ℂ)).tsum_eq
  rw [hG] at ht
  have hg : Integrable G unitMeasure := by
    have hw : Continuous (disc r q) := continuous_const.sub (continuous_const.mul (wave_cont q))
    exact on_unit (hb.mul (hw.clog (fun x => Or.inl (disc_right hr hl q x))))
  have he : K * (∫ x, G x ∂unitMeasure).im = ∫ x, (bias K r q x) ^ 2 ∂unitMeasure := by
    have hi' : (∫ x, (G x).im ∂unitMeasure) = (∫ x, G x ∂unitMeasure).im :=
      Complex.imCLM.integral_comp_comm hg
    rw [← hi', ← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simp only [G, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, bias]
    ring
  rw [← he]
  have hh := (ht.map Complex.imCLM.toAddMonoidHom Complex.imCLM.continuous).mul_left K
  change HasSum (fun j : ℕ => K * (∫ x, F j x ∂unitMeasure).im)
    (K * (∫ x, G x ∂unitMeasure).im) at hh
  simpa only [F, bias_square_term hr hl K hq] using hh

open Lean in
run_cmd do
  for decl in [``bias_square_series] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end RiemannResearch.Analysis.FZInterval
