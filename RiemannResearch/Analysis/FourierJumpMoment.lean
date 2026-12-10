import RiemannResearch.Analysis.FourierL1L2Plancherel
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # A jump obstructs the absolute first Fourier energy

A finite first spectral moment forces translation energy divided by its
length to tend to zero. A jump across a fixed boundary has a positive
lower bound at every sufficiently short translation. This argument avoids
evaluating the singular double integral in the DPP Atlas, Section 10.
-/

noncomputable section
open MeasureTheory Filter Set FourierTransform
open scoped Real Topology

namespace RiemannResearch.Analysis.FourierJumpMoment

def chord (x : ℝ) : ℝ := ‖Complex.exp ((x:ℂ)*Complex.I) - 1‖

private theorem chord_bounds (x : ℝ) : chord x ≤ 2 ∧ chord x ≤ 2*|x| := by
  have h0 : chord x ≤ 2 := by
    calc
      _ ≤ ‖Complex.exp ((x:ℂ)*Complex.I)‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I,norm_one]; norm_num
  refine ⟨h0,?_⟩
  by_cases hx : |x| ≤ 1
  · have h : ‖(x:ℂ)*Complex.I‖ ≤ 1 := by simpa [norm_mul,Real.norm_eq_abs] using hx
    simpa [chord,norm_mul,Real.norm_eq_abs] using Complex.norm_exp_sub_one_le h
  · linarith

theorem spectral_shift_limit {F : ℝ → ℂ} (hf : AEStronglyMeasurable F)
    (hm : Integrable (fun t : ℝ => |t| *‖F t‖^2)) {h : ℕ → ℝ}
    (hp : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => (∫ t, (chord (2*Real.pi*h n*t))^2 * ‖F t‖^2) / h n) atTop (𝓝 0) := by
  let Z := fun n t => (chord (2*Real.pi*h n*t))^2 / h n * ‖F t‖^2
  have hc : Continuous chord := by unfold chord; fun_prop
  have hZ (n : ℕ) : AEStronglyMeasurable (Z n) volume := by
    have hfirst : Continuous (fun t : ℝ => (chord (2*Real.pi*h n*t))^2/h n) :=
      ((hc.comp (continuous_const.mul continuous_id)).pow 2).div_const _
    exact hfirst.aestronglyMeasurable.mul (hf.norm.pow 2)
  have he (n : ℕ) (t : ℝ) : |2*Real.pi*h n*t| = (2*Real.pi)*h n*|t| :=
    by simp [abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (hp n)]
  have hb (n : ℕ) (t : ℝ) : ‖Z n t‖ ≤ 8*Real.pi*(|t| *‖F t‖^2) := by
    let x := 2*Real.pi*h n*t
    have hnn : 0 ≤ chord x := norm_nonneg _
    have hh := mul_le_mul (chord_bounds x).1 (chord_bounds x).2 hnn (by norm_num : (0:ℝ) ≤ 2)
    have hv : (chord x)^2 / h n ≤ 8*Real.pi*|t| := by
      apply (div_le_iff₀ (hp n)).2
      change chord x*chord x ≤ 2*(2*|2*Real.pi*h n*t|) at hh
      rw [he] at hh
      nlinarith only [hh]
    have hn : 0 ≤ Z n t := mul_nonneg (div_nonneg (sq_nonneg _) (hp n).le) (sq_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    exact (mul_le_mul_of_nonneg_right hv (sq_nonneg _)).trans_eq (by ring)
  have ht (t : ℝ) : Tendsto (fun n => Z n t) atTop (𝓝 0) := by
    let C := (4*(2*Real.pi*|t|)^2)*‖F t‖^2
    have hu (n : ℕ) : Z n t ≤ C*(h n) := by
      let x := 2*Real.pi*h n*t
      have hh := pow_le_pow_left₀ (norm_nonneg _ : 0 ≤ chord x) (chord_bounds x).2 2
      have hv : (chord x)^2 / h n ≤ 4*(2*Real.pi*|t|)^2*(h n) := by
        apply (div_le_iff₀ (hp n)).2
        change (chord x)^2 ≤ (2*|2*Real.pi*h n*t|)^2 at hh
        rw [he] at hh
        nlinarith only [hh]
      exact (mul_le_mul_of_nonneg_right hv (sq_nonneg _)).trans_eq (by dsimp [C]; ring)
    exact squeeze_zero (fun n => mul_nonneg (div_nonneg (sq_nonneg _) (hp n).le) (sq_nonneg _))
      hu (by simpa using h0.const_mul C)
  have H := tendsto_integral_of_dominated_convergence (fun t => 8*Real.pi*(|t| *‖F t‖^2))
    hZ (hm.const_mul _) (fun n => ae_of_all _ (hb n)) (ae_of_all _ ht)
  simp only [integral_zero] at H
  apply H.congr
  intro n
  rw [← integral_div]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by dsimp [Z]; ring

theorem shifted_spectrum (f : ℝ → ℂ) (h ξ : ℝ) :
    𝓕 (fun x => f (x+h)) ξ = Complex.exp (((2*Real.pi*h*ξ:ℝ):ℂ)*Complex.I) * 𝓕 f ξ := by
  have he := congrFun (Fourier.fourierIntegral_comp_add_right Real.fourierChar volume f h) ξ
  simpa only [Real.fourier_real_eq,Fourier.fourierIntegral_def, Function.comp_apply,
    Circle.smul_def,smul_eq_mul,Real.fourierChar_apply,mul_assoc] using he

theorem translate_energy (f : ℝ → ℂ) (hf1 : Integrable f) (hf2 : MemLp f 2) (h : ℝ) :
    (∫ x, ‖f (x+h)-f x‖^2) = ∫ t, (chord (2*Real.pi*h*t))^2 * ‖𝓕 f t‖^2 := by
  let g := fun x => f (x+h)
  have hm := measurePreserving_add_right (volume : Measure ℝ) h
  have hg1 : Integrable g := (hm.integrable_comp hf1.aestronglyMeasurable).mpr hf1
  have hg2 : MemLp g 2 := hf2.comp_measurePreserving hm
  have he (t : ℝ) : 𝓕 (fun x => g x-f x) t = (Complex.exp (((2*Real.pi*h*t:ℝ):ℂ)*Complex.I)-1) * 𝓕 f t := by
    have hi {u : ℝ → ℂ} (hu : Integrable u) :
        Integrable (fun x : ℝ => Real.fourierChar (-(x*t)) • u x) := by
      simpa only [ContinuousLinearMap.mul_apply', mul_comm] using
        (Real.fourierIntegral_convergent_iff' (L := ContinuousLinearMap.mul ℝ ℝ) t).mpr hu
    have heq : 𝓕 (fun x => g x-f x) t = 𝓕 g t - 𝓕 f t := by
      simp only [Real.fourier_real_eq, smul_sub]
      exact integral_sub (hi hg1) (hi hf1)
    rw [heq,show 𝓕 g t = _ from shifted_spectrum f h t]
    ring
  calc
    _ = ∫ t, ‖𝓕 (fun x => g x-f x) t‖^2 :=
      (integral_norm_sq_fourier_of_integrable (f := fun x => g x-f x) (hg1.sub hf1) (hg2.sub hf2)).symm
    _ = _ := by simp only [he,norm_mul,mul_pow,chord]

theorem jump_translation_lower (f : ℝ → ℂ) (hf2 : MemLp f 2) {a δ c h : ℝ} (hc : 0 < c)
    (hl : ∀ x ∈ Ioo (a-δ) a, f x = 0) (hr : ∀ x ∈ Ioo a (a+δ), c ≤ ‖f x‖)
    (hp : 0 < h) (hn : h < δ) :
    c^2*h ≤ ∫ x, ‖f (x+h)-f x‖^2 := by
  have hi := (memLp_two_iff_integrable_sq_norm
    ((hf2.comp_measurePreserving (measurePreserving_add_right volume (h))).sub hf2).aestronglyMeasurable).mp
    ((hf2.comp_measurePreserving (measurePreserving_add_right volume (h))).sub hf2)
  let B := Ioo (a-h) a
  have hmB : MeasurableSet B := measurableSet_Ioo
  have hI : Integrable (B.indicator (fun _ : ℝ => c^2)) := (integrable_indicator_iff hmB).mpr
    (integrableOn_const (measure_Ioo_lt_top.ne))
  have hle : ∀ y, B.indicator (fun _ : ℝ => c^2) y ≤ ‖f (y+h)-f y‖^2 := by
    intro y
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy,hl y ⟨by linarith [hy.1],hy.2⟩,sub_zero]
      exact pow_le_pow_left₀ hc.le (hr _ ⟨by linarith [hy.1],by linarith [hy.2]⟩) 2
    · rw [Set.indicator_of_notMem hy]
      exact sq_nonneg _
  have Hb := integral_mono hI hi hle
  rw [integral_indicator hmB] at Hb
  change (∫ _ in Ioo (a-h) a, c^2) ≤ ∫ x, ‖f (x+h)-f x‖^2 at Hb
  rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [hp]), smul_eq_mul] at Hb
  nlinarith only [Hb]

/-- The first absolute spectral moment of an integrable square-integrable
function with a one-sided jump is infinite. The assumptions only concern
a neighbourhood of the jump and allow arbitrary values at its endpoints. -/
theorem not_integrable_moment_of_jump (f : ℝ → ℂ) (hf1 : Integrable f) (hf2 : MemLp f 2)
    {a δ c : ℝ} (hd : 0 < δ) (hc : 0 < c)
    (hl : ∀ x ∈ Ioo (a-δ) a, f x = 0) (hr : ∀ x ∈ Ioo a (a+δ), c ≤ ‖f x‖) :
    ¬ Integrable (fun t : ℝ => |t| *‖𝓕 f t‖^2) := by
  intro hM
  let h := fun n : ℕ => 1/((n:ℝ)+1)
  have hp (n : ℕ) : 0 < h n := by dsimp [h]; positivity
  have h0 : Tendsto h atTop (𝓝 0) := by
    simpa only [h,one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp
      (show Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop from
        tendsto_atTop_mono (fun _ => by linarith) tendsto_natCast_atTop_atTop)
  have hF : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf1
  have H := spectral_shift_limit hF.aestronglyMeasurable hM hp h0
  obtain ⟨n,hn,he⟩ := ((h0.eventually_lt_const hd).and (H.eventually_lt_const (sq_pos_of_pos hc))).exists
  rw [← translate_energy f hf1 hf2] at he
  have Hb := jump_translation_lower f hf2 hc hl hr (hp n) hn
  have hlt := (div_lt_iff₀ (hp n)).mp he
  nlinarith only [Hb,hlt]

end RiemannResearch.Analysis.FourierJumpMoment
