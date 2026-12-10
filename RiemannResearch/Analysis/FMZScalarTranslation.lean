import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

/-! # Fourier translation estimate at the one-dimensional critical exponent
The derivative-modulus check in section 4 of the endpoint note uses a
half-derivative of an L² function on the circle, with normalized Haar measure.
Ford–Zaharescu, arXiv:math/0405459, Theorem 1, motivates this test. -/

noncomputable section
open MeasureTheory
open scoped Real ComplexConjugate
namespace RiemannResearch.Analysis.FMZScalarTranslation

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
private abbrev 𝕋 := AddCircle (1:ℝ)
private abbrev μ : Measure 𝕋 := AddCircle.haarAddCircle

private theorem phase_add (n : ℤ) (x y : 𝕋) :
    fourier n (x + y) = fourier n x * fourier n y := by
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

/-- Exact Fourier coefficient of a translated L² increment. -/
theorem increment_coeff (g : 𝕋 → ℂ) (hg : MemLp g 2 μ) (y : 𝕋) (n : ℤ) :
    fourierCoeff (fun x => g (x+y) - g x) n =
      (fourier n y - 1) * fourierCoeff g n := by
  have hshift : MemLp (fun x => g (x+y)) 2 μ :=
    hg.comp_measurePreserving (measurePreserving_add_right μ y)
  have hsub : fourierCoeff (fun x => g (x+y) - g x) n =
      fourierCoeff (fun x => g (x+y)) n - fourierCoeff g n := by
    simp only [fourierCoeff, smul_sub]
    exact integral_sub ((hshift.integrable (by norm_num)).fourier_smul (-n))
      ((hg.integrable (by norm_num)).fourier_smul (-n))
  have hone : fourier n y * fourier (-n) y = 1 := by
    rw [← fourier_add]
    simp
  have htranslate : fourierCoeff (fun x => g (x+y)) n =
      fourier n y * fourierCoeff g n := by
    simp only [fourierCoeff, smul_eq_mul]
    rw [← integral_const_mul]
    rw [← integral_add_right_eq_self
      (fun x : 𝕋 => fourier n y * (fourier (-n) x * g x)) y]
    apply integral_congr_ae
    filter_upwards with x
    rw [phase_add]
    linear_combination -fourier (-n) x * g (x+y) * hone
  rw [hsub, htranslate]
  ring

private theorem phase_increment_sq (n : ℤ) (t : ℝ) :
    ‖fourier n (t : 𝕋) - 1‖^2 ≤ 4 * Real.pi * |t| * |(n:ℝ)| := by
  let z := fourier n (t : 𝕋)
  have hsmall : ‖z - 1‖ ≤ (2 * Real.pi) * |t| * |(n:ℝ)| := by
    have he : z = Complex.exp (Complex.I * ((2 * Real.pi * (n:ℝ) * t : ℝ) : ℂ)) := by
      rw [show z = _ from fourier_coe_apply]
      push_cast
      congr 1
      ring
    rw [he]
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (n:ℝ) * t)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)] at h
    simpa [mul_comm, mul_assoc, mul_left_comm] using h
  have hlarge : ‖z-1‖ ≤ 2 := by
    have hz : ‖z‖ = 1 := Circle.norm_coe _
    calc
      _ ≤ ‖z‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = _ := by rw [hz, norm_one]; norm_num
  have h := mul_le_mul hlarge hsmall (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  change ‖z-1‖^2 ≤ _
  nlinarith only [h]

private theorem increment_memLp (g : 𝕋 → ℂ) (hg : MemLp g 2 μ) (t : ℝ) :
    MemLp (fun x : 𝕋 => g (x + (t:𝕋)) - g x) 2 μ :=
  (hg.comp_measurePreserving (measurePreserving_add_right μ (t:𝕋))).sub hg

/-- Parseval gives the squared L² half-derivative translation estimate. -/
theorem translation_L2_sq_le (g : 𝕋 → ℂ) (hg : MemLp g 2 μ) (t : ℝ)
    (hE : Summable (fun n : ℤ => |(n:ℝ)| * ‖fourierCoeff g n‖^2)) :
    (∫ x : 𝕋, ‖g (x + (t:𝕋)) - g x‖^2 ∂μ) ≤
      4 * Real.pi * |t| * ∑' n : ℤ, |(n:ℝ)| * ‖fourierCoeff g n‖^2 := by
  let f (x : 𝕋) := g (x+(t:𝕋)) - g x
  have hf : MemLp f 2 μ := increment_memLp g hg t
  have hparse : HasSum (fun n : ℤ => ‖fourierCoeff f n‖^2) (∫ x, ‖f x‖^2 ∂μ) := by
    have h := hasSum_sq_fourierCoeff (hf.toLp f)
    have heq := fourierCoeff_congr_ae hf.coeFn_toLp
    rw [heq] at h
    convert h using 1
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
  change (∫ x, ‖f x‖^2 ∂μ) ≤ _
  rw [← hparse.tsum_eq, ← tsum_mul_left]
  apply hparse.summable.tsum_le_tsum _ (hE.mul_left (4 * Real.pi * |t|))
  intro n
  rw [show fourierCoeff f n = _ from increment_coeff g hg (t:𝕋) n, norm_mul, mul_pow]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (phase_increment_sq n t)
    (sq_nonneg ‖fourierCoeff g n‖)

private theorem mean_norm_sq_le (f : 𝕋 → ℂ) (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖ ∂μ)^2 ≤ ∫ x, ‖f x‖^2 ∂μ := by
  let m := ∫ x, ‖f x‖ ∂μ
  have hi := (hf.integrable (by norm_num)).norm
  have hq : Integrable (fun x => ‖f x‖^2) μ := hf.integrable_norm_pow' (p:=2)
  have hpos : 0 ≤ ∫ x, (‖f x‖ - m)^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have he : (fun x => (‖f x‖ - m)^2) =
      fun x => (‖f x‖^2 - (2*m) * ‖f x‖) + m^2 := by funext x; ring
  have hmul : Integrable (fun x => (2*m) * ‖f x‖) μ := hi.const_mul _
  have hsub : Integrable (fun x => ‖f x‖^2 - (2*m) * ‖f x‖) μ := hq.sub hmul
  have hconst : Integrable (fun _ : 𝕋 => m^2) μ := integrable_const _
  rw [he, integral_add hsub hconst, integral_sub hq hmul, integral_const_mul, integral_const] at hpos
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hpos
  dsimp [m] at hpos
  linarith

theorem translation_L1_sq_le (g : 𝕋 → ℂ) (hg : MemLp g 2 μ) (t : ℝ)
    (hE : Summable (fun n : ℤ => |(n:ℝ)| * ‖fourierCoeff g n‖^2)) :
    (∫ x : 𝕋, ‖g (x + (t:𝕋)) - g x‖ ∂μ)^2 ≤
      4 * Real.pi * |t| * ∑' n : ℤ, |(n:ℝ)| * ‖fourierCoeff g n‖^2 :=
  (mean_norm_sq_le _ (increment_memLp g hg t)).trans (translation_L2_sq_le g hg t hE)

/-- In the Fourier characterization of a periodic weak derivative its nth
coefficient is 2πin a_n. The H^{3/2} energy therefore controls the L¹
translation modulus with the explicit squared constant 16π³. -/
theorem derivative_translation_of_critical_energy
    (a : ℤ → ℂ) (g : 𝕋 → ℂ) (hg : MemLp g 2 μ)
    (hderiv : ∀ n : ℤ, fourierCoeff g n =
      (2 * (Real.pi : ℂ) * Complex.I * (n:ℂ)) * a n)
    (hE : Summable (fun n : ℤ => ‖a n‖^2 * (1 + |(n:ℝ)|)^3)) (t : ℝ) :
    (∫ x : 𝕋, ‖g (x + (t:𝕋)) - g x‖ ∂μ)^2 ≤
      16 * Real.pi^3 * |t| * ∑' n : ℤ, ‖a n‖^2 * (1 + |(n:ℝ)|)^3 := by
  have hb (n : ℤ) : |(n:ℝ)| * ‖fourierCoeff g n‖^2 ≤
      (2 * Real.pi)^2 * (‖a n‖^2 * (1 + |(n:ℝ)|)^3) := by
    have hn : ‖(n:ℂ)‖ = |(n:ℝ)| := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    have htwo : ‖(2:ℂ)‖ = 2 := by norm_num
    rw [hderiv]
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      hn, htwo, abs_of_pos Real.pi_pos, mul_one]
    have hpow := pow_le_pow_left₀ (abs_nonneg (n:ℝ))
      (by linarith : |(n:ℝ)| ≤ 1 + |(n:ℝ)|) 3
    have hh := mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ (2*Real.pi)^2 * ‖a n‖^2 by positivity)
    nlinarith only [hh]
  have hs := hE.mul_left ((2 * Real.pi)^2)
  have hder : Summable (fun n : ℤ => |(n:ℝ)| * ‖fourierCoeff g n‖^2) := by
    apply hs.of_norm_bounded
    intro n
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
    exact hb n
  have he := hder.tsum_le_tsum hb hs
  rw [tsum_mul_left] at he
  calc
    _ ≤ _ := translation_L1_sq_le g hg t hder
    _ ≤ _ := (mul_le_mul_of_nonneg_left he (show 0 ≤ 4 * Real.pi * |t| by positivity)).trans_eq (by ring)

end RiemannResearch.Analysis.FMZScalarTranslation
