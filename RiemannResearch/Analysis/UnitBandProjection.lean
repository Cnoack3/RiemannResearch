import Mathlib.Analysis.Fourier.LpSpace
import RiemannResearch.Probability.DPPIntervalSpectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic

/-! # Fourier projection onto a translated unit band

The kernel convention is negative-exponential synthesis. Analysis thus uses
the inverse of Mathlib's Fourier transform. Hardy and Maïda, *Determinantal
Point Processes* (EMS Newsletter, June 2019), pp. 10–11, identify the centered
sine projection as the unit-spacing bulk model. Arias de Reyna and Rodgers,
arXiv:2311.13441, §5.1, give its correlation determinants. -/

noncomputable section
open MeasureTheory
open scoped FourierTransform ComplexInnerProductSpace
namespace RiemannResearch.Analysis.UnitBand

def band (c : ℝ) : Set ℝ := Set.Icc (c - 1/2) (c + 1/2)

def symbol (c : ℝ) : ℝ → ℂ := (band c).indicator fun _ => 1

theorem symbol_apply (c ξ : ℝ) :
    symbol c ξ = if c - 1/2 ≤ ξ ∧ ξ ≤ c + 1/2 then 1 else 0 := by
  classical
  by_cases h : ξ ∈ band c <;> simp_all [symbol, band, Set.mem_Icc]

abbrev Space := Lp ℂ 2 (volume : Measure ℝ)

private def cut (c : ℝ) (f : Space) : Space :=
  ((Lp.memLp f).indicator (show MeasurableSet (band c) from measurableSet_Icc)).toLp _

private theorem cut_ae (c : ℝ) (f : Space) :
    ⇑(cut c f) =ᵐ[volume] (band c).indicator ⇑f := MemLp.coeFn_toLp _

/-- Frequency-side multiplication by the band indicator on complex L². -/
def multiplier (c : ℝ) : Space →L[ℂ] Space :=
  LinearMap.mkContinuous
    { toFun := cut c
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [cut_ae c (f+g), Lp.coeFn_add f g, Lp.coeFn_add (cut c f) (cut c g),
          cut_ae c f, cut_ae c g] with ξ h₁ h₂ h₃ h₄ h₅
        by_cases h : ξ ∈ band c <;> simp_all [Set.indicator, Pi.add_apply]
      map_smul' := by
        intro a f
        apply Lp.ext
        filter_upwards [cut_ae c (a • f), Lp.coeFn_smul a f, Lp.coeFn_smul a (cut c f),
          cut_ae c f] with ξ h₁ h₂ h₃ h₄
        by_cases h : ξ ∈ band c <;> simp_all [Set.indicator, Pi.smul_apply] } 1 (by
    intro f
    simp only [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [cut_ae c f] with ξ hξ
    by_cases h : ξ ∈ band c <;> simp [hξ, h])

theorem multiplier_apply_ae (c : ℝ) (f : Space) :
    ⇑(multiplier c f) =ᵐ[volume] fun ξ => symbol c ξ * f ξ := by
  filter_upwards [cut_ae c f] with ξ hξ
  change cut c f ξ = _
  by_cases h : ξ ∈ band c <;> simp [hξ, symbol, h]

theorem multiplier_idempotent (c : ℝ) (f : Space) :
    multiplier c (multiplier c f) = multiplier c f := by
  apply Lp.ext
  filter_upwards [multiplier_apply_ae c (multiplier c f), multiplier_apply_ae c f]
    with ξ h₁ h₂
  rw [h₁, h₂]
  by_cases h : ξ ∈ band c <;> simp [symbol, h]

theorem multiplier_symmetric (c : ℝ) (f g : Space) :
    ⟪multiplier c f, g⟫ = ⟪f, multiplier c g⟫ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiplier_apply_ae c f, multiplier_apply_ae c g] with ξ h₁ h₂
  rw [h₁, h₂]
  by_cases h : ξ ∈ band c <;> simp [symbol, h]

/-- Physical-space projection, with negative-exponential synthesis. -/
def projection (c : ℝ) : Space →L[ℂ] Space :=
  let F := (Lp.fourierTransformₗᵢ ℝ ℂ).toContinuousLinearEquiv
  F.toContinuousLinearMap.comp ((multiplier c).comp F.symm.toContinuousLinearMap)

theorem projection_apply (c : ℝ) (f : Space) :
    projection c f = 𝓕 (multiplier c (𝓕⁻ f)) := rfl

theorem projection_idempotent (c : ℝ) (f : Space) :
    projection c (projection c f) = projection c f := by
  simp only [projection_apply, FourierTransform.fourierInv_fourier_eq, multiplier_idempotent]

theorem projection_symmetric (c : ℝ) (f g : Space) :
    ⟪projection c f, g⟫ = ⟪f, projection c g⟫ := by
  have inv (v : Space) : 𝓕 (𝓕⁻ v : Space) = v := (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply v
  conv_lhs => rhs; rw [← inv g]
  conv_rhs => lhs; rw [← inv f]
  simp only [projection_apply, Lp.inner_fourier_eq, multiplier_symmetric]

/-- The retained subspace consists precisely of the functions whose
positive-exponential analysis coefficients vanish off the band. -/
theorem projection_fixed_iff (c : ℝ) (f : Space) :
    projection c f = f ↔ ∀ᵐ ξ : ℝ, ξ ∉ band c → (𝓕⁻ f : Space) ξ = 0 := by
  have hfix : projection c f = f ↔ multiplier c (𝓕⁻ f) = 𝓕⁻ f := by
    rw [projection_apply]
    constructor
    · intro h
      simpa only [FourierTransform.fourierInv_fourier_eq] using
        congrArg (fun g : Space => 𝓕⁻ g) h
    · intro h
      rw [h, FourierTransform.fourier_fourierInv_eq]
  rw [hfix]
  constructor
  · intro h
    filter_upwards [multiplier_apply_ae c (𝓕⁻ f)] with ξ hξ hoff
    rw [h] at hξ
    simpa only [symbol, Set.indicator_of_notMem hoff, zero_mul] using hξ
  · intro h
    apply Lp.ext
    filter_upwards [multiplier_apply_ae c (𝓕⁻ f), h] with ξ hξ hoff
    by_cases hm : ξ ∈ band c <;> simp [hξ, symbol, hm, hoff]

/-- The integral kernel on differences, including zero. -/
def kernel (c u : ℝ) : ℂ :=
  ∫ ξ in c-1/2..c+1/2, Complex.exp (((-2 * Real.pi * ξ * u : ℝ) : ℂ) * Complex.I)

theorem kernel_eq_fourier_symbol (c u : ℝ) : kernel c u = 𝓕 (symbol c) u := by
  classical
  rw [Real.fourier_real_eq_integral_exp_smul]
  let e := fun ξ : ℝ => Complex.exp (((-2 * Real.pi * ξ * u : ℝ) : ℂ) * Complex.I)
  have hξ (ξ : ℝ) : e ξ • symbol c ξ = (band c).indicator e ξ := by
    by_cases h : ξ ∈ band c <;> simp [symbol, h, smul_eq_mul]
  change kernel c u = ∫ ξ, e ξ • symbol c ξ
  simp_rw [hξ]
  rw [band, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    kernel, intervalIntegral.integral_of_le (by linarith)]

private def phase (c u : ℝ) : ℂ :=
  Complex.exp (((-2 * Real.pi * c * u : ℝ) : ℂ) * Complex.I)

theorem kernel_eq_phase_sinc (c u : ℝ) :
    kernel c u = Complex.exp (((-2 * Real.pi * c * u : ℝ) : ℂ) * Complex.I) *
      (Real.sinc (Real.pi*u) : ℂ) := by
  have h := RiemannResearch.DPPSpectral.interval_fourier_phase (c-1/2) (-u)
  rw [show c-1/2+1 = c+1/2 by ring, show c-1/2+1/2 = c by ring,
    show Real.pi*(-u) = -(Real.pi*u) by ring, Real.sinc_neg] at h
  have hξ (ξ : ℝ) : ((2*Real.pi*(-u) : ℝ) : ℂ)*Complex.I*(ξ:ℂ) =
      ((-2*Real.pi*ξ*u : ℝ) : ℂ)*Complex.I := by push_cast; ring
  simp_rw [hξ] at h
  simpa only [kernel, show 2*Real.pi*(-u)*c = -2*Real.pi*c*u by ring] using h

@[simp] theorem kernel_zero (c : ℝ) : kernel c 0 = 1 := by simp [kernel_eq_phase_sinc]

theorem centered_kernel (u : ℝ) : kernel 0 u = (Real.sinc (Real.pi*u) : ℂ) := by
  simp [kernel_eq_phase_sinc]

private theorem phase_sub (c x y : ℝ) : phase c (x-y) = phase c x * phase c (-y) := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- A translation of the band preserves every finite correlation determinant. -/
theorem kernel_det {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ) (x : ι → ℝ) :
    Matrix.det (fun i j => kernel c (x i-x j)) =
      Matrix.det (fun i j => (Real.sinc (Real.pi*(x i-x j)) : ℂ)) := by
  let S : Matrix ι ι ℂ := fun i j => (Real.sinc (Real.pi*(x i-x j)) : ℂ)
  have hm : (fun i j => kernel c (x i-x j)) =
      Matrix.of (fun i j => phase c (x i) *
        (Matrix.of (fun k l => phase c (-x l) * S k l)) i j) := by
    funext i j
    rw [kernel_eq_phase_sinc]
    change phase c (x i-x j) * S i j = phase c (x i) * (phase c (-x j) * S i j)
    rw [phase_sub, mul_assoc]
  have hinv (i : ι) : phase c (x i) * phase c (-x i) = 1 := by
    rw [← phase_sub, sub_self]; simp [phase]
  rw [hm, Matrix.det_mul_column, Matrix.det_mul_row, ← mul_assoc, ← Finset.prod_mul_distrib]
  simp only [hinv, Finset.prod_const_one, one_mul]
  rfl

theorem kernel_pair (c u : ℝ) :
    kernel c 0 * kernel c 0 - kernel c (-u) * kernel c u =
      ((1 - Real.sinc (Real.pi*u)^2 : ℝ) : ℂ) := by
  have h := kernel_det c (![0,u] : Fin 2 → ℝ)
  let pts : Fin 2 → ℝ := ![0,u]
  have hd (K : ℝ → ℂ) : Matrix.det (fun i j => K (pts i-pts j)) =
      K 0 * K 0 - K (-u) * K u := by
    change (Matrix.of fun i j : Fin 2 => K (pts i-pts j)).det = _
    simpa [pts] using Matrix.det_fin_two (Matrix.of fun i j : Fin 2 => K (pts i-pts j))
  change Matrix.det (fun i j => kernel c (pts i-pts j)) =
    Matrix.det (fun i j => (Real.sinc (Real.pi*(pts i-pts j)) : ℂ)) at h
  rw [hd (kernel c), hd (fun t => (Real.sinc (Real.pi*t) : ℂ))] at h
  simpa [pow_two] using h

end RiemannResearch.Analysis.UnitBand
