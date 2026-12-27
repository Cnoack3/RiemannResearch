import RiemannResearch.RH.MertensFourierGram
import RiemannResearch.RH.MertensFourierWaves
import RiemannResearch.RH.MertensFourierMoments
import RiemannResearch.RH.MertensFourierKernel
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The exact parity tests in the unit-interval Hilbert space

The finite Fourier argument of the all-multiplicity Mertens energy note.
The exponent of the wave profile is n, so the order of the zero is n + 1.
-/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ComplexConjugate
namespace RiemannResearch.RH.MertensWeightedEnergy.Fourier
open RiemannResearch.RH.MertensFourierKernel

abbrev μ := volume.restrict (Icc (0 : ℝ) 1)
abbrev H := Lp ℂ 2 μ

def pack (f : ℝ → ℂ) : H := by
  classical
  exact if h : MemLp f 2 μ then h.toLp f else 0

theorem pack_ae {f : ℝ → ℂ} (hf : MemLp f 2 μ) : ⇑(pack f) =ᵐ[μ] f := by
  rw [pack, dif_pos hf]
  exact hf.coeFn_toLp

def phase (ρ : ℂ) (Y x : ℝ) : ℂ :=
  Complex.exp ((ρ.im : ℂ) * Y * Complex.I * x)

theorem phase_norm (ρ : ℂ) (Y x : ℝ) : ‖phase ρ Y x‖ = 1 := by
  simp [phase, Complex.norm_exp]

def wave (n : ℕ) (ρ : ℂ) (Y : ℝ) : H :=
  pack (fun x => (x : ℂ)^n * phase ρ Y x)

theorem wave_ae (n : ℕ) (ρ : ℂ) (Y : ℝ) :
    ∀ᵐ x ∂μ, wave n ρ Y x = (x : ℂ)^n * phase ρ Y x := by
  apply pack_ae
  refine MemLp.of_bound (by unfold phase; fun_prop) 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [norm_mul, phase_norm, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hx.1]
  exact pow_le_one₀ hx.1 hx.2

theorem wave_inner (n : ℕ) (ρ σ : ℂ) (Y : ℝ) :
    ⟪wave n ρ Y, wave n σ Y⟫_ℂ = waveMoment (2*n) ((σ.im - ρ.im) * Y) := by
  rw [L2.inner_def, waveMoment, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [wave_ae n ρ Y, wave_ae n σ Y] with x hx hy
  rw [hx, hy, RCLike.inner_apply, map_mul, map_pow, Complex.conj_ofReal]
  unfold phase
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_mul,
    Complex.ofReal_sub]
  rw [mul_mul_mul_comm, ← Complex.exp_add, two_mul, pow_add]
  congr 2
  ring

theorem wave_limit {ι : Type*} [DecidableEq ι] (n : ℕ) (ρ : ι → ℂ)
    (hinj : Function.Injective (fun i => (ρ i).im)) (i j : ι) :
    Tendsto (fun Y => ⟪wave n (ρ i) Y, wave n (ρ j) Y⟫_ℂ) atTop
      (𝓝 (if i = j then (((2 * ((n + 1 : ℕ) : ℝ) - 1)⁻¹ : ℝ) : ℂ) else 0)) := by
  simp_rw [wave_inner]
  by_cases hij : i = j
  · subst j
    simp only [sub_self, zero_mul, waveMoment_zero, if_true]
    convert tendsto_const_nhds using 2
    push_cast
    rw [one_div]
    congr 1
    ring
  rw [if_neg hij]
  exact waveMoment_tendsto _ (sub_ne_zero.mpr (fun h => hij (hinj h.symm)))

def Z (n : ℕ) (ρ : ℂ) := factor ρ * iteratedDeriv (n + 1) riemannZeta ρ

def D (ρ : ℂ) := 1 - 2 * (2 : ℂ)^(-ρ)
def C (n : ℕ) (ρ : ℂ) := fourierMomentCoeff (n + 1) ρ (D ρ)

theorem coeff_eq (n : ℕ) (ρ : ℂ) :
    C n ρ = ((2*n + 1 : ℕ) : ℂ) / (n + 1) * Z n ρ := by
  unfold C fourierMomentCoeff Z factor D
  push_cast
  rw [show 2 * ((n : ℂ) + 1) - 1 = 2 * (n : ℂ) + 1 by ring]
  ring

theorem coeff_ne {n : ℕ} {ρ : ℂ} (hr : ρ.re = 1 / 2)
    (ho : analyticOrderAt riemannZeta ρ = ((n + 1 : ℕ) : ℕ∞)) : C n ρ ≠ 0 := by
  have h1 : ρ ≠ 1 := by intro e; norm_num [e] at hr
  have h0 : ρ ≠ 0 := by intro e; norm_num [e] at hr
  have hz :=
    ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (analyticAt_riemannZeta h1)).mp ho).2
  rw [coeff_eq]
  exact mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    (by exact_mod_cast Nat.succ_ne_zero n)) (mul_ne_zero
      (div_ne_zero (multiplier_ne_zero hr) h0) hz)

def err (n : ℕ) (ρ : ℂ) (Y : ℝ) : H :=
  pack (fun x => phase ρ Y x * conj (kernelError n (twisted ρ) (Z n ρ) Y x))

def test (n : ℕ) (ρ : ℂ) (Y : ℝ) : H :=
  wave n ρ Y + (conj (C n ρ))⁻¹ • err n ρ Y

theorem err_ae {n : ℕ} {ρ : ℂ} (hr : ρ.re = 1 / 2)
    (ho : analyticOrderAt riemannZeta ρ = ((n + 1 : ℕ) : ℕ∞))
    {Y : ℝ} (hy : 1 ≤ Y) :
    ∀ᵐ x ∂μ, err n ρ Y x = phase ρ Y x * conj (kernelError n (twisted ρ) (Z n ρ) Y x) := by
  obtain ⟨hv, he⟩ := zero_moments hr ho
  have h := error_memLp n _ (twisted_measurable ρ)
    (fun t _ => by simpa only [hr] using twisted_bound ρ t) hv he hy
  apply pack_ae
  refine h.mono ?_ ?_
  · have hme := measurable_error n _ (twisted_measurable ρ) (Z n ρ) Y
    apply Measurable.aestronglyMeasurable
    unfold phase
    fun_prop
  · filter_upwards with x
    simp only [norm_mul, phase_norm, RCLike.norm_conj, one_mul]
    exact le_rfl

theorem test_limit {n : ℕ} {ρ : ℂ} (hr : ρ.re = 1 / 2)
    (ho : analyticOrderAt riemannZeta ρ = ((n + 1 : ℕ) : ℕ∞)) :
    Tendsto (fun Y => ‖test n ρ Y - wave n ρ Y‖) atTop (𝓝 0) := by
  obtain ⟨hv, he⟩ := zero_moments hr ho
  have ht := error_tendsto n _ (twisted_measurable ρ)
    (fun t _ => by simpa only [hr] using twisted_bound ρ t) hv he (err n ρ)
    (by
      filter_upwards [eventually_ge_atTop 1] with Y hy
      filter_upwards [err_ae hr ho hy] with x hx
      rw [hx, norm_mul, phase_norm, one_mul, RCLike.norm_conj]
      rfl)
  simpa [test] using (ht.const_smul (conj (C n ρ))⁻¹).norm


/-- The conjugated test is the exact scaled polynomial kernel, including the endpoint. -/
theorem test_ae {n : ℕ} {ρ : ℂ} (hr : ρ.re = 1 / 2)
    (ho : analyticOrderAt riemannZeta ρ = ((n + 1 : ℕ) : ℕ∞))
    {Y : ℝ} (hy : 1 ≤ Y) :
    ∀ᵐ x ∂μ, conj (test n ρ Y x) = conj (phase ρ Y x) * (Y : ℂ)^(n + 1) *
      (∫ t in Ioc (0 : ℝ) (Y * (1-x)), twisted ρ t * phi n ((x : ℂ) + (t : ℂ)/Y)) /
      C n ρ := by
  have hc := coeff_ne hr ho
  unfold test
  filter_upwards [Lp.coeFn_add (wave n ρ Y) ((conj (C n ρ))⁻¹ • err n ρ Y),
    Lp.coeFn_smul (conj (C n ρ))⁻¹ (err n ρ Y), wave_ae n ρ Y, err_ae hr ho hy]
    with x h₀ h₁ h₂ h₃
  rw [h₀, Pi.add_apply, h₁, Pi.smul_apply, smul_eq_mul, h₂, h₃]
  simp only [map_add, map_mul, map_pow, Complex.conj_ofReal, map_inv₀, starRingEnd_self_apply]
  unfold kernelError
  rw [← coeff_eq]
  field_simp
  ring

end RiemannResearch.RH.MertensWeightedEnergy.Fourier
