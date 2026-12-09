import RiemannResearch.Analysis.GUEHermiteProjection
import RiemannResearch.Probability.ContinuousProjectionGenerating
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The finite Hermite largest-eigenvalue distribution at the soft edge

We use the unscaled probabilists' Hermite modes (eigenvalue weight exp(-x²/2)).
Andréief's identity is supplied by the continuous projection ensemble. The
closed lower half-line includes the eigenvalue at the threshold.
Reference for the Gaussian soft-edge normalization and limiting law:
Tracy and Widom, *The Distribution of the Largest Eigenvalue in the Gaussian
Ensembles*, https://arxiv.org/abs/solv-int/9707001.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ComplexConjugate BigOperators
namespace RiemannResearch.Analysis.GUEHermite.SoftEdge
open ContinuousProjectionDPP

def feature (n : ℕ) (j : Fin n) (x : ℝ) : ℂ := mode j x

private theorem orthonormal_integrals (n : ℕ) (i j : Fin n) :
    (∫ x : ℝ, conj (feature n i x) * feature n j x) = if i = j then 1 else 0 := by
  simp only [feature, Complex.conj_ofReal, ← Complex.ofReal_mul]
  have hi := integral_ofReal (𝕜:=ℂ) (μ:=(volume : Measure ℝ))
    (f:=fun x => mode i x * mode j x)
  refine hi.trans ?_
  rw [integral_mode_mul]
  by_cases h : i = j
  · simp [h]
  · simp [h, show (i:ℕ) ≠ (j:ℕ) from fun he => h (Fin.ext he)]

/-- The Hermite ensemble of labelled points with density |det ψ|²/n!. -/
def ensemble (n : ℕ) : ProbabilityMeasure (Fin n → ℝ) :=
  ⟨law volume (feature n), isProbabilityMeasure_law_of_orthonormal (feature n)
    (fun j => memLp_unscaled_mode j) (orthonormal_integrals n)⟩

/-- The real lower-half-line Gram matrix of the unscaled functions. -/
def lowerGram (n : ℕ) (z : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∫ x in Iic z, mode i x * mode j x

def gapCDF (n : ℕ) (z : ℝ) : ℝ := (lowerGram n z).det

/-- Exact finite law, including n=0, with no random-matrix limit premise. -/
theorem all_le_probability (n : ℕ) (z : ℝ) :
    (ensemble n : Measure (Fin n → ℝ)).real {x | ∀ i, x i ≤ z} = gapCDF n z := by
  classical
  let E : Set (Fin n → ℝ) := {x | ∀ i, x i ≤ z}
  have hE : MeasurableSet E := by
    have hset : E = ⋂ i : Fin n, {x : Fin n → ℝ | x i ≤ z} := by
      ext x; simp [E]
    rw [hset]
    exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i) measurable_const
  have hcomp : windowCompression volume (feature n) (Iic z) =
      (lowerGram n z).map (Complex.ofRealHom) := by
    ext i j
    simp only [windowCompression, feature, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Matrix.map_apply, lowerGram]
    exact integral_ofReal (𝕜:=ℂ) (μ:=volume.restrict (Iic z))
      (f:=fun x => mode i x * mode j x)
  have hc := windowCompression_compl volume (feature n) (fun j => memLp_unscaled_mode j)
    (orthonormal_integrals n) (I := Ioi z) measurableSet_Ioi
  rw [compl_Ioi] at hc
  have hgen := windowCount_generating_det (μ := volume) (feature n)
    (fun j => memLp_unscaled_mode j) (orthonormal_integrals n) (I := Ioi z) measurableSet_Ioi 0
  have hw (x : Fin n → ℝ) : (0:ℂ) ^ windowCount (Ioi z) x =
      ((E.indicator (fun _ => (1:ℝ)) x : ℝ) : ℂ) := by
    rw [← prod_windowWeight]
    by_cases hin : x ∈ E
    · have hle : ∀ i, x i ≤ z := hin
      have hn (i : Fin n) : x i ∉ Ioi z := not_lt_of_ge (hle i)
      simp [Set.indicator_of_mem hin, hn]
    · have ho : ¬ ∀ i, x i ≤ z := hin
      obtain ⟨i,hi⟩ := not_forall.mp ho
      rw [Set.indicator_of_notMem hin, Complex.ofReal_zero]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact if_pos (show x i ∈ Ioi z from lt_of_not_ge hi)
  simp_rw [hw] at hgen
  have hi := integral_ofReal (𝕜:=ℂ) (μ:=law volume (feature n))
    (f:=E.indicator (fun _ => (1:ℝ)))
  have hprob := hi.symm.trans hgen
  rw [integral_indicator hE, setIntegral_one_eq_measureReal] at hprob
  have he : (1 + ((0:ℂ)-1) • windowCompression volume (feature n) (Ioi z)) =
      windowCompression volume (feature n) (Iic z) := by
    rw [hc]
    simp [sub_eq_add_neg]
  rw [he,hcomp] at hprob
  have hd : ((lowerGram n z).map Complex.ofRealHom).det = (((lowerGram n z).det : ℝ) : ℂ) :=
    (RingHom.map_det Complex.ofRealHom (lowerGram n z)).symm
  exact Complex.ofReal_injective (hprob.trans hd)

/-- Center plus the fluctuation of order n^(-1/6). -/
def threshold (n : ℕ) (s : ℝ) : ℝ := 2 * Real.sqrt n + s / (n:ℝ)^(1/6:ℝ)

def normalDensity (x : ℝ) : ℝ := (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(1/2:ℝ)*x^2)
def normalCDF (z : ℝ) : ℝ := ∫ x in Iic z, normalDensity x

private theorem density_deriv (x : ℝ) :
    HasDerivAt normalDensity (-(x * normalDensity x)) x := by
  convert! ((((hasDerivAt_id x).pow 2).const_mul (-(1/2:ℝ))).exp.const_mul
    (Real.sqrt (2*Real.pi))⁻¹) using 1
  dsimp [normalDensity]
  ring

private theorem moment_integrable :
    Integrable normalDensity ∧ Integrable (fun x => x * normalDensity x) ∧
      Integrable (fun x => x^2 * normalDensity x) := by
  have he (x : ℝ) : normalDensity x = mode 0 x * mode 0 x := (mode_zero_mul_self x).symm
  refine ⟨?_, ?_, ?_⟩
  · change Integrable (fun x => normalDensity x)
    simpa only [he] using integrable_mode_mul 0 0
  · simpa only [he, mode_one_eq, mul_assoc] using integrable_mode_mul 1 0
  · convert! integrable_mode_mul 1 1 using 1
    funext x
    rw [he, mode_one_eq]
    ring

/-- The three incomplete normal moments needed by the rank-two determinant. -/
theorem truncated_moments (z : ℝ) :
    (∫ x in Iic z, x * normalDensity x) = -normalDensity z ∧
    (∫ x in Iic z, x^2 * normalDensity x) = normalCDF z - z * normalDensity z := by
  obtain ⟨hi,hx,hxx⟩ := moment_integrable
  have hd x (_ : x ∈ Iic z) := density_deriv x
  have hdn := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic hd hx.neg.integrableOn hi.integrableOn
  have h0 := integral_Iic_of_hasDerivAt_of_tendsto' hd hx.neg.integrableOn hdn
  simp only [integral_neg, sub_zero] at h0
  have hd1 (x : ℝ) (_ : x ∈ Iic z) :
      HasDerivAt (fun x => x*normalDensity x) (normalDensity x - x^2*normalDensity x) x := by
    convert! (hasDerivAt_id x).mul (density_deriv x) using 1
    dsimp
    ring
  have hd1i : Integrable (fun x => normalDensity x - x^2*normalDensity x) := hi.sub hxx
  have hdn1 := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic hd1 hd1i.integrableOn hx.integrableOn
  have h1 := integral_Iic_of_hasDerivAt_of_tendsto' hd1 hd1i.integrableOn hdn1
  rw [integral_sub hi.integrableOn hxx.integrableOn, sub_zero] at h1
  exact ⟨by linarith, by unfold normalCDF; linarith⟩

theorem gapCDF_two (z : ℝ) :
    gapCDF 2 z = normalCDF z * (normalCDF z - z*normalDensity z) - (normalDensity z)^2 := by
  have h := truncated_moments z
  have e00 (x : ℝ) : mode 0 x * mode 0 x = normalDensity x := mode_zero_mul_self x
  have e01 (x : ℝ) : mode 0 x * mode 1 x = x * normalDensity x := by
    rw [mode_one_eq, ← e00]; ring
  have e10 (x : ℝ) : mode 1 x * mode 0 x = x * normalDensity x := by
    rw [mode_one_eq, ← e00]; ring
  have e11 (x : ℝ) : mode 1 x * mode 1 x = x^2 * normalDensity x := by
    rw [mode_one_eq, ← e00]; ring
  rw [gapCDF, Matrix.det_fin_two]
  change (∫ x in Iic z, mode 0 x * mode 0 x) * (∫ x in Iic z, mode 1 x * mode 1 x) -
    (∫ x in Iic z, mode 0 x * mode 1 x) * (∫ x in Iic z, mode 1 x * mode 0 x) = _
  simp_rw [e00, e01, e10, e11]
  rw [h.1, h.2]
  change normalCDF z * _ - _ = _
  ring

theorem gapCDF_two_zero : gapCDF 2 0 = 1/4 - 1/(2*Real.pi) := by
  have h : (∫ x : ℝ, normalDensity x) = 1 := by
    calc
      _ = ∫ x : ℝ, mode 0 x * mode 0 x :=
        integral_congr_ae (ae_of_all _ fun x => (mode_zero_mul_self x).symm)
      _ = 1 := by simpa using integral_mode_mul 0 0
  have hs : Real.sqrt (2*Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  have hh : (∫ x in Ioi (0:ℝ), normalDensity x) = 1/2 := by
    unfold normalDensity
    rw [integral_const_mul, integral_gaussian_Ioi,
      show Real.pi / (1/2:ℝ) = 2*Real.pi by ring]
    field_simp
  have hΦ : normalCDF 0 = 1/2 := by
    rw [normalCDF, ← compl_Ioi, setIntegral_compl measurableSet_Ioi moment_integrable.1, h, hh]
    norm_num
  have hp := Real.sq_sqrt (show 0 ≤ 2*Real.pi by positivity)
  rw [gapCDF_two, hΦ]
  simp only [normalDensity, zero_pow (by decide : 2 ≠ 0), mul_zero, Real.exp_zero,
    mul_one, zero_mul, sub_zero]
  field_simp
  nlinarith

end RiemannResearch.Analysis.GUEHermite.SoftEdge
