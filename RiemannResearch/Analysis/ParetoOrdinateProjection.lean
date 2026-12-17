import RiemannResearch.Analysis.ParetoOrdinateGram
import RiemannResearch.Analysis.FiniteHilbertGram
import RiemannResearch.Analysis.FiniteHilbertGramMatrix
import RiemannResearch.Analysis.FiniteHilbertGramProjection
import RiemannResearch.RH.ThresholdHilbertSpace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.MulAction

/-!
# Finite Pareto projections recovered from actual zero ordinates

Source: user-proposed auxiliary-prime reconstruction. Only the true family
needs to be independent. No positivity or nonsingularity of the observations
at small heights is needed.
-/

noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ParetoOrdinate
open RiemannResearch.RH.Pareto FiniteHilbertGram

def form (N : ℕ) (f g : ThresholdHilbert) : ℝ := (sample N (height N) f g).re

theorem form_limit (f g : ThresholdHilbert) :
    Tendsto (fun N => form N f g) atTop (𝓝 (inner ℝ f g)) := by
  simpa only [form, Function.comp_def, Complex.ofReal_re] using
    Complex.continuous_re.continuousAt.tendsto.comp (sample_limit f g height_tendsto height_ratio)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def sampledGram (v : ι → ThresholdHilbert) (N : ℕ) : Matrix ι ι ℝ :=
  fun i j => form N (v i) (v j)

def sampledCross (v : ι → ThresholdHilbert) (f : ThresholdHilbert) (N : ℕ) (i : ι) : ℝ :=
  form N (v i) f

def sampledCoeff (v : ι → ThresholdHilbert) (f : ThresholdHilbert) (N : ℕ) : ι → ℝ :=
  (sampledGram v N)⁻¹.mulVec (sampledCross v f N)

def sampledEnergy (v : ι → ThresholdHilbert) (f : ThresholdHilbert) (N : ℕ) : ℝ :=
  dotProduct (sampledCross v f N) (sampledCoeff v f N)

omit [Fintype ι] [DecidableEq ι] in
theorem sampledGram_limit (v : ι → ThresholdHilbert) :
    Tendsto (sampledGram v) atTop (𝓝 (gramMatrix v)) := by
  apply tendsto_pi_nhds.2
  intro i
  apply tendsto_pi_nhds.2
  intro j
  exact form_limit (v i) (v j)

theorem determinant_limit (v : ι → ThresholdHilbert) :
    Tendsto (fun N => (sampledGram v N).det) atTop (𝓝 (gramMatrix v).det) :=
  (continuous_id.matrix_det.tendsto _).comp (sampledGram_limit v)

variable {v : ι → ThresholdHilbert}

theorem eventually_det_pos (hv : LinearIndependent ℝ v) :
    ∀ᶠ N in atTop, 0 < (sampledGram v N).det :=
  (determinant_limit v).eventually_const_lt (gramMatrix_det_pos hv)

theorem sampledCoeff_limit (hv : LinearIndependent ℝ v) (f : ThresholdHilbert) :
    Tendsto (sampledCoeff v f) atTop (𝓝 (inverseCoeff hv f)) := by
  have hs : ContinuousAt Ring.inverse (gramMatrix v).det := by
    simpa only [Ring.inverse_eq_inv'] using
      (ContinuousInv₀.continuousAt_inv₀ (ne_of_gt (gramMatrix_det_pos hv)))
  have hi : Tendsto (fun N => (sampledGram v N)⁻¹) atTop (𝓝 (gramMatrix v)⁻¹) :=
    Filter.Tendsto.comp (continuousAt_matrix_inv (gramMatrix v) hs) (sampledGram_limit v)
  rw [inverseCoeff_eq_inv_mulVec hv f]
  apply tendsto_pi_nhds.2
  intro i
  change Tendsto (fun N => ∑ j, (sampledGram v N)⁻¹ i j * form N (v j) f) atTop
    (𝓝 (∑ j, (gramMatrix v)⁻¹ i j * inner ℝ (v j) f))
  exact tendsto_finsetSum Finset.univ (fun j _ =>
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hi i) j).mul (form_limit (v j) f))

/-- Strong convergence to the actual Hilbert-space orthogonal projection. -/
theorem projection_limit (hv : LinearIndependent ℝ v) (f : ThresholdHilbert) :
    Tendsto (fun N => ∑ i, sampledCoeff v f N i • v i) atTop
      (𝓝 ((synthesisSpan v).starProjection f)) := by
  rw [← synthesis_inverseCoeff_eq_projection hv f, Fintype.linearCombination_apply]
  exact tendsto_finsetSum Finset.univ (fun i _ =>
    (tendsto_pi_nhds.mp (sampledCoeff_limit hv f) i).smul tendsto_const_nhds)

theorem sampledEnergy_limit (hv : LinearIndependent ℝ v) (f : ThresholdHilbert) :
    Tendsto (sampledEnergy v f) atTop (𝓝 (dotProduct (cross v f) (inverseCoeff hv f))) := by
  unfold sampledEnergy dotProduct
  exact tendsto_finsetSum Finset.univ (fun i _ =>
    (form_limit (v i) f).mul (tendsto_pi_nhds.mp (sampledCoeff_limit hv f) i))

/-- The scalar squared distance uses only ordinate readings and finite matrix inversion. -/
theorem distance_sq_limit (hv : LinearIndependent ℝ v) (f : ThresholdHilbert) :
    Tendsto (fun N => form N f f - sampledEnergy v f N) atTop
      (𝓝 (‖f - (synthesisSpan v).starProjection f‖ ^ 2)) := by
  have h := (form_limit f f).sub (sampledEnergy_limit hv f)
  rw [real_inner_self_eq_norm_sq, inverseCoeff_eq_inv_mulVec hv f] at h
  rw [← synthesis_inverseCoeff_eq_projection hv f, inverseCoeff_eq_inv_mulVec hv f,
    residual_matrix_value hv f]
  exact h

end RiemannResearch.Analysis.ParetoOrdinate
