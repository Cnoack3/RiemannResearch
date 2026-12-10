import RiemannResearch.Analysis.InterlacingGram
import RiemannResearch.Analysis.PrimeGramShape

/-!
# Signed finite-cutoff interlacing for the physical prime columns

Section 3 of `PRIME_ORDINATE_GRAM_CURVATURE.md` uses the unnormalized
prime frequency measure and its own Hankel moment determinant.
-/
noncomputable section
open Matrix Finset Set MeasureTheory
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimeGramCurvature
open MontgomeryPrimeTrace

def primeFrequencyMeasure (T : ℝ) : Measure ℝ :=
  ∑ j ∈ rows T, ENNReal.ofReal (weight T j) • Measure.dirac (freq T j)

instance (T : ℝ) : IsFiniteMeasure (primeFrequencyMeasure T) := by
  unfold primeFrequencyMeasure
  letI (j : ℕ) : IsFiniteMeasure (ENNReal.ofReal (weight T j) • Measure.dirac (freq T j)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  infer_instance

theorem integral_primeFrequencyMeasure {K : Type*} [RCLike K] {T : ℝ}
    (ht : 1 < T) (f : ℝ → K) :
    (∫ t, f t ∂primeFrequencyMeasure T) =
      ∑ j ∈ rows T, (weight T j : K) * f (freq T j) := by
  unfold primeFrequencyMeasure
  rw [integral_finsetSum_measure]
  · apply sum_congr rfl
    intro j _
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (row_weight_nonneg ht j)]
    exact Algebra.smul_def _ _
  · intro j _
    exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

theorem primeFrequencyMeasure_support {T : ℝ} (ht : 1 < T) :
    ∀ᵐ t ∂primeFrequencyMeasure T, t ∈ Set.Icc (0:ℝ) 1 := by
  rw [primeFrequencyMeasure, ae_finsetSum_measure_iff]
  intro j hj
  exact Measure.ae_smul_measure (by simpa using row_frequency_bounds ht hj) _

theorem primeFrequencyMeasure_gram {k : ℕ} {T : ℝ} (ht : 1 < T) (u : Fin k → ℝ) :
    frequencyGram (primeFrequencyMeasure T) u = primeGram T u := by
  ext i j
  change (∫ t, _ ∂primeFrequencyMeasure T) = primeOnlyKernel T (u j-u i)
  rw [integral_primeFrequencyMeasure ht]
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  simp only [wave,centeredLogPhase,Complex.star_def,← Complex.exp_conj,map_mul,
    Complex.conj_ofReal,Complex.conj_I,← Complex.exp_add]
  congr 1
  unfold freq
  push_cast
  ring

theorem primeFrequencyMeasure_moment (k : ℕ) {T : ℝ} (ht : 1 < T) :
    frequencyMoment (primeFrequencyMeasure T) k = confluentMoments T 0 k := by
  ext i j
  simp [frequencyMoment,confluentMoments,integral_primeFrequencyMeasure ht,moment]

/-- Relative to the actual finite-cutoff coalescent mass, the loss is
nonnegative and bounded by the squared diameter even at repeated nodes. -/
theorem primeGram_signed_interlacing {k : ℕ} {T l h : ℝ} (ht : 1 < T) (hh : 0 ≤ h)
    (u : Fin k → ℝ) (hu : ∀ i, u i ∈ Set.Icc l (l+h)) :
    let B := phaseScale k * (vandermondeFactor u)^2 * (confluentMoments T 0 k).det
    0 ≤ B-(primeGram T u).det.re ∧
      B-(primeGram T u).det.re ≤ B*min 1 (Real.pi^2*((k/2:ℕ):ℝ)^2*h^2) := by
  have H := frequencyGram_signed_interlacing (primeFrequencyMeasure T)
    (primeFrequencyMeasure_support ht) u hh hu
  rw [primeFrequencyMeasure_gram ht] at H
  have he : coalescentGram (primeFrequencyMeasure T) u =
      phaseScale k * (vandermondeFactor u)^2 * (confluentMoments T 0 k).det := by
    have hc : ‖Complex.I*((2*Real.pi:ℝ):ℂ)‖ = 2*Real.pi := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hv : ‖(((Matrix.vandermonde u).det:ℝ):ℂ)‖^2 = (vandermondeFactor u)^2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Matrix.det_vandermonde]
      rfl
    unfold coalescentGram phaseScale squaredInverseFactorials
    rw [primeFrequencyMeasure_moment k ht, alternantScale, norm_mul, mul_pow, hv, norm_prod]
    simp only [norm_pow,hc]
    ring
  rwa [he] at H

end RiemannResearch.Analysis.PrimeGramCurvature
