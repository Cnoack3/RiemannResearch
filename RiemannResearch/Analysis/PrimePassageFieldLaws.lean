import RiemannResearch.Analysis.SharedPrimeArrayPassage
import RiemannResearch.Analysis.ActualPrimeTorusFMZ

/-!
# Expectations of prime-phase field laws

A finite prime torus carries product Haar probability. At height `T` the
actual field samples one positive zero occurrence, retaining multiplicity,
and evaluates the same observation at the prime phases of its ordinate.
Complexifying a real continuous test identifies the signed difference of
these expectations with the arithmetic torus discrepancy exactly.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.PrimePhasePassage.FieldLaws

open ActualPrimeTorusFMZ ActualZeroOrdinate PrimeTorusHaar

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Law of the continuous observation under the finite product Haar probability. -/
def haarFieldLaw {P : Finset ℕ} (field : C(Torus P, E)) : ProbabilityMeasure E :=
  ProbabilityMeasure.map (f := (field : Torus P → E))
    (⟨haar P, inferInstance⟩ : ProbabilityMeasure (Torus P))
    field.continuous.measurable.aemeasurable

/-- Actual multiplicity-weighted law of the field at the phases of a single zero. -/
def actualFieldLaw {P : Finset ℕ} (T : ℝ) (field : C(Torus P, E)) : ProbabilityMeasure E :=
  SharedArray.sampleLaw T (fun ρ => field (primeOrbit P ρ.im))

/-- Complex-valued continuous torus test obtained by evaluating a real field test. -/
def fieldTest {P : Finset ℕ} (field : C(Torus P, E)) (g : E → ℝ) (hg : Continuous g) :
    C(Torus P, ℂ) :=
  ⟨fun θ => (g (field θ) : ℂ), Complex.continuous_ofReal.comp (hg.comp field.continuous)⟩

theorem integral_haarFieldLaw {P : Finset ℕ} (field : C(Torus P, E))
    (g : E → ℝ) (hg : Continuous g) :
    (∫ x, g x ∂(haarFieldLaw field)) = ∫ θ, g (field θ) ∂haar P := by
  change (∫ x, g x ∂(Measure.map field (haar P))) = _
  exact integral_map field.continuous.measurable.aemeasurable hg.aestronglyMeasurable

/-- The full complex discrepancy lies on the real axis for a real field test. -/
theorem complex_expectation_sub_eq {P : Finset ℕ} {T : ℝ} (hN : 0 < Ncount 0 T)
    (field : C(Torus P, E)) (g : E → ℝ) (hg : Continuous g) :
    (((∫ x, g x ∂(actualFieldLaw T field)) - ∫ x, g x ∂(haarFieldLaw field) : ℝ) : ℂ) =
      ((Ncount 0 T : ℂ)⁻¹ • sampleFunctional P T - haarIntegral (ι := P))
        (fieldTest field g hg) := by
  have ha : ((∫ x, g x ∂(actualFieldLaw T field) : ℝ) : ℂ) =
      (Ncount 0 T : ℂ)⁻¹ * sampleFunctional P T (fieldTest field g hg) := by
    rw [actualFieldLaw, SharedArray.integral_sampleLaw T hN _ g hg,
      sampleFunctional_apply, sum_eq_copies]
    simp [fieldTest, div_eq_inv_mul]
  have hh : ((∫ x, g x ∂(haarFieldLaw field) : ℝ) : ℂ) =
      haarIntegral (fieldTest field g hg) := by
    rw [integral_haarFieldLaw field g hg, haarIntegral_apply]
    change _ = ∫ θ : Torus P, (g (field θ) : ℂ) ∂haar P
    rw [integral_complex_ofReal]
  rw [Complex.ofReal_sub, ha, hh, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]

theorem expectation_sub_eq_re {P : Finset ℕ} {T : ℝ} (hN : 0 < Ncount 0 T)
    (field : C(Torus P, E)) (g : E → ℝ) (hg : Continuous g) :
    (∫ x, g x ∂(actualFieldLaw T field)) - ∫ x, g x ∂(haarFieldLaw field) =
      (((Ncount 0 T : ℂ)⁻¹ • sampleFunctional P T - haarIntegral (ι := P))
        (fieldTest field g hg)).re := by
  exact congrArg Complex.re (complex_expectation_sub_eq hN field g hg)

/-- The absolute expectation difference equals the norm of the normalized
arithmetic discrepancy. A continuous bounded-Lipschitz test therefore incurs
exactly the torus error established for its pullback. -/
theorem abs_expectation_sub_eq_norm {P : Finset ℕ} {T : ℝ} (hN : 0 < Ncount 0 T)
    (field : C(Torus P, E)) (g : E → ℝ) (hg : Continuous g) :
    |(∫ x, g x ∂(actualFieldLaw T field)) - ∫ x, g x ∂(haarFieldLaw field)| =
      ‖((Ncount 0 T : ℂ)⁻¹ • sampleFunctional P T - haarIntegral (ι := P))
        (fieldTest field g hg)‖ := by
  rw [← complex_expectation_sub_eq hN field g hg, Complex.norm_real, Real.norm_eq_abs]

/-- Populated cutoffs eventually give the equality even for a height-dependent
set of primes and a height-dependent continuous field. -/
theorem eventually_abs_expectation_sub_eq_norm (primes : ℝ → Finset ℕ)
    (field : ∀ T, C(Torus (primes T), E)) (g : E → ℝ) (hg : Continuous g) :
    ∀ᶠ T : ℝ in atTop,
      |(∫ x, g x ∂(actualFieldLaw T (field T))) - ∫ x, g x ∂(haarFieldLaw (field T))| =
        ‖((Ncount 0 T : ℂ)⁻¹ • sampleFunctional (primes T) T - haarIntegral (ι := primes T))
          (fieldTest (field T) g hg)‖ := by
  filter_upwards [eventually_count_pos] with T hT
  exact abs_expectation_sub_eq_norm hT (field T) g hg

end RiemannResearch.Analysis.PrimePhasePassage.FieldLaws
