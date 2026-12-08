import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Joint Mellin characters of exponentiated real coordinates

For a finite list of coordinates of a real path, the joint Mellin transform
of its coordinatewise exponential, at exponents 1 + iξ, equals the Fourier
transform of the original coordinates. The positive subtype gives an
unambiguous complex power for the multiplicative coordinate.

The exponent convention follows NIST DLMF §2.5(i), equation (2.5.1),
https://dlmf.nist.gov/2.5.E1.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace RiemannResearch.Analysis.JointMellin

abbrev Positive := Set.Ioi (0 : ℝ)

/-- Exponentiate each absolute real coordinate. -/
def expPath {ι : Type*} (x : ι → ℝ) (i : ι) : Positive := ⟨Real.exp (x i), Real.exp_pos _⟩

theorem measurable_expPath {ι : Type*} : Measurable (@expPath ι) :=
  measurable_pi_lambda _ fun i =>
    (Real.continuous_exp.measurable.comp (measurable_pi_apply i)).subtype_mk

def unitLine (ξ : ℝ) : ℂ := 1 + Complex.I * (ξ : ℂ)

/-- A finite joint Mellin character in the convention with exponent s − 1. -/
def kernel {ι : Type*} {d : ℕ} (r : Fin d → ι) (s : Fin d → ℂ)
    (u : ι → Positive) : ℂ :=
  ∏ j, ((u (r j) : ℝ) : ℂ) ^ (s j - 1)

private theorem positive_cpow (u : Positive) (w : ℂ) :
    ((u : ℝ) : ℂ) ^ w = Complex.exp ((Real.log (u : ℝ) : ℂ) * w) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr u.property.ne'),
    ← Complex.ofReal_log u.property.le]

/-- Imaginary powers of a positive base are Fourier characters of its logarithm. -/
theorem positive_cpow_imag (B : Positive) (t : ℝ) :
    ((B : ℝ) : ℂ) ^ (Complex.I * (t : ℂ)) =
      Complex.exp (Complex.I * ((Real.log (B : ℝ) * t : ℝ) : ℂ)) := by
  rw [positive_cpow, Complex.ofReal_mul]
  congr 1
  ac_rfl

private theorem measurable_kernel {ι : Type*} {d : ℕ} (r : Fin d → ι) (s : Fin d → ℂ) :
    Measurable (kernel r s) := by
  have hl : Continuous (fun u : Positive => Real.log (u : ℝ)) :=
    continuous_iff_continuousAt.mpr fun u =>
      (Real.continuousAt_log u.property.ne').comp continuous_subtype_val.continuousAt
  unfold kernel
  simp_rw [positive_cpow]
  apply Finset.measurable_prod
  intro i _
  exact Complex.continuous_exp.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp (hl.measurable.comp
      (measurable_pi_apply (r i)))).mul measurable_const)

/-- The multiplicative character at 1 + iξ is the Fourier character of the logarithms. -/
theorem kernel_unitLine {ι : Type*} {d : ℕ} (r : Fin d → ι) (ξ : Fin d → ℝ)
    (u : ι → Positive) :
    kernel r (fun j => unitLine (ξ j)) u =
      Complex.exp (Complex.I * ((∑ j, ξ j * Real.log (u (r j) : ℝ) : ℝ) : ℂ)) := by
  unfold kernel
  simp_rw [positive_cpow]
  simp only [unitLine, add_sub_cancel_left, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.mul_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  congr 1
  ac_rfl

theorem norm_kernel_unitLine {ι : Type*} {d : ℕ} (r : Fin d → ι) (ξ : Fin d → ℝ)
    (u : ι → Positive) : ‖kernel r (fun j => unitLine (ξ j)) u‖ = 1 := by
  rw [kernel_unitLine, Complex.norm_exp]
  simp [Complex.mul_re]

/-- Every unit-line character is integrable for every finite measure. -/
theorem integrable_kernel_unitLine {ι : Type*} {d : ℕ} (ν : Measure (ι → Positive))
    [IsFiniteMeasure ν] (r : Fin d → ι) (ξ : Fin d → ℝ) :
    Integrable (kernel r (fun j => unitLine (ξ j))) ν :=
  (integrable_const (μ := ν) (1 : ℝ)).mono' (measurable_kernel _ _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => (norm_kernel_unitLine r ξ u).le)

/-- The joint Mellin transform of the selected positive coordinates. -/
def transform {ι : Type*} {d : ℕ} (ν : Measure (ι → Positive))
    (r : Fin d → ι) (s : Fin d → ℂ) : ℂ :=
  ∫ u, kernel r s u ∂ν

/-- The joint Mellin value of exp(X) on Re(s) = 1 is the Fourier value of X. -/
theorem transform_expPath_unitLine {ι : Type*} {d : ℕ} (μ : Measure (ι → ℝ))
    (r : Fin d → ι) (ξ : Fin d → ℝ) :
    transform (μ.map expPath) r (fun j => unitLine (ξ j)) =
      ∫ x, Complex.exp (Complex.I * ((∑ j, ξ j * x (r j) : ℝ) : ℂ)) ∂μ := by
  rw [transform, integral_map measurable_expPath.aemeasurable
    (measurable_kernel _ _).aestronglyMeasurable]
  simp only [kernel_unitLine, expPath, Real.log_exp]

/-- info: 'RiemannResearch.Analysis.JointMellin.positive_cpow_imag'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positive_cpow_imag

/-- info: 'RiemannResearch.Analysis.JointMellin.integrable_kernel_unitLine'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integrable_kernel_unitLine

/-- info: 'RiemannResearch.Analysis.JointMellin.transform_expPath_unitLine'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transform_expPath_unitLine

end RiemannResearch.Analysis.JointMellin
