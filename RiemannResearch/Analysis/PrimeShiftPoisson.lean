import RiemannResearch.Analysis.PrimeShiftRigidity
import RiemannResearch.Analysis.PrimeShiftMellin
import RiemannResearch.Analysis.PrimeShiftRank
import RiemannResearch.RH.CauchyFourierTransform
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Real time, a single Poisson integral, and prime-shift rank

Source: the user's request for a quantum-mechanical interpretation and
single Poisson probe. The real-time conjugation uses the sign -it.
The repository's Cauchy Fourier theorem supplies the transform.
-/
noncomputable section
open Finset Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ComplexConjugate
namespace RiemannResearch.Analysis.PrimeShift
open RiemannResearch.RH.Pareto.SpectralObstruction

theorem generator_hermitian (X : ℕ) : (D X)ᴴ = D X := by
  ext i j
  by_cases h : i = j
  · subst j
    simp only [D,conjTranspose_apply,diagonal_apply_eq]
    exact Complex.conj_ofReal _
  · simp [D,h,Ne.symm h]

theorem evolution_adjoint (X : ℕ) (t : ℝ) :
    (U X (-(t:ℂ)*Complex.I))ᴴ = U X ((t:ℂ)*Complex.I) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp only [U,conjTranspose_apply,diagonal_apply_eq]
    change conj (Complex.exp _) = _
    rw [← Complex.exp_conj, map_mul, map_mul, map_neg, Complex.conj_ofReal,
      Complex.conj_I, Complex.conj_ofReal, neg_mul_neg]
  · simp [U,h,Ne.symm h]

theorem evolution_unitary (X : ℕ) (t : ℝ) :
    (U X (-(t:ℂ)*Complex.I))ᴴ * U X (-(t:ℂ)*Complex.I) = 1 ∧
    U X (-(t:ℂ)*Complex.I) * (U X (-(t:ℂ)*Complex.I))ᴴ = 1 := by
  rw [evolution_adjoint]
  simp [U, diagonal_mul_diagonal, ← Complex.exp_add]

def clock (X : ℕ) (t : ℝ) := response X (-(t:ℂ)*Complex.I)

theorem clock_deriv (X : ℕ) :
    HasDerivAt (fun z : ℂ => response X (-z*Complex.I))
      (-Complex.I * observe (C X)) 0 := by
  have hf : HasDerivAt (response X) (observe (C X)) (-(0:ℂ)*Complex.I) := by
    simpa using response_deriv X
  simpa [Function.comp_def,mul_comm] using
    hf.comp (0:ℂ) ((hasDerivAt_id' (0:ℂ)).neg.mul_const Complex.I)

theorem poisson (X : ℕ) (b : ℝ) (d : ℝ≥0) :
    (∫ t : ℝ, clock X t ∂cauchyMeasure b d) =
      response X (-((d:ℝ):ℂ) - (b:ℂ)*Complex.I) := by
  by_cases hd : d = 0
  · subst d
    simp [clock, cauchyMeasure_zero_scale, neg_mul]
  let μ := cauchyMeasure b d
  have hint (n : ℕ) (_ : n ∈ starts X) :
      Integrable (fun t : ℝ => (weight n : ℂ) *
        Complex.exp (-(t:ℂ)*Complex.I*(gap n : ℂ))) μ := by
    apply (integrable_const (μ := μ) ‖(weight n : ℂ)‖).mono'
      (by fun_prop)
    filter_upwards [] with t
    simp [Complex.norm_exp]
  simp_rw [clock, response_eq]
  rw [integral_finsetSum _ hint]
  refine sum_congr rfl fun n hn => ?_
  rw [integral_const_mul, cauchyMeasure_integral_exp_neg_mul b d hd (gap n),
    abs_of_pos (gap_pos ((mem_starts X n).mp hn).1.1.pos), sub_mul]

def scan (X : ℕ) :=
  (X:ℝ)^2 * (∫ t : ℝ, clock X t ∂cauchyMeasure 0 (X:ℝ≥0)).re

theorem scan_eq (X : ℕ) : scan X = probe X := by
  simp [scan, poisson, probe]

theorem clock_iff : (∀ N : ℕ, ∃ p > N, Twin p) ↔
    ∀ M : ℕ, ∃ j ≥ M, Real.exp (-8) ≤ scan (2^j) := by
  simp_rw [← unbounded_iff, dyadic_iff, scan_eq]

end RiemannResearch.Analysis.PrimeShift
