import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.RunPrimeReading

/-!
# Gaussian residues and the finite run trace

At each positive ordinate the real part of the heat transform separates
into the common scale, the exponential of the rate, and the cosine of the
phase. Conjugation gives the matching contribution at negative height.
-/

noncomputable section
open Zeta23
open scoped BigOperators ComplexConjugate

namespace RiemannResearch.Analysis.PrimeRuns
open GaussianPrimePowerTest ActualZeroOrdinate

theorem runHeat_conj (j : ℕ) (h : ℝ) (z : ℂ) :
    heatTransform h (h / j) (conj z) = conj (heatTransform h (h / j) z) := by
  let p (s : ℂ) := (h : ℂ) * s + ((h / j : ℝ) : ℂ) * s ^ 2 / 4
  have hp : p (conj z) = conj (p z) := by
    have h4 : conj (4 : ℂ) = 4 := by
      rw [show (4 : ℂ) = 1+1+1+1 by norm_num, map_add, map_add, map_add, map_one]
    simp [p, h4]
  change Complex.exp (p (conj z)) = conj (Complex.exp (p z))
  rw [hp]
  apply Complex.ext
  · simp [Complex.exp_re]
  · simp [Complex.exp_im]

/-- The real contribution of one mode, before its multiplicity is applied. -/
theorem runHeat_re (j : ℕ) (h : ℝ) (z : ℂ) :
    (heatTransform h (h / j) z).re =
      runScale j h * Real.exp (h * rate j z) * Real.cos (h * freq j z) := by
  let x := (h : ℂ) * z + ((h / j : ℝ) : ℂ) * z ^ 2 / 4
  have hr : x.re = h / 2 + (h / j) / 16 + h * rate j z := by
    simp only [x, rate, Complex.add_re, Complex.div_ofNat_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, sq, zero_mul, sub_zero]
    rw [← div_div]
    ring
  have hi : x.im = h * freq j z := by
    simp only [x, freq, Complex.add_im, Complex.div_ofNat_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, sq, zero_mul, add_zero]
    rw [← div_div]
    ring
  change (Complex.exp x).re = _
  rw [Complex.exp_re, hr, hi, Real.exp_add, runScale]

/-- The pole and both signs of each chosen zero give the finite approximation
to the right-edge integral, with analytic multiplicities retained. -/
theorem runHeatTrace (j : ℕ) (h : ℝ) :
    (heatTransform h (h / j) 1).re -
      2 * (∑ z ∈ modes j, (zeroMult z : ℝ) * (heatTransform h (h / j) z).re) =
      runMain j h - runScale j h * runTrace j h := by
  rw [heatTransform_one, Complex.ofReal_re, runMain, runTrace,
    Finset.mul_sum, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  rw [runHeat_re, wave]
  ring

#print axioms runHeat_conj
#print axioms runHeatTrace

end RiemannResearch.Analysis.PrimeRuns
