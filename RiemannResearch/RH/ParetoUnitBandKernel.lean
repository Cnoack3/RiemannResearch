/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Fourier projection onto a translated unit band

With the negative Fourier sign, translation of the frequency window changes
only the phase of the sinc kernel. The determinant calculation applies to
each finite number of points, including the fixed- and moving-center Mellin
limits in `ParetoResidueSineLimit` and `ParetoResidueMovingSineLimit`.
For the finite Hermite projection and its GUE bulk limit, see Hardy--Maïda,
*Determinantal Point Processes*, EMS Newsletter, June 2019.
-/

noncomputable section
open Set MeasureTheory
open scoped BigOperators

namespace RiemannResearch.RH.Pareto.SpectralObstruction

/-- The Fourier multiplier of a band acts on the frequency representation. -/
def unitBandFilter (a : ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  (Set.Icc (a - 1 / 2) (a + 1 / 2)).indicator f

theorem unitBandFilter_idempotent (a : ℝ) (f : ℝ → ℂ) :
    unitBandFilter a (unitBandFilter a f) = unitBandFilter a f := by
  funext ξ
  by_cases h : ξ ∈ Set.Icc (a - 1 / 2) (a + 1 / 2)
  · simp only [unitBandFilter, Set.indicator_of_mem h]
  · simp only [unitBandFilter, Set.indicator_of_notMem h]

/-- The unit-length band with center a, with the negative Fourier sign. -/
def unitBandKernel (a t : ℝ) : ℂ :=
  ∫ ξ in (a - 1 / 2)..(a + 1 / 2),
    Complex.exp ((-2 * (Real.pi * t : ℝ) * Complex.I) * ξ)

theorem unitBandKernel_eq (a t : ℝ) :
    unitBandKernel a t = Complex.exp ((-2 * (Real.pi * t : ℝ) * Complex.I) * a) *
      (Real.sinc (Real.pi * t) : ℂ) := by
  by_cases ht : t = 0
  · subst t
    simp [unitBandKernel]
    <;> ring
  let v : ℂ := (Real.pi * t : ℝ)
  have hv : v ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero ht)
  have hc : -2 * v * Complex.I ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hv) Complex.I_ne_zero
  unfold unitBandKernel
  rw [integral_exp_mul_complex hc]
  push_cast
  change (Complex.exp ((-2 * v * Complex.I) * ((a : ℂ) + 1 / 2)) -
    Complex.exp ((-2 * v * Complex.I) * ((a : ℂ) - 1 / 2))) / (-2 * v * Complex.I) = _
  rw [show (-2 * v * Complex.I) * ((a : ℂ) + 1 / 2) = (-2 * v * Complex.I) * a + -(v * Complex.I) by ring,
    show (-2 * v * Complex.I) * ((a : ℂ) - 1 / 2) = (-2 * v * Complex.I) * a + v * Complex.I by ring,
    Complex.exp_add, Complex.exp_add, ← mul_sub, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero ht)]
  push_cast
  rw [← Complex.ofReal_mul]
  change _ = Complex.exp ((-2 * v * Complex.I) * a) * (Complex.sin v / v)
  rw [Complex.sin]
  field_simp [hv, Complex.I_ne_zero]
  <;> ring_nf
  <;> simp [Complex.I_sq]

/-- Shifting a unit band leaves every finite correlation determinant invariant. -/
theorem unitBandKernel_det {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ℝ) (x : ι → ℝ) :
    Matrix.det (fun i j => unitBandKernel a (x i - x j)) =
      Matrix.det (fun i j => (Real.sinc (Real.pi * (x i - x j)) : ℂ)) := by
  let k : ℂ := -2 * (Real.pi : ℂ) * Complex.I * a
  let A (i : ι) := Complex.exp (k * x i)
  let B (i : ι) := Complex.exp (-(k * x i))
  let S : Matrix ι ι ℂ := fun i j => (Real.sinc (Real.pi * (x i - x j)) : ℂ)
  have hab (i : ι) : A i * B i = 1 := by
    simp [A, B, ← Complex.exp_add]
  have he : (fun i j => unitBandKernel a (x i - x j)) =
      Matrix.of (fun i j => A i * (Matrix.of (fun l m => B m * S l m)) i j) := by
    funext i j
    rw [unitBandKernel_eq]
    change _ = A i * (B j * S i j)
    dsimp [A, B, S, k]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [he, Matrix.det_mul_column, Matrix.det_mul_row, ← mul_assoc, ← Finset.prod_mul_distrib]
  simp only [hab, Finset.prod_const_one, one_mul]
  rfl


/-- The two-point determinant at separation t for a band of any center. -/
theorem unitBandKernel_pair (a t : ℝ) :
    unitBandKernel a 0 * unitBandKernel a 0 - unitBandKernel a t * unitBandKernel a (-t) =
      (1 - Real.sinc (Real.pi * t) ^ 2 : ℝ) := by
  simp only [unitBandKernel_eq, mul_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, Real.sinc_zero, Complex.ofReal_one, one_mul, mul_neg,
    Complex.ofReal_neg, Real.sinc_neg, Complex.ofReal_sub, Complex.ofReal_pow]
  have he (z : ℂ) : Complex.exp z * Complex.exp (-z) = 1 := by simp [← Complex.exp_add]
  let z : ℂ := -2 * (Real.pi * t : ℝ) * Complex.I * a
  change 1 - (Complex.exp z * _) * (Complex.exp _ * _) = _
  rw [show - ((-2 : ℂ) * ((Real.pi * t : ℝ) : ℂ)) * Complex.I * a = -z by dsimp [z]; ring]
  rw [show ∀ s : ℂ, (Complex.exp z * s) * (Complex.exp (-z) * s) = s ^ 2 from
    fun s => by calc
      _ = (Complex.exp z * Complex.exp (-z)) * s ^ 2 := by ring
      _ = s ^ 2 := by rw [he, one_mul]]

/-- Normalized Hermite functions for the matrix scaling with Gaussian
weight exp(-n x²/2). Polynomial.hermite uses probabilists' Hermite polynomials. -/
def gueHermiteFunction (n k : ℕ) (x : ℝ) : ℝ :=
  (((n : ℝ) / (2 * Real.pi)) ^ (1 / 4 : ℝ) / Real.sqrt (k.factorial : ℝ)) *
    (Polynomial.hermite k).eval₂ (Int.castRingHom ℝ) (Real.sqrt n * x) *
    Real.exp (-(n : ℝ) * x ^ 2 / 4)

def gueHermiteKernel (n : ℕ) (x y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, gueHermiteFunction n k x * gueHermiteFunction n k y

/-- The finite Hermite kernel keeps modes j<n and kills modes j≥n.
The two analytic hypotheses are integrability and Hermite orthonormality
for the displayed Gaussian scaling. -/
theorem gueHermiteKernel_on_mode (n j : ℕ) (x : ℝ)
    (hint : ∀ k < n, Integrable (fun y => gueHermiteFunction n k y * gueHermiteFunction n j y))
    (hortho : ∀ k < n, (∫ y, gueHermiteFunction n k y * gueHermiteFunction n j y) =
      if k = j then 1 else 0) :
    (∫ y, gueHermiteKernel n x y * gueHermiteFunction n j y) =
      if j < n then gueHermiteFunction n j x else 0 := by
  simp only [gueHermiteKernel, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum (Finset.range n) (fun k hk => (hint k (Finset.mem_range.mp hk)).const_mul _)]
  simp_rw [integral_const_mul]
  calc
    _ = ∑ k ∈ Finset.range n, (if k = j then gueHermiteFunction n k x else 0) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hortho k (Finset.mem_range.mp hk)]
      split_ifs <;> simp
    _ = _ := by simp

end RiemannResearch.RH.Pareto.SpectralObstruction
