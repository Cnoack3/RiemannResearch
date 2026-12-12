/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.FMZTorusTranslation
import RiemannResearch.Analysis.TorusOrbitHaar
import RiemannResearch.Analysis.FMZOrdinateBlock
import RiemannResearch.Analysis.FMZSignedRowNorm
import RiemannResearch.Analysis.FMZGeneralFrequencyAssembly
import RiemannResearch.Analysis.FMZPrimeQuantitativeEndpoint
import RiemannResearch.Analysis.CriticalSobolevOrdinateLaw
import RiemannResearch.Analysis.PrimeTorusFourierSeries
import RiemannResearch.Analysis.PrimeTorusHaarSpecialization
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import RiemannResearch.Analysis.PrimeTorusFourierInversion
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic

/-!
# Covariance of translated torus characters at actual zeta zeros

The empirical matrix is the average of the outer products, one per occurrence.
Its Haar term keeps *all* equal-frequency pairs. Hence the entire difference
is orthogonal to the Haar term for the Frobenius inner product. We retain the
exact second-order identity before estimating the signed residual.
-/

noncomputable section
open Zeta23
open scoped BigOperators
namespace RiemannResearch.Analysis.OrbitGram
open GeneralFrequencyFMZ ActualZeroOrdinate PrimeTorusHaar ZeroOrdinate FMZQuantitativeEndpoint

variable {d : ℕ} {I : Type*}

def gap (α : Fin d → ℝ) (k : I → Mode d) (i j : I) : ℝ :=
  angularHom α (k i - k j)

def feature (k : I → Mode d) (a : I → ℂ) (x : Torus (Fin d)) (i : I) :=
  a i * character (k i) x

/-- Transfer a scalar multiplier to a translated Gram matrix. -/
def liftMode (α : Fin d → ℝ) (k : I → Mode d) (a : I → ℂ) (x : Torus (Fin d))
    (f : ℝ → ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j => feature k a x i * star (feature k a x j) * f (gap α k i j)

def empirical (α : Fin d → ℝ) (k : I → Mode d) (a : I → ℂ) (x : Torus (Fin d))
    (T : ℝ) : Matrix I I ℂ :=
  liftMode α k a x (fun u => ordinateSum T u / (Ncount 0 T : ℂ))

def baseline (α : Fin d → ℝ) (k : I → Mode d) (a : I → ℂ) (x : Torus (Fin d)) :
    Matrix I I ℂ := liftMode α k a x (fun u => if u = 0 then 1 else 0)

def bias (α : Fin d → ℝ) (k : I → Mode d) (a : I → ℂ) (x : Torus (Fin d)) :
    Matrix I I ℂ := liftMode α k a x mainMode

def residual (α : Fin d → ℝ) (k : I → Mode d) (a : I → ℂ) (x : Torus (Fin d))
    (T : ℝ) : Matrix I I ℂ :=
  ((Ncount 0 T : ℂ) / T) • (empirical α k a x T - baseline α k a x) - bias α k a x

variable (α : Fin d → ℝ) (k : I → Mode d) (a : I → ℂ) (x : Torus (Fin d))

theorem empirical_eq_copies (T : ℝ) (i j : I) :
    empirical α k a x T i j =
      (∑ c : Copies T, feature k a (torusLine α c.1.1.im + x) i *
        star (feature k a (torusLine α c.1.1.im + x) j)) / (Ncount 0 T : ℂ) := by
  simp only [empirical, liftMode, Matrix.of_apply, ordinateSum, sum_eq_copies,
    ← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  rw [gap, map_sub, phase_sub]
  have he (l : Mode d) : angularHom α l = angularFrequency α l := rfl
  simp only [feature, character_translate, character_torusLine, he, star_mul]
  ring

theorem baseline_entry (i j : I) :
    baseline α k a x i j = if angularHom α (k i) = angularHom α (k j)
      then feature k a x i * star (feature k a x j) else 0 := by
  simp [baseline, liftMode, gap, map_sub, sub_eq_zero, mul_ite]

/-- Averaging over the actual orbit subgroup, including lower-dimensional orbits. -/
theorem baseline_eq_haar (i j : I) :
    baseline α k a x i j = orbitProjection α x
      ((a i * star (a j)) • character (k i - k j)) := by
  rw [map_smul, orbitProjection_character, smul_eq_mul]
  rw [baseline_entry]
  have hv : angularFrequency α (k i - k j) = angularHom α (k i) - angularHom α (k j) :=
    map_sub (angularHom α) _ _
  simp only [hv, sub_eq_zero]
  split_ifs
  · simp only [feature, star_mul, character_eq_mFourier, sub_eq_add_neg,
      UnitAddTorus.mFourier_add, UnitAddTorus.mFourier_neg, starRingEnd_apply]
    ring
  · simp

theorem scaled_difference {T : ℝ} (hn : 0 < Ncount 0 T) :
    ((Ncount 0 T : ℂ) / T) • (empirical α k a x T - baseline α k a x) =
      liftMode α k a x (ordinateMode T) := by
  have hN : (Ncount 0 T : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  ext i j : 1
  simp only [empirical, baseline, liftMode, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.of_apply, smul_eq_mul, ordinateMode_eq]
  split_ifs <;> field_simp
  all_goals ring

theorem residual_eq {T : ℝ} (hn : 0 < Ncount 0 T) :
    residual α k a x T = liftMode α k a x (signedMode T) := by
  rw [residual, scaled_difference α k a x hn]
  ext i j : 1
  simp [liftMode, bias, signedMode, mul_sub]

variable [Fintype I]

/-- Entrywise square of the Hilbert–Schmidt norm. -/
def hsSq (G : Matrix I I ℂ) : ℝ := ∑ i, ∑ j, ‖G i j‖^2

/-- Scalar representation of a quadratic Gram statistic. -/
def pairSum (f : ℝ → ℝ) : ℝ :=
  ∑ i, ∑ j, ‖a i‖^2 * ‖a j‖^2 * f (gap α k i j)

theorem hsSq_liftMode (f : ℝ → ℂ) :
    hsSq (liftMode α k a x f) = pairSum α k a (fun u => ‖f u‖^2) := by
  simp only [hsSq, liftMode, Matrix.of_apply, feature, norm_mul, norm_star,
    norm_character_apply, mul_one, pairSum, mul_pow]

theorem hsSq_residual {T : ℝ} (hn : 0 < Ncount 0 T) :
    hsSq (residual α k a x T) = pairSum α k a (fun u => ‖signedMode T u‖^2) := by
  rw [residual_eq α k a x hn, hsSq_liftMode]

omit [Fintype I] in
theorem gap_swap (i j : I) : gap α k j i = -gap α k i j := by
  simp only [gap, map_sub, neg_sub]

omit [Fintype I] in
theorem empirical_star (T : ℝ) (i j : I) :
    empirical α k a x T j i = star (empirical α k a x T i j) := by
  simp only [empirical, liftMode, Matrix.of_apply, gap_swap α k i j, ordinateSum_neg,
    star_mul, star_star, star_div₀, star_natCast]
  ring

omit [Fintype I] in
theorem baseline_star (i j : I) :
    baseline α k a x j i = star (baseline α k a x i j) := by
  rw [baseline_entry, baseline_entry]
  by_cases h : angularHom α (k i) = angularHom α (k j)
  · rw [if_pos h, if_pos h.symm, star_mul, star_star]
  · rw [if_neg h, if_neg (Ne.symm h), star_zero]

/-- For Hermitian matrices this statistic is the trace of the square. -/
theorem trace_sq_eq_hsSq [DecidableEq I] (G : Matrix I I ℂ)
    (hg : ∀ i j, G j i = star (G i j)) :
    (G^2).trace = (hsSq G : ℂ) := by
  simp only [sq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hsSq,
    Complex.ofReal_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hg i j, ← starRingEnd_apply, Complex.mul_conj, ← Complex.sq_norm, sq,
    Complex.ofReal_mul]

/-- The support of the Haar blocks is disjoint from the centered part.
This is exact for every cutoff with a nonempty sample. -/
theorem hsSq_excess {T : ℝ} (hn : 0 < Ncount 0 T) :
    hsSq (empirical α k a x T) - hsSq (baseline α k a x) =
      hsSq (empirical α k a x T - baseline α k a x) := by
  unfold hsSq
  simp only [← Finset.sum_sub_distrib, Matrix.sub_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : gap α k i j = 0
  · have he : empirical α k a x T i j = baseline α k a x i j := by
      have hz : ordinateSum T 0 = (Ncount 0 T : ℂ) := by
        simp only [ordinateSum, sum_eq_copies, phase, zero_mul, Complex.ofReal_zero,
          Complex.exp_zero, Finset.sum_const, Finset.card_univ, card_copies,
          nsmul_eq_mul, mul_one]
      have hN : (Ncount 0 T : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      simp only [empirical, baseline, liftMode, Matrix.of_apply, h, hz, div_self hN, if_true]
    simp [he]
  · have hz : baseline α k a x i j = 0 := by
      simp only [baseline, liftMode, Matrix.of_apply, if_neg h, mul_zero]
    simp [hz]

/-- The normalized trace gain has no term linear in T/N, even with repeated
labels or a nontrivial kernel of the real torus direction. -/
theorem scaled_hsSq_excess {T : ℝ} (hn : 0 < Ncount 0 T) (ht : 0 < T) :
    ((Ncount 0 T : ℝ) / T)^2 *
        (hsSq (empirical α k a x T) - hsSq (baseline α k a x)) =
      pairSum α k a (fun u => ‖ordinateMode T u‖^2) := by
  rw [hsSq_excess α k a x hn, ← hsSq_liftMode α k a x, ← scaled_difference α k a x hn]
  simp only [hsSq, Finset.mul_sum, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_div,
    Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, mul_pow]

open Matrix Unitary in
theorem eigen_sq_eq_trace [DecidableEq I] (G : Matrix I I ℂ) (h : G.IsHermitian) :
    (∑ i, h.eigenvalues i ^ 2) = (G^2).trace.re := by
  conv_rhs => rw [h.spectral_theorem, ← map_pow, conjStarAlgAut_apply,
    trace_mul_cycle, ← coe_star]
  simp [sq, diagonal_mul_diagonal, Complex.re_sum]

omit [Fintype I] in
theorem bias_star (i j : I) : bias α k a x j i = star (bias α k a x i j) := by
  have he (u : ℝ) : mainMode (-u) = star (mainMode u) := by
    by_cases h : u = 0 <;> simp [mainMode, orient, h]
  simp only [bias, liftMode, Matrix.of_apply, gap_swap α k i j, he, star_mul, star_star]
  ring

/-- Signed second-order error in the trace of the square. -/
def traceError [DecidableEq I] (T : ℝ) : ℝ :=
  ((Ncount 0 T : ℝ) / T)^2 * (((empirical α k a x T)^2).trace.re -
    ((baseline α k a x)^2).trace.re) - ((bias α k a x)^2).trace.re

def powerError (T u : ℝ) : ℝ := ‖ordinateMode T u‖^2 - ‖mainMode u‖^2

theorem traceError_eq [DecidableEq I] {T : ℝ} (hn : 0 < Ncount 0 T) (ht : 0 < T) :
    traceError α k a x T = pairSum α k a (powerError T) := by
  rw [traceError, trace_sq_eq_hsSq _ (empirical_star α k a x T),
    trace_sq_eq_hsSq _ (baseline_star α k a x), trace_sq_eq_hsSq _ (bias_star α k a x)]
  simp only [Complex.ofReal_re, scaled_hsSq_excess α k a x hn ht, bias, hsSq_liftMode,
    powerError, pairSum, mul_sub, Finset.sum_sub_distrib]

omit [Fintype I] in
theorem empirical_hermitian (T : ℝ) : (empirical α k a x T).IsHermitian := by
  ext i j : 1
  exact (empirical_star α k a x T j i).symm

omit [Fintype I] in
theorem baseline_hermitian : (baseline α k a x).IsHermitian := by
  ext i j : 1
  exact (baseline_star α k a x j i).symm

/-- Explicit eigenvalue form. The arithmetic coefficient is a nonnegative
weighted sum over ordered pairs, independent of the translation. -/
theorem traceError_eigenvalues [DecidableEq I] (T : ℝ) :
    traceError α k a x T =
      ((Ncount 0 T : ℝ) / T)^2 *
        ((∑ i, (empirical_hermitian α k a x T).eigenvalues i ^ 2) -
         (∑ i, (baseline_hermitian α k a x).eigenvalues i ^ 2)) -
        pairSum α k a (fun u => ‖mainMode u‖^2) := by
  rw [traceError, eigen_sq_eq_trace, eigen_sq_eq_trace,
    trace_sq_eq_hsSq _ (bias_star α k a x), Complex.ofReal_re, bias, hsSq_liftMode]

end RiemannResearch.Analysis.OrbitGram
