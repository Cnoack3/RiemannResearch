/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PrimePassageTorusField
import RiemannResearch.Analysis.DyadicWassersteinPrimeCosine
import Mathlib.Probability.Independence.Basic

/-! # The increment law in the Haar passage experiment

The actual finite prime torus underlying the orbit comparison gives independent,
identically distributed increments in the row-major mesh. Their law is centered,
has second moment one, and has absolute value bounded by the square root of two.
These supply the distributional hypotheses on the increments in the
Komlós–Major–Tusnády strong approximation theorem.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate
namespace RiemannResearch.Analysis.PrimePhasePassage.Cells

open PoissonHaar PrimeTorusHaar PrimeOrbitCosine DyadicZeroWasserstein
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- A single unscaled increment on one unit circle. -/
def haarReward : C(CircleSpace,ℝ) :=
  ⟨fun z => Real.sqrt 2 * (fourier 1 z).re,
    continuous_const.mul (Complex.continuous_re.comp (fourier 1).continuous)⟩

theorem haarReward_abs_le (z : CircleSpace) : |haarReward z| ≤ Real.sqrt 2 := by
  change |Real.sqrt 2 * (fourier 1 z).re| ≤ _
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_of_le_one_right (Real.sqrt_nonneg _)
  exact (Complex.abs_re_le_norm _).trans_eq (by simp [fourier_apply,Circle.norm_coe])

theorem haarReward_mean :
    (∫ z, haarReward z ∂AddCircle.haarAddCircle (T:=1)) = 0 := by
  change (∫ z, Real.sqrt 2 * harmonicCosine 1 z ∂AddCircle.haarAddCircle (T:=1)) = 0
  rw [integral_const_mul, integral_harmonicCosine (by norm_num : (1:ℤ) ≠ 0), mul_zero]

/-- Pointwise second-harmonic identity before Haar averaging. -/
theorem haarReward_sq (z : CircleSpace) : haarReward z ^ 2 = 1 + harmonicCosine 2 z := by
  let a := fourier (1:ℤ) z
  have hu : ‖a‖ = 1 := by simp [a,fourier_apply,Circle.norm_coe]
  have hc : a * conj a = 1 := by rw [Complex.mul_conj',hu]; norm_num
  have hre := congrArg Complex.re hc
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re] at hre
  have h2 : fourier 2 z = a*a :=
    by simpa only [show (1:ℤ)+1=2 by norm_num,a] using
      (fourier_add (m:=1) (n:=1) (x:=z))
  change (Real.sqrt 2 * a.re)^2 = 1 + (fourier 2 z).re
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),h2,Complex.mul_re]
  nlinarith only [hre]

theorem haarReward_secondMoment :
    (∫ z, haarReward z ^ 2 ∂AddCircle.haarAddCircle (T:=1)) = 1 := by
  have hi : Integrable (harmonicCosine 2) (AddCircle.haarAddCircle (T:=1)) :=
    (integrable_const ‖harmonicCosine 2‖).mono' (harmonicCosine 2).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => (harmonicCosine 2).norm_coe_le_norm x))
  simp_rw [haarReward_sq]
  rw [integral_add (integrable_const _) hi, integral_harmonicCosine (by norm_num : (2:ℤ) ≠ 0)]
  simp

/-- Boundedness provides every exponential absolute moment used in the strong approximation. -/
theorem haarReward_exp_integrable (c : ℝ) :
    Integrable (fun z => Real.exp (c * |haarReward z|)) (AddCircle.haarAddCircle (T:=1)) := by
  apply (integrable_const (Real.exp (|c| * Real.sqrt 2))).mono'
    ((Real.continuous_exp.comp (continuous_const.mul haarReward.continuous.abs)).aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro z
  change |Real.exp (c * |haarReward z|)| ≤ Real.exp (|c| * Real.sqrt 2)
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (haarReward_abs_le z) (abs_nonneg _)))

def haarMeshReward (n m : ℕ) (order : RowOrder) (a : Fin n × Fin (3*m))
    (x : PhaseTorus n m) : ℝ := haarReward (x (cellPrimeEquiv n m order a))

/-- Exact identification with the finite field used in the original orbit theorem. -/
theorem torusField_eq_haarMeshRewards (K : Set (ℝ × ℝ)) [CompactSpace K]
    (n m : ℕ) (order : RowOrder) (x : PhaseTorus n m) :
    torusField K n m order x = endpointField K m (fun j r =>
      if hr : r < 3*m then haarMeshReward n m order (j,⟨r,hr⟩) x else 0) := rfl

theorem iIndepFun_haarMeshReward (n m : ℕ) (order : RowOrder) :
    iIndepFun (haarMeshReward n m order) (haar (firstPrimes (dimension n m))) := by
  have h : iIndepFun (fun (p : firstPrimes (dimension n m)) (x : PhaseTorus n m) =>
      haarReward (x p)) (haar (firstPrimes (dimension n m))) :=
    iIndepFun_pi (fun _ => haarReward.continuous.measurable.aemeasurable)
  exact iIndepFun.precomp (g := ⇑(cellPrimeEquiv n m order)) (cellPrimeEquiv n m order).injective h

theorem law_haarMeshReward (n m : ℕ) (order : RowOrder) (a : Fin n × Fin (3*m)) :
    (haar (firstPrimes (dimension n m))).map (haarMeshReward n m order a) =
      (AddCircle.haarAddCircle (T:=1)).map haarReward := by
  let p := cellPrimeEquiv n m order a
  have he := measurePreserving_eval (fun _ : firstPrimes (dimension n m) =>
    AddCircle.haarAddCircle (T:=1)) p
  change Measure.map (haarReward ∘ (fun x : PhaseTorus n m => x p)) (Measure.pi (fun _ : firstPrimes (dimension n m) => AddCircle.haarAddCircle (T:=1))) = _
  rw [← Measure.map_map haarReward.continuous.measurable he.measurable,he.map_eq]

end RiemannResearch.Analysis.PrimePhasePassage.Cells
