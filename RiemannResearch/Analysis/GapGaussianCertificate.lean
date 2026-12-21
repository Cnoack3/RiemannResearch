/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.GapBoundedLipschitz
import RiemannResearch.Analysis.CriticalThreePrimeLimits
import RiemannResearch.Analysis.ActualThreePrimeAdjacentGaps
import RiemannResearch.Analysis.OrdinateLagPhase
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! # A finite bound for Gaussian integrated discrepancy

Scalarize a Fourier test in the direction of the difference. Apply the
bounded Lipschitz estimate before integration, keeping the normalization
and rounding errors from the three-prime observation.
-/

noncomputable section
open MeasureTheory Zeta23
open scoped BigOperators
namespace RiemannResearch.Analysis.GapLaplace
open ActualInfinitePrimeTorus ActualZeroOrdinate ZeroOrdinate

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

def baseCost (μ ν : ProbabilityMeasure Plane) (K d : ℕ) (R : ℝ) : ℝ :=
  9 ^ d * certificate μ ν K + 2 * (boxTail μ R + boxTail ν R)

def slopeCost (d : ℕ) (R r : ℝ) : ℝ := 4 * Real.exp R * variationCost d r

theorem baseCost_nonneg (μ ν : ProbabilityMeasure Plane) (K d : ℕ) (R : ℝ) :
    0 ≤ baseCost μ ν K d R := by
  have h := certificate_nonneg μ ν K
  have hn (ρ : ProbabilityMeasure Plane) : 0 ≤ boxTail ρ R := measureReal_nonneg
  have hμ := hn μ
  have hν := hn ν
  unfold baseCost
  positivity

theorem slopeCost_nonneg (d : ℕ) (R : ℝ) {r : ℝ} (hr : 0 < r) :
    0 ≤ slopeCost d R r := by
  unfold slopeCost variationCost
  positivity

/-- The variance-optimal choice in the elementary absolute-deviation bound. -/
theorem slopeCost_optimal {d : ℕ} (hd : d ≠ 0) (R : ℝ) :
    slopeCost d R (1 / (2 * Real.sqrt d)) = 2 * Real.exp R / Real.sqrt d := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hp := Real.sqrt_pos.2 hd'
  unfold slopeCost variationCost
  field_simp
  ring_nf
  nlinarith only [Real.sq_sqrt hd'.le]

/-- Model and finite-height physical tails. The comparison part of this
bound requires only two K by K tables. -/
theorem baseCost_actual {Q : ProbabilityMeasure (ℤ → ℝ)}
    (hQ : SinePalmJointGap.TwoSidedSinePalm Q) {T R : ℝ}
    (ht : 1 ≤ T) (hn : 0 < Ncount 0 T - 2) (hR : 0 < R) (K d : ℕ) :
    baseCost (palm Q) (unfoldedBlockLaw T 2) K d R ≤
      9 ^ d * certificate (palm Q) (unfoldedBlockLaw T 2) K +
      2 * (1 - SinePalmJointGap.jointGapCDF R R +
        2 * GapBlockEquicontinuity.coefficient 2 T / R) := by
  rw [baseCost, palm_boxTail hQ hR.le]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (actual_boxTail ht hn hR)) (by norm_num))

private theorem plane_norm (x y : Plane) :
    ‖x - y‖ ≤ |x 0 - y 0| + |x 1 - y 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  change Real.sqrt (‖x 0 - y 0‖ ^ 2 + ‖x 1 - y 1‖ ^ 2) ≤ _
  simp only [Real.norm_eq_abs, sq_abs]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  nlinarith only [sq_abs (x 0 - y 0), sq_abs (x 1 - y 1),
    mul_nonneg (abs_nonneg (x 0 - y 0)) (abs_nonneg (x 1 - y 1))]

theorem fourier_error (μ ν : ProbabilityMeasure Plane) (K : ℕ) (R : ℝ)
    {d : ℕ} (hd : d ≠ 0) {r : ℝ} (hr : 0 < r) (t : Plane) :
    ‖charFun (ν : Measure Plane) t - charFun (μ : Measure Plane) t‖ ≤
      baseCost μ ν K d R + ‖t‖ * slopeCost d R r := by
  let e := fun x : Plane => OrdinateLagPhase.phase 1 (inner ℝ x t)
  have he (x : Plane) : ‖e x‖ = 1 := OrdinateLagPhase.norm_phase _ _
  have hme : Measurable e := by unfold e OrdinateLagPhase.phase; fun_prop
  have hi (ρ : ProbabilityMeasure Plane) : Integrable e (ρ : Measure Plane) :=
    (integrable_const (1 : ℝ)).mono' hme.aestronglyMeasurable (ae_of_all _ fun x => (he x).le)
  have hi' (ρ : ProbabilityMeasure Plane) :
      (∫ x, e x ∂(ρ : Measure Plane)) = charFun (ρ : Measure Plane) t := by
    simp only [charFun_apply, e, OrdinateLagPhase.phase, one_mul, mul_comm Complex.I]
  obtain ⟨g, hg, heq⟩ := exists_dual_vector'' ℝ
    (charFun (ν : Measure Plane) t - charFun (μ : Measure Plane) t)
  have hnorm (z : ℂ) : |g z| ≤ ‖z‖ := by
    rw [← Real.norm_eq_abs]
    exact (g.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) hg)
  have hl (x y : Plane) :
      |g (e x) - g (e y)| ≤ ‖t‖ * (|x 0 - y 0| + |x 1 - y 1|) := by
    rw [← map_sub]
    refine (hnorm _).trans ((OrdinateLagPhase.phase_norm_sub_le 1 _ _).trans ?_)
    rw [abs_one, one_mul, ← inner_sub_left, ← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans (by rw [mul_comm]; gcongr; exact plane_norm x y)
  have h := bounded_lipschitz μ ν K R hd hr (fun x => g (e x))
    (g.continuous.measurable.comp hme) (fun x => (hnorm _).trans_eq (he x)) (norm_nonneg t) hl
  rw [g.integral_comp_comm (hi ν), g.integral_comp_comm (hi μ), hi', hi', ← map_sub, heq] at h
  exact (le_abs_self _).trans h

private theorem gaussian_half :
    (∫ t : Plane, Real.exp (-(1 / 2 : ℝ) * ‖t‖ ^ 2)) = 2 * Real.pi := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num)]
  norm_num [finrank_euclideanSpace]
  ring

/-- Uniform perturbations may include rounding and missing starts.
This version uses an elementary Gaussian majorant for both terms. -/
theorem gaussian_of_affine (F : Plane → ℂ) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : ∀ t, ‖F t‖ ≤ A + ‖t‖ * B) :
    (∫ t : Plane, Real.exp (-‖t‖ ^ 2) * ‖F t‖ ^ 2) ≤ 2 * Real.pi * (A + B) ^ 2 := by
  let G := fun t : Plane => Real.exp (-(1 / 2 : ℝ) * ‖t‖ ^ 2)
  have hi : Integrable G := by
    by_contra hn
    have hz : (∫ t, G t) = 2 * Real.pi := gaussian_half
    rw [integral_undef hn] at hz
    exact (by positivity : 0 < 2 * Real.pi).ne hz
  rw [← gaussian_half, ← integral_mul_const]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => mul_nonneg (Real.exp_pos _).le
    (sq_nonneg _)) (hi.mul_const _)
  filter_upwards with t
  let u := ‖t‖ ^ 2 / 4
  have h1 : 1 ≤ Real.exp u := Real.one_le_exp_iff.mpr (by unfold u; positivity)
  have h2 : ‖t‖ ≤ Real.exp u := by
    apply le_trans _ (Real.add_one_le_exp u)
    unfold u
    nlinarith [sq_nonneg (‖t‖ - 2)]
  have h3 : ‖F t‖ ≤ Real.exp u * (A + B) := by
    rw [mul_add]
    exact (h t).trans (add_le_add (le_mul_of_one_le_left ha h1)
      (mul_le_mul_of_nonneg_right h2 hb))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h3 2)
    (Real.exp_pos _).le).trans_eq ?_
  rw [mul_pow, ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  change Real.exp _ * (A + B) ^ 2 = Real.exp (-(1 / 2 : ℝ) * ‖t‖ ^ 2) * (A + B) ^ 2
  congr 2
  unfold u
  push_cast
  ring

theorem gaussian_error (μ ν : ProbabilityMeasure Plane) (K : ℕ) (R : ℝ)
    {d : ℕ} (hd : d ≠ 0) {r : ℝ} (hr : 0 < r) :
    (∫ t : Plane, Real.exp (-‖t‖ ^ 2) *
      ‖charFun (ν : Measure Plane) t - charFun (μ : Measure Plane) t‖ ^ 2) ≤
      2 * Real.pi * (baseCost μ ν K d R + slopeCost d R r) ^ 2 :=
  gaussian_of_affine (fun t => charFun (ν : Measure Plane) t - charFun (μ : Measure Plane) t)
    (baseCost_nonneg _ _ _ _ _) (slopeCost_nonneg _ _ hr) (fourier_error μ ν K R hd hr)

/-- Additional observation error. The unnormalized transform is missing
exactly two starts, independent of the rounding calculation. -/
def observation (T : ℝ) : ℝ :=
  Real.log 2 * (T / (Ncount 0 T : ℝ)) + |validFraction T 2 - 1|

theorem rounded_gaussian_error {T : ℝ} (ht : 0 ≤ T) (hn : 2 < Ncount 0 T)
    {p q s : Nat.Primes} (hp : NextPrime p q) (hq : NextPrime q s)
    (μ : ProbabilityMeasure Plane) (K : ℕ) (R : ℝ)
    {d : ℕ} (hd : d ≠ 0) {r : ℝ} (hr : 0 < r) :
    (∫ t : Plane, Real.exp (-‖t‖ ^ 2) *
      ‖roundedThreePrimeSample T p q s (t 0) (t 1) - charFun (μ : Measure Plane) t‖ ^ 2) ≤
      2 * Real.pi * (observation T + baseCost μ (unfoldedBlockLaw T 2) K d R +
        slopeCost d R r) ^ 2 := by
  let ν := unfoldedBlockLaw T 2
  have ho : 0 ≤ observation T := add_nonneg (mul_nonneg (Real.log_nonneg (by norm_num))
    (div_nonneg ht (Nat.cast_nonneg _))) (abs_nonneg _)
  refine gaussian_of_affine (fun t => roundedThreePrimeSample T p q s (t 0) (t 1) -
    charFun (μ : Measure Plane) t) (add_nonneg ho (baseCost_nonneg _ _ _ _ _))
      (slopeCost_nonneg _ _ hr) ?_
  intro t
  have ht' : gapPairVector (t 0) (t 1) = t := by
    ext i
    fin_cases i <;> simp [gapPairVector]
  have he : ‖unfoldedAdjacentGapTransform T (t 0) (t 1) - charFun (ν : Measure Plane) t‖ ≤
      |validFraction T 2 - 1| := by
    rw [unfoldedAdjacentGapTransform_charFun hn, ht']
    change ‖charFun (ν : Measure Plane) t * (validFraction T 2 : ℂ) -
      charFun (ν : Measure Plane) t‖ ≤ _
    rw [show ∀ a : ℂ, a * (validFraction T 2 : ℂ) - a =
        a * ((validFraction T 2 - 1 : ℝ) : ℂ) from fun a => by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (norm_charFun_le_one _)
  rw [add_assoc (observation T)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (charFun (ν : Measure Plane) t) _).trans
    (add_le_add ?_ (fourier_error μ ν K R hd hr t))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (unfoldedAdjacentGapTransform T (t 0) (t 1)) _).trans
    (add_le_add (roundedThreePrimeSample_error_consecutive ht hp hq _ _) he)

end RiemannResearch.Analysis.GapLaplace
