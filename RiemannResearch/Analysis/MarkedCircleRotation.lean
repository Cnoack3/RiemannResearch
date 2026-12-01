/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# A reflected quadratic mark on an irrational rotation

We use the unit circle in turns, so a coordinate x represents the angle 2πx.
Normalized Haar gives the mark 1+cos(angle) a nonzero first harmonic. An
irrational rotation realizes these Haar averages for every continuous test.
The geometric-sum and Fourier calculations apply to the model circle.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.MarkedCircleRotation
open ZeroOrdinate

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Turns are measured modulo one. -/
abbrev Turn := AddCircle (1 : ℝ)

theorem irrational_rotation_ergodic {a : ℝ} (ha : Irrational a) :
    Ergodic (((a : Turn) + ·) : Turn → Turn) := by
  apply AddCircle.ergodic_add_left.mpr
  apply AddCircle.denseRange_zsmul_iff.mp
  exact AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using ha)

private theorem irrational_mode_cancel {a : ℝ} (ha : Irrational a) {k : ℤ} (hk : k ≠ 0) :
    Tendsto (fun n => mean n (fun j : ℕ => fourier k ((a*(j : ℝ) : ℝ) : Turn)))
      atTop (𝓝 0) := by
  let v : ℝ := 2 * Real.pi * (k : ℝ) * a
  let q := phase v 1
  have hq : q ≠ 1 := by
    intro h
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
    have hi := congrArg Complex.im hm
    have hr : v = (m : ℝ) * (2 * Real.pi) := by
      simpa [Complex.mul_im, Complex.mul_re] using hi
    have he : (k : ℝ) * a = (m : ℝ) := by
      apply mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity)
      simpa only [v, mul_assoc, mul_comm (m : ℝ) (2 * Real.pi)] using hr
    exact (ha.intCast_mul hk).ne_int m he
  have hpow (j : ℕ) : fourier k ((a*(j : ℝ) : ℝ) : Turn) = q ^ j := by
    rw [fourier_sample]
    change phase v (j : ℝ) = (phase v 1)^j
    unfold phase
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  apply mean_tendsto_zero_of_sum_bound _ (fun _ => 1) (2 / ‖q-1‖)
  · have ht : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop := by
      simpa using tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop ht
  · intro n
    simp_rw [hpow]
    rw [geom_sum_eq hq, norm_div, mul_one]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    have hnorm : ‖q‖ = 1 := phase_norm _ _
    calc
      _ ≤ ‖q ^ (n + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [norm_pow, hnorm]

/-- Every continuous test along the irrational orbit from zero has its Haar mean. -/
theorem irrational_rotation_samples_haar {a : ℝ} (ha : Irrational a) (f : C(Turn, ℂ)) :
    Tendsto (fun n => mean n (fun j : ℕ => f ((a*(j : ℝ) : ℝ) : Turn))) atTop
      (𝓝 (probabilityIntegral (AddCircle.haarAddCircle (T := 1)) f)) := by
  apply converge_of_dense_tests (fourier (T := 1)) span_fourier_closure_eq_top
    _ _ (probabilityIntegral_bound _) _ f
  intro k
  rw [haarIntegral_fourier]
  by_cases hk : k = 0
  · subst k
    simp
  · rw [if_neg hk]
    exact irrational_mode_cancel ha hk

def rotationMark (x : Turn) : ℝ := 1 + (fourier 1 x).re

theorem rotationMark_angle (x : ℝ) : rotationMark (x : Turn) = 1 + Real.cos (2*Real.pi*x) := by
  have he := fourier_sample (1 : ℤ) 1 x
  simpa [rotationMark, phase, Complex.exp_re] using congrArg (fun z : ℂ => 1 + z.re) he

theorem rotationMark_even (x : ℝ) : rotationMark ((-x : ℝ) : Turn) = rotationMark (x : Turn) := by
  simp only [rotationMark_angle, mul_neg, Real.cos_neg]

theorem rotationMark_nonneg (x : Turn) : 0 ≤ rotationMark x := by
  have h := Complex.abs_re_le_norm (fourier 1 x)
  have hn : ‖fourier 1 x‖ = 1 := Circle.norm_coe _
  rw [hn] at h
  unfold rotationMark
  linarith [(abs_le.mp h).1]

theorem reflected_squared_marks (x : Turn) :
    (Real.sqrt (rotationMark x))^2 = rotationMark x ∧
      (-Real.sqrt (rotationMark x))^2 = rotationMark x := by
  simp [Real.sq_sqrt (rotationMark_nonneg x)]

/-- Its three Fourier coefficients are 1/2, 1 and 1/2 at indices 0, 1 and 2. -/
def markedFirstHarmonic : C(Turn, ℂ) :=
  fourier 1 + (1/2 : ℂ) • (fourier 2 + fourier 0)

theorem markedFirstHarmonic_apply (x : Turn) :
    markedFirstHarmonic x = (rotationMark x : ℂ) * fourier 1 x := by
  let z := fourier 1 x
  have h2 : fourier 2 x = z*z := fourier_add (m := 1) (n := 1)
  have hpair : z * conj z = 1 := by
    have h := (fourier_add (m := 1) (n := -1) (x := x)).symm
    rw [fourier_neg, show (1 : ℤ) + -1 = 0 by decide, fourier_zero] at h
    exact h
  have hre : (z.re : ℂ) = (z + conj z) / 2 := by
    rw [Complex.add_conj]
    push_cast
    ring
  simp only [markedFirstHarmonic, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    smul_eq_mul, fourier_zero, rotationMark, Complex.ofReal_add, Complex.ofReal_one, h2]
  change z + (1 / 2 : ℂ) * (z*z + 1) = (1 + (z.re : ℂ))*z
  rw [hre]
  linear_combination -(1/2 : ℂ) * hpair

theorem haar_first_and_marked_harmonics :
    probabilityIntegral (AddCircle.haarAddCircle (T := 1)) (fourier 1) = 0 ∧
      probabilityIntegral (AddCircle.haarAddCircle (T := 1)) markedFirstHarmonic = 1 / 2 := by
  constructor
  · simp [haarIntegral_fourier]
  · simp [markedFirstHarmonic, haarIntegral_fourier, smul_eq_mul]

/-- The time averages of the unweighted and marked first harmonics on the
same irrational orbit tend to zero and one half, respectively. -/
theorem irrational_rotation_first_and_marked {a : ℝ} (ha : Irrational a) :
    Tendsto (fun n => mean n (fun j : ℕ => fourier 1 ((a*(j : ℝ) : ℝ) : Turn))) atTop (𝓝 0) ∧
    Tendsto (fun n => mean n (fun j : ℕ => (rotationMark ((a*(j : ℝ) : ℝ) : Turn) : ℂ) *
        fourier 1 ((a*(j : ℝ) : ℝ) : Turn))) atTop (𝓝 (1/2)) := by
  have h := haar_first_and_marked_harmonics
  exact ⟨by simpa only [h.1] using irrational_rotation_samples_haar ha (fourier 1),
    by simpa only [h.2, markedFirstHarmonic_apply] using
      irrational_rotation_samples_haar ha markedFirstHarmonic⟩

end RiemannResearch.Analysis.MarkedCircleRotation
