import RiemannResearch.Analysis.FZGaussianMean
import RiemannResearch.Analysis.FZSignedTwists
import Mathlib.Tactic

/-!
# Positive quadratic forms for the actual retained twists

A shifted block has a single extra Fourier character. Its real part
is bounded above by the unshifted block with all signs preserved.
-/

noncomputable section
open Set Filter MeasureTheory Metric Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

open scoped ComplexConjugate FourierTransform

def twistBlock (α S : ℝ) (X : ℕ) (v : ℝ) (M : ℕ) (d : ℤ) : ℝ :=
  ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, (twistTerm α S X v (d + j - i)).re

def phaseVector (v : ℝ) (M : ℕ) (x : ℝ) : ℂ :=
  ∑ j ∈ Finset.range M, fourier (j : ℤ) ((v - x : ℝ) : UnitAddCircle)

def phaseWave (v : ℝ) (n : ℤ) (x : ℝ) : ℂ :=
  fourier n ((v - x : ℝ) : UnitAddCircle)

theorem phaseWave_norm (v : ℝ) (n : ℤ) (x : ℝ) : ‖phaseWave v n x‖ = 1 := by
  rw [phaseWave, fourier_apply, Circle.norm_coe]

theorem twistTerm_density (α S : ℝ) (X : ℕ) (v : ℝ) (n : ℤ) :
    twistTerm α S X v n = ∫ x, phaseWave v n x * (criticalDensity α S X x : ℂ) := by
  rw [twistTerm, criticalTwist_eq, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  rw [phaseWave, fourier_coe_apply, fourier_coe_apply, mul_right_comm, ← Complex.exp_add]
  change _ * (criticalDensity α S X x : ℂ) = _
  congr 2
  push_cast
  ring

theorem wave_integrable {α S : ℝ} {X : ℕ} (hi : Integrable (criticalDensity α S X))
    (v : ℝ) (n : ℤ) : Integrable (fun x => phaseWave v n x * (criticalDensity α S X x : ℂ)) := by
  have h : Continuous (phaseWave v n) := by
    unfold phaseWave
    simp_rw [fourier_coe_apply]
    fun_prop
  refine hi.mono' (h.aestronglyMeasurable.mul hi.ofReal.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul, phaseWave_norm, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (density_nonneg _ _ _ _)]

theorem twistBlock_integral {α S : ℝ} {X : ℕ} (hi : Integrable (criticalDensity α S X))
    (v : ℝ) (M : ℕ) (d : ℤ) :
    twistBlock α S X v M d = (∫ x, phaseWave v d x *
      (↑(‖phaseVector v M x‖^2 * criticalDensity α S X x) : ℂ)).re ∧
    Integrable (fun x => phaseWave v d x *
      (↑(‖phaseVector v M x‖^2 * criticalDensity α S X x) : ℂ)) := by
  let f := fun (i j : ℕ) (x : ℝ) =>
    phaseWave v (d + j - i) x * (criticalDensity α S X x : ℂ)
  let D := Finset.range M
  have he : (fun x => phaseWave v d x *
      (↑(‖phaseVector v M x‖^2 * criticalDensity α S X x) : ℂ)) =
      fun x => ∑ i ∈ D, ∑ j ∈ D, f i j x := by
    funext x
    rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    unfold phaseVector
    rw [map_sum, Finset.sum_mul_sum]
    simp only [D, Finset.sum_mul, Finset.mul_sum, f, phaseWave, sub_eq_add_neg, fourier_add,
      fourier_neg]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have h1 (i j : ℕ) : Integrable (f i j) := wave_integrable hi v _
  have h2 (i : ℕ) : Integrable (fun x => ∑ j ∈ D, f i j x) :=
    integrable_finsetSum _ fun j _ => h1 i j
  rw [he]
  refine ⟨?_, integrable_finsetSum _ fun i _ => h2 i⟩
  rw [integral_finsetSum D (fun i _ => h2 i), Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum D (fun j _ => h1 i j), Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => congrArg Complex.re (twistTerm_density _ _ _ _ _)


theorem twistBlock_le {α S : ℝ} {X : ℕ} (hi : Integrable (criticalDensity α S X))
    (v : ℝ) (M : ℕ) (d : ℤ) :
    twistBlock α S X v M d ≤ twistBlock α S X v M 0 := by
  obtain ⟨hd,hi'⟩ := twistBlock_integral hi v M d
  obtain ⟨hz,hz'⟩ := twistBlock_integral hi v M 0
  rw [hd,hz]
  refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans_eq ?_)
  refine Eq.trans ?_ (integral_re hz')
  apply integral_congr_ae
  filter_upwards with x
  rw [norm_mul, phaseWave_norm, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (density_nonneg _ _ _ _))]
  have he : phaseWave v 0 x = 1 := by simp [phaseWave]
  rw [he, one_mul]
  exact (Complex.ofReal_re _).symm

/-- The diagonal block is the Fejér mean times M. -/
theorem twistBlock_zero {α S : ℝ} {X : ℕ} (hi : Integrable (criticalDensity α S X))
    (v : ℝ) (M : ℕ) :
    twistBlock α S X v M 0 =
      ∫ x, ‖phaseVector v M x‖^2 * criticalDensity α S X x := by
  obtain ⟨hh,hint⟩ := twistBlock_integral hi v M 0
  rw [hh, ← show _ = (∫ x, phaseWave v 0 x * (↑(‖phaseVector v M x‖^2 *
    criticalDensity α S X x) : ℂ)).re from integral_re hint]
  have he (x : ℝ) : phaseWave v 0 x = 1 := by simp [phaseWave]
  apply integral_congr_ae
  filter_upwards with x
  rw [he, one_mul]
  exact Complex.ofReal_re _

#print axioms twistBlock_le


end RiemannResearch.Analysis.FZInterval
