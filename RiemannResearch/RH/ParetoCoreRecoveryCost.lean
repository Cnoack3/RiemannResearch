import RiemannResearch.RH.ParetoCorePrimeRecovery
import RiemannResearch.RH.MobiusCoefficientDefect
import RiemannResearch.RH.ResidueModeGramInverse
import RiemannResearch.Analysis.FiniteHilbertGramProjection
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact coefficient energy and stability of finite Pareto core recovery

Source: the user's finite Pareto reconstruction, finite Parseval, and the
Cauchy--Schwarz inequality. This module measures the inverse-occupation
cost of recovering the native prime reward. The input errors below are
pointwise errors in the explicit core coordinates; a local trace-norm bound
is not substituted for that stronger input.
-/

noncomputable section
open scoped BigOperators ComplexConjugate

namespace RiemannResearch.RH.Pareto.CorePrimeRecovery
open MellinFrequency CoefficientStabilization IntegerDPP
open SparseMellin.ArithmeticCore
open RiemannResearch.Analysis.FiniteHilbertGram

/-- The real inverse-matrix coefficient is the physical Fourier coefficient. -/
theorem rawCoefficient_eq_inner (i : ℕ) (j : Fin (i + 1)) :
    rawCoefficient i j = inner ℝ (residueAtom i) (residueMode j.val) := by
  rw [residueMode_expansion_finite (i + 1) j]
  simp only [rawCoefficient, Matrix.mul_apply, Matrix.transpose_apply, inner_sum,
    inner_smul_right, fullGram, gramMatrix]
  exact Finset.sum_congr rfl (fun _ _ => by simp [mul_comm])

/-- No remainder occurs: the raw conductor belongs to this finite mode span. -/
theorem rawCoefficient_sum_sq (i : ℕ) :
    (∑ j : Fin (i + 1), (rawCoefficient i j) ^ 2) = ‖residueAtom i‖ ^ 2 := by
  let v := fun j : Fin (i + 1) => residueMode j.val
  have ho : Orthonormal ℝ v := residueMode_orthonormal.comp _ Fin.val_injective
  have hm : residueAtom i ∈ synthesisSpan v := by
    rw [show synthesisSpan v = finiteSpace (i + 1) from residueMode_finiteSpace (i + 1)]
    exact Submodule.subset_span ⟨Fin.last i, rfl⟩
  have hfix : (synthesisSpan v).starProjection (residueAtom i) = residueAtom i := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hm
    intro w hw
    simp
  have he := projection_norm_sq_eq_orthonormal_sum ho (residueAtom i)
  rw [hfix] at he
  calc
    _ = ∑ j : Fin (i + 1), (inner ℝ (v j) (residueAtom i)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [rawCoefficient_eq_inner, real_inner_comm]
    _ = _ := he.symm

def recoveryCost (θ : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j : Fin (i + 1), (weightedCoefficient θ i j) ^ 2

/-- Any occupation schedule equal to one on the required prefix has exactly
the original coefficient energy. No assumption on its tail is needed. -/
theorem recoveryCost_eq_of_unit_prefix (θ : ℕ → ℝ) (i : ℕ)
    (hunit : ∀ j : Fin (i + 1), θ j.val = 1) :
    recoveryCost θ i = ‖residueAtom i‖ ^ 2 := by
  unfold recoveryCost
  simp_rw [weightedCoefficient, hunit, Real.sqrt_one, div_one]
  exact rawCoefficient_sum_sq i

theorem prime_recoveryCost_le_of_unit_prefix (θ : ℕ → ℝ) {p : ℕ}
    (hp : p.Prime) (hunit : ∀ j : Fin (p - 2 + 1), θ j.val = 1) :
    recoveryCost θ (p - 2) ≤ Real.log p / p := by
  rw [recoveryCost_eq_of_unit_prefix θ (p - 2) hunit]
  have he : p - 2 + 2 = p := Nat.sub_add_cancel hp.two_le
  simpa only [he] using residueAtom_norm_sq_le_log (p - 2)

theorem recoveryCost_nonneg (θ : ℕ → ℝ) (i : ℕ) : 0 ≤ recoveryCost θ i :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Exact inverse-occupation energy, before any lower-weight estimate. -/
theorem recoveryCost_eq (θ : ℕ → ℝ) (hθ : ∀ j, 0 < θ j) (i : ℕ) :
    recoveryCost θ i =
      ∑ j : Fin (i + 1), (rawCoefficient i j) ^ 2 / θ j.val := by
  unfold recoveryCost weightedCoefficient
  apply Finset.sum_congr rfl
  intro j _
  rw [div_pow, Real.sq_sqrt (hθ j.val).le]

theorem recoveryCost_le (θ : ℕ → ℝ) (hθ : ∀ j, 0 < θ j) (i : ℕ)
    {η : ℝ} (hη : 0 < η) (hlower : ∀ j : Fin (i + 1), η ≤ θ j.val) :
    recoveryCost θ i ≤ ‖residueAtom i‖ ^ 2 / η := by
  rw [recoveryCost_eq θ hθ, ← rawCoefficient_sum_sq, Finset.sum_div]
  exact Finset.sum_le_sum fun j _ =>
    div_le_div_of_nonneg_left (sq_nonneg _) hη (hlower j)

theorem recoveryCost_le_log (θ : ℕ → ℝ) (hθ : ∀ j, 0 < θ j) (i : ℕ)
    {η : ℝ} (hη : 0 < η) (hlower : ∀ j : Fin (i + 1), η ≤ θ j.val) :
    recoveryCost θ i ≤
      (Real.log ((i + 2 : ℕ) : ℝ) / ((i + 2 : ℕ) : ℝ)) / η :=
  (recoveryCost_le θ hθ i hη hlower).trans
    (div_le_div_of_nonneg_right (residueAtom_norm_sq_le_log i) hη.le)

/-- Recovery applied to an arbitrary vector of approximate core values. -/
def coordinateSum (θ : ℕ → ℝ) (i : ℕ) (q : Fin (i + 1) → ℂ) : ℂ :=
  ∑ j : Fin (i + 1), (weightedCoefficient θ i j : ℂ) * q j

theorem coordinateSum_exact (θ : ℕ → ℝ) (i : ℕ) (t : ℝ) :
    coordinateSum θ i (fun j => weightedModeSymbol θ (i + 1) j t) =
      recoveredSymbol θ i t := rfl

theorem coordinateSum_difference (θ : ℕ → ℝ) (i : ℕ)
    (q q' : Fin (i + 1) → ℂ) :
    coordinateSum θ i q - coordinateSum θ i q' =
      ∑ j : Fin (i + 1), (weightedCoefficient θ i j : ℂ) * (q j - q' j) := by
  simp only [coordinateSum, mul_sub, Finset.sum_sub_distrib]

theorem coordinateSum_error_sq_le (θ : ℕ → ℝ) (i : ℕ)
    (q q' : Fin (i + 1) → ℂ) :
    ‖coordinateSum θ i q - coordinateSum θ i q'‖ ^ 2 ≤
      recoveryCost θ i * ∑ j : Fin (i + 1), ‖q j - q' j‖ ^ 2 := by
  rw [coordinateSum_difference]
  have hn : ‖∑ j : Fin (i + 1), (weightedCoefficient θ i j : ℂ) * (q j - q' j)‖ ≤
      ∑ j : Fin (i + 1), |weightedCoefficient θ i j| * ‖q j - q' j‖ := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
      (norm_sum_le (Finset.univ : Finset (Fin (i + 1)))
        (fun j => (weightedCoefficient θ i j : ℂ) * (q j - q' j)))
  have hnonneg : 0 ≤ ∑ j : Fin (i + 1),
      |weightedCoefficient θ i j| * ‖q j - q' j‖ :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (i + 1)))
    (fun j => |weightedCoefficient θ i j|) (fun j => ‖q j - q' j‖)
  have hs' : (∑ j : Fin (i + 1), |weightedCoefficient θ i j| * ‖q j - q' j‖) ^ 2 ≤
      recoveryCost θ i * ∑ j : Fin (i + 1), ‖q j - q' j‖ ^ 2 := by
    simpa only [sq_abs, recoveryCost] using hs
  have hsq : ‖∑ j : Fin (i + 1), (weightedCoefficient θ i j : ℂ) * (q j - q' j)‖ ^ 2 ≤
      (∑ j : Fin (i + 1), |weightedCoefficient θ i j| * ‖q j - q' j‖) ^ 2 := by
    nlinarith [norm_nonneg (∑ j : Fin (i + 1),
      (weightedCoefficient θ i j : ℂ) * (q j - q' j))]
  exact hsq.trans hs'

/-- The native real reward evaluated on a finite vector of core approximations. -/
def rewardOfCoordinates (θ : ℕ → ℝ) (p : ℕ)
    (q : Fin (p - 2 + 1) → ℂ) : ℝ :=
  Real.sqrt 2 * ((Real.sqrt (p : ℝ) : ℂ) *
    star (1 / (p : ℂ) - coordinateSum θ (p - 2) q)).re

theorem rewardOfCoordinates_exact (θ : ℕ → ℝ) (p : ℕ) (t : ℝ) :
    rewardOfCoordinates θ p (fun j => weightedModeSymbol θ (p - 2 + 1) j t) =
      recoveredReward θ p t := rfl

/-- The complete signed recovery error, before taking an absolute value. -/
theorem rewardOfCoordinates_difference (θ : ℕ → ℝ) (p : ℕ)
    (q q' : Fin (p - 2 + 1) → ℂ) :
    rewardOfCoordinates θ p q - rewardOfCoordinates θ p q' =
      -(Real.sqrt 2 * Real.sqrt (p : ℝ)) *
        (coordinateSum θ (p - 2) q - coordinateSum θ (p - 2) q').re := by
  simp only [rewardOfCoordinates, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.star_def,
    Complex.conj_re, Complex.sub_re]
  ring

theorem rewardOfCoordinates_error_sq_le (θ : ℕ → ℝ) (p : ℕ)
    (q q' : Fin (p - 2 + 1) → ℂ) :
    |rewardOfCoordinates θ p q - rewardOfCoordinates θ p q'| ^ 2 ≤
      (2 * (p : ℝ)) * recoveryCost θ (p - 2) *
        ∑ j : Fin (p - 2 + 1), ‖q j - q' j‖ ^ 2 := by
  let d := coordinateSum θ (p - 2) q - coordinateSum θ (p - 2) q'
  have hre : |d.re| ≤ ‖d‖ := Complex.abs_re_le_norm d
  have hre2 : d.re ^ 2 ≤ ‖d‖ ^ 2 := by
    nlinarith [norm_nonneg d, abs_nonneg d.re, sq_abs d.re]
  have hp0 : 0 ≤ 2 * (p : ℝ) := by positivity
  calc
    _ = (2 * (p : ℝ)) * d.re ^ 2 := by
      dsimp only [d]
      rw [rewardOfCoordinates_difference]
      simp only [sq_abs, mul_pow, neg_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt (Nat.cast_nonneg p)]
    _ ≤ (2 * (p : ℝ)) * ‖d‖ ^ 2 := mul_le_mul_of_nonneg_left hre2 hp0
    _ ≤ (2 * (p : ℝ)) * (recoveryCost θ (p - 2) *
        ∑ j : Fin (p - 2 + 1), ‖q j - q' j‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (coordinateSum_error_sq_le θ (p - 2) q q') hp0
    _ = _ := by ring

/-- The logarithmic prime-reward amplification depends only on unit weights
on the required finite prefix, so any regularized tail may be attached. -/
theorem prime_reward_error_sq_le_of_unit_prefix (θ : ℕ → ℝ) {p : ℕ}
    (hp : p.Prime) (hunit : ∀ j : Fin (p - 2 + 1), θ j.val = 1)
    (q q' : Fin (p - 2 + 1) → ℂ) :
    |rewardOfCoordinates θ p q - rewardOfCoordinates θ p q'| ^ 2 ≤
      2 * Real.log p * ∑ j : Fin (p - 2 + 1), ‖q j - q' j‖ ^ 2 := by
  have hc := prime_recoveryCost_le_of_unit_prefix θ hp hunit
  have hp0 : 0 ≤ 2 * (p : ℝ) := by positivity
  have hsum : 0 ≤ ∑ j : Fin (p - 2 + 1), ‖q j - q' j‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  calc
    _ ≤ (2 * (p : ℝ)) * recoveryCost θ (p - 2) *
        ∑ j : Fin (p - 2 + 1), ‖q j - q' j‖ ^ 2 :=
      rewardOfCoordinates_error_sq_le θ p q q'
    _ ≤ (2 * (p : ℝ)) * (Real.log p / p) *
        ∑ j : Fin (p - 2 + 1), ‖q j - q' j‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hp0) hsum
    _ = _ := by field_simp [hpne]

end RiemannResearch.RH.Pareto.CorePrimeRecovery
