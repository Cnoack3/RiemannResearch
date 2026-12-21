import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.FejerGridInterpolation
import RiemannResearch.Analysis.FejerFrequencyGrid
import RiemannResearch.Analysis.MontgomeryCauchyGram
import RiemannResearch.Analysis.MontgomeryFejerArithmeticGrid
import RiemannResearch.Analysis.MontgomeryFejerGapMass
import RiemannResearch.Analysis.MontgomeryFormFactor
import RiemannResearch.Analysis.MontgomeryLocalMass
import RiemannResearch.Analysis.OrdinateCollisionCertificate
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Curvature in the physical bandwidth

Source: user-provided second derivative argument. All sums are finite and the
second moment is computed on the entire mesh, including repeated ordinates.
-/

noncomputable section
namespace RiemannResearch.Analysis.MontgomeryFormFactor
open ActualZeroOrdinate FejerFrequencyGrid MontgomeryPoisson MontgomeryLocalMass
open OrdinateCollisionCertificate

private theorem cosine_curvature {ι : Type} [Fintype ι] (c r : ι → ℝ) (v : ℝ) :
    |deriv (deriv (fun t : ℝ => ∑ i, c i * Real.cos (r i * t))) v| ≤
      ∑ i, |c i| * (r i) ^ 2 := by
  have h₁ (t : ℝ) : HasDerivAt (fun u : ℝ => ∑ i, c i * Real.cos (r i * u))
      (∑ i, c i * (-Real.sin (r i * t) * r i)) t := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul (r i)).cos.const_mul (c i))
  have h₂ : HasDerivAt (fun t : ℝ => ∑ i, c i * (-Real.sin (r i * t) * r i))
      (∑ i, c i * (-(Real.cos (r i * v) * r i) * r i)) v := by
    apply HasDerivAt.fun_sum
    intro i _
    have h := ((((hasDerivAt_id' v).const_mul (r i)).sin.neg).mul_const (r i)).const_mul (c i)
    simp only [mul_one, Pi.neg_apply] at h
    exact h
  rw [funext (fun t => (h₁ t).deriv), h₂.deriv]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_mul, abs_neg, abs_mul, mul_assoc |Real.cos _|, ← sq, sq_abs]
  linarith only [mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (r i * v))
    (mul_nonneg (abs_nonneg (c i)) (sq_nonneg (r i)))]

private theorem single_gap_moment {M : ℕ} (hM : 0 < M) (d : ℝ) :
    (∑ j : Fin M, ∑ k : Fin M,
      |cauchyWeight d / (M : ℝ) ^ 2| * ((((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)) * d / (M : ℝ)) ^ 2) =
      (2 / 3 * (1 - 1 / (M : ℝ) ^ 2)) * (1 - cauchyWeight d) := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have he : cauchyWeight d * d ^ 2 = 4 * (1 - cauchyWeight d) := by
    unfold cauchyWeight
    field_simp
    ring
  simp only [abs_of_nonneg (div_nonneg (cauchyWeight_nonneg d) (sq_nonneg (M : ℝ))),
    div_pow, mul_pow, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul,
    grid_index_second_moment]
  rw [show 1 - cauchyWeight d = cauchyWeight d * d ^ 2 / 4 by linarith only [he]]
  field_simp
  ring

/-- The second derivative is bounded pointwise, uniformly in bandwidth,
even at alias resonances. The finite mesh correction is retained. -/
theorem physical_grid_curvature {T : ℝ} (hT : 1 < T) {M : ℕ} (hM : 0 < M) (v : ℝ) :
    |deriv (deriv (fun t : ℝ => fejerArithmeticGridEnergy T (t / Real.log T) M)) v| ≤
      (2 / 3 * (1 - 1 / (M : ℝ) ^ 2)) * fejerGapMass T := by
  let I := (Copies T × Copies T) × (Fin M × Fin M)
  let d (p : Copies T × Copies T) := copyOrdinate T p.1 - copyOrdinate T p.2
  let c (p : I) := cauchyWeight (d p.1) / (M : ℝ) ^ 2
  let r (p : I) := (((p.2.1 : ℕ) : ℝ) - ((p.2.2 : ℕ) : ℝ)) * d p.1 / (M : ℝ)
  have hl := (Real.log_pos hT).ne'
  have he : (fun t : ℝ => fejerArithmeticGridEnergy T (t / Real.log T) M) =
      (fun t : ℝ => ∑ p : I, c p * Real.cos (r p * t)) := by
    funext t
    dsimp only [I, c, r, d]
    simp only [fejerArithmeticGridEnergy_eq_kernelEnergy, kernelEnergy,
      fejerArithmeticGridStep, div_mul_cancel₀ _ hl, gridKernel_eq_cosAverage,
      Fintype.sum_prod_type, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [show ((((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)) *
        (2 * (t / (M : ℝ) * (copyOrdinate T i - copyOrdinate T j) / 2))) =
        (((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)) * (copyOrdinate T i - copyOrdinate T j) /
          (M : ℝ) * t by ring]
    ring
  rw [he]
  refine (cosine_curvature c r v).trans_eq ?_
  dsimp only [I, c, r, d]
  simp only [Fintype.sum_prod_type, fejerGapMass, kernelEnergy, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    single_gap_moment hM _

end RiemannResearch.Analysis.MontgomeryFormFactor
