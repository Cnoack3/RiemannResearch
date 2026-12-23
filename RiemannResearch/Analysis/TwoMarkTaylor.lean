import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Taylor remainders for real projections and independent bounded blocks

See TwoMarkGaussianLimit.md §§2–4. These estimates apply to atomic laws.
Independence is used only between blocks in the product MGF estimate.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators ENNReal
namespace RiemannResearch.Analysis.TwoMarkArithmetic

/-- Integral Taylor remainder for any scalar projection, including atomic
laws. No bounded support is needed. The last retained degree is n. -/
theorem taylor_char {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ}
    (hm : MemLp id (↑(n + 1) : ℝ≥0∞) μ) :
    ‖charFun μ 1 - ∑ j ∈ Finset.range (n + 1),
       ((j.factorial : ℂ)⁻¹ * Complex.I ^ j) * ((∫ x, x ^ j ∂μ : ℝ) : ℂ)‖ ≤
      (∫ x : ℝ, |x| ^ (n + 1) ∂μ) / (n + 1).factorial := by
  let f := charFun μ
  have hcd : ContDiff ℝ (n + 1 : ℕ) f := contDiff_charFun hm
  have hi : MemLp id (↑n : ℝ≥0∞) μ := hm.mono_exponent (by simp)
  have hu : UniqueDiffOn ℝ (uIcc (0:ℝ) 1) := uniqueDiffOn_uIcc zero_ne_one
  have hpoly : taylorWithinEval f n (uIcc (0:ℝ) 1) 0 1 =
      taylorWithinEval f n univ 0 1 := by
    rw [taylor_within_apply, taylor_within_apply]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n + 1 := (Finset.mem_range.mp hj).le
    have hc : ContDiffAt ℝ j f 0 := (hcd.of_le (by exact_mod_cast hj')).contDiffAt
    rw [iteratedDerivWithin_eq_iteratedDeriv hu hc left_mem_uIcc,
      iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_univ hc (mem_univ _)]
  have ht := taylor_integral_remainder (x₀ := (0:ℝ)) (x := 1) (n := n) (f := f)
    hcd.contDiffOn
  rw [hpoly] at ht
  unfold f at ht
  rw [taylorWithinEval_charFun_zero hi] at ht
  simp only [Complex.ofReal_one, one_mul] at ht
  rw [ht]
  let M := ∫ x : ℝ, |x| ^ (n + 1) ∂μ
  have hd (t : ℝ) (ht' : t ∈ Icc (0:ℝ) 1) :
      ‖iteratedDerivWithin (n + 1) (charFun μ) (uIcc (0:ℝ) 1) t‖ ≤ M := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu hcd.contDiffAt
      (by simpa [uIcc_of_le zero_le_one] using ht'), iteratedDeriv_charFun hm, norm_mul,
      norm_pow, Complex.norm_I, one_pow, one_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    apply le_of_eq
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hdcont := hcd.contDiffOn (s := uIcc (0:ℝ) 1)
  have hcont : ContinuousOn (iteratedDerivWithin (n + 1) f (uIcc (0:ℝ) 1)) (uIcc (0:ℝ) 1) :=
    hdcont.continuousOn_iteratedDerivWithin le_rfl hu
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  calc
    _ ≤ ∫ t : ℝ in 0..1, (1-t)^n / n.factorial * M := by
      refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ ?_
      · apply ContinuousOn.intervalIntegrable
        exact ((show Continuous (fun t : ℝ => (1-t)^n / n.factorial) by fun_prop).continuousOn.smul
          hcont).norm
      · apply Continuous.intervalIntegrable
        fun_prop
      · intro t ht'
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg
          (div_nonneg (pow_nonneg (sub_nonneg.mpr ht'.2) _) (Nat.cast_nonneg _))]
        exact mul_le_mul_of_nonneg_left (hd t ht')
          (div_nonneg (pow_nonneg (sub_nonneg.mpr ht'.2) _) (Nat.cast_nonneg _))
    _ = M / (n + 1).factorial := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
        intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^n) 1]
      simp only [sub_self, sub_zero, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _),
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_inv_rev]
      ring

section Tail
open ProbabilityTheory
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A centered block small at the testing frequency has a quadratic MGF
bound. The variance is the integral over one prime angle. -/
theorem mgf_block (X : Ω → ℝ) (hX : Measurable X) (h0 : ∫ w, X w ∂μ = 0)
    (t : ℝ) (hb : ∀ w, |X w| ≤ 1 / 2) (ht : |t| ≤ 2) :
    mgf X μ t ≤ Real.exp (t ^ 2 * ∫ w, X w ^ 2 ∂μ) := by
  have hi : Integrable X μ := Integrable.of_bound hX.aestronglyMeasurable (1 / 2)
    (Filter.Eventually.of_forall fun w => by simpa using hb w)
  have hi2 : Integrable (fun w => X w ^ 2) μ := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hw := hb w
    rw [abs_le] at hw
    nlinarith
  have h1 : Integrable (fun w => 1 + t * X w) μ :=
    (integrable_const (1:ℝ) (μ := μ)).add (hi.const_mul t)
  have h2 := hi2.const_mul (t ^ 2)
  unfold mgf
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => (Real.exp_pos _).le)
    (h1.add h2) (Filter.Eventually.of_forall ?_)).trans ?_
  · intro w
    change Real.exp (t * X w) ≤ 1 + t * X w + t ^ 2 * X w ^ 2
    have hwt : |t * X w| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul ht (hb w) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have hh := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hwt)).2
    rw [mul_pow] at hh
    linarith
  · simp only [Pi.add_apply]
    rw [integral_add h1 h2, integral_add (integrable_const _) (hi.const_mul t)]
    simp only [integral_const, probReal_univ, one_smul, integral_const_mul, h0, mul_zero, add_zero]
    rw [add_comm]
    exact Real.add_one_le_exp _

theorem mgf_blocks [Fintype ι] (X : ι → Ω → ℝ) (h : iIndepFun X μ)
    (hm : ∀ i, Measurable (X i)) (hz : ∀ i, ∫ w, X i w ∂μ = 0)
    (hb : ∀ i w, |X i w| ≤ 1 / 2) (t : ℝ) (ht : |t| ≤ 2) :
    mgf (∑ i, X i) μ t ≤ Real.exp (t ^ 2 * ∑ i, ∫ w, X i w ^ 2 ∂μ) := by
  rw [h.mgf_sum hm, Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ => mgf_nonneg)
    (fun i _ => mgf_block (X i) (hm i) (hz i) t (hb i) ht)

omit [IsProbabilityMeasure μ] in
/-- A geometric Taylor tail from two real exponential tests.
The two integrability conditions hold automatically for bounded sums. -/
theorem factorial_tail (Y : Ω → ℝ) (n : ℕ) (C : ℝ)
    (hi : ∀ t : ℝ, Integrable (fun w => Real.exp (t * Y w)) μ)
    (hp : mgf Y μ 2 ≤ C) (hm : mgf Y μ (-2) ≤ C) :
    (∫ w, |Y w| ^ n ∂μ) / n.factorial ≤ 2 * C / 2 ^ n := by
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 2 ^ n), mul_comm _ ((2:ℝ)^n),
    ← integral_div, ← integral_const_mul]
  have hpos : 0 ≤ᵐ[μ] (fun w => 2 ^ n * (|Y w| ^ n / (n.factorial : ℝ))) :=
    Filter.Eventually.of_forall fun w => by dsimp; positivity
  refine (integral_mono_of_nonneg hpos
    ((hi 2).add (hi (-2))) (Filter.Eventually.of_forall ?_)).trans ?_
  · intro w
    dsimp only
    rw [← mul_div_assoc, ← mul_pow]
    refine (Real.pow_div_factorial_le_exp _ (by positivity) n).trans ?_
    rcases le_total 0 (Y w) with h | h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos h, mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  · simp only [Pi.add_apply]
    rw [integral_add (hi 2) (hi (-2))]
    exact (add_le_add hp hm).trans_eq (by ring)

/-- A single estimate for all the centered independent prime blocks,
with no dependence on their number or on the order of the moment. -/
theorem bounded_sum_tail [Fintype ι] (X : ι → Ω → ℝ) (h : iIndepFun X μ)
    (hm : ∀ i, Measurable (X i)) (hz : ∀ i, ∫ w, X i w ∂μ = 0)
    (hb : ∀ i w, |X i w| ≤ 1 / 2) (d : ℕ) :
    (∫ w, |(∑ i, X i) w| ^ d ∂μ) / d.factorial ≤
      2 * Real.exp (4 * ∑ i, ∫ w, X i w ^ 2 ∂μ) / 2 ^ d := by
  apply factorial_tail
  · intro t
    refine Integrable.of_bound (by simp only [Finset.sum_apply]; fun_prop)
      (Real.exp (|t| * (∑ _i : ι, (1 / 2 : ℝ)))) (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, Finset.sum_apply]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => hb i w)) (abs_nonneg _)
  · simpa only [show (2 : ℝ)^2 = 4 by norm_num] using mgf_blocks X h hm hz hb 2 (by norm_num)
  · simpa only [show (-2 : ℝ)^2 = 4 by norm_num] using mgf_blocks X h hm hz hb (-2) (by norm_num)

end Tail
end RiemannResearch.Analysis.TwoMarkArithmetic
