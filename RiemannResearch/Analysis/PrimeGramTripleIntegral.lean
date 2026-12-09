import RiemannResearch.Analysis.PrimeGramCurvature
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Integrated curvature for a cluster of three ordered nodes

One node is the anchor. Integrating over the other two nodes in ascending
order fixes the multiplicity convention for the model coefficient.
-/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.Analysis.PrimeGramCurvature

def tripleWeight (x y : ℝ) : ℝ := x^2*y^2*(y-x)^2

theorem tripleWeight_inner (y : ℝ) : (∫ x in (0:ℝ)..y, tripleWeight x y) = y^7/30 := by
  have he (x : ℝ) : tripleWeight x y = y^4*x^2 - (2*y^3)*x^3 + y^2*x^4 := by
    unfold tripleWeight; ring
  simp_rw [he]
  rw [intervalIntegral.integral_add
    ((show Continuous (fun x:ℝ ↦ y^4*x^2-(2*y^3)*x^3) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun x:ℝ ↦ y^2*x^4) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_sub
    ((show Continuous (fun x:ℝ ↦ y^4*x^2) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun x:ℝ ↦ (2*y^3)*x^3) by fun_prop).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul, integral_pow]
  norm_num <;> ring

theorem tripleWeight_simplex (q : ℝ) :
    (∫ y in (0:ℝ)..q, ∫ x in (0:ℝ)..y, tripleWeight x y) = q^8/240 := by
  simp_rw [tripleWeight_inner]
  rw [intervalIntegral.integral_div,integral_pow]
  norm_num <;> ring

/-- Quantitative transfer from a pointwise Vandermonde estimate to the
ordered triple integral. The error is allowed to depend on the window. -/
theorem ordered_triple_integral_error (f : ℝ → ℝ → ℝ) {q K E : ℝ} (hq : 0 ≤ q)
    (hf : ∀ y ∈ Icc (0:ℝ) q, IntervalIntegrable (fun x ↦ f x y) volume 0 y)
    (hF : IntervalIntegrable (fun y ↦ ∫ x in (0:ℝ)..y, f x y) volume 0 q)
    (hb : ∀ y ∈ Icc (0:ℝ) q, ∀ x ∈ Icc (0:ℝ) y,
      |f x y - K*tripleWeight x y| ≤ E*tripleWeight x y) :
    |(∫ y in (0:ℝ)..q, ∫ x in (0:ℝ)..y, f x y) - K*(q^8/240)| ≤ E*(q^8/240) := by
  let F := fun y ↦ ∫ x in (0:ℝ)..y, f x y
  have hpoly (A : ℝ) : Continuous (fun y : ℝ ↦ A*(y^7/30)) := by fun_prop
  have hin (A y : ℝ) : (∫ x in (0:ℝ)..y, A*tripleWeight x y) = A*(y^7/30) := by
    rw [intervalIntegral.integral_const_mul,tripleWeight_inner]
  have hout (A : ℝ) : (∫ y in (0:ℝ)..q, A*(y^7/30)) = A*(q^8/240) := by
    rw [intervalIntegral.integral_const_mul,← tripleWeight_simplex q]
    simp_rw [tripleWeight_inner]
  have hrow (y : ℝ) (hy : y ∈ Icc (0:ℝ) q) : |F y-K*(y^7/30)| ≤ E*(y^7/30) := by
    have hc (A : ℝ) : Continuous (fun x ↦ A*tripleWeight x y) := by unfold tripleWeight; fun_prop
    rw [← hin K y,← hin E y]
    dsimp only [F]
    rw [← intervalIntegral.integral_sub (hf y hy) ((hc K).intervalIntegrable _ _)]
    apply (intervalIntegral.abs_integral_le_integral_abs hy.1).trans
    exact intervalIntegral.integral_mono_on hy.1 ((hf y hy).sub ((hc K).intervalIntegrable _ _)).abs
      ((hc E).intervalIntegrable _ _) (hb y hy)
  change |(∫ y in (0:ℝ)..q,F y)-K*(q^8/240)| ≤ _
  rw [← hout K,← hout E,← intervalIntegral.integral_sub hF ((hpoly K).intervalIntegrable _ _)]
  apply (intervalIntegral.abs_integral_le_integral_abs hq).trans
  exact intervalIntegral.integral_mono_on hq (hF.sub ((hpoly K).intervalIntegrable _ _)).abs
    ((hpoly E).intervalIntegrable _ _) hrow

theorem ordered_triple_coefficient : clusterCoefficient 3/240 = Real.pi^6/32400 := by
  rw [clusterCoefficient_three]; ring

end RiemannResearch.Analysis.PrimeGramCurvature
