import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Real integral estimates for the ordinate and reduced Palm kernels

Sources: A path to ordinate pair correlation, (4.4), and Divisor logarithms
and the reduced Palm bound, p. i, RH editions. The signed formula is per
root. Passing to the infinite zero sum and obtaining the legal trial's
pointwise error are separate arguments.
-/
noncomputable section
open MeasureTheory Set
namespace RiemannResearch.Analysis.OrdinateKernelIntegrals

def pole (b v x : ℝ) := v / ((x - b)^2 + v^2)

theorem pole_continuous (b : ℝ) {v : ℝ} (hv : v ≠ 0) :
    Continuous (pole b v) := by
  unfold pole
  exact continuous_const.div (by fun_prop) (fun x =>
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hv)).ne')

theorem pole_integral (a b c : ℝ) {v : ℝ} (hv : v ≠ 0) :
    (∫ x in a..c, pole b v x) =
      Real.arctan ((c - b) / v) - Real.arctan ((a - b) / v) := by
  have hd (x : ℝ) :
      HasDerivAt (fun u : ℝ => Real.arctan ((u - b) / v)) (pole b v x) x := by
    have h := (Real.hasDerivAt_arctan ((x-b)/v)).comp x
      (((hasDerivAt_id' x).sub_const b).div_const v)
    have eq : pole b v x = (1 / (1 + ((x - b) / v)^2)) * (1 / v) := by
      unfold pole
      have h0 : 0 < (x - b)^2 + v^2 :=
        add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hv)
      have h1 : 0 < 1 + ((x - b) / v)^2 := by positivity
      field_simp
      ring
    rw [eq]
    exact h
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((pole_continuous b hv).intervalIntegrable _ _)

theorem arctan_difference (c h y : ℝ) (h₀ : y ≠ 0) (h₁ : y + h ≠ 0) :
    (1 / Real.pi) * (∫ x in (1 / 2 : ℝ)..c,
      pole (1 / 2) (y + h) x - pole (1 / 2) y x) =
    (1 / Real.pi) * (Real.arctan ((c - 1 / 2) / (y + h)) -
      Real.arctan ((c - 1 / 2) / y)) := by
  rw [intervalIntegral.integral_sub ((pole_continuous _ h₁).intervalIntegrable _ _)
    ((pole_continuous _ h₀).intervalIntegrable _ _),
    pole_integral _ _ _ h₁, pole_integral _ _ _ h₀]
  simp

theorem envelope_integral {R : ℝ} (hr : 0 ≤ R) :
    (∫ x in -R..R, 1 + |x|) = 2 * R + R ^ 2 := by
  have hc : Continuous (fun x : ℝ => 1 + |x|) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-R) 0) (hc.intervalIntegrable 0 R)]
  have hleft : (∫ x in -R..0, 1 + |x|) = ∫ x in -R..0, 1 - x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (neg_nonpos.mpr hr)] at hx
    simp [abs_of_nonpos hx.2, sub_eq_add_neg]
  have hright : (∫ x in (0:ℝ)..R, 1 + |x|) = ∫ x in (0:ℝ)..R, 1 + x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hr] at hx
    simp [abs_of_nonneg hx.1]
  rw [hleft, hright, intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _),
    intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _)]
  simp [integral_id]
  ring

theorem reduced_palm {R C L : ℝ} (hr : 0 ≤ R) (A : ℝ → ℝ)
    (hi : IntervalIntegrable (fun x => |A x - 1 + Real.sinc (Real.pi * x) ^ 2|) volume (-R) R)
    (hp : ∀ x ∈ Set.Icc (-R) R, |A x - 1 + Real.sinc (Real.pi * x) ^ 2| ≤ C / L * (1 + |x|)) :
    (∫ x in -R..R, |A x - 1 + Real.sinc (Real.pi * x) ^ 2|) ≤
    C / L * (2 * R + R^2) := by
  rw [← envelope_integral hr, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on (by linarith) hi
    ((show Continuous (fun x : ℝ => C / L * (1 + |x|)) by fun_prop).intervalIntegrable _ _) hp

/-- info: 'RiemannResearch.Analysis.OrdinateKernelIntegrals.arctan_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms arctan_difference

/-- info: 'RiemannResearch.Analysis.OrdinateKernelIntegrals.reduced_palm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reduced_palm

end RiemannResearch.Analysis.OrdinateKernelIntegrals
