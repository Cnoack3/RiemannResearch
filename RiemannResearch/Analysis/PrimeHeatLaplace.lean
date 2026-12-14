import RiemannResearch.Analysis.ReciprocalGaussian
import RiemannResearch.Analysis.PrimeHeatBranch
import RiemannResearch.Analysis.HeatPrimeInversion
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Laplace and Fourier transforms of the zero-extended heat kernel
Source: PRIME_RISE_GENERATING_FUNCTIONS.md, (6). Frequencies use Mathlib's 2π convention.
-/
noncomputable section
open MeasureTheory Filter Set Asymptotics TopologicalSpace
open scoped FourierTransform Real Topology
namespace RiemannResearch.Analysis.PrimeRuns
open GaussianPrimePowerTest

def heatOffset (j : ℝ) := 1/2 + 1/(16*j)
def laplaceHeat (j L : ℝ) (u : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-(↑(heatOffset j) + u)*t) * ↑(heatWeight t (t/j) L)

private theorem root_match {j : ℝ} (hj : 0 < j) {u : ℂ} (hu : 0 < u.re) :
    inverseHeat j u + 2*j =
      2*↑(√j)*(((j + heatOffset j : ℝ) : ℂ) + u).sqrt := by
  let C := ((j + heatOffset j : ℝ) : ℂ) + u
  have hc : 0 < C.re := by
    simp only [C,Complex.add_re,Complex.ofReal_re,heatOffset]
    positivity
  have hn : C ≠ 0 := fun h => by rw [h,Complex.zero_re] at hc; exact lt_irrefl _ hc
  have hs : C.sqrt ^ 2 = C := by
    rw [sqrt_eq_exp hn,sq,← Complex.exp_add,add_halves,Complex.exp_log hn]
  have hsj : (↑(√j) : ℂ)^2 = j := by rw [← Complex.ofReal_pow,Real.sq_sqrt hj.le]
  have hsq : (inverseHeat j u + 2*j)^2 = (2*↑(√j)*C.sqrt)^2 := by
    rw [mul_pow (2 * _),hs,mul_pow 2,hsj]
    have he := inverseHeat_eq hj hu
    dsimp only [C,heatOffset]
    push_cast
    have hj' : (j:ℂ) ≠ 0 := by exact_mod_cast hj.ne'
    linear_combination (norm := (field_simp; ring)) (4 * (j:ℂ)) * he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h
  · exact h
  · have h1 := inverseHeat_half hj hu
    have h2 := mul_pos (Real.sqrt_pos.mpr hj) (ReciprocalGaussian.positive_root hc)
    have he := congrArg Complex.re h
    simp [Complex.mul_re,Complex.mul_im] at he
    linarith


private theorem deriv_factor {j : ℝ} (hj : 0 < j) {u : ℂ} (hu : 0 < u.re) :
    deriv (inverseHeat j) u = (↑(√j) : ℂ) /
      (((j + heatOffset j : ℝ) : ℂ) + u).sqrt := by
  let C := ((j + heatOffset j : ℝ) : ℂ) + u
  have hc : 0 < C.re := by
    simp only [C,Complex.add_re,Complex.ofReal_re,heatOffset]
    positivity
  have hn : C.sqrt ≠ 0 := fun h => by
    have hr := ReciprocalGaussian.positive_root hc
    rw [h,Complex.zero_re] at hr
    exact lt_irrefl _ hr
  have hd := inverseHeat_deriv_eq hj hu
  rw [root_match hj hu] at hd
  apply (eq_div_iff hn).mpr
  apply mul_left_cancel₀ (show 2 * (↑(√j):ℂ) ≠ 0 by
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hj).ne'))
  have hsj : (↑(√j) : ℂ)^2 = j := by rw [← Complex.ofReal_pow,Real.sq_sqrt hj.le]
  linear_combination hd - 2 * hsj


theorem split_heat {j t : ℝ} (hj : 0 < j) (ht : 0 < t) (L : ℝ) (u : ℂ) :
    laplaceHeat j L u t =
      (↑(√j) / ↑(√π) * Complex.exp (2*(j:ℂ)*L)) *
      (Complex.exp (-(((j + heatOffset j : ℝ) : ℂ) + u)*t -
        ((((√j * L)^2 / t : ℝ)) : ℂ)) / ↑(√t)) := by
  rw [laplaceHeat,heatWeight,Real.sqrt_mul Real.pi_pos.le,Real.sqrt_div ht.le,
    mul_pow (√j),Real.sq_sqrt hj.le,Complex.ofReal_div,Complex.ofReal_exp]
  have hn : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hn' : (j:ℂ) ≠ 0 := by exact_mod_cast hj.ne'
  rw [← mul_div_assoc,← Complex.exp_add,mul_assoc (↑(√j) / ↑(√π) : ℂ),
    ← mul_div_assoc (Complex.exp _),← Complex.exp_add]
  push_cast
  have he : -(↑(heatOffset j) + u)*t + -((L:ℂ)-t)^2/(t/(j:ℂ)) =
      2*(j:ℂ)*L + (-((j:ℂ)+↑(heatOffset j)+u)*t - (j:ℂ)*L^2/t) := by
    field_simp
    ring
  rw [he]
  field_simp

theorem laplace_heat_eq {j L : ℝ} (hj : 0 < j) (hL : 0 < L) {u : ℂ} (hu : 0 < u.re) :
    (∫ t in Ioi 0, laplaceHeat j L u t) =
      deriv (inverseHeat j) u * Complex.exp (-(L:ℂ)*inverseHeat j u) := by
  have hc : 0 < (((j + heatOffset j : ℝ) : ℂ) + u).re := by
    simp only [Complex.add_re,Complex.ofReal_re,heatOffset]
    positivity
  have he := ReciprocalGaussian.integral_sq hc (mul_pos (Real.sqrt_pos.mpr hj) hL).le
  rw [setIntegral_congr_fun measurableSet_Ioi
    (fun t ht => split_heat hj (show 0 < t from ht) L u),integral_const_mul,he,deriv_factor hj hu]
  rw [mul_mul_mul_comm,← Complex.exp_add,Complex.ofReal_mul]
  have hπ : (↑(√π) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  congr 1
  · rw [div_mul_div_comm, mul_comm (↑(√π) : ℂ),
      mul_div_mul_right _ _ hπ]
  · congr 1
    linear_combination (L:ℂ) * root_match hj hu

#print axioms laplace_heat_eq
end RiemannResearch.Analysis.PrimeRuns
