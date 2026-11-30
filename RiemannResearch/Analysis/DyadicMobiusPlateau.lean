/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.DyadicInversePrefix
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# A flat Möbius prefix for the full inverse detector

Subtract a difference of two linear Möbius mollifiers from the full product.
Conrey, *More than two fifths of the zeros of the Riemann zeta function are
on the critical line*, J. reine angew. Math. 399 (1989), 1–26,
https://doi.org/10.1515/crll.1989.399.1, supplies the external second-moment
input for fixed exponents below 4/7. The two moment hypotheses are explicit
below. Conrey--Farmer, *Mean values of L-functions and symmetry*, §3,
https://aimath.org/~kaur/publications/40.pdf, gives the cumulative fixed-length
form on [1,T]. The remaining full-length residual is a separate analytic estimate.
-/

noncomputable section
open MeasureTheory
open RiemannResearch.Analysis.DirichletMeanSquare
namespace RiemannResearch.Analysis.InghamInverse.MobiusPlateau

/-- The normalized linear Möbius taper in the variable (x = \log n / \log T). -/
def linearTaper (θ x : ℝ) : ℝ := max (θ - x) 0 / θ

/-- A linear combination with a flat prefix and a compact transition. -/
def plateau (a b x : ℝ) : ℝ :=
  b / (b-a) * linearTaper b x - a / (b-a) * linearTaper a x

theorem plateau_eq_clipped_difference {a b : ℝ} (ha : 0 < a) (hab : a < b) (x : ℝ) :
    plateau a b x = (max (b-x) 0 - max (a-x) 0) / (b-a) := by
  have hb : 0 < b := ha.trans hab
  unfold plateau linearTaper
  field_simp [ha.ne', hb.ne', sub_ne_zero.mpr hab.ne']

theorem plateau_eq_one {a b x : ℝ} (ha : 0 < a) (hab : a < b) (hx : x ≤ a) :
    plateau a b x = 1 := by
  rw [plateau_eq_clipped_difference ha hab,
    max_eq_left (sub_nonneg.mpr (hx.trans hab.le)), max_eq_left (sub_nonneg.mpr hx)]
  field_simp [sub_ne_zero.mpr hab.ne']
  ring

theorem plateau_eq_transition {a b x : ℝ} (ha : 0 < a) (hab : a < b)
    (hax : a ≤ x) (hxb : x ≤ b) : plateau a b x = (b-x)/(b-a) := by
  rw [plateau_eq_clipped_difference ha hab,
    max_eq_left (sub_nonneg.mpr hxb), max_eq_right (sub_nonpos.mpr hax), sub_zero]

theorem plateau_eq_zero {a b x : ℝ} (ha : 0 < a) (hab : a < b) (hx : b ≤ x) :
    plateau a b x = 0 := by
  rw [plateau_eq_clipped_difference ha hab,
    max_eq_right (sub_nonpos.mpr hx), max_eq_right (sub_nonpos.mpr (hab.le.trans hx))]
  simp

/-- Log-linear coefficient on the positive integers, including its Möbius sign. -/
def coefficient (f : ℝ → ℝ) (T : ℝ) (n : ℕ) : ℂ :=
  (ArithmeticFunction.moebius n : ℂ) * (f (Real.log n / Real.log T) : ℂ)

/-- Critical-line Dirichlet polynomial summed through N. A common upper limit
may be used for both tapers since the shorter taper is identically zero above its cutoff. -/
def mollifier (f : ℝ → ℝ) (T : ℝ) (N : ℕ) : ℝ → ℂ :=
  tailPartial (coefficient f T) (1/2) 0 N

theorem plateau_mollifier_eq (a b T : ℝ) (N : ℕ) (t : ℝ) :
    mollifier (plateau a b) T N t =
      (b/(b-a) : ℝ) * mollifier (linearTaper b) T N t -
      (a/(b-a) : ℝ) * mollifier (linearTaper a) T N t := by
  unfold mollifier tailPartial tailTerm tailCoefficient coefficient plateau
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

/-- Exact cancellation through (T^a) for any product coefficient sequence
equal to Möbius there. This also includes the endpoint when (T^a) is an integer. -/
theorem residual_coefficient_zero {a b T : ℝ} (ha : 0 < a) (hab : a < b)
    (hT : 1 < T) (c : ℕ → ℂ) {n : ℕ} (hn : 0 < n) (hnT : (n : ℝ) ≤ T ^ a)
    (hc : c n = (ArithmeticFunction.moebius n : ℂ)) :
    c n - coefficient (plateau a b) T n = 0 := by
  have hT0 : 0 < T := by linarith
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hl := Real.log_le_log hn0 hnT
  rw [Real.log_rpow hT0] at hl
  have hx : Real.log n / Real.log T ≤ a := (div_le_iff₀ (Real.log_pos hT)).mpr hl
  simp [coefficient, plateau_eq_one ha hab hx, hc]

/-- All coefficients at and above (T^b) are retained in full. -/
theorem residual_coefficient_unchanged {a b T : ℝ} (ha : 0 < a) (hab : a < b)
    (hT : 1 < T) (c : ℕ → ℂ) {n : ℕ} (hnT : T ^ b ≤ (n : ℝ)) :
    c n - coefficient (plateau a b) T n = c n := by
  have hT0 : 0 < T := by linarith
  have hl := Real.log_le_log (Real.rpow_pos_of_pos hT0 b) hnT
  rw [Real.log_rpow hT0] at hl
  have hx : b ≤ Real.log n / Real.log T := (le_div_iff₀ (Real.log_pos hT)).mpr hl
  simp [coefficient, plateau_eq_zero ha hab hx]

/-- The two fixed exponents used in the endpoint detector. -/
theorem numerical_range : (0 : ℝ) < 56/100 ∧ (56 : ℝ)/100 < 57/100 ∧
    (57 : ℝ)/100 < 4/7 := by norm_num

/-- Uniform linear-scale bound for the actual inflated interval. -/
def LinearBudget (H : ℝ) (f : ℝ → ℝ → ℂ) : Prop :=
  ∃ K : ℝ, ∀ S, H ≤ S → (∫ t in 2*S/3..3 * S, ‖f S t‖ ^ 2) ≤ K*S

private theorem budget_scale {H : ℝ} {f : ℝ → ℝ → ℂ} (c : ℂ) (hf : LinearBudget H f) :
    LinearBudget H (fun S t => c * f S t) := by
  obtain ⟨K,hK⟩ := hf
  refine ⟨‖c‖^2 * K, ?_⟩
  intro S hS
  simp only [norm_mul, mul_pow, intervalIntegral.integral_const_mul]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hK S hS) (sq_nonneg ‖c‖)

private theorem budget_add {H : ℝ} (hH : 0 ≤ H) {f g : ℝ → ℝ → ℂ}
    (hfc : ∀ S, Continuous (f S)) (hgc : ∀ S, Continuous (g S))
    (hf : LinearBudget H f) (hg : LinearBudget H g) :
    LinearBudget H (fun S t => f S t + g S t) := by
  obtain ⟨K,hK⟩ := hf
  obtain ⟨L,hL⟩ := hg
  refine ⟨2*(K+L), ?_⟩
  intro S hS
  have hab : 2*S/3 ≤ 3 * S := by linarith
  exact (integrated_square_add_le (f S) (g S) (hfc S) (hgc S) hab).trans
    (by nlinarith only [hK S hS,hL S hS])

def criticalZeta (t : ℝ) : ℂ := riemannZeta ((1/2 : ℂ) + (t : ℂ) * Complex.I)

private theorem continuousZeta : Continuous criticalZeta := by
  apply continuous_iff_continuousAt.mpr
  intro t
  unfold criticalZeta
  apply (differentiableAt_riemannZeta ?_).continuousAt.comp (by fun_prop)
  intro he
  have hr := congrArg Complex.re he
  norm_num [Complex.add_re, Complex.mul_re] at hr

/-- Both genuine linear mollifiers use the larger finite support at (T=3S).
The comparison theorem proves the budget for the centered plateau term
from their two individual critical-line moment inputs. -/
theorem centered_plateau_budget (a b H : ℝ) (hH : 0 ≤ H) (N : ℝ → ℕ)
    (hA : LinearBudget H (fun S t => criticalZeta t * mollifier (linearTaper a) (3 * S) (N S) t))
    (hB : LinearBudget H (fun S t => criticalZeta t * mollifier (linearTaper b) (3 * S) (N S) t)) :
    LinearBudget H (fun S t => criticalZeta t * mollifier (plateau a b) (3 * S) (N S) t - 1) := by
  let ma : ℝ → ℝ → ℂ := fun S t => criticalZeta t * mollifier (linearTaper a) (3 * S) (N S) t
  let mb : ℝ → ℝ → ℂ := fun S t => criticalZeta t * mollifier (linearTaper b) (3 * S) (N S) t
  let A : ℂ := ((- (a/(b-a)) : ℝ) : ℂ)
  let B : ℂ := ((b/(b-a) : ℝ) : ℂ)
  have hc (f : ℝ → ℝ) (S : ℝ) :
      Continuous (fun t => criticalZeta t * mollifier f (3 * S) (N S) t) :=
    continuousZeta.mul (continuous_tailPartial _ _ _ _)
  have hm := budget_add hH
    (f := fun S t => B * mb S t) (g := fun S t => A * ma S t)
    (fun S => continuous_const.mul (hc _ S)) (fun S => continuous_const.mul (hc _ S))
    (budget_scale B hB) (budget_scale A hA)
  have hone : LinearBudget H (fun _ _ => (-1 : ℂ)) := by
    refine ⟨3,?_⟩
    intro S hS
    simp only [norm_neg, norm_one, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    linarith
  have h := budget_add hH (f := fun S t => B*mb S t + A*ma S t) (g := fun _ _ => (-1 : ℂ))
    (fun S => (continuous_const.mul (hc _ S)).add (continuous_const.mul (hc _ S)))
    (fun _ => continuous_const) hm hone
  convert h using 1
  funext S t
  simp only [A, B, ma, mb, Complex.ofReal_neg, plateau_mollifier_eq]
  ring

/-- The full detector has an (O(S)) second moment exactly when the product
after removing the plateau has one, using only the two named linear-mollifier
moment budgets. Taking product = M Q_S preserves the full contour cutoff. -/
theorem full_detector_iff_plateau_residual (a b H : ℝ) (hH : 0 ≤ H)
    (N : ℝ → ℕ) (product : ℝ → ℝ → ℂ) (hprod : ∀ S, Continuous (product S))
    (hA : LinearBudget H (fun S t => criticalZeta t * mollifier (linearTaper a) (3 * S) (N S) t))
    (hB : LinearBudget H (fun S t => criticalZeta t * mollifier (linearTaper b) (3 * S) (N S) t)) :
    LinearBudget H (fun S t => criticalZeta t * product S t - 1) ↔
    LinearBudget H (fun S t =>
      criticalZeta t * (product S t - mollifier (plateau a b) (3 * S) (N S) t)) := by
  obtain ⟨C,hC⟩ := centered_plateau_budget a b H hH N hA hB
  apply dyadic_full_second_iff_tail _
      (fun S t => criticalZeta t * mollifier (plateau a b) (3 * S) (N S) t - 1) _
      _ _ hH hC
  · intro S
    have hp : Continuous (mollifier (plateau a b) (3 * S) (N S)) := continuous_tailPartial _ _ _ _
    exact ⟨(continuousZeta.mul (hprod S)).sub continuous_const,
      (continuousZeta.mul hp).sub continuous_const, continuousZeta.mul ((hprod S).sub hp)⟩
  · intro S t
    ring


/-- Restrict a nonnegative critical-line second moment from Conrey's published
cumulative interval [1,3S] to the detector interval [2S/3,3S]. -/
theorem dyadic_budget_of_cumulative {H : ℝ} (hH : 2 ≤ H) (f : ℝ → ℝ → ℂ)
    (hf : ∀ S, Continuous (f S))
    (h : ∃ C : ℝ, ∀ S, H ≤ S → (∫ t in 1..3 * S, ‖f S t‖ ^ 2) ≤ C * (3 * S)) :
    LinearBudget H f := by
  obtain ⟨C,hC⟩ := h
  refine ⟨3*C,?_⟩
  intro S hS
  have hleft : 1 ≤ 2*S/3 := by linarith
  have hf2 : Continuous (fun t => ‖f S t‖ ^ 2) := (hf S).norm.pow 2
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf2.intervalIntegrable 1 (2*S/3)) (hf2.intervalIntegrable (2*S/3) (3 * S))
  have hpos : 0 ≤ ∫ t in 1..2*S/3, ‖f S t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hleft (fun _ _ => sq_nonneg _)
  calc
    _ ≤ (∫ t in 1..2 * S / 3, ‖f S t‖ ^ 2) + (∫ t in 2 * S / 3..3 * S, ‖f S t‖ ^ 2) :=
      le_add_of_nonneg_left hpos
    _ = ∫ t in 1..3 * S, ‖f S t‖ ^ 2 := hadd
    _ ≤ C * (3 * S) := hC S hS
    _ = _ := by ring

/-- Fixed common summation limit for the 0.56 and 0.57 mollifiers in the
site detector. The 0.56 taper vanishes above its own natural cutoff. -/
def comparisonLength (S : ℝ) : ℕ := ⌊(3 * S) ^ (57/100 : ℝ)⌋₊

/-- Fixed-exponent detector with the genuine critical-line finite product.
The two displayed cumulative bounds are the published Conrey inputs at
T = 3S, P(x)=x and Q(x)=1. M and Q are evaluated with their own cutoffs. -/
theorem finite_detector_iff_plateau_residual {H : ℝ} (hH : 2 ≤ H)
    (m q : ℝ → ℕ → ℂ) (D K : ℝ → ℕ)
    (hConrey : ∀ θ ∈ ({56/100, 57/100} : Finset ℝ), ∃ C : ℝ, ∀ S, H ≤ S →
      (∫ t in 1..3 * S,
        ‖criticalZeta t * mollifier (linearTaper θ) (3 * S) (comparisonLength S) t‖ ^ 2)
      ≤ C * (3 * S)) :
    let F := fun S t => tailPartial (m S) (1/2) 0 (D S) t * tailPartial (q S) (1/2) 0 (K S) t
    LinearBudget H (fun S t => criticalZeta t * F S t - 1) ↔
    LinearBudget H (fun S t => criticalZeta t *
      (F S t - mollifier (plateau (56/100) (57/100)) (3 * S) (comparisonLength S) t)) := by
  dsimp only
  have hc (θ S : ℝ) : Continuous (fun t =>
      criticalZeta t * mollifier (linearTaper θ) (3 * S) (comparisonLength S) t) :=
    continuousZeta.mul (continuous_tailPartial _ _ _ _)
  apply full_detector_iff_plateau_residual _ _ _ (by linarith) comparisonLength _
    (fun S => (continuous_tailPartial _ _ _ _).mul (continuous_tailPartial _ _ _ _))
  · exact dyadic_budget_of_cumulative hH _ (hc _) (hConrey _ (by simp))
  · exact dyadic_budget_of_cumulative hH _ (hc _) (hConrey _ (by simp))

end RiemannResearch.Analysis.InghamInverse.MobiusPlateau
