import RiemannResearch.Analysis.PrimeGramSineProfile
import RiemannResearch.Analysis.PrimeGramCurvature
import RiemannResearch.Analysis.PrimeDeterminantGapModes
import RiemannResearch.Analysis.DyadicPrimeSineGap
import RiemannResearch.Analysis.PrimeOnlyMovingDeterminants
import RiemannResearch.Analysis.PrimeOnlySineKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-point prime determinants at actual dyadic gaps

Source: the user-provided adjacent-gap application of the prime sine kernel.
Combine the finite-mass identity with the curvature estimate at small
separations and the modulus estimate elsewhere. No simplicity assumption
is made, and a tie contributes exactly zero error.
-/

noncomputable section
open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.DyadicPrimeSineGap
open PrimeGramCurvature MontgomeryPrimeTrace HarmonicGap

/-- Keep both signed errors, including the diagonal at finite cutoff. -/
theorem two_point_error_identity (T h : ℝ) :
    rawDet T h - (1 - Real.sinc (Real.pi*h)^2) =
      (determinantMode T 0 - 1) - (determinantMode T h - Real.sinc (Real.pi*h)^2) := by
  rw [determinantMode_eq, determinantMode_eq, rawDet, diagSq]
  ring

/-- The determinant really is evaluated on the two locations 0 and h. -/
theorem det_at_gap (T h : ℝ) :
    Matrix.det (fun i j : Fin 2 => primeOnlyKernel T (![0,h] i - ![0,h] j)) =
      (rawDet T h : ℂ) := by
  rw [primeOnly_two_point_exact, rawDet, diagSq, primeOnlyKernel_zero, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

/-- A bound quadratic at collisions and linear at large displacements. -/
theorem two_point_error_min :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ h : ℝ,
      |rawDet T h - (1 - Real.sinc (Real.pi*h)^2)| ≤
        C * min (h^2) |h| / Real.log T := by
  obtain ⟨A,hA,hb⟩ := determinant_bound
  let C := 12 * Real.pi^2 + 3*A
  refine ⟨C, by unfold C; positivity, ?_⟩
  filter_upwards [hb, eventually_gt_atTop (1:ℝ)] with T H hT h
  have hL := Real.log_pos hT
  rcases le_total |h| 1 with hs|hl
  · have hsq : h^2 ≤ |h| := by
      rw [← sq_abs h, sq]
      exact mul_le_of_le_one_right (abs_nonneg _) hs
    rw [min_eq_left hsq]
    apply (uniform_sine_profile_curvature hT h).trans
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by unfold C; linarith) (sq_nonneg h)) hL.le
  · have hsq : |h| ≤ h^2 := by
      rw [← sq_abs h, sq]
      exact le_mul_of_one_le_right (abs_nonneg _) hl
    have h0 := H 0
    simp only [mul_zero, Real.sinc_zero, one_pow, abs_zero, add_zero, mul_one] at h0
    rw [min_eq_right hsq, two_point_error_identity]
    apply (abs_sub _ _).trans
    apply (add_le_add h0 (H h)).trans
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hL.le
    unfold C
    nlinarith only [mul_le_mul_of_nonneg_left hl hA.le,
      mul_nonneg (sq_nonneg Real.pi) (abs_nonneg h)]

/-- One threshold works for every real dilation, including moving ones. -/
theorem dyadic_determinant_error_rate :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop, ∀ s : ℝ,
      gapMean T (fun g => |rawDet T (s*g) - (1 - Real.sinc (Real.pi*(s*g))^2)|) ≤
        A * |s| / Real.log T := by
  obtain ⟨C,hC,h⟩ := two_point_error_min
  obtain ⟨B,hB,hmean⟩ := eventually_bounded_dyadic_gap_mean
  refine ⟨C*B, by positivity, ?_⟩
  filter_upwards [h,hmean,eventually_gt_atTop (1:ℝ)] with T he hm hT s
  have hL := Real.log_pos hT
  calc
    _ ≤ (∑ j ∈ range (pairCount T), C * (|s| * gap T j) / Real.log T) / pairCount T := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro j _
      apply (he (s * gap T j)).trans
      apply div_le_div_of_nonneg_right _ hL.le
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact (min_le_right _ _).trans_eq (by rw [abs_mul, abs_of_nonneg (gap_nonneg hT.le j)])
    _ = C * |s| / Real.log T * gapMean T id := by
      simp only [← sum_div, ← mul_sum, gapMean, id_eq]
      ring
    _ ≤ C * |s| / Real.log T * B := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = C * B * |s| / Real.log T := by ring

/-- Dilation by any o(log T) factor preserves the mean approximation. -/
theorem dyadic_determinant_error_tendsto (s : ℝ → ℝ)
    (hs : Tendsto (fun T => |s T| / Real.log T) atTop (𝓝 0)) :
    Tendsto (fun T => gapMean T (fun g =>
      |rawDet T (s T*g) - (1 - Real.sinc (Real.pi*(s T*g))^2)|)) atTop (𝓝 0) := by
  obtain ⟨A,_,h⟩ := dyadic_determinant_error_rate
  have hlim := hs.const_mul A
  simp only [mul_zero, ← mul_div_assoc] at hlim
  apply squeeze_zero' _ _ hlim
  · exact Eventually.of_forall fun T =>
      div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [h] with T ht using ht (s T)

open Lean in
run_cmd do
  for decl in [``det_at_gap,
               ``two_point_error_identity,
               ``two_point_error_min,
               ``dyadic_determinant_error_rate,
               ``dyadic_determinant_error_tendsto] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end RiemannResearch.Analysis.DyadicPrimeSineGap
