import RiemannResearch.Analysis.FMZPrimeAxisBlock
import RiemannResearch.Analysis.ActualLandauOperatorResidual
import RiemannResearch.Analysis.ActualRationalLandauLogPowers

/-!
# Centered Landau approximation on an integer-base frequency ball

The rational contour bound applies in both orientations and removes every
zero-frequency character. Reflection is the remaining error for the actual
ordinate statistic on this band.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FMZQuantitativeEndpoint
open GeneralFrequencyFMZ ActualZeroOrdinate

def centeredLandauMode (T u : ℝ) : ℂ :=
  if u = 0 then 0 else landauSum T u / (T : ℂ)

/-- Exact splitting with the actual signed horizontal correction. -/
theorem signedMode_eq_landau_sub (T u : ℝ) :
    signedMode T u = (centeredLandauMode T u - mainMode u) -
      (landauSum T u - ordinateSum T u) / (T : ℂ) := by
  by_cases hu : u = 0
  · simp [hu, signedMode, centeredLandauMode, ordinateMode, orient, ordinateSum, ZeroOrdinate.phase]
  · simp only [signedMode, centeredLandauMode, if_neg hu, ordinateMode_eq, sub_zero]
    ring

theorem eventually_prime_landau_band_pow (q : ℕ) {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, 0 < p i) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ k : Mode d,
      (∑ i, Real.log (p i : ℝ)) * ‖k‖ ≤ Real.log T / 8 →
      ‖centeredLandauMode T (primeHom p k) - mainMode (primeHom p k)‖ ≤ C / (Real.log T)^q := by
  obtain ⟨C, hC, he⟩ := eventually_rational_landau_error_le_inv_log_pow q
  refine ⟨C, hC, ?_⟩
  filter_upwards [he, eventually_gt_atTop (1 : ℝ)] with T hband hT k hk
  obtain ⟨n, m, hn, hm, hv, hnL, hmL⟩ := exists_prime_rational_representation p hp k
  change primeHom p k = Real.log ((n : ℝ) / m) at hv
  rw [hv, mainMode_rational hn hm]
  have hL := Real.log_pos hT
  have ht0 : (T : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hT).ne'
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hpos {x y : ℕ} (hy : 0 < y) (hxy : y < x) :
      0 < Real.log ((x : ℝ) / y) :=
    Real.log_pos ((one_lt_div (by exact_mod_cast hy)).2 (by exact_mod_cast hxy))
  have hcomp (x y : ℕ) (hy : 0 < y) (hxy : y < x) (hxL : Real.log (x : ℝ) ≤ Real.log T / 8) :
      ‖landauSum T (Real.log ((x : ℝ) / y)) / (T : ℂ) + (rationalLandauMain x y : ℂ)‖ ≤
        C / (Real.log T)^q := by
    refine le_trans (le_of_eq ?_) (hband x y hy hxy hxL)
    congr 1
    push_cast
    field_simp
  rcases lt_trichotomy m n with hh|hh|hh
  · simpa [centeredLandauMode, (hpos hm hh).ne', rationalFMZMain, hh, hh.ne'] using
      hcomp n m hm hh (hnL.trans hk)
  · subst n
    simp [centeredLandauMode, rationalFMZMain, hm0.ne'] <;> positivity
  · have hrev : Real.log ((n : ℝ) / m) = -Real.log ((m : ℝ) / n) := by
      rw [Real.log_div hn0.ne' hm0.ne', Real.log_div hm0.ne' hn0.ne']; ring
    have hnz := (neg_ne_zero.mpr (hpos hn hh).ne')
    rw [hrev]
    have heq : centeredLandauMode T (-Real.log ((m : ℝ) / n)) - rationalFMZMain n m =
        star (landauSum T (Real.log ((m : ℝ) / n)) / (T : ℂ) + (rationalLandauMain m n : ℂ)) := by
      simp [centeredLandauMode, hnz, rationalFMZMain, not_lt_of_gt hh, hh, hh.ne, landauSum_neg]
    rw [heq, norm_star]
    exact hcomp m n hn hh (hmL.trans hk)

theorem eventually_prime_landau_band {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, 0 < p i) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ k : Mode d,
      (∑ i, Real.log (p i : ℝ)) * ‖k‖ ≤ Real.log T / 8 →
      ‖centeredLandauMode T (primeHom p k) - mainMode (primeHom p k)‖ ≤ C / Real.log T := by
  simpa only [pow_one] using eventually_prime_landau_band_pow 1 p hp

end RiemannResearch.Analysis.FMZQuantitativeEndpoint
