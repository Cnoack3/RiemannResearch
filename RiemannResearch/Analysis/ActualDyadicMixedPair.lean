import RiemannResearch.Analysis.DyadicMixedFrequency
import RiemannResearch.Analysis.ActualZeroTriangularIntegral
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.MontgomeryAllPairWordRounding
import RiemannResearch.Analysis.MontgomeryMacroscopicGap
import RiemannResearch.Analysis.ActualZeroCountUpper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Positive zeta-ordinate pairs from dyadic mixed-rational FMZ remainders

This specializes the all-frequency dyadic rounding of the prime-power Parseval
handoff to actual occurrences. The full ordered equal-ordinate atom survives
inside the integral. The signed error has a uniform rate for cubic denominators.
The sine-kernel limit of the integral is a separate analytic obligation.
-/

noncomputable section

open Filter MeasureTheory Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.DyadicMixedFrequency

open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open MontgomeryAllPairWordRounding MontgomeryPositiveGap

/-- The centered rational FMZ remainder at a dyadic mixed word. -/
def actualDyadicRemainder (k : ℕ) (T x : ℝ) : ℂ :=
  centeredRationalOrdinate T (roundedRatio k x).1 (roundedRatio k x).2 / (T : ℂ) -
    rationalFMZMain (roundedRatio k x).1 (roundedRatio k x).2

/-- Signed difference between the unfolded strict-positive statistic and the
complete collision-subtracted mixed-word integral. -/
def actualDyadicPairError (k : ℕ) (T : ℝ) (w f : ℝ → ℝ) : ℝ :=
  positiveTestSum (copyOrdinate T) (fun d => f (Real.log T / (2 * Real.pi) * d)) /
      unfoldedCutoff T -
    (∫ v, w v * (T ^ 2 * Complex.normSq (actualDyadicRemainder k T (Real.log T * v)) -
      (actualCollision T : ℝ))) / (2 * unfoldedCutoff T)

theorem actualDyadicPairIdentity (k : ℕ) (T : ℝ) (w f : ℝ → ℝ) :
    positiveTestSum (copyOrdinate T) (fun d => f (Real.log T / (2 * Real.pi) * d)) /
        unfoldedCutoff T =
      (∫ v, w v * (T ^ 2 * Complex.normSq (actualDyadicRemainder k T (Real.log T * v)) -
        (actualCollision T : ℝ))) / (2 * unfoldedCutoff T) + actualDyadicPairError k T w f := by
  unfold actualDyadicPairError
  ring

private theorem actual_normSq_remainder (k : ℕ) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    Complex.normSq (occurrenceAmplitude (copyOrdinate T) (frequency k x)) =
      T ^ 2 * Complex.normSq (actualDyadicRemainder k T x) := by
  have h := dyadic_ordinate_eq_remainder k T x
  change ordinateSum T (frequency k x) / (T : ℂ) = actualDyadicRemainder k T x at h
  have ht : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have he := (div_eq_iff ht).mp h
  rw [actual_occurrenceAmplitude, he, Complex.normSq_mul, Complex.normSq_ofReal]
  ring

/-- Finite normalized formula for all strictly positive gaps. Fourier inversion
is specified for the chosen real cosine weight. Multiplicities enter through
the actual copies and their ordered same-ordinate collision atom. -/
theorem actualPositiveTestDyadic_error (k : ℕ) {T : ℝ} (hT : 1 < T)
    {w f : ℝ → ℝ} (hw : Integrable w)
    (hinv : ∀ d, f (Real.log T / (2 * Real.pi) * d) =
       ∫ v, w v * Real.cos (d * (Real.log T * v))) :
    |actualDyadicPairError k T w f| ≤
      (∫ v, |w v|) * ((Ncount 0 T : ℝ) * ((Ncount 0 T - 1 : ℕ) : ℝ) *
        (T * (1 / (denominator k : ℝ)))) / (2 * unfoldedCutoff T) := by
  have ht := zero_lt_one.trans hT
  have hl := Real.log_pos hT
  have hD : 0 < unfoldedCutoff T := by unfold unfoldedCutoff; positivity
  have hy (i j : Copies T) : |copyOrdinate T i - copyOrdinate T j| ≤ T := by
    have hi := (mem_cutoff.mp i.1.property).2
    have hj := (mem_cutoff.mp j.1.property).2
    dsimp only [copyOrdinate]
    exact abs_le.mpr ⟨by linarith [hi.1, hj.2], by linarith [hi.2, hj.1]⟩
  have hφ : Measurable (fun v : ℝ => Real.log T * v) :=
    measurable_const.mul measurable_id
  have h := integrated_dyadic_frequency_error k (copyOrdinate T) ht.le hy hw hφ
  have he := integrated_normSq_sub_collision (copyOrdinate T) hw hφ
  rw [← funext hinv] at he
  rw [he] at h
  simp_rw [actual_normSq_remainder k ht] at h
  rw [card_copies] at h
  unfold actualDyadicPairError
  have hr (P Z : ℝ) : |P / unfoldedCutoff T - Z / (2 * unfoldedCutoff T)| =
      |2 * P - Z| / (2 * unfoldedCutoff T) := by
    rw [show P / unfoldedCutoff T - Z / (2 * unfoldedCutoff T) =
      (2 * P - Z) / (2 * unfoldedCutoff T) by field_simp]
    rw [abs_div, abs_of_pos (show 0 < 2 * unfoldedCutoff T by positivity)]
  rw [hr]
  exact div_le_div_of_nonneg_right h (by positivity)

/-- A single absolute constant works for every integrable weight, every
T ≥ 9, and every dyadic denominator at least T³. -/
theorem actualPositiveTestDyadic_log_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 9 ≤ T → ∀ (k : ℕ), T ^ 3 ≤ (denominator k : ℝ) →
      ∀ {w f : ℝ → ℝ}, Integrable w →
      (∀ d, f (Real.log T / (2 * Real.pi) * d) =
        ∫ v, w v * Real.cos (d * (Real.log T * v))) →
      |actualDyadicPairError k T w f| ≤
        (∫ v, |w v|) * C * (Real.log T / T) := by
  obtain ⟨A, hA, hN⟩ := exists_count_le_height_log
  refine ⟨Real.pi * A ^ 2, by positivity, ?_⟩
  intro T hT k hQ w f hw hinv
  have ht : 1 < T := by linarith
  have ht0 : 0 < T := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  have hD : 0 < unfoldedCutoff T := by unfold unfoldedCutoff; positivity
  have hi : 0 ≤ ∫ v, |w v| := integral_nonneg (fun _ => abs_nonneg _)
  have hN' : ((Ncount 0 T - 1 : ℕ) : ℝ) ≤ (Ncount 0 T : ℝ) := by
    exact_mod_cast (Nat.sub_le (Ncount 0 T) 1)
  have hp := mul_le_mul (hN T hT) (hN'.trans (hN T hT)) (by positivity)
    (by positivity : 0 ≤ A * T * Real.log T)
  have hq := one_div_le_one_div_of_le (pow_pos ht0 3) hQ
  have hb := mul_le_mul hp (mul_le_mul_of_nonneg_left hq ht0.le) (by positivity)
    (by positivity : 0 ≤ (A * T * Real.log T) * (A * T * Real.log T))
  refine (actualPositiveTestDyadic_error k ht hw hinv).trans ?_
  calc
    _ ≤ (∫ v, |w v|) * (((A * T * Real.log T) * (A * T * Real.log T)) *
          (T * (1 / T ^ 3))) / (2 * unfoldedCutoff T) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb hi) (by positivity)
    _ = _ := by
      unfold unfoldedCutoff
      field_simp [ht0.ne', hl.ne', Real.pi_ne_zero]

end RiemannResearch.Analysis.DyadicMixedFrequency
