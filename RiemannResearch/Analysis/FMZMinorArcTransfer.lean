import RiemannResearch.Analysis.FMZSignedArcTransfer
import RiemannResearch.Analysis.ActualMovingArcDiscrepancy

/-!
# Signed minor-arc transfer

This file separates the algebraic and FMZ reconstruction parts of the
minor-arc argument from its remaining analytic input.

The major-arc application is intended to use Siegel--Walfisz uniformly for
moduli in a fixed logarithmic range, as in Harper's notes:
https://warwick.ac.uk/fac/sci/maths/people/staff/harper/elementarymethodsnotes2.pdf

The one-sided signed lower bound beyond those logarithmic major arcs is not
proved here. It remains an explicit analytic hypothesis. All transfer results
below retain the signs of the lag weights.
-/

set_option autoImplicit false
noncomputable section
open Finset Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.FMZMinorArc

open PrimeWordSampling
open FMZBands

/-- The part of a signed statistic left after removing its major arcs. -/
def minorRemainder (total major : ℝ) : ℝ := total - major

/-- Separate control of the total statistic and its major arcs transfers to
the minor-arc remainder, without discarding signs. -/
theorem minor_remainder_transfer
    {actualTotal primeTotal actualMajor primeMajor E M : ℝ}
    (htotal : |actualTotal - primeTotal| ≤ E)
    (hmajor : |actualMajor - primeMajor| ≤ M) :
    |minorRemainder actualTotal actualMajor -
      minorRemainder primeTotal primeMajor| ≤ E + M := by
  calc
    _ = |(actualTotal - primeTotal) - (actualMajor - primeMajor)| := by
      congr 1
      unfold minorRemainder
      ring
    _ ≤ |actualTotal - primeTotal| + |actualMajor - primeMajor| := abs_sub _ _
    _ ≤ E + M := add_le_add htotal hmajor

/-- A pointwise bound on signed coefficients gives an explicit moving-support
cost. No positivity assumption is made on the coefficients. -/
theorem abs_weight_sum_le_card_mul
    (D : Finset ℕ) (w : ℕ → ℝ) (W : ℝ)
    (hw : ∀ d ∈ D, |w d| ≤ W) :
    (∑ d ∈ D, |w d|) ≤ D.card * W := by
  calc
    (∑ d ∈ D, |w d|) ≤ ∑ _d ∈ D, W := by
      apply sum_le_sum
      intro d hd
      exact hw d hd
    _ = D.card * W := by rw [sum_const, nsmul_eq_mul]

/-- The minor-arc floor is exactly the corresponding lower bound on the full
statistic after its major term is restored. -/
theorem minor_target_iff {total major threshold : ℝ} :
    minorRemainder total major ≥ -threshold ↔ total ≥ major - threshold := by
  constructor <;> intro h <;> unfold minorRemainder at * <;> linarith

/-- The exact 0.51 bookkeeping used in the atlas: a strict major-arc margin
and the matching closed minor-arc floor force positivity of the full signed
statistic. -/
theorem minor_arc_51_suffices {total major singularSeries : ℝ}
    (hmajor : major > (51 / 100 : ℝ) * singularSeries)
    (hminor : minorRemainder total major ≥
      -(51 / 100 : ℝ) * singularSeries) :
    0 < total := by
  unfold minorRemainder at hminor
  linarith

/-- The weaker half-threshold needed for an isolated successful scale. -/
theorem half_threshold_of_major_minor {total major margin : ℝ}
    (hmajor : major > (1 / 2 : ℝ) + margin)
    (hminor : minorRemainder total major ≥ -margin) :
    (1 / 2 : ℝ) < total := by
  unfold minorRemainder at hminor
  linarith

/-- A strict actual minor-arc margin survives an explicit transfer error. -/
theorem prime_minor_gt_of_actual_margin
    {actualTotal primeTotal actualMajor primeMajor target error margin : ℝ}
    (htransfer :
      |minorRemainder actualTotal actualMajor -
        minorRemainder primeTotal primeMajor| ≤ error)
    (hactual : target + error + margin <
      minorRemainder actualTotal actualMajor) :
    target + margin < minorRemainder primeTotal primeMajor := by
  have hhigh := le_of_abs_le htransfer
  linarith

/-- Under RH, signed moving lag supports transfer to the prime word. Removing
an independently estimated major-arc term costs exactly its own discrepancy;
the FMZ part costs the signed l1 norm, not a positivity surrogate. -/
theorem signed_minor_RH (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (H r : ℝ) (j : ℕ),
      1 ≤ (X : ℝ) → 1 < H → H ≤ (X : ℝ)^2 → 0 ≤ r → r ≤ 1 →
      4 * (C * X * Real.log X) ≤ r * H →
      ∀ (D : Finset ℕ) (I : ℕ → Finset ℕ) (w : ℕ → ℝ)
        (actualMajor primeMajor : ℝ),
      (∀ d ∈ D, ∀ n ∈ I d, 1 < n ∧ n+d ≤ X) →
      |minorRemainder
          (signedLags D I w (fun n => sharpen j (reading H n))) actualMajor -
        minorRemainder (signedLags D I w primeBit) primeMajor| ≤
        (∑ d ∈ D, |w d|) * budget X (r ^ (2 ^ j : ℕ) / 4) +
          |actualMajor - primeMajor| := by
  obtain ⟨C, hC, htransfer⟩ := signed_lags_RH rh
  refine ⟨C, hC, ?_⟩
  intro X H r j hX hH htop hr hu hc D I w actualMajor primeMajor hI
  apply minor_remainder_transfer
  · simpa using
      (htransfer X H r j hX hH htop hr hu hc D I w 0 hI)
  · exact le_rfl

/-- Explicit uniform form for frequency-dependent moving supports. The support
and weights can depend on the observed readings. -/
theorem signed_minor_moving_support_RH (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (H r : ℝ) (j : ℕ),
      1 ≤ (X : ℝ) → 1 < H → H ≤ (X : ℝ)^2 → 0 ≤ r → r ≤ 1 →
      4 * (C * X * Real.log X) ≤ r * H →
      ∀ (D : Finset ℕ) (I : ℕ → Finset ℕ) (w : ℕ → ℝ)
        (W actualMajor primeMajor : ℝ),
      (∀ d ∈ D, |w d| ≤ W) →
      (∀ d ∈ D, ∀ n ∈ I d, 1 < n ∧ n+d ≤ X) →
      |minorRemainder
          (signedLags D I w (fun n => sharpen j (reading H n))) actualMajor -
        minorRemainder (signedLags D I w primeBit) primeMajor| ≤
        D.card * W * budget X (r ^ (2 ^ j : ℕ) / 4) +
          |actualMajor - primeMajor| := by
  obtain ⟨C, hC, htransfer⟩ := signed_minor_RH rh
  refine ⟨C, hC, ?_⟩
  intro X H r j hX hH htop hr hu hc D I w W actualMajor primeMajor hw hI
  refine (htransfer X H r j hX hH htop hr hu hc D I w
    actualMajor primeMajor hI).trans ?_
  have hweights := abs_weight_sum_le_card_mul D w W hw
  have hbudget : 0 ≤ budget X (r ^ (2 ^ j : ℕ) / 4) := by
    unfold budget
    positivity
  exact add_le_add
    (mul_le_mul_of_nonneg_right hweights hbudget) le_rfl

/-- The origin-moment arc discrepancy at the prescribed logarithmic prime
frequency u = log prime. The reciprocal arc order is displayed explicitly
as log prime / (pi log T). -/
theorem prescribed_prime_arc_log_over_logT
    {T K : ℝ} {prime m : ℕ}
    (hlogp : 0 < Real.log prime) (hlogT : 0 < Real.log T)
    (hq : 2 ≤ (Real.pi * Real.log T) / Real.log prime)
    (hK : 0 ≤ K) (hm : 0 < m)
    (horder :
      Real.log ((Real.pi * Real.log T) / Real.log prime) ≤ m)
    (hmoment : ∀ a w : ℝ, 0 ≤ w →
      w ≤ 1 + 1 / ((Real.pi * Real.log T) / Real.log prime) →
      ∫ s in a..a + 1,
        |ActualZeroOrdinate.ordinatePhaseLift T (Real.log prime) (s + w) -
          ActualZeroOrdinate.ordinatePhaseLift T (Real.log prime) s - w| ^ m ≤
        (K * Real.log
          (2 + ((Real.pi * Real.log T) / Real.log prime)) /
          ((Real.pi * Real.log T) / Real.log prime)) ^ m)
    (a w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    |ActualZeroOrdinate.ordinatePhaseLift T (Real.log prime) (a + w) -
      ActualZeroOrdinate.ordinatePhaseLift T (Real.log prime) a - w| ≤
      (Real.exp 1 * K *
        Real.log (2 + ((Real.pi * Real.log T) / Real.log prime)) + 1) *
        (Real.log prime / (Real.pi * Real.log T)) := by
  have h := ActualZeroOrdinate.ordinate_arc_log_over_q hq hK hm horder
    hmoment a w hw
  apply h.trans_eq
  field_simp

end RiemannResearch.Analysis.FMZMinorArc
