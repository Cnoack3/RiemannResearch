import RiemannResearch.Analysis.ReflectedFixedRowContour

/-!
# The signed prime-row criterion on regular rational heights

At a height which is not a zero ordinate, use the ordinary signed
prime rectangle directly. There is no limiting operation in the height
variable in this reading. Regular rational heights are unbounded by
local finiteness of the zeros. An upper bound for all rows along
arbitrarily large arrays at an unbounded set of these fixed rational
heights is equivalent to RH. The constant and the array sizes may
depend on the rational height.

The rectangle has lower edge 1, which is below all positive zero
ordinates. The proof uses the ordinary signed rectangle identity from
PrimeContourGaussianOccurrence and simultaneous phase recurrence from
ReflectedFixedRowContour. The actual arithmetic upper bound is open.
-/

noncomputable section
open Zeta23
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate PrimeCountingWindow

def RegularRowHeight (H : ℝ) : Prop :=
  1 ≤ H ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → ρ.im ≠ H

/-- The complete signed rectangle at the given height itself. -/
def regularPrimeRowRectangle (H : ℝ) (n : ℕ) (j : Fin n) : ℝ :=
  (∑ r ∈ Finset.range (n^3), (primeRectangleAmplitude 1 H (logCell (n^3) j (n^3+r))).re) /
    (n^3 : ℕ)

theorem regularPrimeRowRectangle_eq {H : ℝ} (hH : RegularRowHeight H) :
    regularPrimeRowRectangle H = reflectedPrimeRowContour 1 H := by
  have he (u : ℝ) : primeRectangleAmplitude 1 H u = markedPrimePrefix 1 H u :=
    (primeRectangleAmplitude_eq_raw (by norm_num : (0:ℝ)<1) hH.1
      ActualZeroReciprocalConstant.cutoff_one_empty hH.2 u).trans
      (markedPrimePrefix_eq_landauSum (by norm_num : (0:ℝ)<1)
        ActualZeroReciprocalConstant.cutoff_one_empty H u).symm
  funext n j
  unfold regularPrimeRowRectangle reflectedPrimeRowContour
  simp_rw [he]

theorem regularPrimeRowRectangleBound_iff_critical {H : ℝ} (hH : RegularRowHeight H) :
    FixedCofinalRowBound (regularPrimeRowRectangle H) ↔
      ∀ ρ ∈ ActualZeroOrdinate.cutoff H, ρ.re = 1/2 := by
  rw [regularPrimeRowRectangle_eq hH, fixedReflectedRowContourOne_iff_critical]

theorem exists_regular_rational_row_height (H : ℝ) :
    ∃ q : ℚ, H < (q:ℝ) ∧ RegularRowHeight (q:ℝ) := by
  obtain ⟨b,hb,hgap⟩ := PrimeCountingWindow.exists_right_gap (max H 1)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hb
  have hq1 : 1 < (q:ℝ) := (le_max_right _ _).trans_lt hq
  refine ⟨q,(le_max_left _ _).trans_lt hq,hq1.le,?_⟩
  exact (hgap _ ⟨hq,hq'⟩).2 (zero_lt_one.trans hq1)

/-- It suffices to find successful fixed regular rational heights beyond
every real height. Inside each selected prefix, the one-sided row estimate
only has to hold along some unbounded subsequence of array sizes. -/
theorem unboundedRegularRationalRowRectangles_iff_RH :
    (∀ H : ℝ, ∃ q : ℚ, H ≤ (q:ℝ) ∧ RegularRowHeight (q:ℝ) ∧
      FixedCofinalRowBound (regularPrimeRowRectangle (q:ℝ))) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply unboundedReflectedRowContourOne_iff_RH.mp
    intro H
    obtain ⟨q,hq,hreg,hbound⟩ := h H
    rw [regularPrimeRowRectangle_eq hreg] at hbound
    exact ⟨q,hq,hbound⟩
  · intro hrh H
    obtain ⟨q,hq,hreg⟩ := exists_regular_rational_row_height H
    refine ⟨q,hq.le,hreg,?_⟩
    rw [regularPrimeRowRectangle_eq hreg]
    have hh := cofinalReflectedRowContourOne_iff_RH.mpr hrh
    exact hh (q:ℝ) (zero_lt_one.trans_le hreg.1)

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.unboundedRegularRationalRowRectangles_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unboundedRegularRationalRowRectangles_iff_RH

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
