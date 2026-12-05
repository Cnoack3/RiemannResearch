import RiemannResearch.Analysis.ReflectedPrimeRowTrace
import RiemannResearch.Analysis.LandauPrimeCountingWindow
import RiemannResearch.Analysis.ReciprocalHeightExclusion
import RiemannResearch.Analysis.XiEvenGridZeroWindow

/-!
# Complete signed Landau rectangles for the central reflected row

After dividing the middle m cells by m, the reflected row trace over a fixed
positive-height prefix is the mean of the real parts of the corresponding
marked arithmetic prefixes. Those prefixes use the full signed rectangle
at frequency log p, with the upper endpoint approached from the right.
This preserves every occurrence even if several zeros have the queried
ordinate. The averaging over primes commutes with the finite residue sum.

The cofinal bound on these complete arithmetic contours, for each fixed
upper height and simultaneously for all rows, remains open. The theorem
below identifies it exactly with RH. For the rectangle convention and
the right-hand limit see LandauPrimeCountingWindow. The explicit-formula
method uses Ford and Zaharescu, Lemma 1, https://arxiv.org/abs/math/0405459.
-/

noncomputable section
open Zeta23
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ZeroOrdinate ActualZeroOrdinate PrimeCountingWindow

/-- A finite average of complete signed rectangles. Each upper boundary
is interpreted from the right. -/
def reflectedPrimeRowContour (A H : ℝ) (n : ℕ) (j : Fin n) : ℝ :=
  (∑ r ∈ Finset.range (n^3), (markedPrimePrefix A H (logCell (n^3) j (n^3+r))).re) /
    (n^3 : ℕ)

private theorem prefix_eq_central_cell {A : ℝ} (hA : 0 < A) (hb : ActualZeroOrdinate.cutoff A = ∅)
    (H : ℝ) (m j r : ℕ) :
    (markedPrimePrefix A H (logCell m j (m+r))).re = realSum H (reflectedCentralCell m j r) := by
  rw [markedPrimePrefix_eq_landauSum hA hb, landauSum_eq_cosh, ActualZeroOrdinate.sum, Complex.re_sum]
  unfold realSum
  apply Finset.sum_congr rfl
  intro ρ _
  simp [reflectedCentralCell, phase, Complex.mul_re, Complex.exp_re, mul_comm, -Complex.ofReal_cosh]

theorem reflectedPrimeRowContour_eq_trace {A : ℝ} (hA : 0 < A)
    (hb : ActualZeroOrdinate.cutoff A = ∅) (H : ℝ) (n : ℕ) (j : Fin n) :
    reflectedPrimeRowContour A H n j = reflectedPrimeRowTrace H n j := by
  unfold reflectedPrimeRowContour
  simp_rw [prefix_eq_central_cell hA hb]
  unfold reflectedPrimeRowTrace realSum reflectedCentralMean
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [← Finset.mul_sum, mul_div_assoc]

/-- The contour input involves a fixed height, growing prime arrays,
and a one-sided upper bound at arbitrarily large row counts. -/
def CofinalReflectedRowContourBound (A : ℝ) : Prop :=
  ∀ H : ℝ, 0 < H → ∃ B : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∀ j : Fin n, reflectedPrimeRowContour A H n j ≤ B

theorem cofinalReflectedRowContourBound_iff_RH {A : ℝ} (hA : 0 < A)
    (hb : ActualZeroOrdinate.cutoff A = ∅) :
    CofinalReflectedRowContourBound A ↔ RiemannHypothesis := by
  unfold CofinalReflectedRowContourBound
  simp_rw [reflectedPrimeRowContour_eq_trace hA hb]
  exact cofinalReflectedRowTraceBound_iff_RH

/-- Fixing the lower edge at one leaves no free parameter in the criterion. -/
theorem cofinalReflectedRowContourOne_iff_RH :
    CofinalReflectedRowContourBound 1 ↔ RiemannHypothesis :=
  cofinalReflectedRowContourBound_iff_RH (by norm_num) ActualZeroReciprocalConstant.cutoff_one_empty

/-- The verified critical window gives a uniform signed contour bound through
height 20.14, for every row of every cubic prime array. -/
theorem reflectedPrimeRowContourOne_le_count_through_1007_div_50 {H : ℝ} (hH : H ≤ 1007 / 50)
    {n : ℕ} (j : Fin n) :
    reflectedPrimeRowContour 1 H n j ≤ (Ncount 0 H : ℝ) := by
  rw [reflectedPrimeRowContour_eq_trace (by norm_num : (0:ℝ) < 1)
    ActualZeroReciprocalConstant.cutoff_one_empty]
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  unfold reflectedPrimeRowTrace
  rw [← realSum_one H]
  apply realSum_mono
  intro ρ hρ
  obtain ⟨hz,hpos,hheight⟩ := mem_cutoff.mp hρ
  have hhi : |ρ.im| ≤ 1007 / 50 := by rw [abs_of_pos hpos]; exact hheight.trans hH
  have hc : ρ.re = 1/2 := (XiEvenGridZeroWindow.simple_critical_through_1007_div_50 ⟨ρ,hz⟩ hhi).2
  exact (abs_le.mp (reflectedCentralMean_critical (m := n^3) (j := j.val) (by positivity) hc)).2

#print axioms reflectedPrimeRowContour_eq_trace
#print axioms cofinalReflectedRowContourBound_iff_RH
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.cofinalReflectedRowContourOne_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cofinalReflectedRowContourOne_iff_RH
#print axioms reflectedPrimeRowContourOne_le_count_through_1007_div_50

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
