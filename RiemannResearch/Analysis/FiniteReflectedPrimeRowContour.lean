import RiemannResearch.Analysis.FiniteMarkedPrimePrefix
import RiemannResearch.Analysis.ReflectedFixedRowContour
import RiemannResearch.Analysis.ReflectedPassageGrowth

/-!
# The signed row criterion with a finite right edge

Use the last included prime Q in the cubic array and truncate the upward
vertical prime-power series at Q² for every frequency log p. The signed
error in the normalized row mean is the mean of the omitted signed tails.
The bound from FiniteMarkedPrimePrefix tends to zero uniformly in all rows
and both heights. The other three edges remain exact. In particular the
result is a truncation theorem for the complete rectangle, rather than a
bound on any one edge in isolation.

The theorem preserves the order of quantifiers in ReflectedFixedRowContour.
Fix the height before seeking an upper bound over all rows at unbounded
row counts. Proving that bound on unbounded heights would give RH, and
remains open. The signed identity derives from the rectangle convention
in LandauPrimeCountingWindow. For the method see Ford–Zaharescu,
Lemma 1, https://arxiv.org/abs/math/0405459.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualInfinitePrimeTorus PrimeCountingWindow

/-- Q is the last included prime when n is positive. -/
def lastRowPrime (n : ℕ) : ℕ := orderedPrime ((n-1)*(3*n^3)+(3*n^3-1))

theorem lastRowPrime_ge_two (n : ℕ) : 2 ≤ lastRowPrime n :=
  (orderedPrime _).property.two_le

theorem log_lastRowPrime (n : ℕ) : Real.log (lastRowPrime n) = lastLog n := rfl

/-- Common signed amplitude error radius for every row and endpoint height. -/
def rowContourRadius (n : ℕ) : ℝ := markedPrefixRadius (lastRowPrime n)

theorem rowContourRadius_tendsto_zero : Tendsto rowContourRadius atTop (𝓝 0) := by
  have hlim := lastLog_tendsto_atTop.const_div_atTop (2*(Real.log 4+4)/Real.pi)
  refine squeeze_zero (fun n => markedPrefixRadius_nonneg (lastRowPrime_ge_two n)) ?_ hlim
  intro n
  have hp := lastLog_pos n
  have h4 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  have he : Real.exp (-lastLog n / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  change (2*(Real.log 4+4)/Real.pi) * Real.exp (-lastLog n/2) / lastLog n ≤ _
  exact div_le_div_of_nonneg_right (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he
      (show 0 ≤ 2*(Real.log 4+4)/Real.pi by positivity)) hp.le

/-- Same complete contour at every middle-cell prime, with the upward
vertical truncated inclusively at Q². -/
def finiteReflectedPrimeRowContour (A H : ℝ) (n : ℕ) (j : Fin n) : ℝ :=
  (∑ r ∈ Finset.range (n^3),
    (finiteMarkedPrimePrefix ((lastRowPrime n)^2) A H (logCell (n^3) j (n^3+r))).re) / (n^3 : ℕ)

/-- The actual signed remainder, before taking its norm. -/
def reflectedPrimeRowTail (A H : ℝ) (n : ℕ) (j : Fin n) : ℝ :=
  (∑ r ∈ Finset.range (n^3),
    (if H < A then 0 else
      markedPrimeTail ((lastRowPrime n)^2) A H (logCell (n^3) j (n^3+r))).re) / (n^3 : ℕ)

private theorem central_le_log_lastRowPrime {n : ℕ} (j : Fin n) {r : ℕ} (hr : r < n^3) :
    logCell (n^3) j (n^3+r) ≤ Real.log (lastRowPrime n) := by
  rw [log_lastRowPrime]
  exact row_le_lastLog j (by omega)

theorem reflectedPrimeRowContour_sub_finite {A : ℝ} (hA : 0 < A)
    (hb : ActualZeroOrdinate.cutoff A = ∅) (H : ℝ) (n : ℕ) (j : Fin n) :
    reflectedPrimeRowContour A H n j - finiteReflectedPrimeRowContour A H n j =
      reflectedPrimeRowTail A H n j := by
  unfold reflectedPrimeRowContour finiteReflectedPrimeRowContour reflectedPrimeRowTail
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  rw [← Complex.sub_re]
  exact congrArg Complex.re (markedPrimePrefix_sub_finite (lastRowPrime_ge_two n) le_rfl
    (central_le_log_lastRowPrime j (Finset.mem_range.mp hr)) hA hb H)

theorem abs_reflectedPrimeRowContour_sub_finite {A : ℝ} (hA : 0 < A)
    (hb : ActualZeroOrdinate.cutoff A = ∅) (H : ℝ) (n : ℕ) (j : Fin n) :
    |reflectedPrimeRowContour A H n j - finiteReflectedPrimeRowContour A H n j| ≤
      rowContourRadius n := by
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  have hpos : 0 < ((n^3 : ℕ) : ℝ) := by positivity
  let f := fun r : ℕ => (markedPrimePrefix A H (logCell (n^3) j (n^3+r))).re -
    (finiteMarkedPrimePrefix ((lastRowPrime n)^2) A H (logCell (n^3) j (n^3+r))).re
  unfold reflectedPrimeRowContour finiteReflectedPrimeRowContour
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hpos]
  apply (div_le_iff₀ hpos).mpr
  calc
    |∑ r ∈ Finset.range (n^3), f r| ≤ ∑ r ∈ Finset.range (n^3), |f r| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Finset.range (n^3), rowContourRadius n := by
      apply Finset.sum_le_sum
      intro r hr
      unfold f
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans
        (norm_markedPrimePrefix_sub_finite (lastRowPrime_ge_two n)
          (central_le_log_lastRowPrime j (Finset.mem_range.mp hr)) hA hb H)
    _ = _ := by simp [mul_comm]

/-- The cutoff Q² and tolerance are independent of the fixed or varying height. -/
theorem eventually_reflectedPrimeRowContour_sub_finite_lt {A : ℝ} (hA : 0 < A)
    (hb : ActualZeroOrdinate.cutoff A = ∅) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (H : ℝ) (j : Fin n),
      |reflectedPrimeRowContour A H n j - finiteReflectedPrimeRowContour A H n j| < ε := by
  filter_upwards [rowContourRadius_tendsto_zero.eventually (eventually_lt_nhds hε)] with n hr H j
  exact (abs_reflectedPrimeRowContour_sub_finite hA hb H n j).trans_lt hr

theorem fixedFiniteReflectedRowBound_iff_complete {A : ℝ} (hA : 0 < A)
    (hb : ActualZeroOrdinate.cutoff A = ∅) (H : ℝ) :
    FixedCofinalRowBound (finiteReflectedPrimeRowContour A H) ↔
      FixedCofinalRowBound (reflectedPrimeRowContour A H) := by
  symm
  apply fixedCofinalRowBound_congr
  refine ⟨1, ?_⟩
  filter_upwards [eventually_reflectedPrimeRowContour_sub_finite_lt hA hb one_pos] with n hn j
  exact (hn H j).le

theorem fixedFiniteReflectedRowBound_iff_critical {A : ℝ} (hA : 0 < A)
    (hb : ActualZeroOrdinate.cutoff A = ∅) (H : ℝ) :
    FixedCofinalRowBound (finiteReflectedPrimeRowContour A H) ↔
      ∀ ρ ∈ ActualZeroOrdinate.cutoff H, ρ.re = 1/2 :=
  (fixedFiniteReflectedRowBound_iff_complete hA hb H).trans
    (fixedReflectedRowContourBound_iff_critical hA hb H)

theorem unboundedFiniteReflectedRowContourOne_iff_RH :
    (∀ H : ℝ, ∃ T : ℝ, H ≤ T ∧ FixedCofinalRowBound (finiteReflectedPrimeRowContour 1 T)) ↔
      RiemannHypothesis := by
  simp_rw [fixedFiniteReflectedRowBound_iff_complete (by norm_num : (0:ℝ) < 1)
    ActualZeroReciprocalConstant.cutoff_one_empty]
  exact unboundedReflectedRowContourOne_iff_RH

/-- An unconditional bound for all finite row readings through height 20.14. -/
theorem finiteReflectedPrimeRowContourOne_le_count_add_radius_through_1007_div_50
    {H : ℝ} (hH : H ≤ 1007/50) {n : ℕ} (j : Fin n) :
    finiteReflectedPrimeRowContour 1 H n j ≤ (Ncount 0 H : ℝ) + rowContourRadius n := by
  have hc := reflectedPrimeRowContourOne_le_count_through_1007_div_50 hH j
  have hr := (abs_le.mp (abs_reflectedPrimeRowContour_sub_finite
    (by norm_num : (0:ℝ)<1) ActualZeroReciprocalConstant.cutoff_one_empty H n j)).1
  linarith

#print axioms reflectedPrimeRowContour_sub_finite
#print axioms eventually_reflectedPrimeRowContour_sub_finite_lt
#print axioms fixedFiniteReflectedRowBound_iff_critical
#print axioms unboundedFiniteReflectedRowContourOne_iff_RH
#print axioms finiteReflectedPrimeRowContourOne_le_count_add_radius_through_1007_div_50

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
