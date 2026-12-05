import RiemannResearch.Analysis.ReflectedRowTraceGrowth
import RiemannResearch.Analysis.ReflectedPrimeRowContour

/-!
# A signed contour criterion for each individual height

Let H be fixed. The complete signed contour for each prime in the central
third of a row is evaluated with the inclusive upper height H. The average
over that third is reflectedPrimeRowContour. A one-sided upper bound shared
by all rows at arbitrarily large array sizes is equivalent to every zero
with 0 < Im ρ ≤ H lying on the critical line. Both the bound and the
subsequence may depend on H. If the condition holds at unbounded heights,
then RH follows. Conversely, RH bounds every row by the multiplicity count.

The geometric input is simultaneous phase recurrence on the finite prefix.
ReflectedRowTraceGrowth combines this with the PNT row spacing estimate.
ReflectedPrimeRowContour proves the complete signed identity by the
residue theorem with a right limit at the upper edge. The uniform bound for
an unbounded family of heights is open. The results below identify it
exactly and allow approximations with bounded errors for each fixed H.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate ActualZeroCollisionCertificate

/-- A common upper bound for all rows at arbitrarily large sizes. -/
def FixedCofinalRowBound (f : (n : ℕ) → Fin n → ℝ) : Prop :=
  ∃ B : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ j : Fin n, f n j ≤ B

theorem FixedCofinalRowBound.of_eventually_le_add {f g : (n : ℕ) → Fin n → ℝ}
    (hf : FixedCofinalRowBound f) {C : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, ∀ j : Fin n, g n j ≤ f n j + C) :
    FixedCofinalRowBound g := by
  obtain ⟨B,hB⟩ := hf
  obtain ⟨N₀,hN⟩ := eventually_atTop.1 h
  refine ⟨B+C, fun N => ?_⟩
  obtain ⟨n,hn,hj⟩ := hB (max N N₀)
  refine ⟨n, (le_max_left _ _).trans hn, fun j => ?_⟩
  exact (hN n ((le_max_right _ _).trans hn) j).trans (by linarith only [hj j])

/-- An eventual error bound over all rows preserves the cofinal criterion.
The bound can depend on the chosen height. -/
theorem fixedCofinalRowBound_congr {f g : (n : ℕ) → Fin n → ℝ}
    (h : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ j : Fin n, |f n j - g n j| ≤ C) :
    FixedCofinalRowBound f ↔ FixedCofinalRowBound g := by
  obtain ⟨C,hC⟩ := h
  constructor
  · intro hf
    apply hf.of_eventually_le_add (C := C)
    filter_upwards [hC] with n hn j
    linarith only [(abs_le.mp (hn j)).1]
  · intro hg
    apply hg.of_eventually_le_add (C := C)
    filter_upwards [hC] with n hn j
    linarith only [(abs_le.mp (hn j)).2]

/-- Local signed contour criterion with an arbitrary zero-free lower edge. -/
theorem fixedReflectedRowContourBound_iff_critical {A : ℝ} (hA : 0 < A)
    (hb : ActualZeroOrdinate.cutoff A = ∅) (H : ℝ) :
    FixedCofinalRowBound (reflectedPrimeRowContour A H) ↔
      ∀ ρ ∈ ActualZeroOrdinate.cutoff H, ρ.re = 1/2 := by
  unfold FixedCofinalRowBound
  simp_rw [reflectedPrimeRowContour_eq_trace hA hb]
  exact fixedReflectedRowTraceBound_iff_critical H

/-- The explicit lower edge one is zero-free. -/
theorem fixedReflectedRowContourOne_iff_critical (H : ℝ) :
    FixedCofinalRowBound (reflectedPrimeRowContour 1 H) ↔
      ∀ ρ ∈ ActualZeroOrdinate.cutoff H, ρ.re = 1/2 :=
  fixedReflectedRowContourBound_iff_critical (by norm_num)
    ActualZeroReciprocalConstant.cutoff_one_empty H

/-- The maximum of one and all signed row contour averages in this array. -/
def reflectedRowContourMax (A H : ℝ) (n : ℕ) : ℝ :=
  (insert 1 (Finset.univ.image (reflectedPrimeRowContour A H n))).max'
    ⟨1, Finset.mem_insert_self _ _⟩

theorem reflectedRowContourMax_eq {A : ℝ} (hA : 0 < A)
    (hb : ActualZeroOrdinate.cutoff A = ∅) (H : ℝ) (n : ℕ) :
    reflectedRowContourMax A H n = reflectedRowTraceMax H n := by
  have he : reflectedPrimeRowContour A H n = reflectedPrimeRowTrace H n :=
    funext (reflectedPrimeRowContour_eq_trace hA hb H n)
  simp only [reflectedRowContourMax, he]
  rfl

/-- The growth exponent of the signed contour maximum at any one fixed height
is the largest horizontal displacement in its inclusive prefix. -/
theorem reflectedRowContourMax_log_growth (H : ℝ) :
    Tendsto (fun n : ℕ => Real.log (reflectedRowContourMax 1 H n) / lastLog n)
      atTop (𝓝 (fixedPrefixDisplacement H)) := by
  simp_rw [reflectedRowContourMax_eq (by norm_num : (0:ℝ) < 1)
    ActualZeroReciprocalConstant.cutoff_one_empty]
  exact reflectedRowTraceMax_log_growth H

theorem unboundedCriticalPrefixes_iff_RH :
    (∀ H : ℝ, ∃ T : ℝ, H ≤ T ∧
      ∀ ρ ∈ ActualZeroOrdinate.cutoff T, ρ.re = 1/2) ↔ RiemannHypothesis := by
  have he : (∀ T : ℝ, ∀ ρ ∈ ActualZeroOrdinate.cutoff T, ρ.re = 1/2) ↔ RiemannHypothesis :=
    MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
      MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH
  constructor
  · intro h
    apply he.mp
    intro H ρ hρ
    obtain ⟨T,hT,hcrit⟩ := h H
    obtain ⟨hz,hp,hh⟩ := mem_cutoff.mp hρ
    exact hcrit ρ (mem_cutoff.mpr ⟨hz,hp,hh.trans hT⟩)
  · exact fun h H => ⟨H,le_rfl,he.mpr h H⟩

/-- It suffices to obtain fixed-height contour bounds for an unbounded set
of heights. The sizes selected for distinct heights can be unrelated. -/
theorem unboundedReflectedRowContourOne_iff_RH :
    (∀ H : ℝ, ∃ T : ℝ, H ≤ T ∧ FixedCofinalRowBound (reflectedPrimeRowContour 1 T)) ↔
      RiemannHypothesis := by
  simp_rw [fixedReflectedRowContourOne_iff_critical]
  exact unboundedCriticalPrefixes_iff_RH

theorem cofinalSetReflectedRowContourOne_iff_RH (S : Set ℝ)
    (hS : ∀ H : ℝ, ∃ T ∈ S, H ≤ T) :
    (∀ H ∈ S, FixedCofinalRowBound (reflectedPrimeRowContour 1 H)) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply unboundedReflectedRowContourOne_iff_RH.mp
    intro H
    obtain ⟨T,hT,hle⟩ := hS H
    exact ⟨T, hle, h T hT⟩
  · intro h H _
    refine ⟨(Ncount 0 H : ℝ), fun N => ⟨N,le_rfl,fun j => ?_⟩⟩
    rw [reflectedPrimeRowContour_eq_trace (by norm_num : (0:ℝ) < 1)
      ActualZeroReciprocalConstant.cutoff_one_empty]
    exact reflectedPrimeRowTrace_le_count h H j

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.fixedReflectedRowContourOne_iff_critical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedReflectedRowContourOne_iff_critical
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.unboundedReflectedRowContourOne_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unboundedReflectedRowContourOne_iff_RH

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
