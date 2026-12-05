import RiemannResearch.Analysis.FiniteReflectedPrimeRowContour
import RiemannResearch.Analysis.ReflectedRowContourDiagonal

/-!
# A dyadic comparison with the same truncated right edge at both frequencies

Each row is averaged at its cell frequencies log p and compared with the
zero-frequency reading on the same contour. The right edges of both
readings are cut at Q², for Q the last included prime of the array.
All other edges retain their exact signs and values. The inclusive upper
limit is taken at each dyadic test height. At each level K the table
uses row count 2^K and heights 2^k for 0 ≤ k ≤ K. Its tolerance can be
any prescribed positive constant. The error is uniform even over all
real heights, so no additional condition on the height schedule enters.

The signed comparison for the actual finite right edges and the three
remaining exact edges at unbounded levels is open. The result adapts
the approximation theorem in ReflectedRowContourDiagonal.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open PrimeCountingWindow

/-- Finite right-edge signed difference on the row and on its reference. -/
def finiteSignedRowResidual (H : ℝ) (n : ℕ) (j : Fin n) : ℝ :=
  finiteReflectedPrimeRowContour 1 H n j -
    (finiteMarkedPrimePrefix ((lastRowPrime n)^2) 1 H 0).re

/-- Exact signed tail at both frequencies. -/
theorem signedRowResidual_sub_finite (H : ℝ) (n : ℕ) (j : Fin n) :
    signedRowResidual H n j - finiteSignedRowResidual H n j =
      reflectedPrimeRowTail 1 H n j -
        (if H < 1 then 0 else markedPrimeTail ((lastRowPrime n)^2) 1 H 0).re := by
  have hb := ActualZeroReciprocalConstant.cutoff_one_empty
  have hA : (0:ℝ) < 1 := by norm_num
  have hu : (0:ℝ) ≤ Real.log (lastRowPrime n) := (lastLog_pos n).le
  have h := congrArg Complex.re
    (markedPrimePrefix_sub_finite (lastRowPrime_ge_two n) le_rfl hu hA hb H)
  rw [Complex.sub_re, markedPrimePrefix_zero hA hb, Complex.ofReal_re] at h
  have hr := reflectedPrimeRowContour_sub_finite hA hb H n j
  unfold signedRowResidual finiteSignedRowResidual
  linarith only [h, hr]

theorem abs_finiteSignedRowResidual_sub_complete (H : ℝ) (n : ℕ) (j : Fin n) :
    |finiteSignedRowResidual H n j - signedRowResidual H n j| ≤ 2*rowContourRadius n := by
  have hb := ActualZeroReciprocalConstant.cutoff_one_empty
  have hA : (0:ℝ) < 1 := by norm_num
  have hu : (0:ℝ) ≤ Real.log (lastRowPrime n) := (lastLog_pos n).le
  have h := (Complex.abs_re_le_norm _).trans
    (norm_markedPrimePrefix_sub_finite (lastRowPrime_ge_two n) hu hA hb H)
  rw [Complex.sub_re, markedPrimePrefix_zero hA hb, Complex.ofReal_re] at h
  change |_ - _| ≤ rowContourRadius n at h
  have hr := abs_reflectedPrimeRowContour_sub_finite hA hb H n j
  rw [abs_le] at h hr ⊢
  unfold finiteSignedRowResidual signedRowResidual
  constructor <;> linarith only [h.1,h.2,hr.1,hr.2]

theorem cofinalFiniteDyadicRowTable_iff_RH {ε : ℝ} (hε : 0 < ε) :
    CofinalDyadicRowTable finiteSignedRowResidual ε ↔ RiemannHypothesis := by
  apply cofinalDyadicRowTable_approx_iff_RH
  have hlim : Tendsto (fun n => 2 * rowContourRadius n) atTop (𝓝 0) := by
    simpa using rowContourRadius_tendsto_zero.const_mul 2
  filter_upwards [hlim.eventually (eventually_lt_nhds hε)] with n hr H j
  exact (abs_finiteSignedRowResidual_sub_complete H n j).trans hr.le

/-- The actual enclosure at level K. No free tolerance is needed. -/
def finiteRowCertificate (K : ℕ) : Prop :=
  DyadicRowTable finiteSignedRowResidual (2 * rowContourRadius (2^K)) K

theorem finiteRowCertificate_of_RH (h : RiemannHypothesis) (K : ℕ) :
    finiteRowCertificate K := by
  intro k _ j
  have h₁ := (abs_le.mp (abs_finiteSignedRowResidual_sub_complete ((2:ℝ)^k) (2^K) j)).2
  have h₂ := signedRowResidual_nonpos_of_RH h ((2:ℝ)^k) (2^K) j
  linarith only [h₁,h₂]

/-- The table may use its own shrinking error bound. Under RH every level passes,
and an unbounded sequence of passing levels already suffices. -/
theorem cofinalFiniteRowCertificate_iff_RH :
    (∀ L : ℕ, ∃ K : ℕ, L ≤ K ∧ finiteRowCertificate K) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply (cofinalFiniteDyadicRowTable_iff_RH (by norm_num : (0:ℝ)<1)).mp
    obtain ⟨N,hN⟩ := eventually_atTop.1
      (rowContourRadius_tendsto_zero.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)))
    intro L
    obtain ⟨K,hK,hcert⟩ := h (max L N)
    have hsmall := hN (2^K) (((le_max_right L N).trans hK).trans (rowLevel_lt_two_pow K).le)
    refine ⟨K, (le_max_left L N).trans hK, ?_⟩
    intro k hk j
    exact (hcert k hk j).trans (by linarith only [hsmall])
  · exact fun h L => ⟨L, le_rfl, finiteRowCertificate_of_RH h L⟩

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.cofinalFiniteRowCertificate_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cofinalFiniteRowCertificate_iff_RH
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.signedRowResidual_sub_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signedRowResidual_sub_finite
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.cofinalFiniteDyadicRowTable_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cofinalFiniteDyadicRowTable_iff_RH

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
