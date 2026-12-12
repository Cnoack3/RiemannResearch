import RiemannResearch.Analysis.CriticalGapBlockRounding
import RiemannResearch.Analysis.InverseLogAnchoredGapTests
import RiemannResearch.Analysis.CriticalOrdinateLag
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.ActualPrimeChronologicalJointLaw
import RiemannResearch.Analysis.ActualPrimeGapBlocks
import RiemannResearch.Analysis.ActualThreePrimeAdjacentGaps
import RiemannResearch.Analysis.OrdinateLagPhase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact limiting worst-case error for a block of consecutive gaps

The sum of the gaps bounds the absolute phase error in each row.
Compare the chord subtended by that error with the chord subtended by
half the limiting span, capped at a semicircle. A constant target order
in the zero cell attains the limiting upper bound.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.InverseLogAnchoredGapTests
open ActualZeroOrdinate ActualInfinitePrimeTorus OrdinateLagPhase

/-- Chord at half the limiting scaled span, capped at the diameter. -/
def limitingChord (c : ℝ) : ℝ := 2 * Real.sin (Real.pi * min c 1 / 2)

private theorem phase_chord_sq (x y : ℝ) :
    ‖OrdinateLagPhase.phase 1 x - OrdinateLagPhase.phase 1 y‖ ^ 2 =
      2 - 2 * Real.cos (x - y) := by
  have he : OrdinateLagPhase.phase 1 x - OrdinateLagPhase.phase 1 y =
      OrdinateLagPhase.phase 1 y * (OrdinateLagPhase.phase 1 (x - y) - 1) := by
    unfold OrdinateLagPhase.phase
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [he, norm_mul, OrdinateLagPhase.norm_phase, one_mul,
    Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    OrdinateLagPhase.phase, one_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  nlinarith [Real.sin_sq_add_cos_sq (x - y)]

private theorem chord_identity {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ Real.pi) :
    ‖OrdinateLagPhase.phase 1 t - OrdinateLagPhase.phase 1 0‖ =
      2 * Real.sin (t / 2) := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ t / 2 by positivity)
    (by linarith)
  have h := phase_chord_sq t 0
  rw [sub_zero] at h
  have hcos := Real.cos_two_mul' (t / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hcos
  nlinarith [norm_nonneg (OrdinateLagPhase.phase 1 t - OrdinateLagPhase.phase 1 0),
    Real.sin_sq_add_cos_sq (t / 2)]

private theorem phase_chord_bound {c X x y : ℝ} (hc : 0 ≤ c) (hxy : |x - y| ≤ X / 2) :
    ‖OrdinateLagPhase.phase 1 x - OrdinateLagPhase.phase 1 y‖ ≤
      limitingChord c + |X - 2 * Real.pi * c| / 2 := by
  rcases le_total 1 c with hc' | hc'
  · rw [limitingChord, min_eq_right hc', mul_one, Real.sin_pi_div_two]
    have h := norm_sub_le (OrdinateLagPhase.phase 1 x) (OrdinateLagPhase.phase 1 y)
    rw [OrdinateLagPhase.norm_phase, OrdinateLagPhase.norm_phase] at h
    linarith [abs_nonneg (X - 2 * Real.pi * c)]
  have hp : Real.pi * c ≤ Real.pi := mul_le_of_le_one_right Real.pi_pos.le hc'
  rw [limitingChord, min_eq_left hc', ← chord_identity (by positivity) hp]
  have he : ‖OrdinateLagPhase.phase 1 x - OrdinateLagPhase.phase 1 y‖ =
      ‖OrdinateLagPhase.phase 1 |x - y| - OrdinateLagPhase.phase 1 0‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [phase_chord_sq, phase_chord_sq, sub_zero, Real.cos_abs]
  rw [he]
  rcases le_total |x - y| (Real.pi * c) with h | h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [phase_chord_sq, phase_chord_sq, sub_zero, sub_zero]
    linarith [Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hp h]
  · have htri := dist_triangle (OrdinateLagPhase.phase 1 |x - y|)
      (OrdinateLagPhase.phase 1 (Real.pi * c)) (OrdinateLagPhase.phase 1 0)
    simp only [dist_eq_norm] at htri
    apply htri.trans
    rw [add_comm]
    apply add_le_add le_rfl
    apply (OrdinateLagPhase.phase_norm_sub_le _ _ _).trans
    rw [abs_one, one_mul, abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [le_abs_self (X - 2 * Real.pi * c)]

/-- The exact norm of the error for prescribed test frequencies. -/
def blockRoundingError {d : ℕ} (T : ℝ) (ξ : Fin d → ℝ) : ℝ :=
  ‖roundedRatioBlock T ξ - gapBlockTransform T
    (fun r => Real.log T / (2 * Real.pi) * ξ r)‖

def worstBlockRoundingError (T : ℝ) (d : ℕ) : ℝ :=
  sSup (Set.range (fun ξ : Fin d → ℝ => blockRoundingError T ξ))

private theorem row_chord_bound {c T : ℝ} (hc : 0 ≤ c)
    {d : ℕ} (j : ℕ) (u v : Fin d → ℝ) (huv : ∀ i, |u i - v i| ≤ (Real.log T)⁻¹ / 2) :
    ‖OrdinateLagPhase.phase 1 (∑ r, u r * cutoffGap T (j + r.val)) -
      OrdinateLagPhase.phase 1 (∑ r, v r * cutoffGap T (j + r.val))‖ ≤
      limitingChord c + |(Real.log T)⁻¹ *
        (cutoffOrdinate T (j + d) - cutoffOrdinate T j) - 2 * Real.pi * c| / 2 := by
  apply phase_chord_bound hc
  calc
    _ = |∑ r, (u r - v r) * cutoffGap T (j + r.val)| := by
      simp only [sub_mul, Finset.sum_sub_distrib]
    _ ≤ ∑ r, |(u r - v r) * cutoffGap T (j + r.val)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : Fin d, (Real.log T)⁻¹ / 2 * cutoffGap T (j + r.val) := by
      apply Finset.sum_le_sum
      intro r _
      rw [abs_mul, abs_of_nonneg (cutoffGap_nonneg T _)]
      exact mul_le_mul_of_nonneg_right (huv r) (cutoffGap_nonneg T _)
    _ = _ := by rw [← Finset.mul_sum, sum_consecutive_cutoffGap]; ring

/-- The finite error keeps the valid-start fraction and the mean absolute
span deviation explicitly. It holds for every frequency vector. -/
theorem blockRoundingError_le {c T : ℝ} (hc : 0 ≤ c) (ht : 1 < T)
    {d : ℕ} (ξ : Fin d → ℝ) :
    blockRoundingError T ξ ≤ validFraction T d * limitingChord c +
      ((∑ j ∈ Finset.range (Ncount 0 T - d),
        |(Real.log T)⁻¹ * (cutoffOrdinate T (j + d) - cutoffOrdinate T j) -
          2 * Real.pi * c|) / (Ncount 0 T : ℝ)) / 2 := by
  let v : Fin d → ℝ := fun r => Real.log T / (2 * Real.pi) * ξ r
  let u : Fin d → ℝ := fun r =>
    (roundedOrder (Real.log T)⁻¹ (v r) : ℝ) * (Real.log T)⁻¹
  have huv : ∀ i, |u i - v i| ≤ (Real.log T)⁻¹ / 2 :=
    fun i => roundedOrder_error (inv_pos.mpr (Real.log_pos ht)) (v i)
  rw [blockRoundingError, roundedRatioBlock, ratioBlock_eq_gapBlockTransform]
  change ‖gapBlockTransform T u - gapBlockTransform T v‖ ≤ _
  unfold gapBlockTransform
  rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast]
  apply (div_le_div_of_nonneg_right ((_root_.norm_sum_le _ _).trans
    (Finset.sum_le_sum (fun j _ => row_chord_bound hc j u v huv)))
    (Nat.cast_nonneg _)).trans_eq
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.sum_div, validFraction]
  ring

private theorem range_bounded {T : ℝ} (ht : 1 < T) (d : ℕ) :
    BddAbove (Set.range (fun ξ : Fin d → ℝ => blockRoundingError T ξ)) := by
  refine ⟨((d : ℝ) * ((Real.log T)⁻¹ / 2)) * (T / (Ncount 0 T : ℝ)), ?_⟩
  rintro _ ⟨ξ, rfl⟩
  exact roundedRatioBlock_error ht ξ

/-- A common target in the zero rounding cell realizes the limiting chord. -/
private theorem chord_witness {c : ℝ} (hc : 0 ≤ c) :
    ∃ a : ℝ, -(1 / 2) ≤ a ∧ a < 1 / 2 ∧
      ‖1 - OrdinateLagPhase.phase a (2 * Real.pi * c)‖ = limitingChord c := by
  have hw : ∃ a : ℝ, -(1 / 2) ≤ a ∧ a < 1 / 2 ∧
      a * (2 * Real.pi * c) = -(Real.pi * min c 1) := by
    rcases le_total c 1 with h | h
    · refine ⟨-(1 / 2), le_rfl, by norm_num, ?_⟩
      rw [min_eq_left h]
      ring
    · have hp : 0 < c := zero_lt_one.trans_le h
      refine ⟨-(1 / 2) / c, ?_, ?_, ?_⟩
      · rw [le_div_iff₀ hp]
        linarith
      · rw [div_lt_iff₀ hp]
        linarith
      · rw [min_eq_right h]
        field_simp
  obtain ⟨a, ha, ha', he⟩ := hw
  refine ⟨a, ha, ha', ?_⟩
  let t := Real.pi * min c 1
  have ht : 0 ≤ t := mul_nonneg Real.pi_pos.le (le_min hc zero_le_one)
  have ht' : t ≤ Real.pi := mul_le_of_le_one_right Real.pi_pos.le (min_le_right _ _)
  have hz : OrdinateLagPhase.phase 1 0 = 1 := by simp [OrdinateLagPhase.phase]
  have hx : OrdinateLagPhase.phase a (2 * Real.pi * c) = OrdinateLagPhase.phase 1 (-t) := by
    simp only [OrdinateLagPhase.phase, one_mul, he, t]
  change _ = 2 * Real.sin (t / 2)
  rw [hx, ← chord_identity ht ht']
  have heq : ‖OrdinateLagPhase.phase 1 0 - OrdinateLagPhase.phase 1 (-t)‖ =
      ‖OrdinateLagPhase.phase 1 t - OrdinateLagPhase.phase 1 0‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [phase_chord_sq, phase_chord_sq, sub_neg_eq_add, zero_add, sub_zero]
  simpa only [hz] using heq

/-- Exact worst-case asymptotic over the entire frequency space at length
d(T). For d(T)/log² T → c the limit is 2 sin(π min(c,1)/2). -/
theorem worstBlockRoundingError_tendsto {d : ℝ → ℕ} {c : ℝ}
    (hd : Tendsto (fun T => (d T : ℝ) / (Real.log T) ^ 2) atTop (𝓝 c)) :
    Tendsto (fun T => worstBlockRoundingError T (d T)) atTop (𝓝 (limitingChord c)) := by
  have hc : 0 ≤ c := ge_of_tendsto' hd (fun T => by positivity)
  obtain ⟨a, ha, ha', hw⟩ := chord_witness hc
  have hlow := (critical_rounding_defect hd ha ha').norm
  rw [hw] at hlow
  have hu := ((validFraction_of_log_sq_lag hd).mul_const (limitingChord c)).add
    ((critical_span_mean_abs_tendsto hd).div_const 2)
  rw [one_mul, zero_div, add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
    exact le_csSup (range_bounded ht (d T))
      ⟨(fun _ => 2 * Real.pi * a / (Real.log T) ^ 2), rfl⟩
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨ξ, rfl⟩
    exact blockRoundingError_le hc ht ξ

/-- info:
'RiemannResearch.Analysis.InverseLogAnchoredGapTests.worstBlockRoundingError_tendsto'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms worstBlockRoundingError_tendsto

end RiemannResearch.Analysis.InverseLogAnchoredGapTests
