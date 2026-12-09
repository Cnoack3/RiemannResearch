import RiemannResearch.Analysis.ReciprocalWeightedMarkedZeros
import RiemannResearch.Analysis.ActualZeroDiscrepancy
import RiemannResearch.Analysis.SignedMellinContourCurvature
import RiemannResearch.Analysis.ReciprocalMellinCutoffs
import RiemannResearch.Analysis.MarkedZetaZeros
import RiemannResearch.Analysis.MellinMarkedFredholm
import RiemannResearch.Analysis.ReflectedPassageEdgeTail

/-!
# Signed contour representation of reciprocal-weighted horizontal energy

The boundary term uses the right-continuous count, even at a zero ordinate.
The curvature inside the height integral uses the full signed Mellin residual.
No interchange of the height integral with a frequency limit is needed.
Source: the supplied Abel identity, combined with the repository's signed contour curvature.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ReciprocalWeightedZeros
open ActualZeroOrdinate LowFrequencyMellinPrimeDetector

private theorem sum_charge (T : ℝ) : ∑ c ∈ through T, charge c = horizontalEnergy T :=
  sum_through T (fun z => (z.re - 1 / 2) ^ 2)

private theorem sum_step {T t : ℝ} (ht : t ≤ T) (hg : RvM.GoodHeight t) :
    ∑ c ∈ through T, charge c * tailStep (height c) t =
      horizontalEnergy t * (2 / t ^ 3) := by
  classical
  have he : (through T).filter (fun c => height c < t) = through t := by
    ext c
    rw [Finset.mem_filter, mem_through, mem_through]
    have hne : height c ≠ t := hg c.1.1 (positive_zero_in_strip c.1.property.1 (height_pos c))
    exact ⟨fun h => h.2.le, fun h => ⟨h.trans ht, lt_of_le_of_ne h hne⟩⟩
  rw [← sum_charge, ← he, Finset.sum_mul, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : height c < t <;> simp [tailStep, Set.indicator, h]

/-- The exact finite Abel formula includes every copy at T, including when T is singular. -/
theorem weighted_abel {T : ℝ} (hT : 0 ≤ T) :
    prefixEnergy T = horizontalEnergy T / T ^ 2 +
      2 * ∫ t in 0..T, horizontalEnergy t / t ^ 3 := by
  rw [prefixEnergy, finite_abel hT (through T)
    (fun c hc => ⟨(height_pos c).le, mem_through.mp hc⟩), sum_charge,
    ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ActualZeroDiscrepancy.ae_goodHeight] with t hg h
  rw [uIoc_of_le hT] at h
  rw [sum_step h.2 hg]
  ring

/-- Quadratic frequency germ of the complete signed contour; the energy below A is zero. -/
def signedCurvature (A t : ℝ) : ℝ :=
  if t < A then 0 else limUnder (𝓝[≠] (0 : ℝ)) (fun u => 2 * contourResidual A t u / u ^ 2)

theorem signedCurvature_eq {A t : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hg : RvM.GoodHeight t) : signedCurvature A t = horizontalEnergy t := by
  by_cases h : t < A
  · have hsub := ActualZeroCoshMass.cutoff_subset_of_le h.le
    rw [hb] at hsub
    have he := Finset.subset_empty.mp hsub
    simp [signedCurvature, h, horizontalEnergy, realSum, he]
  · simp only [signedCurvature, if_neg h]
    exact (tendsto_contourResidual_curvature hA (le_of_not_gt h) hb hg).limUnder_eq

theorem weighted_abel_contour {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (hT : 0 ≤ T) :
    prefixEnergy T = horizontalEnergy T / T ^ 2 +
      2 * ∫ t in 0..T, signedCurvature A t / t ^ 3 := by
  rw [weighted_abel hT]
  congr 1
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ActualZeroDiscrepancy.ae_goodHeight] with t hg _
  rw [signedCurvature_eq hA hb hg]

private theorem boundary_tendsto :
    Tendsto (fun T : ℝ => horizontalEnergy T / T ^ 2) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  · exact Eventually.of_forall fun T => div_nonneg (horizontalEnergy_nonneg T) (sq_nonneg T)
  · have hc := eventually_count_le_log_of_lt
        (show 1 / (2 * Real.pi) < 1 from (div_lt_one (by positivity)).mpr (by linarith [Real.pi_gt_three]))
    filter_upwards [hc, eventually_gt_atTop (0:ℝ)] with T h ht
    have hH := horizontalEnergy_le_count T
    have hn : (0 : ℝ) ≤ Ncount 0 T := Nat.cast_nonneg _
    calc
      _ ≤ (T * Real.log T) / T ^ 2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg T)
      _ = _ := by
        change T * Real.log T / T ^ 2 = Real.log T / T
        field_simp [ht.ne'] <;> ring

/-- The improper integral of the signed contour curvature is W times the second moment. -/
theorem signed_contour_integral_tendsto {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) :
    Tendsto (fun T : ℝ => 2 * ∫ t in 0..T, signedCurvature A t / t ^ 3)
      atTop (𝓝 (W * energy)) := by
  have hp : Tendsto prefixEnergy atTop (𝓝 (W * energy)) := by
    rw [show W * energy = ∑' c, charge c * weight c by
      rw [energy_eq_tsum]; field_simp [W_pos.ne']]
    exact charge_summable.hasSum.comp tendsto_through
  have he : (fun T => prefixEnergy T - horizontalEnergy T / T ^ 2) =ᶠ[atTop]
      (fun T => 2 * ∫ t in 0..T, signedCurvature A t / t ^ 3) := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
    linarith [weighted_abel_contour hA hb hT]
  simpa only [sub_zero] using (hp.sub boundary_tendsto).congr' he

theorem energy_zero_iff_prescribed_certificate {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) :
    energy = 0 ↔ CofinalReciprocalCertificate A (fun T => ⌈T ^ 2 / Real.sqrt (Real.log T)⌉₊)
      (fun T => chebyshevTailFactor / Real.sqrt (Real.log T)) :=
  energy_zero_iff_RH.trans (cofinal_subquadratic_reciprocal_iff_RH hA hb).symm

/-- One regular finite prime score bounds the whole weighted energy with an omitted-mass error. -/
theorem energy_le_prescribed_and_tail {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hAT : A ≤ T) (hT : 2 ≤ T) (hg : RvM.GoodHeight T) :
    W * energy ≤ (4 / A ^ 2) *
      (truncatedReciprocalScore A T ⌈T ^ 2 / Real.sqrt (Real.log T)⌉₊ +
        chebyshevTailFactor / Real.sqrt (Real.log T)) + tailMass T / 4 := by
  have hw (c : PositiveCopies) : weight c ≤ 1 / A ^ 2 := by
    have h : A < height c := by
      by_contra! h
      have hm := mem_cutoff_iff_zeta.mpr ⟨c.1.property.1, height_pos c, h⟩
      rw [hb] at hm
      exact Finset.notMem_empty _ hm
    exact one_div_le_one_div_of_le (sq_pos_of_pos hA) (pow_le_pow_left₀ hA.le h.le 2)
  have hprefix : prefixEnergy T ≤ horizontalEnergy T / A ^ 2 := by
    rw [← sum_charge, Finset.sum_div]
    apply Finset.sum_le_sum
    intro c _
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (hw c) (charge_nonneg c)
  have hscore := MarkedZetaZeros.horizontalEnergy_div_four_le_prescribed_upper hA hb hAT hT hg
  have hH : horizontalEnergy T ≤ 4 *
      (truncatedReciprocalScore A T ⌈T ^ 2 / Real.sqrt (Real.log T)⌉₊ +
        chebyshevTailFactor / Real.sqrt (Real.log T)) := by linarith only [hscore]
  have htE : W * energy ≤ prefixEnergy T + tailMass T / 4 := by
    have h := mul_le_mul_of_nonneg_right (energy_truncation T).2 W_pos.le
    have he : (energy - prefixEnergy T / W) * W = W * energy - prefixEnergy T := by
      field_simp [W_pos.ne'] <;> ring
    have ht : tailMass T / (4 * W) * W = tailMass T / 4 := by
      field_simp [W_pos.ne'] <;> ring
    rw [he, ht] at h
    linarith only [h]
  calc
    _ ≤ horizontalEnergy T / A ^ 2 + tailMass T / 4 := htE.trans (add_le_add hprefix le_rfl)
    _ ≤ _ := by
      refine add_le_add ?_ le_rfl
      simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        div_le_div_of_nonneg_right hH (sq_nonneg A)

theorem energy_zero_iff_marked_det {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    energy = 0 ↔ ∀ ε : ℝ, 0 < ε → ∀ H : ℝ, ∃ T : ℝ, H ≤ T ∧
      MellinMarkedFredholm.actualDet T L t < 1 + ε :=
  energy_zero_iff_RH.trans (MellinMarkedFredholm.riemannHypothesis_iff_cofinal_det hL ht)

open PrimePhasePassage PrimePhasePassage.SharedArray in
theorem energy_zero_iff_passage_tail (order : RowOrder) (n : ℝ → ℕ)
    (hn : Tendsto n atTop atTop) :
    energy = 0 ↔ ∃ᶠ T : ℝ in atTop, passageEdgeTail order (n T) T 0 < 2 / (Ncount 0 T : ℝ) :=
  energy_zero_iff_RH.trans (cofinal_passageEdgeTail_iff_RH order n hn).symm

#print axioms weighted_abel_contour
#print axioms signed_contour_integral_tendsto
#print axioms energy_zero_iff_prescribed_certificate

end RiemannResearch.Analysis.ReciprocalWeightedZeros
