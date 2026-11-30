import RiemannResearch.RH.ParetoTransportRate
import RiemannResearch.RH.RiemannHypothesisRightHalfStrip

/-! # Persistent lower bounds for the actual cumulative Pareto transport

Source: the GUE and Zeta Ordinates site's full-prefix argument. This file
retains the multiplicity and displacement of an identified zero. The cutoff
can be any later height; no distributional hypothesis or error estimate is
needed in this direction of the obstruction.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators ComplexConjugate ENNReal
namespace RiemannResearch.RH.Pareto.ReflectedTransport
open RiemannResearch.Analysis ActualZeroOrdinate ActualZeroCoshMass

/-- The full quadratic cost is a cumulative sum of T-independent per-root
charges, counted with the original analytic multiplicities. -/
theorem actualCumulativeCost_eq_realSum (T : ℝ) :
    actualCumulativeCost T = ENNReal.ofReal
      (realSum T (fun ρ => ReflectedPareto.radialCost |ρ.re - 1/2|)) := by
  rw [actualCumulativeCost_eq_ofReal, realSum_eq_copies]
  rfl

theorem actualCumulativeCost_monotone : Monotone actualCumulativeCost := by
  intro S T hST
  rw [actualCumulativeCost_eq_realSum, actualCumulativeCost_eq_realSum]
  apply ENNReal.ofReal_le_ofReal
  unfold realSum
  exact Finset.sum_le_sum_of_subset_of_nonneg (cutoff_subset_of_le hST)
    (fun ρ _ _ => mul_nonneg (Nat.cast_nonneg _) (ReflectedPareto.radialCost_nonneg _))

/-- The two copies at physical site two give this explicit squared floor.
An off-line pair of multiplicity m has charge m/3 times the squared defect. -/
def reflectedPairFloor (ρ : ℂ) : ℝ :=
  (zeroMult ρ : ℝ) / 3 * (coshDefect (Real.log 2) ρ)^2

theorem reflectedPairFloor_pos {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ cutoff T)
    (hoff : ρ.re ≠ 1/2) : 0 < reflectedPairFloor ρ := by
  have hm : (0 : ℝ) < (zeroMult ρ : ℝ) := by exact_mod_cast multiplicity_pos hρ
  have hdef := coshDefect_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne' hoff
  exact mul_pos (div_pos hm (by norm_num)) (sq_pos_of_pos hdef)

/-- A named off-line root is detected at every later positive cutoff with
the same absolute count-rescaled distance floor. -/
theorem reflected_pair_scaled_floor {B T : ℝ} {ρ : ℂ} (hρ : ρ ∈ cutoff B)
    (hoff : ρ.re ≠ 1/2) (hBT : B ≤ T) :
    Real.sqrt (reflectedPairFloor ρ) ≤ Real.sqrt (Ncount 0 T : ℝ) * actualWasserstein T := by
  have hmem := cutoff_subset_of_le hBT hρ
  have hcount : 0 < Ncount 0 T := by
    rw [count_eq_sum]
    exact (multiplicity_pos hmem).trans_le
      (Finset.single_le_sum (fun z _ => Nat.zero_le (zeroMult z)) hmem)
  have hN : (0 : ℝ) < (Ncount 0 T : ℝ) := by exact_mod_cast hcount
  rw [scaled_actualWasserstein_eq hN]
  apply Real.sqrt_le_sqrt
  have hE : ENNReal.ofReal (reflectedPairFloor ρ) ≤ actualCumulativeCost T :=
    ActualParetoTransport.reflected_pair_cumulative_floor hmem hoff
  have hr := (ENNReal.toReal_mono (actualCumulativeCost_ne_top T) hE)
  rwa [ENNReal.toReal_ofReal (reflectedPairFloor_pos hmem hoff).le] at hr

/-- The negation of RH supplies a single positive-height root on the right
whose quantitative floor survives every later cutoff. -/
theorem not_RH_persistent_right_root_floor (h : ¬ RiemannHypothesis) :
    ∃ ρ : ℂ, ρ ∈ cutoff ρ.im ∧ (1/2 : ℝ) < ρ.re ∧ 0 < reflectedPairFloor ρ ∧
      ∀ T : ℝ, ρ.im ≤ T →
        Real.sqrt (reflectedPairFloor ρ) ≤ Real.sqrt (Ncount 0 T : ℝ) * actualWasserstein T := by
  have hx : ¬ ∀ s : ℂ, (1/2 : ℝ) < s.re → s.re < 1 → riemannZeta s ≠ 0 :=
    fun hf => h (RiemannResearch.RH.riemannHypothesis_iff_right_half_strip_zero_free.mpr hf)
  push_neg at hx
  obtain ⟨s, hr, h1, hz⟩ := hx
  have h0 : 0 < s.re := by linarith
  have hstrip : IsNontrivialZero s := ⟨hz, h0, h1⟩
  suffices hex : ∃ ρ : ℂ, ρ ∈ cutoff ρ.im ∧ (1/2 : ℝ) < ρ.re by
    obtain ⟨ρ, hρ, hrρ⟩ := hex
    exact ⟨ρ, hρ, hrρ, reflectedPairFloor_pos hρ hrρ.ne',
      fun T ht => reflected_pair_scaled_floor hρ hrρ.ne' ht⟩
  rcases lt_trichotomy 0 s.im with him | him | him
  · exact ⟨s, mem_cutoff.mpr ⟨hstrip, him, le_rfl⟩, hr⟩
  · have he : s = (s.re : ℂ) := by apply Complex.ext <;> simp [him.symm]
    exact False.elim (RiemannResearch.RH.riemannZeta_ofReal_ne_zero s.re h0 h1.ne
      ((congrArg riemannZeta he).symm.trans hz))
  · have hc : IsNontrivialZero (conj s) := by
      refine ⟨?_, h0, h1⟩
      rw [Zeta23.riemannZeta_conj hstrip.not_trivial.2, hz, map_zero]
    have hci : 0 < (conj s).im := by simpa only [Complex.conj_im] using neg_pos.mpr him
    exact ⟨conj s, mem_cutoff.mpr ⟨hc, hci, le_rfl⟩, by simpa using hr⟩

/-- On every divergent sequence the same fixed root forces a positive
lower bound in Wasserstein units, with the reciprocal square-root scale. -/
theorem not_RH_persistent_floor_along_sequences (h : ¬ RiemannHypothesis) :
    ∃ ρ : ℂ, ρ ∈ cutoff ρ.im ∧ (1/2 : ℝ) < ρ.re ∧ 0 < reflectedPairFloor ρ ∧
      ∀ T : ℕ → ℝ, Tendsto T atTop atTop →
        ∀ᶠ j in atTop, Real.sqrt (reflectedPairFloor ρ) / Real.sqrt (Ncount 0 (T j) : ℝ)
          ≤ actualWasserstein (T j) := by
  obtain ⟨ρ, hm, hr, hp, hw⟩ := not_RH_persistent_right_root_floor h
  refine ⟨ρ, hm, hr, hp, ?_⟩
  intro T hT
  filter_upwards [hT.eventually_ge_atTop ρ.im, hT.eventually eventually_count_pos] with j hj hn
  have hn' : 0 < (Ncount 0 (T j) : ℝ) := by exact_mod_cast hn
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hn')).mpr
  simpa only [mul_comm] using hw (T j) hj

end RiemannResearch.RH.Pareto.ReflectedTransport
end
