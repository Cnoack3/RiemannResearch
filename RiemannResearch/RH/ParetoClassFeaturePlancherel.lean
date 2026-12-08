import RiemannResearch.RH.ParetoResidueFrequencyKernel
import RiemannResearch.RH.MellinModeOrthonormality
import RiemannResearch.RH.ParetoPeriodicRegrouping

/-! The normalized, disjoint physical residue classes and their actual critical
Mellin transforms. The cross Plancherel identity is applied to the complete
class indicators, including all progression tails. -/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace RiemannResearch.RH.Pareto.ResidueMellin
open MellinFrequency (criticalPoint)

private def classScale {N : ℕ} (r : Fin N) := (Real.sqrt (classWeight N r.castSucc))⁻¹

private def classSequence {N : ℕ} (r : Fin N) (k : ℕ) : ℝ :=
  if k % (N+1) = r.val+1 then classScale r else 0

private theorem classSequence_bound {N : ℕ} (r : Fin N) (k : ℕ) :
    |classSequence r k| ≤ classScale r := by
  have hs : 0 ≤ classScale r := inv_nonneg.mpr (Real.sqrt_nonneg _)
  unfold classSequence
  split_ifs <;> simp [abs_of_nonneg hs, hs]

private theorem classSequence_period {N : ℕ} (r : Fin N) (k : ℕ) :
    classSequence r (k+(N+1)) = classSequence r k := by simp [classSequence]

private theorem classSequence_zero {N : ℕ} (r : Fin N) : classSequence r 0 = 0 := by
  simp [classSequence]

private theorem classSequence_multiples {N : ℕ} (r : Fin N) : classSequence r (N+1) = 0 := by
  simp [classSequence]

private theorem classSequence_at {N : ℕ} (r j : Fin N) :
    classSequence r (j.val+1) = if j = r then classScale r else 0 := by
  have h : j.val+1 < N+1 := Nat.succ_lt_succ j.isLt
  simp [classSequence, Nat.mod_eq_of_lt h, Fin.val_inj]

private theorem classSequence_summable {N : ℕ} (r : Fin N) :
    Summable (fun k => positiveWeight k * classSequence r k ^ 2) := by
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (positiveWeight_nonneg k) (sq_nonneg _))
    _ (positiveWeight_summable.mul_right (classScale r ^ 2))
  intro k
  by_cases h : k % (N+1) = r.val+1
  · simp [classSequence, h]
  · simp only [classSequence, if_neg h, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact mul_nonneg (positiveWeight_nonneg _) (sq_nonneg _)

def physicalClassIndicator {N : ℕ} (r : Fin N) : ThresholdHilbert :=
  sequenceHilbert (classSequence r) (classSequence_summable r)

private theorem physicalClassIndicator_sequence {N : ℕ} (r : Fin N) :
    hilbertSequence (physicalClassIndicator r) = classSequence r :=
  hilbertSequence_sequenceHilbert _ _ (classSequence_zero r)

private theorem physicalClassIndicator_bound {N : ℕ} (r : Fin N) (k : ℕ) :
    |hilbertSequence (physicalClassIndicator r) k| ≤ classScale r := by
  rw [physicalClassIndicator_sequence]
  exact classSequence_bound r k

private theorem weighted_classSequence_at {N : ℕ} (r j : Fin N) :
    (Real.sqrt (classWeight N j.castSucc) : ℂ) * (classSequence r (j.val+1) : ℂ) =
      if j = r then 1 else 0 := by
  rw [classSequence_at]
  split_ifs with h
  · subst j
    rw [classScale, Complex.ofReal_inv, mul_inv_cancel₀]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (classWeight_pos _ _)).ne'
  · simp

theorem physicalClassIndicator_mellin {N : ℕ} (r : Fin N) (t : ℝ) :
    paretoMellin (physicalClassIndicator r) (criticalPoint t) = classFrequencyFeature N r t := by
  have hp (j : Fin (N+1)) (k : ℕ) :
      hilbertSequence (physicalClassIndicator r) (j.val + (N+1)*k + 1) =
        hilbertSequence (physicalClassIndicator r) (j.val+1) := by
    rw [physicalClassIndicator_sequence, show j.val + (N+1)*k + 1 = (j.val+1)+(N+1)*k by omega]
    exact periodic_add_mul _ _ (classSequence_period r) _ _
  rw [paretoMellin_eq_classFeatures_add_multiples N _ hp (physicalClassIndicator_bound r) t,
    physicalClassIndicator_sequence, classSequence_multiples]
  simp only [Complex.ofReal_zero, mul_zero, zero_div, add_zero, weighted_classSequence_at]
  simp

theorem physicalClassIndicator_inner {N : ℕ} (i j : Fin N) :
    inner ℝ (physicalClassIndicator i) (physicalClassIndicator j) =
      if i = j then 1 else 0 := by
  rw [hilbert_inner_weighted, physicalClassIndicator_sequence, physicalClassIndicator_sequence,
    periodic_paretoInner_mixed (N+1) (Nat.succ_pos _) _ _ (classSequence_bound i)
      (classSequence_bound j) (classSequence_period i) (classSequence_period j),
    Fin.sum_univ_castSucc]
  change (∑ r : Fin N, classWeight N r.castSucc *
      (classSequence i (r.val+1) * classSequence j (r.val+1))) +
    classWeight N (Fin.last N) * (classSequence i (N+1) * classSequence j (N+1)) = _
  rw [classSequence_multiples, zero_mul, mul_zero, add_zero]
  rw [Finset.sum_eq_single i]
  · rw [classSequence_at, if_pos rfl, classSequence_at]
    split_ifs with h
    · subst j
      rw [classScale, ← mul_inv, ← pow_two, Real.sq_sqrt (classWeight_pos _ _).le,
        mul_inv_cancel₀ (classWeight_pos _ _).ne']
    · simp
  · intro r _ hr
    rw [classSequence_at, if_neg hr, zero_mul, mul_zero]
  · simp

/-- Full cross-Gram of the actual class Mellin features in ordinary Fourier frequency. -/
theorem classFrequencyFeature_fourier_gram {N : ℕ} (i j : Fin N) :
    (∫ ξ : ℝ, star (classFrequencyFeature N i (2*Real.pi*ξ)) *
      classFrequencyFeature N j (2*Real.pi*ξ)) = if i = j then (1 : ℂ) else 0 := by
  let F (r : Fin N) := paretoMellinLogFourier (physicalClassIndicator r)
  have hae (r : Fin N) : (fun ξ => F r ξ) =ᵐ[volume]
      (fun ξ => classFrequencyFeature N r (2*Real.pi*ξ)) := by
    simpa only [physicalClassIndicator_mellin] using
      paretoMellinLogFourier_ae_eq_of_bounded (physicalClassIndicator r) (physicalClassIndicator_bound r)
  calc
    _ = inner ℂ (F i) (F j) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hae i, hae j] with ξ hi hj
      rw [hi,hj]
      simp [RCLike.inner_apply, mul_comm]
    _ = ((inner ℝ (physicalClassIndicator i) (physicalClassIndicator j) : ℝ) : ℂ) :=
      paretoMellinLogFourier_inner _ _
    _ = _ := by rw [physicalClassIndicator_inner]; split_ifs <;> simp

end RiemannResearch.RH.Pareto.ResidueMellin
