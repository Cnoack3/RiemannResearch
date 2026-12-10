import RiemannResearch.Analysis.PrimeGramInterlacing
import RiemannResearch.Analysis.PrimeGramClusterTransfer

/-!
# The finite-cutoff coalescent coefficient on the ordered simplex

Integrating the signed interlacing inequality preserves its sign and its
relative diameter factor. The coefficient is computed from the prime
moments at the same cutoff as the physical window.
-/
noncomputable section
open Matrix Set MeasureTheory
namespace RiemannResearch.Analysis.PrimeGramCurvature

def orderedCoalescent (n : ℕ) (T : ℝ) : ℝ :=
  phaseScale (n + 1) * (confluentMoments T 0 (n + 1)).det * (hilbertMoment 3 n).det

theorem integrated_signed_interlacing (n : ℕ) {T q : ℝ} (ht : 1 < T) (hq : 0 ≤ q) :
    let B := orderedCoalescent n T * q ^ clusterExponent n
    B - anchoredClusterIntegral n T q ∈
      Icc 0 (B * min 1 (Real.pi ^ 2 * (((n + 1) / 2 : ℕ) : ℝ) ^ 2 * q ^ 2)) := by
  let k := n + 1
  let m := n * (n + 1)
  let b := phaseScale k * (confluentMoments T 0 k).det * q ^ m
  let r := min 1 (Real.pi ^ 2 * ((k / 2 : ℕ) : ℝ) ^ 2 * q ^ 2)
  let ν := (cubeVolume n).restrict (orderChamber n)
  let f := fun x : Fin n → ℝ ↦ (primeGram T (anchoredNodes q x)).det.re
  let W := fun x : Fin n → ℝ ↦ b * anchorWeight x
  letI : IsFiniteMeasure (cubeVolume n) := by unfold cubeVolume; infer_instance
  letI : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  have hx : ∀ᵐ x ∂ν, ∀ i, x i ∈ Icc (0 : ℝ) 1 :=
    (cube_coordinates n).filter_mono (ae_mono Measure.restrict_le_self)
  have hpoint : ∀ᵐ x ∂ν, W x - f x ∈ Icc 0 (W x * r) := by
    filter_upwards [hx] with x hx
    have hu (i : Fin k) : anchoredNodes q x i ∈ Icc (0 : ℝ) (0 + q) := by
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa [anchoredNodes] using hq
      · simp only [anchoredNodes, Fin.cons_succ, zero_add]
        exact ⟨mul_nonneg hq (hx j).1, mul_le_of_le_one_right hq (hx j).2⟩
    have H := primeGram_signed_interlacing ht hq _ hu
    dsimp only at H
    rw [anchored_vandermonde_scaling] at H
    have hw : phaseScale k * (q ^ m * anchorWeight x) * (confluentMoments T 0 k).det = W x := by
      dsimp [W, b]
      ring
    rw [hw] at H
    exact H
  have hw : Integrable W ν := (anchorWeight_integrable n).restrict.const_mul b
  have hS : ∀ᵐ x ∂ν, x ∈ Icc (fun _ : Fin n ↦ (0 : ℝ)) (fun _ ↦ 1) :=
    hx.mono fun _ H ↦ ⟨fun i ↦ (H i).1, fun i ↦ (H i).2⟩
  have hf : Integrable f ν := continuous_integrable_of_compact_ae isCompact_Icc hS
    (continuous_anchored_primeGram_at_width n T q)
  have hlo := integral_nonneg_of_ae (hpoint.mono fun _ H ↦ H.1)
  have hhi := integral_mono_ae (hw.sub hf) (hw.mul_const r) (hpoint.mono fun _ H ↦ H.2)
  change (∫ x, W x - f x ∂ν) ≤ ∫ x, W x * r ∂ν at hhi
  rw [integral_sub hw hf] at hlo hhi
  rw [integral_mul_const] at hhi
  have hW : q ^ n * (∫ x, W x ∂ν) = orderedCoalescent n T * q ^ clusterExponent n := by
    dsimp only [W]
    rw [integral_const_mul, show (∫ x, anchorWeight x ∂ν) = (hilbertMoment 3 n).det
      from all_rank_anchored_simplex n]
    dsimp [orderedCoalescent, b, m, k, clusterExponent]
    rw [pow_add]
    ring
  change orderedCoalescent n T * q ^ clusterExponent n - q ^ n * (∫ x, f x ∂ν) ∈
    Icc 0 ((orderedCoalescent n T * q ^ clusterExponent n) * r)
  rw [← hW, ← mul_sub]
  exact ⟨mul_nonneg (pow_nonneg hq n) hlo,
    (mul_le_mul_of_nonneg_left hhi (pow_nonneg hq n)).trans_eq (mul_assoc _ _ _).symm⟩

end RiemannResearch.Analysis.PrimeGramCurvature
