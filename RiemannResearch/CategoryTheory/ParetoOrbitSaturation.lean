import RiemannResearch.CategoryTheory.ParetoCharacterCrossShortfall
import RiemannResearch.RH.MixedCaptureLegalTrials
import RiemannResearch.RH.SemiprimeBlockRemainders
import RiemannResearch.RH.LegalTailMeanCapacityDilation
import RiemannResearch.RH.PhysicalHeadSectionLog
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Compact Orbit — simultaneous Pareto conclusions

Compact Orbit A16, A17, A19, A33 and the saturation records motivate these
finite identities. All consequences of RH take it as a hypothesis.
-/

noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.RH.Pareto.PrimePowerSchur
open CoefficientStabilization MixedPacketDensity CenteredMeanSnake
open RiemannResearch.RH.ParetoDensityDilation RiemannResearch.RH.QDensityMetricInverse
open RiemannResearch.RH.ZetaTwoProbability
open RiemannResearch.RH.ZetaTwoHilbert RiemannResearch.RH.ZetaTwoParetoTransfer
open RiemannResearch.RH.QParetoEquivalence RiemannResearch.RH.QDensityMetric
open SemiprimeFekete PhysicalHeadSectionGrowth AffineHeadTower
open CenteredMeanSnake.PhysicalHeadSections FiniteHeadRepair

theorem orbit_residual_zero (hRH : RiemannHypothesis) : limitResidual = 0 :=
  limitResidual_zero_iff_energy_zero.mpr (limitEnergy_zero_iff_mem.mpr
    (BaezDuarte.naturalApproximation_iff_one_mem.mp
      (riemannHypothesis_iff_naturalApproximation.mp hRH)))

theorem orbit_screened_one (hRH : RiemannHypothesis) : normalizedScreenedTwo = hilbertOne := by
  have hu := normalizedScreenedTwo_norm_eq_one_iff.mpr
    (limitResidual_zero_iff_energy_zero.mp (orbit_residual_zero hRH))
  have h : ‖normalizedScreenedTwo - hilbertOne‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hu, normalizedScreenedTwo_mean, hilbertOne_norm_sq]
    norm_num
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))

/-- A single height suffices for the reverse implication, while the forward
direction attains both optima simultaneously at every height. -/
theorem orbit_saturation_iff (K : ℕ) :
    RiemannHypothesis ↔ normalizedLegalTailMeanCapacity K = 1 ∧ kappa K = 1 ∧
      ‖mixedClosure.starProjection (ramanujanPacketHilbert 2)‖ ^ 2 =
        Real.log 2 - (Real.log 2) ^ 2 := by
  refine ⟨fun h => ⟨(normalizedLegalTailMeanCapacity_eq_one_iff_RH K).mpr h,
    kappa_eq_one_of_rh h K, ?_⟩,
    fun h => (normalizedLegalTailMeanCapacity_eq_one_iff_RH K).mp h.1⟩
  rw [full_mixed_capture_eq_limitEnergy, limitResidual_zero_iff_energy_zero.mp
    (orbit_residual_zero h), sub_zero, div_one]

/-- An arbitrary accuracy schedule with an exact finite head. Both the
distance and the squared norm excess are controlled by the same error. -/
theorem scheduled_head_repair (hRH : RiemannHypothesis) (g : ThresholdHilbert)
    (hg : g ∈ closedSpace) (hm : inner ℝ g hilbertOne = 1)
    (δ : ℕ → ℝ) (hd : ∀ n, 0 < δ n) :
    ∃ B : ℕ → ℕ, ∃ m : ℕ → ThresholdHilbert, ∀ n,
      m n ∈ mixedSpace (Finset.Icc 2 (B n)) ∧ g + m n ∈ fiber n ∧
      ‖g + m n‖ ^ 2 = 1 + ‖hilbertOne - (g + m n)‖ ^ 2 ∧
      ‖g + m n‖ ^ 2 < 1 + δ n ^ 2 := by
  have ho := BaezDuarte.naturalApproximation_iff_one_mem.mp
    (riemannHypothesis_iff_naturalApproximation.mp hRH)
  choose B m hx hy hz using fun n => exists_finite_section_near_one g hg hm ho n (hd n)
  refine ⟨B, m, fun n => ⟨hx n, hy n, ?_⟩⟩
  have hmean : inner ℝ (g + m n) hilbertOne = 1 := (hy n).2.1
  have he : ‖g + m n‖ ^ 2 = 1 + ‖hilbertOne - (g + m n)‖ ^ 2 := by
    rw [norm_sub_sq_real, hilbertOne_norm_sq, real_inner_comm, hmean]
    ring
  refine ⟨he, he.trans_lt ?_⟩
  have hx := hz n
  nlinarith only [hx, norm_nonneg (hilbertOne - (g + m n))]

/-- The leakage itself need not be zero at a finite index. -/
theorem consecutive_leakage_sq (hRH : RiemannHypothesis) (j : ℕ) :
    ‖(-zetaTwo) • DilationDensityLeakage.leakage (consecutivePacket j)‖ ^ 2 ≤
      4 / (Nat.nth Nat.Prime j : ℝ) := by
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hlt := hmono (Nat.lt_succ_self j)
  have h := projected_error_sq_le closedSpace
    (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j)
    (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (j + 1)) hlt.ne
    (mixedClosure_le_closedSpace (consecutivePacket_mem_mixed j))
  have he : closedSpaceᗮ.starProjection hilbertOne = 0 := by
    simpa only [Submodule.starProjection_orthogonal_val, limitResidual, limitProjection] using
      orbit_residual_zero hRH
  rw [he, sub_zero, min_eq_left hlt.le] at h
  exact h

/-- All individual signed pairings and all ordinary and corrected blocks
vanish exactly. No condition on the starting prime or block length. -/
theorem orbit_block_zero (hRH : RiemannHypothesis) (k n : ℕ) :
    signedPairing k = 0 ∧ reciprocalResiduePairing k = 0 ∧
    cumulative (k + n) - cumulative k = 0 ∧ correctedBlock k n = 0 ∧ upperBlock n = 0 := by
  have hz := orbit_residual_zero hRH
  have hu := upperBlock_error_le n
  simp only [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,
    add_zero, zero_mul, abs_nonpos_iff] at hu
  refine ⟨?_, ?_, ?_, ?_, hu⟩ <;>
    simp [signedPairing, cumulative, correctedBlock, reciprocalResiduePairing, hz]

end RiemannResearch.RH.Pareto.PrimePowerSchur

namespace RiemannResearch.CategoryTheory.ParetoCharacterScreenedEnergy
open RiemannResearch.RH.Pareto RiemannResearch.RH.Pareto.PrimePowerSchur
open MixedConductorBasis

/-- Exact slack of the diagonal certificate as two squares plus the
screened contribution. This identity has no RH hypothesis. -/
theorem diagonal_cross_gap (s : Finset Index) :
    2 * (diagonalShortfallUpper s - characterCrossShortfall s) =
      (‖characterResidual s 2‖ - ‖characterResidual s 3‖) ^ 2 +
      ‖characterResidual s 2 - characterResidual s 3‖ ^ 2 +
      2 * ((Real.log 2) ^ 2 + (Real.log 3) ^ 2 - Real.log 2 * Real.log 3) *
        (‖normalizedScreenedTwo‖ ^ 2 - 1) := by
  rw [diagonalShortfallUpper_exact, characterCrossShortfall_exact, norm_sub_sq_real]
  ring

/-- The old finite lower bound divided by 3 − 2 mass. Under RH the
restricted energy gives the full numerator, simultaneously for all periods. -/
theorem period_floor_of_rh (hRH : RiemannHypothesis) (s : Finset Index) (L : ℕ)
    (hL : IsCharacterPeriod s L) :
    2 * Real.log 2 * Real.log 3 * multiplesMass L ≤ characterCrossShortfall s := by
  have h := characterCrossShortfall_ge_weighted_energy s L hL
  rw [orbit_screened_one hRH, hilbertOne_norm_sq] at h
  unfold multiplesMass
  linarith only [h]

/-- Uniformly over every finite refinement and every common period. -/
theorem joint_finite_certificate (hRH : RiemannHypothesis) {ε : ℝ} (he : 0 < ε) :
    ∃ s₀ : Finset Index, ∀ s : Finset Index, s₀ ⊆ s → ∀ L : ℕ, IsCharacterPeriod s L →
      2 * Real.log 2 * Real.log 3 * multiplesMass L ≤ characterCrossShortfall s ∧
      characterCrossShortfall s ≤ diagonalShortfallUpper s ∧
      diagonalShortfallUpper s < ε := by
  have h := diagonalShortfallUpper_tendsto
  rw [orbit_screened_one hRH, hilbertOne_norm_sq, sub_self, mul_zero] at h
  obtain ⟨s₀, hs⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds he))
  exact ⟨s₀, fun s hsub L hL => ⟨period_floor_of_rh hRH s L hL,
    characterCrossShortfall_le_diagonalUpper s, hs s hsub⟩⟩

open Lean in
run_cmd do
  for decl in [``orbit_saturation_iff,
               ``scheduled_head_repair,
               ``consecutive_leakage_sq,
               ``orbit_block_zero,
               ``diagonal_cross_gap,
               ``joint_finite_certificate] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end RiemannResearch.CategoryTheory.ParetoCharacterScreenedEnergy
