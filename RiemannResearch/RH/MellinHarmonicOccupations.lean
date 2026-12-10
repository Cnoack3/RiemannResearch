import RiemannResearch.Analysis.HarmonicPrefixBound
import RiemannResearch.RH.MellinPositiveOccupations
import RiemannResearch.RH.MellinSpectralLocalMass
import Mathlib.Analysis.PSeries

/-!
# All-mode harmonic Mellin occupations

Source: user-provided Pareto DPP/Brownian/Airy discussion, 9 December 2026.
Finite Abel summation transfers the proved logarithmic prefix estimate to
the exact uniform bound `4 * log 2 + 260`. Every actual mode remains present.
The global occupation sum diverges, while every finite-measure spatial
window has summable weighted mode masses. Continuum DPP existence remains
a separate probability construction; no Airy limit is inferred from these
local mass estimates.
-/

noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology

namespace RiemannResearch.RH.Pareto.PositiveOccupations

open CoefficientStabilization MellinFrequency MellinSpectralMass
open RiemannResearch.Analysis

def harmonicOccupation (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

theorem harmonicOccupation_pos (j : ℕ) : 0 < harmonicOccupation j := by
  unfold harmonicOccupation
  positivity

theorem harmonicOccupation_le_one (j : ℕ) : harmonicOccupation j ≤ 1 := by
  unfold harmonicOccupation
  apply (div_le_one (by positivity : (0 : ℝ) < (j : ℝ) + 1)).mpr
  linarith [Nat.cast_nonneg (α := ℝ) j]

theorem harmonicOccupation_not_summable : ¬ Summable harmonicOccupation := by
  intro h
  change Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)) at h
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  simpa only [Nat.cast_add, Nat.cast_one] using h

theorem harmonicOccupation_prefix_tendsto_atTop :
    Tendsto (fun N => ∑ j ∈ Finset.range N, harmonicOccupation j) atTop atTop := by
  simpa only [harmonicOccupation] using Real.tendsto_sum_range_one_div_nat_succ_atTop

theorem harmonic_weightedMode_closedSpace :
    RiemannResearch.Analysis.ExhaustiveWalk.dictionaryClosure
      (weightedMode harmonicOccupation) = closedSpace :=
  weightedMode_closedSpace harmonicOccupation harmonicOccupation_pos

theorem mode_prefix_eq_diagonal (t : ℝ) (n : ℕ) :
    prefixSum (fun j => ‖modeFeature j t‖ ^ 2) n = (kernel n t t).re := by
  rw [diagonal_eq_sum_norm_sq]
  exact (Fin.sum_univ_eq_sum_range (fun j : ℕ => ‖modeFeature j t‖ ^ 2) n).symm

theorem harmonic_diagonal_summable (t : ℝ) :
    Summable (fun j => harmonicOccupation j * ‖modeFeature j t‖ ^ 2) := by
  have hs := harmonic_summable_of_log_prefix (fun j => ‖modeFeature j t‖ ^ 2)
    4 256 (fun j => sq_nonneg _) (by norm_num) (by norm_num)
    (fun n => by rw [mode_prefix_eq_diagonal]; exact legal_diagonal_log_upper_four n t)
  simpa only [harmonicOccupation, div_eq_mul_inv, one_mul, mul_comm] using hs

def harmonicDiagonal (t : ℝ) : ℝ :=
  ∑' j, harmonicOccupation j * ‖modeFeature j t‖ ^ 2

theorem harmonicDiagonal_nonneg (t : ℝ) : 0 ≤ harmonicDiagonal t :=
  tsum_nonneg (fun j => mul_nonneg (harmonicOccupation_pos j).le (sq_nonneg _))

theorem harmonicDiagonal_le (t : ℝ) :
    harmonicDiagonal t ≤ 4 * Real.log 2 + 260 := by
  have h := harmonic_tsum_le_of_log_prefix (fun j => ‖modeFeature j t‖ ^ 2)
    4 256 (fun j => sq_nonneg _) (by norm_num) (by norm_num)
    (fun n => by rw [mode_prefix_eq_diagonal]; exact legal_diagonal_log_upper_four n t)
  have he : harmonicDiagonal t = ∑' j, ‖modeFeature j t‖ ^ 2 / ((j : ℝ) + 1) := by
    apply tsum_congr
    intro j
    simp only [harmonicOccupation, div_eq_mul_inv, one_mul, mul_comm]
  rw [he]
  linarith

theorem localMellinModeMass_nonneg (I : Set ℝ) (j : ℕ) :
    0 ≤ localMellinModeMass I j := integral_nonneg (fun _ => sq_nonneg _)

theorem local_mode_prefix_eq_integral (I : Set ℝ) (n : ℕ) :
    prefixSum (localMellinModeMass I) n =
      ∫ t in I, (kernel n t t).re ∂frequencyMeasure := by
  have hi (j : ℕ) : Integrable (fun t => ‖modeFeature j t‖ ^ 2) frequencyMeasure :=
    (memLp_two_iff_integrable_sq_norm
      (modeFeature_continuous j).measurable.aestronglyMeasurable).1 (modeFeature_memLp j)
  induction n with
  | zero => simp [prefixSum, diagonal_eq_sum_norm_sq]
  | succ n ih =>
    rw [prefixSum_succ, ih]
    simp_rw [diagonal_succ_add_mode]
    exact (integral_add (diagonal_integrable n).integrableOn (hi n).integrableOn).symm

theorem local_mode_prefix_log_bound (I : Set ℝ)
    [IsFiniteMeasure (frequencyMeasure.restrict I)] (n : ℕ) :
    prefixSum (localMellinModeMass I) n ≤
      (4 * frequencyMeasure.real I) * Real.log ((n : ℝ) + 1) +
        256 * frequencyMeasure.real I := by
  rw [local_mode_prefix_eq_integral]
  calc
    _ ≤ ∫ _ in I, 4 * Real.log ((n : ℝ) + 1) + 256 ∂frequencyMeasure :=
      integral_mono (diagonal_integrable n).integrableOn (integrable_const _)
        (legal_diagonal_log_upper_four n)
    _ = _ := by rw [setIntegral_const, smul_eq_mul]; ring

theorem harmonic_local_mass_summable (I : Set ℝ)
    [IsFiniteMeasure (frequencyMeasure.restrict I)] :
    Summable (fun j => harmonicOccupation j * localMellinModeMass I j) := by
  have hs := harmonic_summable_of_log_prefix (localMellinModeMass I)
    (4 * frequencyMeasure.real I) (256 * frequencyMeasure.real I)
    (localMellinModeMass_nonneg I) (by positivity) (by positivity)
    (local_mode_prefix_log_bound I)
  simpa only [harmonicOccupation, div_eq_mul_inv, one_mul, mul_comm] using hs

def harmonicLocalMass (I : Set ℝ) : ℝ :=
  ∑' j, harmonicOccupation j * localMellinModeMass I j

theorem harmonicLocalMass_le (I : Set ℝ)
    [IsFiniteMeasure (frequencyMeasure.restrict I)] :
    harmonicLocalMass I ≤ (4 * Real.log 2 + 260) * frequencyMeasure.real I := by
  have h := harmonic_tsum_le_of_log_prefix (localMellinModeMass I)
    (4 * frequencyMeasure.real I) (256 * frequencyMeasure.real I)
    (localMellinModeMass_nonneg I) (by positivity) (by positivity)
    (local_mode_prefix_log_bound I)
  have he : harmonicLocalMass I =
      ∑' j, localMellinModeMass I j / ((j : ℝ) + 1) := by
    apply tsum_congr
    intro j
    simp only [harmonicOccupation, div_eq_mul_inv, one_mul, mul_comm]
  rw [he]
  exact h.trans_eq (by ring)

/-- Even though the weighted span is unchanged and the total occupation
sum is infinite, a shrinking native window has vanishing expected mass. -/
theorem harmonicLocalMass_tendsto_zero (I : ℕ → Set ℝ)
    (hfinite : ∀ n, IsFiniteMeasure (frequencyMeasure.restrict (I n)))
    (hsize : Tendsto (fun n => frequencyMeasure.real (I n)) atTop (𝓝 0)) :
    Tendsto (fun n => harmonicLocalMass (I n)) atTop (𝓝 0) := by
  have hupper : Tendsto
      (fun n => (4 * Real.log 2 + 260) * frequencyMeasure.real (I n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hsize.const_mul (4 * Real.log 2 + 260)
  apply squeeze_zero
    (fun n => tsum_nonneg (fun j => mul_nonneg (harmonicOccupation_pos j).le
      (localMellinModeMass_nonneg (I n) j)))
    (fun n => ?_) hupper
  let _ := hfinite n
  exact harmonicLocalMass_le (I n)

end RiemannResearch.RH.Pareto.PositiveOccupations
