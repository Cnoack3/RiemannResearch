import RiemannResearch.Analysis.HarmonicTailBound
import RiemannResearch.RH.MellinOccupationCompression

/-!
# Exact conductor-cutoff bounds for harmonic Mellin tails

Source: user-provided all-mode Pareto regularization, 9 December 2026.
The finite Abel argument gives a uniform diagonal tail and, after spatial
compression, an explicit upper bound on the exact discarded nuclear norm.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace RiemannResearch.RH.Pareto.PositiveOccupations

open MellinFrequency MellinSpectralMass RiemannResearch.Analysis

theorem harmonicDiagonal_tail_le (t : ℝ) (N : ℕ) :
    (∑' j, harmonicOccupation (j + N) * ‖modeFeature (j + N) t‖ ^ 2) ≤
      (4 * Real.log ((N : ℝ) + 2) + 260) / ((N : ℝ) + 1) := by
  have h := harmonic_tail_le_of_log_prefix (fun j => ‖modeFeature j t‖ ^ 2)
    4 256 (fun j => sq_nonneg _) (by norm_num) (by norm_num)
    (fun n => by rw [mode_prefix_eq_diagonal]; exact legal_diagonal_log_upper_four n t) N
  calc
    _ = ∑' j, ‖modeFeature (j + N) t‖ ^ 2 / (((j + N : ℕ) : ℝ) + 1) := by
      apply tsum_congr
      intro j
      simp only [harmonicOccupation, div_eq_mul_inv, one_mul, mul_comm]
    _ ≤ (256 + 4 * Real.log ((N : ℝ) + 2) + 4) / ((N : ℝ) + 1) := h
    _ = _ := by ring

theorem harmonicLocalMass_tail_le (B : Set ℝ)
    [IsFiniteMeasure (frequencyMeasure.restrict B)] (N : ℕ) :
    (∑' j, harmonicOccupation (j + N) * localMellinModeMass B (j + N)) ≤
      frequencyMeasure.real B *
        ((4 * Real.log ((N : ℝ) + 2) + 260) / ((N : ℝ) + 1)) := by
  have h := harmonic_tail_le_of_log_prefix (localMellinModeMass B)
    (4 * frequencyMeasure.real B) (256 * frequencyMeasure.real B)
    (localMellinModeMass_nonneg B) (by positivity) (by positivity)
    (local_mode_prefix_log_bound B) N
  calc
    _ = ∑' j, localMellinModeMass B (j + N) / (((j + N : ℕ) : ℝ) + 1) := by
      apply tsum_congr
      intro j
      simp only [harmonicOccupation, div_eq_mul_inv, one_mul, mul_comm]
    _ ≤ (256 * frequencyMeasure.real B +
        (4 * frequencyMeasure.real B) * Real.log ((N : ℝ) + 2) +
          4 * frequencyMeasure.real B) / ((N : ℝ) + 1) := h
    _ = _ := by ring

end RiemannResearch.RH.Pareto.PositiveOccupations

namespace RiemannResearch.RH.Pareto.MellinOccupations

open MellinFrequency PositiveOccupations RiemannResearch.Analysis.HilbertNuclear

theorem harmonicCompression_tail_bound (B : Set ℝ)
    [IsFiniteMeasure (frequencyMeasure.restrict B)] (N : ℕ) :
    traceNorm (harmonicCompression B - head harmonicOccupation B N) ≤
      ENNReal.ofReal (frequencyMeasure.real B *
        ((4 * Real.log ((N : ℝ) + 2) + 260) / ((N : ℝ) + 1))) := by
  rw [harmonicCompression, compression_tail_traceNorm _ _ _ _ (harmonic_local_mass_summable B)]
  exact ENNReal.ofReal_le_ofReal (harmonicLocalMass_tail_le B N)

end RiemannResearch.RH.Pareto.MellinOccupations
