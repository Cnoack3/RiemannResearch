import RiemannResearch.RH.ParetoOccupationLaw

/-!
# Harmonic finite-rank processes and the local operator tail

Finite-rank sampling uses prefix bits directly. On each finite-measure window
the exact trace-norm error tends to zero. The companion paper constructs the
limiting law by a spatial total-variation argument and countable extension.
-/

noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace RiemannResearch.RH.Pareto.OccupationLaw
open MellinFrequency MellinSpectralMass MellinOccupations PositiveOccupations
open RiemannResearch.Analysis

def harmonicCut (N : ℕ) : Measure (Measure ℝ) :=
  truncation harmonicOccupation (fun j => ⟨(harmonicOccupation_pos j).le, harmonicOccupation_le_one j⟩) N

instance harmonicCut_probability (N : ℕ) : IsProbabilityMeasure (harmonicCut N) :=
  truncation_probability _ _ N

theorem harmonic_window_tail (B : Set ℝ) [IsFiniteMeasure (frequencyMeasure.restrict B)] (N : ℕ) :
    HilbertNuclear.traceNorm (harmonicCompression B - head harmonicOccupation B N) =
      ENNReal.ofReal (∑' j, harmonicOccupation (j + N) * localMellinModeMass B (j + N)) :=
  compression_tail_traceNorm _ (fun j => (harmonicOccupation_pos j).le) harmonicOccupation_le_one B
    (harmonic_local_mass_summable B) N

theorem harmonic_window_tail_limit (B : Set ℝ) [IsFiniteMeasure (frequencyMeasure.restrict B)] :
    Tendsto (fun N => HilbertNuclear.traceNorm (harmonicCompression B - head harmonicOccupation B N))
      atTop (𝓝 0) := by
  simp_rw [harmonic_window_tail]
  simpa only [ENNReal.ofReal_zero, Function.comp_def] using
    (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp
      (tendsto_sum_nat_add (fun j => harmonicOccupation j * localMellinModeMass B j))

end RiemannResearch.RH.Pareto.OccupationLaw
