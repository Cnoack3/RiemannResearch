import RiemannResearch.Analysis.PositiveOccupationGlobalTrace
import RiemannResearch.RH.MellinOccupationCompression
import RiemannResearch.RH.MellinPrefixHarmonicOccupations

/-! # Actual harmonic Mellin operators have infinite global trace

Source: the user's all-mode Pareto regularization, 9 December 2026.
Global nuclear norm infinity and finite local compression norms are separate
proved statements. Neither is represented by a nonsummable real `tsum`.
-/

noncomputable section

namespace RiemannResearch.RH.Pareto.MellinOccupations

open PositiveOccupations RiemannResearch.Analysis

theorem harmonicOperator_traceNorm_top :
    HilbertNuclear.traceNorm
      (operator harmonicOccupation (fun j => (harmonicOccupation_pos j).le)
        harmonicOccupation_le_one) = ⊤ :=
  PositiveOccupation.operator_traceNorm_eq_top vector vector_orthonormal harmonicOccupation
    (fun j => (harmonicOccupation_pos j).le) harmonicOccupation_le_one
    harmonicOccupation_not_summable

theorem prefixHarmonicOperator_traceNorm_top (N : ℕ) :
    HilbertNuclear.traceNorm
      (operator (prefixHarmonicOccupation N) (fun j => (prefixHarmonicOccupation_pos N j).le)
        (prefixHarmonicOccupation_le_one N)) = ⊤ :=
  PositiveOccupation.operator_traceNorm_eq_top vector vector_orthonormal (prefixHarmonicOccupation N)
    (fun j => (prefixHarmonicOccupation_pos N j).le) (prefixHarmonicOccupation_le_one N)
    (prefixHarmonicOccupation_not_summable N)

end RiemannResearch.RH.Pareto.MellinOccupations
