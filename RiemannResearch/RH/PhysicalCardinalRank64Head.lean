import RiemannResearch.RH.PhysicalCardinalRank64Site12
import RiemannResearch.RH.PhysicalCardinalRank64Site13
import RiemannResearch.RH.PhysicalCardinalRank64Site14
import RiemannResearch.RH.PhysicalCardinalRank64Site15
import RiemannResearch.RH.PhysicalCardinalRank64Site16
import RiemannResearch.RH.PhysicalCardinalRank64Site17
import RiemannResearch.RH.PhysicalCardinalRank64Site18
import RiemannResearch.RH.PhysicalCardinalRank64Site19
import RiemannResearch.RH.PhysicalCardinalRank64Site20
import RiemannResearch.RH.PhysicalCardinalRank64Site21
import RiemannResearch.RH.PhysicalCardinalRank64Site22
import RiemannResearch.RH.PhysicalCardinalRank64Site23
import RiemannResearch.RH.PhysicalCardinalRank64Site24
import RiemannResearch.RH.PhysicalCardinalRank64Site25
import RiemannResearch.RH.PhysicalCardinalRank64Site31

/-!
# Rank-64 positivity on the first twenty-five physical sites

Source: Christian Noack's sitewise rank-64 construction, December 2026.
Each site uses its own reflected trial. The witnesses apply at every larger
projection rank by membership of the trial in the nested finite spaces.
-/

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal

theorem first_twenty_five_positive_from_sixty_four (N k : ℕ) (hN : 64 ≤ N)
    (hk : 0 < k) (h : k ≤ 25) : 0 < sectionCoordinate N k := by
  cases N with
  | zero => omega
  | succ n =>
    by_cases h₁ : k ≤ 11
    · exact first_eleven_positive_from_ten n k (by omega) hk h₁
    have h₂ : 12 ≤ k := by omega
    interval_cases k
    · exact Rank64.site12_positive n hN
    · exact Rank64.site13_positive n hN
    · exact Rank64.site14_positive n hN
    · exact Rank64.site15_positive n hN
    · exact Rank64.site16_positive n hN
    · exact Rank64.site17_positive n hN
    · exact Rank64.site18_positive n hN
    · exact Rank64.site19_positive n hN
    · exact Rank64.site20_positive n hN
    · exact Rank64.site21_positive n hN
    · exact Rank64.site22_positive n hN
    · exact Rank64.site23_positive n hN
    · exact Rank64.site24_positive n hN
    · exact Rank64.site25_positive n hN

#print axioms first_twenty_five_positive_from_sixty_four
#print axioms Rank64.site31_positive

end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal
