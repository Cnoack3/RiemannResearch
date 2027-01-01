import RiemannResearch.Analysis.MellinRoughCoefficients
import RiemannResearch.Analysis.MellinMixedWheel
import RiemannResearch.Analysis.MellinPairWheel
import RiemannResearch.Analysis.MellinPairTail
import RiemannResearch.Analysis.MellinSingularLimit

/-!
# Signed density coefficients at the actual cutoffs

Notes 484 and 487. The two retained small-prime products have the same
limit after normalization. The other three scalar coefficients are rapid.
-/

noncomputable section
open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.CompositeMellinTransfer
open RiemannResearch.Analysis.MellinLocalFactors

def pairRatio (X : ℕ) : ℝ := pairPartial X pairWeight / V (wheelPrimes X) ^ 2
def mixedRatio (X : ℕ) : ℝ := mixedWheel X / V (wheelPrimes X)

theorem pairRatio_rapid : Rapid fun X => pairRatio X - seriesS := by
  intro a
  have h := (pair_tail_rapid pairWeight pairWeight_bound a).add (normalized_rapid.2 a)
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [wheel_upTo, buffer_atTop.eventually (eventually_ge_atTop 2)]
    with X hX hk
  have ht : 2 ∈ wheelPrimes X := by
    rw [hX.1]
    exact mem_upTo.mpr ⟨by exact_mod_cast hk.trans hX.2, Nat.prime_two⟩
  rw [pairWeight_sum ht, sub_div, pairRatio]
  ring

theorem mixedRatio_rapid : Rapid fun X => mixedRatio X - seriesS :=
  mixedWheel_normalized normalized_rapid.1

theorem retained_coefficients {Y T : ℕ → ℝ} (h : Admissible Y T)
    (hy : ∀ᶠ X : ℕ in atTop, Real.exp (Real.log X / 4) ≤ Y X) :
    (Rapid fun X => mixedRatio X - seriesS) ∧ (Rapid fun X => pairRatio X - seriesS) ∧
      CoefficientDecay Y :=
  ⟨mixedRatio_rapid, pairRatio_rapid, wide_coefficients h hy⟩

end RiemannResearch.Analysis.CompositeMellinTransfer
