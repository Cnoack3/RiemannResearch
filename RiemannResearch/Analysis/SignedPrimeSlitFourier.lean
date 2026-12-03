import RiemannResearch.Analysis.SignedPrimeMarkedSlit
import RiemannResearch.Analysis.PositiveGapFourierTruncation

/-!
# The marked-slit collision bound as a Fourier triangle

The translated second factorial moment uses the exact occurrence count and
subtracts only the self-label diagonal. Distinct-label tied ordinates remain
as the explicit nonnegative term E/(2N).

Source: user-provided marked-slit reduction, 2026-12-03.
All identities are finite; no limiting zero-statistics hypothesis is assumed.
-/

noncomputable section
open MeasureTheory Zeta23
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate MontgomeryPositiveGap PositiveGapFourierTruncation
open ActualZeroWindowVariance OrdinateCollisionCertificate

/-- Reindexing the translated pair moment by analytic zero copies. -/
theorem integral_centralSlitChoose_eq_copyPairs (T h : ℝ) (hh : 0 ≤ h) :
    (∫ t : ℝ, ((centralSlitCount T h t).choose 2 : ℝ)) =
      ((∑ i : Copies T, ∑ j : Copies T, max (h - |copyOrdinate T i-copyOrdinate T j|) 0)
        - (Ncount 0 T : ℝ) * h) / 2 := by
  have hc := TranslatedSlitPairs.integral_slitChoose_eq_allPairs
    (Finset.range (Ncount 0 T)) (cutoffOrdinate T) h hh
  simp only [TranslatedSlitPairs.slitCount, ← centralSlitCount_eq_card,
    Finset.card_range] at hc
  rw [hc]
  have hs : (∑ i ∈ Finset.range (Ncount 0 T), ∑ j ∈ Finset.range (Ncount 0 T),
      max (h - |cutoffOrdinate T i-cutoffOrdinate T j|) 0) =
      ∑ i : Copies T, ∑ j : Copies T, max (h - |copyOrdinate T i-copyOrdinate T j|) 0 := by
    rw [cutoffOrdinate_sum T (fun x => ∑ j ∈ Finset.range (Ncount 0 T),
      max (h - |x-cutoffOrdinate T j|) 0)]
    apply Finset.sum_congr rfl
    intro i hi
    exact cutoffOrdinate_sum T (fun y => max (h - |copyOrdinate T i-y|) 0)
  rw [hs]

/-- Whole-line unordered slit-pair count per occurrence and per slit length.
Here h is the unfolded slit width. -/
def actualSlitPairMean (T h : ℝ) : ℝ :=
  (∫ t : ℝ, ((centralSlitCount T (h / unfoldingScale T) t).choose 2 : ℝ)) /
    ((Ncount 0 T : ℝ) * (h / unfoldingScale T))

/-- The physical translated-slit normalization equals the diagonal-centered
Fourier triangle, with the exact count N and smooth density D both retained. -/
theorem actualSlitPairMean_eq_fourier {T h : ℝ}
    (hT : 1 < T) (hN : 0 < Ncount 0 T) (hh : 0 < h) :
    actualSlitPairMean T h =
      (T * Real.log T / (2 * Real.pi)) / (2 * (Ncount 0 T : ℝ) * h) *
        centeredTriangle T h ((Ncount 0 T : ℝ) /
          (T * Real.log T / (2 * Real.pi))) := by
  let s := unfoldingScale T
  have hs : 0 < s := div_pos (Real.log_pos hT) (by positivity)
  have hn : (Ncount 0 T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have ht : T ≠ 0 := (zero_lt_one.trans hT).ne'
  rw [actualSlitPairMean, integral_centralSlitChoose_eq_copyPairs T _
    (div_nonneg hh.le hs.le), centeredTriangle_eq_power_sub hh.le, full_power_physical hT hh.le]
  unfold actualPhysicalTriangleEnergy
  let S := ∑ i : Copies T, ∑ j : Copies T,
    max (h/s - |copyOrdinate T i-copyOrdinate T j|) 0
  change (S - (Ncount 0 T : ℝ) * (h/s)) / 2 / ((Ncount 0 T : ℝ) * (h/s)) =
    (T * Real.log T / (2 * Real.pi)) / (2 * (Ncount 0 T : ℝ) * h) *
      (S/T - h * ((Ncount 0 T : ℝ) / (T * Real.log T / (2 * Real.pi))))
  rw [show T * Real.log T / (2 * Real.pi) = T*s by dsimp [s, unfoldingScale]; ring]
  field_simp [ht, hn, hs.ne', hh.ne'] <;> ring

/-- Every tied unordered pair contributes 1/N after normalization.
The remaining term is the strict positive-gap triangle. -/
theorem actualSlitPairMean_eq_ties_add_positive {T h : ℝ}
    (hT : 1 < T) (hN : 0 < Ncount 0 T) (hh : 0 < h) :
    actualSlitPairMean T h =
      (occurrenceExcess (copyOrdinate T) : ℝ) / (2 * (Ncount 0 T : ℝ)) +
        (T * Real.log T / (2 * Real.pi)) / ((Ncount 0 T : ℝ) * h) *
          (∫ u in (0 : ℝ)..h, positiveGapMass T u) := by
  rw [actualSlitPairMean_eq_fourier hT hN hh]
  exact diagonalCenteredTriangle_normalized hT hN hh

/-- The full pair bound cannot vanish unless the normalized tie excess does. -/
theorem tiedExcess_le_actualSlitPairMean {T h : ℝ}
    (hT : 1 < T) (hN : 0 < Ncount 0 T) (hh : 0 < h) :
    (occurrenceExcess (copyOrdinate T) : ℝ) / (2 * (Ncount 0 T : ℝ)) ≤
      actualSlitPairMean T h := by
  rw [actualSlitPairMean_eq_ties_add_positive hT hN hh]
  apply le_add_of_nonneg_right
  apply mul_nonneg
  · exact div_nonneg (div_nonneg
      (mul_nonneg (zero_lt_one.trans hT).le (Real.log_pos hT).le) (by positivity))
      (mul_nonneg (Nat.cast_nonneg _) hh.le)
  · exact intervalIntegral.integral_nonneg hh.le (fun u _ => positiveGapMass_nonneg hT u)

/-- Normalization of the actual collision bound, uniform in the flanks. -/
theorem markedCollisionMean_le_pairMean {T h : ℝ} (hT : 1 < T) (hh : 0 < h)
    (a b : ℝ) :
    markedCollisionMean T a b h ≤ actualSlitPairMean T h := by
  unfold markedCollisionMean
  have hs : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  have hw := div_nonneg hh.le hs.le
  have he := slitCollision_volume_le_pairs T (a / unfoldingScale T)
    (b / unfoldingScale T) (h / unfoldingScale T) hw
  rw [← integral_centralSlitChoose T _ hw] at he
  exact div_le_div_of_nonneg_right he (mul_nonneg (Nat.cast_nonneg _) hw)

/-- info: 'RiemannResearch.Analysis.PrimeCountingWindow.actualSlitPairMean_eq_fourier'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actualSlitPairMean_eq_fourier

/-- info: 'RiemannResearch.Analysis.PrimeCountingWindow.actualSlitPairMean_eq_ties_add_positive'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actualSlitPairMean_eq_ties_add_positive

end RiemannResearch.Analysis.PrimeCountingWindow
