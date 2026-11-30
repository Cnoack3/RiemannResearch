import RiemannResearch.RH.ParetoResidueMovingSineLimit
import RiemannResearch.Analysis.MontgomerySampledCountError
import RiemannResearch.Analysis.MontgomeryReconstructedGapTests

/-! # Comparing all positive zero gaps with the finite moving Mellin pair kernel

The model side is evaluated at a finite period at every height. The comparison
is equivalent to ordinary positive-gap PCC when tested at positive rational
widths. Coincident distinct copies contribute separately at gap zero.
-/
noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPositiveGap
open RiemannResearch.RH.Pareto.ResidueMellin

/-- Any integer model ranks tending to infinity and any admissible moving
center may be used. The substantive arithmetic input is the vanishing of
the difference involving the actual, multiplicity-weighted zero pairs. -/
theorem positiveGapPCC_iff_movingMellinPairComparison
    (m : ℝ → ℕ) (hm : Tendsto m atTop atTop) (c : ℕ → ℝ)
    (hc : ∀ᶠ M : ℕ in atTop, (M : ℝ) + 1 ≤ c M ∧ c M ≤ 2 * ((M : ℝ) + 1)) :
    PositiveGapPCC ↔ ∀ q : ℚ, 0 < q →
      Tendsto (fun T : ℝ => positiveGapMass T q -
        ∫ x in (0 : ℝ)..(q : ℝ), squarePeriodPair (m T) (c (m T)) x) atTop (𝓝 0) := by
  rw [positiveGapPCC_iff_rationalWidthLimits]
  have hmodel (q : ℚ) (hq : 0 < q) :
      Tendsto (fun T : ℝ => ∫ x in (0 : ℝ)..(q : ℝ), squarePeriodPair (m T) (c (m T)) x)
        atTop (𝓝 (sineGapMass q)) :=
    (squarePeriod_pair_integral_tendsto c hc (q := (q : ℝ)) (by exact_mod_cast hq.le)).comp hm
  constructor
  · intro h q hq
    simpa only [sub_self] using (h q hq).sub (hmodel q hq)
  · intro h q hq
    simpa only [sub_add_cancel, zero_add] using (h q hq).add (hmodel q hq)

end RiemannResearch.Analysis.MontgomeryPositiveGap

namespace RiemannResearch.Analysis.ActualZeroOrdinate
open RiemannResearch.RH.Pareto.ResidueMellin

/-- An exact physical comparison, test by test, for the reduced factorial gap
measure. Its distinct labels include different copies at the same ordinate. -/
theorem factorialGap_sine_iff_movingMellinComparison
    (m : ℝ → ℕ) (hm : Tendsto m atTop atTop) (c : ℕ → ℝ)
    (hc : ∀ᶠ M : ℕ in atTop, (M : ℝ) + 1 ≤ c M ∧ c M ≤ 2 * ((M : ℝ) + 1))
    {g : ℝ → ℝ} (hg : MeasureTheory.Integrable g)
    {R : ℝ} (hR : 0 ≤ R) (hz : ∀ x, R < |x| → g x = 0) :
    Tendsto (fun T : ℝ => ∫ x, g x ∂(factorialGapMeasure T (Real.log T/(2*Real.pi))))
      atTop (𝓝 (∫ x, g x * (1 - Real.sinc (Real.pi * x) ^ 2))) ↔
    Tendsto (fun T : ℝ => (∫ x, g x ∂(factorialGapMeasure T (Real.log T/(2*Real.pi)))) -
      ∫ x, g x * squarePeriodPair (m T) (c (m T)) x) atTop (𝓝 0) := by
  have h := (squarePeriod_pair_test_tendsto c hc hg hR hz).comp hm
  constructor
  · intro hs
    simpa only [Function.comp_apply, sub_self] using hs.sub h
  · intro he
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using he.add h

end RiemannResearch.Analysis.ActualZeroOrdinate
