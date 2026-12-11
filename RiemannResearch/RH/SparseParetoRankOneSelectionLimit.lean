import RiemannResearch.RH.SparseParetoZeroMarkLimit

/-! # Exact scaled empty-event limit for rank-one occurrence selections -/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature
open RiemannResearch.Analysis.ActualZeroOrdinate
open RiemannResearch.Analysis.ActualZeroCoshMass
open MellinFrequency

/-- For one mode the difference of the two selection partition functions is
exactly the weighted horizontal mark, with its empirical normalization. -/
theorem scaled_rank_one_empty_factor (T u : ℝ) :
    scaledEmptyGap 1 T u = markedMass T u * (labelNormalizer 1 T)⁻¹ *
      (markedNormalizer 1 T u)⁻¹ := by
  have hcomp (a : ℂ → ℝ) :
      (occurrenceDet 1 T 1 a).re + (occurrenceDet 1 T (-1) a).re = 2 := by
    simp [occurrenceDet] <;> ring
  have ha := congrArg Complex.re (determinant_one 1 T)
  have hb := congrArg Complex.re (marked_determinant 1 T u)
  simp only [Complex.ofReal_re] at ha hb
  have hd : markedNormalizer 1 T u - labelNormalizer 1 T =
      (occurrenceDet 1 T (-1) 1).re - (occurrenceDet 1 T (-1) (horizontalMark u)).re := by
    linarith only [ha, hb, hcomp 1, hcomp (horizontalMark u)]
  have hs : occurrenceScale T * (markedNormalizer 1 T u - labelNormalizer 1 T) =
      markedMass T u := by
    rw [hd]
    exact scaled_marked_difference T u
  rw [scaledEmptyGap, emptyGap_eq, ← mul_div_assoc, hs]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Exact first-order asymptotic for the difference between the empty-event
probabilities of the two genuine rank-one laws on actual occurrence labels. -/
theorem scaled_rank_one_empty_tendsto_total {u : ℝ}
    (hb : BddAbove (Set.range (fun T => coshMass T u))) :
    Tendsto (fun T => scaledEmptyGap 1 T u) atTop
      (𝓝 (((⨆ H : ℝ, coshMass H u) * ‖feature 0 0‖ ^ 2) /
        (prefixPolynomial (Set.Ioc 0 1) 1 1).re ^ 2)) := by
  let p := (prefixPolynomial (Set.Ioc 0 1) 1 1).re
  have hZ : Tendsto (fun T => labelNormalizer 1 T) atTop (𝓝 p) := by
    simpa only [Function.comp_def, determinant_one, Complex.ofReal_re] using
      Complex.continuous_re.continuousAt.tendsto.comp (occurrenceDet_tendsto_prefix 1 1)
  have hp : 0 < p := zero_lt_one.trans_le (ge_of_tendsto' hZ (one_le_labelNormalizer 1))
  have hU := hZ.inv₀ hp.ne'
  have he (T : ℝ) : (labelNormalizer 1 T)⁻¹ - emptyGap 1 T u =
      (markedNormalizer 1 T u)⁻¹ := by
    have ha := (zero_lt_one.trans_le (one_le_labelNormalizer 1 T)).ne'
    have hb' := (zero_lt_one.trans_le ((one_le_labelNormalizer 1 T).trans
      (labelNormalizer_le_marked 1 T u))).ne'
    rw [emptyGap_eq]
    field_simp [ha, hb'] <;> ring
  have hM : Tendsto (fun T => (markedNormalizer 1 T u)⁻¹) atTop (𝓝 p⁻¹) := by
    simpa only [he, sub_zero] using hU.sub (emptyGap_tendsto_zero (fun _ => 1) u)
  have ht := ((markedMass_tendsto_total hb).mul hU).mul hM
  simpa only [scaled_rank_one_empty_factor, p, pow_two, div_eq_mul_inv, mul_inv_rev, mul_assoc]
    using ht

end RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature
