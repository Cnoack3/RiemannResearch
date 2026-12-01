import RiemannResearch.Analysis.MontgomerySharpMesoscopicGap
import RiemannResearch.Analysis.MontgomeryOrdinateIntervalUpper
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.RH.ParetoResidueMovingSineLimit

/-! # Relative comparison of actual zeta pairs with the finite Mellin model

The comparison is per unit unfolded width. At physical widths tending to
infinity it follows from the actual cumulative zero count, without a
pair-correlation assumption. At physical widths at most one half the stated
GLSS triangle estimate supplies the actual count input.
-/
noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPositiveGap
open RiemannResearch.RH.Pareto.ResidueMellin

theorem sineGapMass_div_growing_width_tendsto {q : ℝ → ℝ} (hq : Tendsto q atTop atTop) :
    Tendsto (fun T => sineGapMass (q T) / q T) atTop (𝓝 1) := by
  have h := ((sineGapMass_sub_id_tendsto_neg_half.comp hq).div_atTop hq).add
    (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℝ)))
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [hq.eventually_gt_atTop 0] with T hT
  change (sineGapMass (q T)-q T)/q T + 1 = sineGapMass (q T)/q T
  field_simp [ne_of_gt hT] <;> ring

/-- A first-order actual pair law and the certified model bandwidth give
relative agreement. Fixed-width PCC is neither used nor concluded. -/
theorem relative_actual_movingMellin_of_pair_average
    {q : ℝ → ℝ} (hq : Tendsto q atTop atTop)
    (hp : Tendsto (fun T => positiveGapMass T (q T) / q T) atTop (𝓝 1))
    (m : ℝ → ℕ) (hm : Tendsto m atTop atTop) (c : ℝ → ℝ)
    (hc : ∀ᶠ T : ℝ in atTop, (m T : ℝ)+1 ≤ c T ∧ c T ≤ 2*((m T : ℝ)+1))
    (hw : ∀ᶠ T : ℝ in atTop, 2*Real.pi*q T ≤ Real.log ((m T:ℝ)+1)) :
    Tendsto (fun T => (positiveGapMass T (q T) -
      (∫ x in (0:ℝ)..(q T), squarePeriodPair (m T) (c T) x)) / q T) atTop (𝓝 0) := by
  have he := squarePeriod_pair_average_growingWindow_tendsto m hm c q hc
    (hq.eventually_gt_atTop 0) hw
  have hs := sineGapMass_div_growing_width_tendsto hq
  have h := (hp.sub hs).sub he
  rw [sub_self, sub_zero] at h
  apply h.congr
  intro T
  dsimp only [sineGapMass]
  ring

/-- Unconditional relative actual-to-Mellin agreement for widths growing
faster than log T and slower than the entire unfolded positive prefix. -/
theorem relative_actual_movingMellin_wide
    {q : ℝ → ℝ} (hq : Tendsto q atTop atTop)
    (hfast : Tendsto (fun T : ℝ => q T / Real.log T) atTop atTop)
    (hshort : Tendsto (fun T : ℝ => q T / unfoldedCutoff T) atTop (𝓝 0))
    (m : ℝ → ℕ) (hm : Tendsto m atTop atTop) (c : ℝ → ℝ)
    (hc : ∀ᶠ T : ℝ in atTop, (m T : ℝ)+1 ≤ c T ∧ c T ≤ 2*((m T : ℝ)+1))
    (hw : ∀ᶠ T : ℝ in atTop, 2*Real.pi*q T ≤ Real.log ((m T:ℝ)+1)) :
    Tendsto (fun T => (positiveGapMass T (q T) -
      (∫ x in (0:ℝ)..(q T), squarePeriodPair (m T) (c T) x)) / q T) atTop (𝓝 0) :=
  relative_actual_movingMellin_of_pair_average hq
    (positiveGapMass_mesoscopic_tendsto hfast hshort) m hm c hc hw

/-- The published short physical-window triangle estimate gives the
complementary growing unfolded width result below half a physical unit. -/
theorem relative_actual_movingMellin_of_GLSS
    (hGLSS : GLSSPhysicalUnitTriangle) {q : ℝ → ℝ} (hq : Tendsto q atTop atTop)
    (hphysical : ∀ᶠ T : ℝ in atTop, 2*q T ≤ Real.log T/(2*Real.pi))
    (m : ℝ → ℕ) (hm : Tendsto m atTop atTop) (c : ℝ → ℝ)
    (hc : ∀ᶠ T : ℝ in atTop, (m T : ℝ)+1 ≤ c T ∧ c T ≤ 2*((m T : ℝ)+1))
    (hw : ∀ᶠ T : ℝ in atTop, 2*Real.pi*q T ≤ Real.log ((m T:ℝ)+1)) :
    Tendsto (fun T => (positiveGapMass T (q T) -
      (∫ x in (0:ℝ)..(q T), squarePeriodPair (m T) (c T) x)) / q T) atTop (𝓝 0) :=
  relative_actual_movingMellin_of_pair_average hq
    (positiveGapMass_div_moving_width_of_GLSS hGLSS hq hphysical) m hm c hc hw

end RiemannResearch.Analysis.MontgomeryPositiveGap
