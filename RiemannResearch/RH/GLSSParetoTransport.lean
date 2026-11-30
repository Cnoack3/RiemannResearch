import RiemannResearch.RH.ParetoDensityOneTransport
import RiemannResearch.Analysis.GLSSZeroCounts

/-! # From the GLSS horizontal-multiplicity theorem to the reflected Pareto law
The ordinary positive-gap route includes the Fujii increment hypothesis from
the repository's formalization of GLSS. The four-point window route supplies
its own second-moment estimate. Both use the stated density and edge providers.
-/
noncomputable section
open Filter Asymptotics MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ActualZeroCollisionCertificate
open ActualZeroOrdinate

private theorem criticalLineCount_eq_RvM_line (T : ℝ) :
    (criticalLineCount T : ℝ) = (N0 0 T : ℝ) := by
  classical
  rw [onLineCount_eq_realSum, realSum_eq_copies]
  symm
  calc
    (∑ j : Copies T, if j.1.1.re = 1/2 then (1:ℝ) else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Copies T => j.1.1.re = 1/2), (1:ℝ) := by
      rw [Finset.sum_filter]
    _ = _ := by simp [criticalLineCount]

theorem offline_fraction_tendsto_zero_of_glss (h : GLSSCountAsymptotics) :
    Tendsto (fun T : ℝ => strictTail T 0 / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  have hcount : ∀ᶠ T : ℝ in atTop, (Ncount 0 T : ℝ) ≠ 0 := by
    filter_upwards [eventually_count_pos] with T ht
    exact_mod_cast ht.ne'
  have hs : Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ))
      atTop (𝓝 1) := (isEquivalent_iff_tendsto_one hcount).mp h.simpleCritical
  have hu : Tendsto (fun T : ℝ => 1 - (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ))
      atTop (𝓝 0) := by simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hs
  apply squeeze_zero' _ _ hu
  · exact Eventually.of_forall (fun T => div_nonneg (strictTail_nonneg _ _) (Nat.cast_nonneg _))
  · filter_upwards [eventually_count_pos] with T ht
    have hp : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast ht
    have hline : (simpleCriticalCount T : ℝ) ≤ (N0 0 T : ℝ) := by
      rw [← criticalLineCount_eq_RvM_line]
      exact_mod_cast simpleCriticalCount_le_criticalLineCount T
    have htotal := strictTail_zero_add_onLineCount T
    calc
      strictTail T 0 / (Ncount 0 T : ℝ) ≤
          ((Ncount 0 T : ℝ)-(simpleCriticalCount T : ℝ))/(Ncount 0 T : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hp.le
      _ = _ := by rw [sub_div, div_self hp.ne']

end RiemannResearch.Analysis.ActualZeroCollisionCertificate

namespace RiemannResearch.RH.Pareto.ReflectedTransport
open RiemannResearch.Analysis ActualZeroOrdinate MontgomeryPositiveGap ActualZeroCollisionCertificate

theorem actualWasserstein_little_o_of_positiveGapPCC {a κ : ℝ}
    (ha : 0 < a) (hκ : 0 < κ) (hD : UniformSelbergDensity a)
    (hclear : ∀ᶠ T : ℝ in atTop, ∀ j : Copies T,
      copyDisplacement T j ≤ 1/2 - κ/Real.log T)
    (hp : PositiveGapPCC) (hf : FujiiArgumentIncrementUpper) :
    Tendsto (fun T : ℝ => (Real.log T)^2 * actualWasserstein T) atTop (𝓝 0) :=
  actualWasserstein_little_o_inverse_log_sq ha hκ hD hclear
    (offline_fraction_tendsto_zero_of_glss (glss_counts_of_positiveGapPCC hp hf))

theorem actualWasserstein_little_o_of_four_point_windows {a κ : ℝ}
    (ha : 0 < a) (hκ : 0 < κ) (hD : UniformSelbergDensity a)
    (hclear : ∀ᶠ T : ℝ in atTop, ∀ j : Copies T,
      copyDisplacement T j ≤ 1/2 - κ/Real.log T)
    {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {X : ℚ → Ξ → ℕ} {N : ℚ → ℕ → Ξ → ℕ} (h : FourPointWindowTests ν X N) :
    Tendsto (fun T : ℝ => (Real.log T)^2 * actualWasserstein T) atTop (𝓝 0) :=
  actualWasserstein_little_o_inverse_log_sq ha hκ hD hclear
    (offline_fraction_tendsto_zero_of_glss (glss_counts_of_four_point_windows h).2)

end RiemannResearch.RH.Pareto.ReflectedTransport
end
