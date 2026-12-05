import RiemannResearch.Analysis.InghamBandTieDensity
import RiemannResearch.Analysis.XiEvenGridZeroWindow

/-! # The two orders of limit for the in-band consecutive-gap put -/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.ActualInfinitePrimeTorus
open ActualZeroOrdinate ActualZeroCollisionCertificate MontgomeryPositiveGap

/-- If the fixed-strike puts have limits, a zero right slope of the limiting
put is sufficient. The strike is fixed before the cutoff tends to infinity. -/
theorem simpleCritical_density_of_originalBandShortfall_limit
    (g A : ℝ → ℝ) (hg : ∀ᶠ T : ℝ in atTop, 0 ≤ g T)
    (hA : ∀ q : ℝ, 0 < q → Tendsto (fun T => originalBandShortfall T (g T) q)
      atTop (𝓝 (A q)))
    (hslope : Tendsto (fun q : ℝ => A q / q) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  apply simpleCritical_density_of_originalBandShortfall g hg
  intro ε hε
  have he : ∀ᶠ q : ℝ in 𝓝[>] 0, 0 < q ∧ A q / q < ε :=
    (show ∀ᶠ q : ℝ in 𝓝[>] 0, 0 < q from self_mem_nhdsWithin).and
      (hslope.eventually (eventually_lt_nhds hε))
  obtain ⟨q, hq, hm⟩ := he.exists
  refine ⟨q, hq, ?_⟩
  exact ((hA q hq).eventually (eventually_lt_nhds ((div_lt_iff₀ hq).mp hm))).mono
    fun _ h => h.le

/-- An adaptively selected vanishing strike can always read the exact finite tie
fraction, since every positive gap in a fixed finite sample is bounded away from 0.
There is no universality estimate for a specified sequence of strikes in this statement. -/
theorem exists_originalBandShortfall_reading_strike (g : ℝ → ℝ) :
    ∃ q : ℝ → ℝ, (∀ T, 0 < q T) ∧ Tendsto q atTop (𝓝 0) ∧
      ∀ᶠ T : ℝ in atTop, originalBandShortfall T (g T) (q T) / q T =
        (originalBandTieCount T (g T) : ℝ) / (Ncount 0 T : ℝ) := by
  classical
  have hex (T : ℝ) : ∃ q : ℝ, 0 < q ∧ (1 < T → q ≤ T⁻¹ ∧
      originalBandShortfall T (g T) q / q =
        (originalBandTieCount T (g T) : ℝ) / (Ncount 0 T : ℝ)) := by
    by_cases hT : 1 < T
    · have hi : 0 < T⁻¹ := inv_pos.mpr (zero_lt_one.trans hT)
      have he : ∀ᶠ q : ℝ in 𝓝[>] 0, 0 < q ∧ q < T⁻¹ ∧ originalBandShortfall T (g T) q / q =
          (originalBandTieCount T (g T) : ℝ) / (Ncount 0 T : ℝ) := by
        filter_upwards [self_mem_nhdsWithin,
          (eventually_lt_nhds hi).filter_mono nhdsWithin_le_nhds,
          originalBandShortfall_eventually_zeroStrike hT (g T)] with q hp hs hr
        exact ⟨hp, hs, hr⟩
      obtain ⟨q, hp, hs, hr⟩ := he.exists
      exact ⟨q, hp, fun _ => ⟨hs.le,hr⟩⟩
    · exact ⟨1, zero_lt_one, fun h => (hT h).elim⟩
  choose q hpos hread using hex
  refine ⟨q, hpos, ?_, ?_⟩
  · apply squeeze_zero' (Eventually.of_forall (fun T => (hpos T).le)) _
      (tendsto_inv_atTop_zero : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0))
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact (hread T hT).1
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact (hread T hT).2

/-- Density one is equivalent to the existence of a shrinking sequence of positive
strikes with a vanishing put per unit strike. The forward implication can choose the
strike from each sample and is not a proof of convergence at prescribed strikes. -/
theorem simpleCritical_density_iff_exists_shrinking_originalBandShortfall
    (g : ℝ → ℝ) (hg : ∀ᶠ T : ℝ in atTop, 0 ≤ g T) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ↔
    ∃ q : ℝ → ℝ, (∀ T, 0 < q T) ∧ Tendsto q atTop (𝓝 0) ∧
      Tendsto (fun T => originalBandShortfall T (g T) (q T) / q T) atTop (𝓝 0) := by
  rw [simpleCritical_density_iff_originalBandTieDensity g hg]
  constructor
  · intro h
    obtain ⟨q, hp, hz, hr⟩ := exists_originalBandShortfall_reading_strike g
    exact ⟨q, hp, hz, h.congr' (hr.mono fun _ e => e.symm)⟩
  · rintro ⟨q, hp, -, hz⟩
    apply squeeze_zero' (Eventually.of_forall fun T => by positivity) _ hz
    exact Eventually.of_forall fun T => (le_div_iff₀ (hp T)).mpr
      (originalBandTieFraction_mul_le_shortfall T (g T) (q T) (hp T).le)

/-- Fixed-height exclusion, certified independently by the finite prime grid. -/
theorem zeroInteriorGapCount_through_1007_div_50 {T : ℝ} (hT : T ≤ 1007/50) :
    zeroInteriorGapCount T = 0 := by
  apply (zeroInteriorGapCount_eq_zero_iff T).mpr
  intro ρ hρ
  obtain ⟨hz, hp, hle⟩ := mem_cutoff.mp hρ
  have h := XiEvenGridZeroWindow.simple_critical_through_1007_div_50 ⟨ρ,hz⟩
    (by simpa only [abs_of_pos hp] using hle.trans hT)
  exact ⟨h.2,h.1⟩

/-- One fixed location with a genuinely zero microscopic slope. Every
cutoff from 1 to 20.14 is covered by the existing arithmetic certificate. -/
theorem originalBandShortfall_zeroSlope_through_1007_div_50 {T : ℝ}
    (hT : 1 < T) (hB : T ≤ 1007/50) (g : ℝ) :
    ∀ᶠ q : ℝ in 𝓝[>] (0 : ℝ), originalBandShortfall T g q / q = 0 := by
  have hc := (originalBandTieCount_bounds T g).1
  rw [zeroInteriorGapCount_through_1007_div_50 hB] at hc
  simpa only [Nat.eq_zero_of_le_zero hc, Nat.cast_zero, zero_div] using
    originalBandShortfall_eventually_zeroStrike hT g

#print axioms originalBandShortfall_zeroSlope_through_1007_div_50

#print axioms simpleCritical_density_of_originalBandShortfall_limit
#print axioms simpleCritical_density_iff_exists_shrinking_originalBandShortfall
end RiemannResearch.Analysis.ActualInfinitePrimeTorus
