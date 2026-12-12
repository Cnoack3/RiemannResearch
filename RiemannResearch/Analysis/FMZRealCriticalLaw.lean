import RiemannResearch.Analysis.FMZRealBandContour
import RiemannResearch.Analysis.FMZSmallFrequencyNecessity

/-!
# Small-frequency FMZ criteria from the actual uniform real contour
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open ActualZeroOrdinate ZeroOrdinate

/-- Countably many real frequencies with controlled radial growth and
punctured small-frequency tails. The contour estimate is internal. -/
theorem actual_FMZ_of_small_frequency_tail_of_density {ι : Type*}
    (a : ι → ℂ) (r u : ι → ℝ) {M : ℝ} (hM : 0 ≤ M) (hr : ∀ k, 0 ≤ r k)
    (ha : Summable fun k => ‖a k‖)
    (hweak : Tendsto (fun x : ℝ => x * modeTail a r x) atTop (𝓝 0))
    (hsmall : Tendsto (fun x : ℝ => x * nearZeroMass u (fun k => ‖a k‖) x) atTop (𝓝 0))
    (hgrowth : ∀ k, a k ≠ 0 → |u k| ≤ M * r k) {slope : ℝ} (hslope : 0 < slope) (hD : UniformSelbergDensity slope) :
    Tendsto (fun T : ℝ => ∑' k, a k * ordinateMode T (u k)) atTop
      (𝓝 (∑' k, a k * mainMode (u k))) :=
  actual_FMZ_of_small_frequency_tail a r u hM hr ha hweak hsmall hgrowth
    realLandauBand_unconditional hslope hD

/-- The signed law for an individual torus test under the punctured small-frequency
condition, using the uniform real contour and a one-log Selberg density estimate. -/
theorem criticalSobolev_FMZ_of_small_frequency_tail_of_density {d : ℕ} (α : Fin d → ℝ)
    (a : (Fin d → ℤ) → ℂ) (henergy : Summable (FMZCriticalSobolev.energy a))
    (hsmall : Tendsto (fun x : ℝ => x * nearZeroMass (angularFrequency α) (fun k => ‖a k‖) x)
      atTop (𝓝 0)) {slope : ℝ} (hslope : 0 < slope) (hD : UniformSelbergDensity slope) :
    Tendsto (fun T : ℝ => (ActualZeroOrdinate.sum T (fun ρ =>
      centeredOrbitTest a (angularFrequency α) ρ.im)) / (T : ℂ))
      atTop (𝓝 (∑' k, a k * mainMode (angularFrequency α k))) := by
  have ha := FMZCriticalSobolev.summable_norm_of_energy henergy
  simp_rw [centeredOrbitTest_exchange _ _ ha]
  apply actual_FMZ_of_small_frequency_tail (slope := slope) a (fun k => ‖k‖) (angularFrequency α)
    (M := (2 * Real.pi) * ∑ i, |α i|) (by positivity) norm_nonneg ha
    (FMZCriticalSobolev.tendsto_radius_mul_tail henergy) hsmall
  · intro k _
    exact angularFrequency_bound α k
  · exact realLandauBand_unconditional
  · exact hslope
  · exact hD

/-- Sufficiency in the all-critical-tests inverse-weight criterion. -/
theorem criticalSobolev_FMZ_of_small_inverse_mass_of_density {d : ℕ} (α : Fin d → ℝ)
    {C : ℝ} (hC : ∀ X : ℝ, 1 ≤ X → X ^ 2 * smallFrequencyInverseMass (angularFrequency α) X ≤ C)
    {slope : ℝ} (hslope : 0 < slope) (hD : UniformSelbergDensity slope)
    (a : (Fin d → ℤ) → ℂ) (henergy : Summable (FMZCriticalSobolev.energy a)) :
    Tendsto (fun T : ℝ => (ActualZeroOrdinate.sum T (fun ρ =>
      centeredOrbitTest a (angularFrequency α) ρ.im)) / (T : ℂ))
      atTop (𝓝 (∑' k, a k * mainMode (angularFrequency α k))) :=
  criticalSobolev_FMZ_of_small_frequency_tail_of_density α a henergy
    (small_frequency_tail_of_inverse_mass _ henergy hC) hslope hD

/-- Under the positive-slope density estimate, the single arithmetic inverse-mass
bound is equivalent to the actual signed limit for every critical Sobolev test. -/
theorem all_critical_tests_iff_small_inverse_mass_of_density {d : ℕ} (α : Fin d → ℝ)
    {slope : ℝ} (hslope : 0 < slope) (hD : UniformSelbergDensity slope) :
    (∀ a : (Fin d → ℤ) → ℂ, Summable (FMZCriticalSobolev.energy a) →
      Tendsto (fun T : ℝ =>
        (ActualZeroOrdinate.sum T (fun ρ => centeredOrbitTest a (angularFrequency α) ρ.im)) / (T : ℂ))
        atTop (𝓝 (∑' k, a k * mainMode (angularFrequency α k)))) ↔
    ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → X ^ 2 * smallFrequencyInverseMass (angularFrequency α) X ≤ C := by
  constructor
  · intro hall
    by_contra hbad
    obtain ⟨a, T, ha, hT, hun⟩ := unbounded_critical_test_of_unbounded_inverse_mass _ hbad
    exact hun (Metric.isBounded_range_of_tendsto _ (((hall a ha).comp hT).norm)).bddAbove
  · rintro ⟨C, hC⟩ a ha
    exact criticalSobolev_FMZ_of_small_inverse_mass_of_density α hC hslope hD a ha

end RiemannResearch.Analysis.GeneralFrequencyFMZ
