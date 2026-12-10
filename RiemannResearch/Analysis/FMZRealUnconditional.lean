import RiemannResearch.Analysis.FMZRealSignedEstimate
import RiemannResearch.Analysis.FMZEndpointQuotient

/-!
# The unconditional critical FMZ criterion for real vectors

Decay of the punctured small-frequency coefficient mass suffices for each
individual critical test. For all tests at once the necessary and
sufficient condition is bounded scaled inverse mass in that same region.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open ActualZeroOrdinate FMZCriticalSobolev FMZQuantitativeEndpoint

theorem criticalSobolev_FMZ_of_small_frequency_tail_unconditional {d : ℕ}
    (α : Fin d → ℝ) (a : Mode d → ℂ) (ha : Summable (energy a))
    (hsmall : Tendsto (fun X : ℝ => X * nearZeroMass (angularFrequency α) (fun k => ‖a k‖) X)
      atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => ActualZeroOrdinate.sum T
      (fun ρ => centeredOrbitTest a (angularFrequency α) ρ.im) / (T : ℂ)) atTop
      (𝓝 (∑' k, a k * mainMode (angularFrequency α k))) := by
  classical
  by_cases hz : ∃ i, α i ≠ 0
  · obtain ⟨i, hi⟩ := hz
    obtain ⟨b, A, D, hb, _, _, he⟩ := eventually_real_signed_estimate α i hi
    have hcl := clippedMass_tendsto_zero a (angularHom α) (summable_norm_of_energy ha) hb
    have hX := Real.tendsto_log_atTop.atTop_div_const (by norm_num : (0 : ℝ)<4)
    have hs := ((hsmall.comp hX).const_mul (4 * A))
    have hnear : Tendsto (fun T : ℝ => A * (Real.log T *
        nearZeroMass (angularHom α) (fun k => ‖a k‖) (Real.log T / 4))) atTop (𝓝 0) := by
      rw [mul_zero] at hs
      apply hs.congr'
      apply Eventually.of_forall
      intro T
      let m := nearZeroMass (angularFrequency α) (fun k => ‖a k‖) (Real.log T / 4)
      change (4 * A) * (Real.log T / 4 * m) = A * (Real.log T * m)
      ring
    apply tendsto_sub_nhds_zero_iff.1
    apply squeeze_zero_norm' (he.mono (fun _ hT => hT a ha))
    simpa only [zero_add, mul_zero] using (hcl.add hnear).add (criticalSignedRate_tendsto_zero.const_mul (D * energyNorm a))
  · have hzero : ∀ i, α i = 0 := by simpa only [not_exists, not_not] using hz
    have hv (k : Mode d) : angularFrequency α k = 0 := by simp [angularFrequency, hzero]
    simp [hv, centeredOrbitTest, mainMode, orient, ActualZeroOrdinate.sum, tendsto_const_nhds]


/-- Exact arithmetic criterion for every fixed signed critical Sobolev test. -/
theorem all_critical_tests_iff_small_inverse_mass_unconditional {d : ℕ} (α : Fin d → ℝ) :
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
    exact criticalSobolev_FMZ_of_small_frequency_tail_unconditional α a ha
      (small_frequency_tail_of_inverse_mass _ ha hC)

/-- info: 'RiemannResearch.Analysis.GeneralFrequencyFMZ.all_critical_tests_iff_small_inverse_mass_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms all_critical_tests_iff_small_inverse_mass_unconditional

end RiemannResearch.Analysis.GeneralFrequencyFMZ

namespace RiemannResearch.Analysis.FMZEndpointQuotient
open GeneralFrequencyFMZ FMZQuantitativeEndpoint

/-- The signed law for all critical tests, in coordinates adapted to the
rational rank of the direction. All ordinate and contour estimates are unconditional. -/
theorem all_critical_tests_iff_quotient_floor_unconditional {d : ℕ} (α : Fin d → ℝ) :
    ∃ m q : ℕ, d = m + q ∧ m = Module.finrank ℚ (Submodule.span ℚ (Set.range α)) ∧
    ∃ e : (Mode m × Mode q) ≃ₗ[ℤ] Mode d,
    ∃ w : Mode m →+ ℝ, Function.Injective w ∧
      (∀ z, angularFrequency α (e z) = w z.1) ∧
      ((∀ a : Mode d → ℂ, Summable (FMZCriticalSobolev.energy a) →
        Tendsto (fun T : ℝ => (ActualZeroOrdinate.sum T (fun ρ =>
          centeredOrbitTest a (angularFrequency α) ρ.im)) / (T : ℂ))
          atTop (𝓝 (∑' k, a k * mainMode (angularFrequency α k)))) ↔
       ∃ C : ℝ, 0 < C ∧ ∀ l, l ≠ 0 →
         Real.exp (-(C * (1 + ‖l‖) ^ (((m : ℝ) + 2) / 2))) ≤ |w l|) := by
  obtain ⟨m, q, hdim, hrank, e, w, hinj, hfreq, hfloor⟩ := quotient_diophantine_criterion α
  exact ⟨m, q, hdim, hrank, e, w, hinj, hfreq,
    (all_critical_tests_iff_small_inverse_mass_unconditional α).trans hfloor⟩

end RiemannResearch.Analysis.FMZEndpointQuotient
