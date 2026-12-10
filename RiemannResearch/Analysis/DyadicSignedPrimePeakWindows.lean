import RiemannResearch.Analysis.DyadicPrimePeakMass

/-!
# Both frequency signs in the microscopic prime-peak estimate

The actual finite-height signed power is even. Reflection therefore controls
the positive and negative peak windows simultaneously, without parity or
continuity assumptions on the bounded Fourier test.
-/

noncomputable section
open MeasureTheory Filter Set Zeta23
open scoped Topology ENNReal BigOperators
namespace RiemannResearch.Analysis.DyadicSignedPairRemainder

theorem signedPower_even {T : ℝ} (hT : 1 ≤ T) (u : ℝ) :
    rawPower T (-u)-complexPower T (-u) = rawPower T u-complexPower T u := by
  rw [rawPower_even hT,complexPower_even]

def signedPrimePeakWindows (T R : ℝ) (P : Finset ℕ) : Set ℝ :=
  primePeakWindows T R P ∪ ((fun u : ℝ => -u) ⁻¹' primePeakWindows T R P)

private theorem reflected_peak_integral {T : ℝ} (hT : 1 ≤ T) (W : Set ℝ) (test : ℝ → ℂ) :
    (∫⁻ u in ((fun v : ℝ => -v) ⁻¹' W), ENNReal.ofReal ‖test u*(rawPower T u-complexPower T u)‖) =
      ∫⁻ u in W, ENNReal.ofReal ‖test (-u)*(rawPower T u-complexPower T u)‖ := by
  let f := fun u : ℝ => ENNReal.ofReal ‖test (-u)*(rawPower T u-complexPower T u)‖
  calc
    _ = ∫⁻ u in ((fun v : ℝ => -v) ⁻¹' W), f (-u) := by
      apply lintegral_congr
      intro u
      simp only [f,neg_neg,signedPower_even hT]
    _ = ∫⁻ u in W, f u := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding f W

/-- The whole signed union contributes vanishing absolute mass to every
uniformly bounded moving Fourier weight. The test itself can be asymmetric. -/
theorem signed_prime_peak_test_tendsto {ι : Type*} {l : Filter ι} {T : ι → ℝ}
    {R η M : ℝ} (hR : 0 ≤ R) (hη : 0 < η) (hM : 0 ≤ M) (hT : Tendsto T l atTop)
    (P : ι → Finset ℕ) (hp : ∀ᶠ i in l, ∀ p ∈ P i, p.Prime ∧ (p:ℝ) ≤ (Real.log (T i))^(2-η))
    (test : ι → ℝ → ℂ) (hw : ∀ᶠ i in l, ∀ u ∈ signedPrimePeakWindows (T i) R (P i), ‖test i u‖ ≤ M) :
    Tendsto (fun i => ∫⁻ u in signedPrimePeakWindows (T i) R (P i),
      ENNReal.ofReal ‖test i u*(rawPower (T i) u-complexPower (T i) u)‖) l (𝓝 0) := by
  have hpos := prime_peak_test_union_tendsto hR hη hM hT P hp test (by
    filter_upwards [hw] with i hi
    intro u hu
    exact hi u (Or.inl hu))
  have hneg := prime_peak_test_union_tendsto hR hη hM hT P hp (fun i u => test i (-u)) (by
    filter_upwards [hw] with i hi
    intro u hu
    apply hi (-u) (Or.inr ?_)
    change -(-u) ∈ primePeakWindows (T i) R (P i)
    simpa only [neg_neg] using hu)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0:ℝ≥0∞)))
    (by simpa only [add_zero] using hpos.add hneg) (Eventually.of_forall fun _ => zero_le) _
  filter_upwards [hT.eventually_ge_atTop 1] with i ht
  let W := primePeakWindows (T i) R (P i)
  let f := fun u : ℝ => ENNReal.ofReal ‖test i u*(rawPower (T i) u-complexPower (T i) u)‖
  apply (lintegral_union_le f W ((fun u : ℝ => -u) ⁻¹' W)).trans_eq
  rw [reflected_peak_integral ht W (test i)]

end RiemannResearch.Analysis.DyadicSignedPairRemainder
