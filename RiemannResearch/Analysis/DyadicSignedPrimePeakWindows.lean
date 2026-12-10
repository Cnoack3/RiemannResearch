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

/-- Quantitative two-sided estimate, uniform even over height-dependent
subfamilies and asymmetric bounded Fourier weights. -/
theorem signed_prime_peak_test_bound {R η : ℝ} (hR : 0 ≤ R) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ (Real.log T)^(2-η)) →
      ∀ M : ℝ, 0 ≤ M → ∀ w : ℝ → ℂ, (∀ u ∈ signedPrimePeakWindows T R P, ‖w u‖ ≤ M) →
      (∫⁻ u in signedPrimePeakWindows T R P, ENNReal.ofReal ‖w u*(rawPower T u-complexPower T u)‖) ≤
        ENNReal.ofReal (M*(C*(Real.log (Real.log T))^3/(Real.log T)^2)) := by
  obtain ⟨C,hC,h⟩ := prime_peak_union_bound hR hη
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ),(Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 0]
    with T ht hT hlog P hP M hM w hw
  let W := primePeakWindows T R P
  let D := signedPrimePeakWindows T R P
  let f := fun u => ENNReal.ofReal ‖rawPower T u-complexPower T u‖
  let B := C*(Real.log (Real.log T))^3/(Real.log T)^2
  have hB : 0 ≤ B := div_nonneg (mul_nonneg hC.le (pow_nonneg hlog 3)) (sq_nonneg _)
  have hW : MeasurableSet W := MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ => measurableSet_Icc
  have hD : MeasurableSet D := hW.union (hW.preimage measurable_neg)
  have href : (∫⁻ u in ((fun v : ℝ => -v) ⁻¹' W), f u) = ∫⁻ u in W, f u := by
    simpa only [one_mul] using reflected_peak_integral hT W (fun _ => (1:ℂ))
  have hu : (∫⁻ u in D, f u) ≤ ENNReal.ofReal (B+B) := by
    apply (lintegral_union_le f W ((fun v : ℝ => -v) ⁻¹' W)).trans
    rw [href,ENNReal.ofReal_add hB hB]
    exact add_le_add (ht P hP) (ht P hP)
  calc
    _ ≤ ∫⁻ u in D, ENNReal.ofReal M*f u := by
      apply setLIntegral_mono' hD
      intro u hu'
      rw [norm_mul,← ENNReal.ofReal_mul hM]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hw u hu') (norm_nonneg _))
    _ = ENNReal.ofReal M * ∫⁻ u in D, f u := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal (B+B) := mul_le_mul_of_nonneg_left hu bot_le
    _ = _ := by rw [← ENNReal.ofReal_mul hM]; congr 1; dsimp [B]; ring

end RiemannResearch.Analysis.DyadicSignedPairRemainder
