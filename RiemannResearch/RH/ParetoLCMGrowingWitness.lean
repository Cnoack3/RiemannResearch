import RiemannResearch.RH.ParetoLCMPalmBounds
import RiemannResearch.RH.ParetoResidualBoundaryEnergy

/-! # Recovery of physical Fourier energy on expanding unfolded windows

The reference frequency is `ξ = t/(2π)`. Pulling back a fixed physical frequency
band along the stage chart gives an unfolded window of width proportional to
`log (N+1)`. The results concern individual vectors and assume strong physical
convergence where it is used. They do not assert convergence of the reduced-Palm
projections or identify witness energy with the full trace deficit.
-/
noncomputable section
open Filter MeasureTheory FourierTransform Set
open scoped Topology
namespace RiemannResearch.RH.Pareto.SparseComposite
open QFullDivisorProjection

/-- Unfolded points whose angular height divided by `2π` belongs to `B`. -/
def physicalBandPullback (L c : ℝ) (B : Set ℝ) : Set ℝ :=
  (fun x : ℝ => c/(2*Real.pi) + L⁻¹*x) ⁻¹' B

theorem integral_physicalBandPullback {L : ℝ} (hL : 0 < L) (c : ℝ)
    {B : Set ℝ} (hB : MeasurableSet B) (g : ℝ → ℝ) :
    (∫ x in physicalBandPullback L c B, L⁻¹ * g (c/(2*Real.pi) + L⁻¹*x)) =
      ∫ ξ in B, g ξ := by
  let b := c/(2*Real.pi)
  have hpre : MeasurableSet (physicalBandPullback L c B) :=
    hB.preimage (by fun_prop)
  have he : (physicalBandPullback L c B).indicator (fun x => L⁻¹ * g (b+L⁻¹*x)) =
      fun x => L⁻¹ * B.indicator g (b+L⁻¹*x) := by
    funext x
    by_cases hx : b+L⁻¹*x ∈ B
    · rw [indicator_of_mem (show x ∈ physicalBandPullback L c B from hx), indicator_of_mem hx]
    · rw [indicator_of_notMem (show x ∉ physicalBandPullback L c B from hx),
        indicator_of_notMem hx, mul_zero]
  have hc := Measure.integral_comp_inv_mul_left (fun y : ℝ => B.indicator g (b+y)) L
  change (∫ x in physicalBandPullback L c B, L⁻¹ * g (b+L⁻¹*x)) = _
  rw [← integral_indicator hpre, he, integral_const_mul]
  simp only [abs_of_pos hL, integral_add_left_eq_self, smul_eq_mul] at hc
  rw [hc, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul, integral_indicator hB]

theorem bandEnergy_eq_restriction (B : Set ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (∫ ξ in B, ‖u ξ‖ ^ 2) = ‖LpToLpRestrictCLM ℝ ℂ ℂ volume 2 B u‖ ^ 2 := by
  let v := LpToLpRestrictCLM ℝ ℂ ℂ volume 2 B u
  have hv : v =ᵐ[volume.restrict B] u := LpToLpRestrictCLM_coeFn ℂ B u
  have hn := L2.inner_def (𝕜 := ℂ) v v
  simp only [inner_self_eq_norm_sq_to_K] at hn
  norm_cast at hn
  calc
    (∫ ξ in B, ‖u ξ‖ ^ 2) = ∫ ξ in B, ‖v ξ‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [hv] with ξ hξ
      rw [hξ]
    _ = _ := hn.symm

/-- Restricted energy is continuous for strong convergence of complex L²
boundary witnesses, including functions assembled from complex class features. -/
theorem bandEnergy_tendsto_of_strong {u : ℕ → Lp ℂ 2 (volume : Measure ℝ)}
    {v : Lp ℂ 2 (volume : Measure ℝ)} (hu : Tendsto u atTop (𝓝 v)) (B : Set ℝ) :
    Tendsto (fun j => ∫ ξ in B, ‖u j ξ‖ ^ 2) atTop (𝓝 (∫ ξ in B, ‖v ξ‖ ^ 2)) := by
  simp only [bandEnergy_eq_restriction]
  exact (((LpToLpRestrictCLM ℝ ℂ ℂ volume 2 B).continuous.tendsto v).comp hu).norm.pow 2

private theorem logPeriod_pos (j : ℕ) : 0 < Real.log ((compositeIndex j : ℝ)+1) := by
  have hj : 0 < compositeIndex j := by
    dsimp [compositeIndex]
    have := compositePeriod_ge j
    omega
  have hp : (0 : ℝ) < compositeIndex j := by exact_mod_cast hj
  exact Real.log_pos (by linarith)

/-- A strong physical limit recovers its actual Fourier energy on the growing
pullback of every fixed Borel band, even for moving centers. -/
theorem physicalBand_energy_tendsto {f : ℕ → ThresholdHilbert} {v : ThresholdHilbert}
    (hf : Tendsto f atTop (𝓝 v)) (c : ℕ → ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    let L (j : ℕ) := Real.log ((compositeIndex j : ℝ)+1)
    Tendsto (fun j => ∫ x in physicalBandPullback (L j) (c j) B,
      (L j)⁻¹ * ‖paretoMellinLogFourier (f j) (c j/(2*Real.pi)+(L j)⁻¹*x)‖ ^ 2)
      atTop (𝓝 (∫ ξ in B, ‖paretoMellinLogFourier v ξ‖ ^ 2)) := by
  dsimp only
  have he (j : ℕ) := integral_physicalBandPullback (logPeriod_pos j) (c j) hB
    (fun ξ => ‖paretoMellinLogFourier (f j) ξ‖ ^ 2)
  simp only [he]
  apply bandEnergy_tendsto_of_strong _ B
  change Tendsto (fun j => 𝓕 (paretoMellinLogIsometry (f j))) atTop
    (𝓝 (𝓕 (paretoMellinLogIsometry v)))
  exact ((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.tendsto _).comp
    ((paretoMellinLogIsometry.continuous.tendsto v).comp hf)

/-- For bounded physical site sequences the limiting band energy can also
be read through the literal pointwise Mellin transform, with `t = 2π ξ`. -/
theorem physicalBand_energy_eq_mellin_of_bounded (f : ThresholdHilbert) {C : ℝ}
    (hb : ∀ k, |hilbertSequence f k| ≤ C) (B : Set ℝ) :
    (∫ ξ in B, ‖paretoMellinLogFourier f ξ‖ ^ 2) =
      ∫ ξ in B, ‖paretoMellin f (MellinFrequency.criticalPoint (2*Real.pi*ξ))‖ ^ 2 := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (μ := volume) (s := B)
    (paretoMellinLogFourier_ae_eq_of_bounded f hb)] with ξ hξ
  rw [hξ]

/-- Every threshold strictly below the energy of a strong physical limit is
eventually exceeded on a single bounded physical band. Its unfolded pullback
grows with the logarithm of the period; the theorem gives no fixed unfolded
window when the threshold is positive. -/
theorem exists_band_eventually_recovers {f : ℕ → ThresholdHilbert} {v : ThresholdHilbert}
    (hf : Tendsto f atTop (𝓝 v)) (c : ℕ → ℝ) {a : ℝ} (ha : a < ‖v‖ ^ 2) :
    let L (j : ℕ) := Real.log ((compositeIndex j : ℝ)+1)
    ∃ n : ℕ, ∀ᶠ j in atTop,
      a < ∫ x in physicalBandPullback (L j) (c j) (Icc (-(n : ℝ)) n),
        (L j)⁻¹ * ‖paretoMellinLogFourier (f j) (c j/(2*Real.pi)+(L j)⁻¹*x)‖ ^ 2 := by
  let B (n : ℕ) := Icc (-(n : ℝ)) n
  have hmono : Monotone B := by
    intro m n hmn
    have h : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact Icc_subset_Icc (neg_le_neg h) h
  have hall : (⋃ n, B n) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    exact mem_iUnion.mpr ⟨n,
      (abs_le.mp hn.le)⟩
  have hu := Lp.memLp (paretoMellinLogFourier v)
  have hi := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have htot := tendsto_setIntegral_of_monotone (s := B) (fun _ => measurableSet_Icc)
    hmono hi.integrableOn
  rw [hall, setIntegral_univ,
    RiemannResearch.RH.ParetoResidualBoundaryEnergy.paretoMellinLogFourier_integral_energy] at htot
  obtain ⟨n, hn⟩ := (htot.eventually (lt_mem_nhds ha)).exists
  exact ⟨n, (physicalBand_energy_tendsto hf c (B := B n) measurableSet_Icc).eventually
    (lt_mem_nhds hn)⟩

end RiemannResearch.RH.Pareto.SparseComposite
