import RiemannResearch.RH.ParetoLCMPalmBounds
import RiemannResearch.RH.IntegerDPPMellinObstruction
import RiemannResearch.RH.MellinModeOrthonormality

/-! # A fixed physical vector has vanishing energy in a running-LCM window

The unitary Fourier variable is the critical-line height divided by 2π.
Consequently, the Fourier footprint of a bounded unfolded window has length
tending to zero. Absolute continuity of the energy integral applies even
when the physical vector has no pointwise boundary Mellin transform.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace RiemannResearch.RH.Pareto.SparseComposite
open QFullDivisorProjection CoefficientStabilization

/-- Width multiplier in ordinary Fourier frequency, with the repository's
running-LCM period. -/
def lcmFourierScale (j : ℕ) : ℝ := (Real.log ((compositeIndex j : ℝ) + 1))⁻¹

/-- The image of an unfolded window in ordinary Fourier frequency. -/
def lcmFourierWindow (j : ℕ) (c : ℝ) (W : Set ℝ) : Set ℝ :=
  (fun x => c / (2 * Real.pi) + x * lcmFourierScale j) '' W

theorem lcmFourierWindow_chartHeight (j : ℕ) (c : ℝ) (W : Set ℝ) :
    lcmFourierWindow j c W =
      (fun x => chartHeight (compositeIndex j) c x / (2 * Real.pi)) '' W := by
  have hp : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  unfold lcmFourierWindow
  congr 1
  funext x
  unfold chartHeight lcmFourierScale
  rw [add_div]
  congr 1
  simp only [div_eq_mul_inv]
  calc
    _ = x * (Real.log ((compositeIndex j : ℝ) + 1))⁻¹ *
      ((2 * Real.pi) * (2 * Real.pi)⁻¹) := by rw [mul_inv_cancel₀ hp, mul_one]
    _ = _ := by ring

theorem lcmFourierScale_tendsto_zero :
    Tendsto lcmFourierScale atTop (𝓝 0) := by
  have hlog : Tendsto (fun j => Real.log ((compositeIndex j : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_mono (fun j => show (compositeIndex j : ℝ) ≤
        (compositeIndex j : ℝ) + 1 by linarith)
        (tendsto_natCast_atTop_atTop.comp compositeIndex_tendsto))
  exact tendsto_inv_atTop_zero.comp hlog

theorem volume_lcmFourierWindow_tendsto_zero (c : ℕ → ℝ)
    {W : Set ℝ} {R : ℝ} (hsub : W ⊆ Icc (-R) R) :
    Tendsto (fun j => volume (lcmFourierWindow j (c j) W)) atTop (𝓝 0) := by
  have hu : Tendsto (fun j => ENNReal.ofReal ((2 * R) * lcmFourierScale j))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp
      (by simpa using (lcmFourierScale_tendsto_zero.const_mul (2 * R)) :
        Tendsto (fun j => (2 * R) * lcmFourierScale j) atTop (𝓝 0))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => zero_le) _
  intro j
  let b := c j / (2 * Real.pi)
  let a := lcmFourierScale j
  have ha : 0 ≤ a := inv_nonneg.mpr (Real.log_nonneg (by
    have hn : 0 ≤ (compositeIndex j : ℝ) := Nat.cast_nonneg _
    linarith))
  have hs : lcmFourierWindow j (c j) W ⊆ Icc (b - R*a) (b + R*a) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨hl,hr⟩ := hsub hx
    change b - R*a ≤ b+x*a ∧ b+x*a ≤ b + R*a
    constructor
    · have := mul_le_mul_of_nonneg_right hl ha
      linarith
    · linarith only [mul_le_mul_of_nonneg_right hr ha]
  calc
    volume (lcmFourierWindow j (c j) W) ≤ volume (Icc (b - R*a) (b+R*a)) := measure_mono hs
    _ = ENNReal.ofReal ((2 * R) * lcmFourierScale j) := by
      rw [Real.volume_Icc]
      congr 1
      dsimp [a]
      ring

/-- Every fixed physical vector has vanishing Fourier energy in the bounded
unfolded window. The conclusion even permits moving centers. -/
theorem fixedPhysical_windowEnergy_tendsto_zero (f : ThresholdHilbert)
    (c : ℕ → ℝ) {W : Set ℝ} {R : ℝ} (hsub : W ⊆ Icc (-R) R) :
    Tendsto (fun j => ∫ ξ in lcmFourierWindow j (c j) W,
      ‖paretoMellinLogFourier f ξ‖ ^ 2) atTop (𝓝 0) := by
  have hm := Lp.memLp (paretoMellinLogFourier f)
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  exact hi.tendsto_setIntegral_nhds_zero (volume_lcmFourierWindow_tendsto_zero c hsub)

/-- The positive global vacancy forced by an off-line zero coexists with
vanishing window energy of the *same fixed first-site residual*. This does
not identify the energy with the trace of the stage-dependent deficit. -/
theorem offLine_globalVacancy_and_localResidual (ρ : ℂ) (hρ : (1 / 2 : ℝ) < ρ.re)
    (hne : ρ ≠ 1) (hz : riemannZeta ρ = 0) (c : ℕ → ℝ)
    {W : Set ℝ} {R : ℝ} (hsub : W ⊆ Icc (-R) R) :
    0 < IntegerDPP.limitingVacancy ∧
      Tendsto (fun j => ∫ ξ in lcmFourierWindow j (c j) W,
        ‖paretoMellinLogFourier
          (paretoPointHilbert 0 - closedSpace.starProjection (paretoPointHilbert 0)) ξ‖ ^ 2)
        atTop (𝓝 0) :=
  ⟨(IntegerDPP.mellinVacancyFloor_pos ρ hρ).trans_le
      (IntegerDPP.mellinVacancyFloor_le_limitingVacancy ρ hρ hne hz),
    fixedPhysical_windowEnergy_tendsto_zero _ c hsub⟩

end RiemannResearch.RH.Pareto.SparseComposite
