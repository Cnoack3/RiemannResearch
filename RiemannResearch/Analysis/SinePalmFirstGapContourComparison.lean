import RiemannResearch.Analysis.DyadicFirstGapContourTransform
import RiemannResearch.Analysis.AriasRodgersFirstGapDensity
import RiemannResearch.Analysis.AriasRodgersSpacingCondition
import RiemannResearch.Analysis.SinePalmFirstGapFredholm
import RiemannResearch.Analysis.SignedPrimeTwoGapPalm
import RiemannResearch.Analysis.OrdinateLagPhase
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Signed contour comparison with the reduced sine Fredholm determinant

Arias de Reyna and Rodgers, https://arxiv.org/abs/2311.13441, §5.2, use the next
point of the sine Palm process as the indexed first-gap target. The model
premise here specifies only that probability law. For one frequency the
arithmetic obligation is one signed oscillatory comparison, with any growing
width cutoff. The argument keeps the global successors of actual dyadic roots.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.SinePalmFirstGapContour
open AriasRodgersSpacing ThreePrimeFirstGap SinePalmGapBlockSieve
open DyadicFirstGapContour OrdinateLagPhase PrimeCountingWindow

/-- The model survival at a nonnegative width uses just the reduced sine law. -/
theorem firstPalm_survival {P : ProbabilityMeasure (ℕ → ℝ)} (hP : SinePalmForwardLaw P)
    {u : ℝ} (hu : 0 ≤ u) :
    (firstPalmLaw P : Measure ℝ).real (Ioi u) = palmTwoGapVoid 0 u := by
  have hc : (firstPalmLaw P : Measure ℝ).real (Iic u) = palmFirstGapCDF u := by
    rw [← first_palmBlockSeries_eq_fredholm hu]
    unfold firstPalmLaw Measure.real
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (continuous_apply 0).measurable measurableSet_Iic]
    have he : (fun y : ℕ → ℝ => y 0) ⁻¹' Iic u =
        {y | ∀ i : Fin (0 + 1), y i.val ≤ u} := by ext y; simp
    rw [he]
    exact hP 0 (fun _ => u) u hu (fun _ => le_rfl)
  have h := measureReal_add_measureReal_compl (μ := (firstPalmLaw P : Measure ℝ))
    (s := Iic u) measurableSet_Iic
  rw [compl_Iic, hc, palmFirstGapCDF] at h
  have hone : (firstPalmLaw P : Measure ℝ).real univ = 1 := by simp
  rw [hone] at h
  linarith

/-- Fourier integral of the reduced sine Fredholm survival on a finite interval. -/
def fredholmIntegral (ξ R : ℝ) : ℂ :=
  1 + (ξ : ℂ) * Complex.I * ∫ u in (0 : ℝ)..R, (palmTwoGapVoid 0 u : ℂ) * phase ξ u

/-- A clipped characteristic function written in terms of the strict survival.
This holds for any probability measure on the nonnegative half-line. -/
theorem probability_tail_integral (Q : ProbabilityMeasure ℝ)
    (hQ : ∀ᵐ g ∂(Q : Measure ℝ), 0 ≤ g) (ξ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    1 + (ξ : ℂ) * Complex.I *
        (∫ u in (0 : ℝ)..R, ((Q : Measure ℝ).real (Ioi u) : ℂ) * phase ξ u) =
      ∫ g, phase ξ (min g R) ∂Q := by
  let F (u g : ℝ) : ℂ := if u < g then phase ξ u else 0
  have hφ : Continuous (phase ξ) := by unfold phase; fun_prop
  have hm : Measurable (Function.uncurry F) := by
    change Measurable (fun z : ℝ × ℝ => if z.1 < z.2 then phase ξ z.1 else 0)
    exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (hφ.measurable.comp measurable_fst) measurable_const
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc (0 : ℝ) R)).prod (Q : Measure ℝ)) := by
    apply memLp_one_iff_integrable.mp
    apply MemLp.of_bound hm.aestronglyMeasurable 1
    apply ae_of_all
    intro z
    change ‖if z.1 < z.2 then phase ξ z.1 else 0‖ ≤ 1
    split_ifs <;> simp
  have row (u : ℝ) : (∫ g, F u g ∂Q) = ((Q : Measure ℝ).real (Ioi u) : ℂ) * phase ξ u := by
    have he : F u = (Ioi u).indicator (fun _ => phase ξ u) := by
      funext g
      by_cases h : u < g <;> simp [F, h]
    rw [he, integral_indicator measurableSet_Ioi, setIntegral_const, Complex.real_smul]
  have hw : (∫ u in (0 : ℝ)..R, ((Q : Measure ℝ).real (Ioi u) : ℂ) * phase ξ u) =
      ∫ g, (∫ u in (0 : ℝ)..R, F u g) ∂Q := by
    simp_rw [← row, intervalIntegral.integral_of_le hR]
    exact integral_integral_swap hi
  have scaled : (ξ : ℂ) * Complex.I *
      (∫ u in (0 : ℝ)..R, ((Q : Measure ℝ).real (Ioi u) : ℂ) * phase ξ u) =
      ∫ g, phase ξ (min g R) - 1 ∂Q := by
    rw [hw, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hQ] with g hg
    exact phase_cut_integral ξ hg hR
  have hint : Integrable (fun g : ℝ => phase ξ (min g R)) (Q : Measure ℝ) := by
    apply memLp_one_iff_integrable.mp
    apply MemLp.of_bound (hφ.comp (continuous_id.min continuous_const)).aestronglyMeasurable 1
    exact ae_of_all _ (fun _ => (norm_phase _ _).le)
  rw [scaled, integral_sub hint (integrable_const 1)]
  simp

/-- The truncated Fredholm expression is exactly the first Palm characteristic
function with the gap capped at the specified width. -/
theorem fredholmIntegral_eq_clipped {P : ProbabilityMeasure (ℕ → ℝ)} (hP : SinePalmForwardLaw P)
    (ξ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    fredholmIntegral ξ R = ∫ g, phase ξ (min g R) ∂(firstPalmLaw P) := by
  have hn : ∀ᵐ g ∂(firstPalmLaw P : Measure ℝ), g ∉ Iic (0 : ℝ) := by
    rw [ae_iff]
    have he : {g : ℝ | ¬ g ∉ Iic (0 : ℝ)} = Iic 0 := by ext g; simp
    rw [he]
    exact firstPalmLaw_Iic_zero hP
  have hp : ∀ᵐ g ∂(firstPalmLaw P : Measure ℝ), 0 ≤ g :=
    hn.mono fun _ h => (lt_of_not_ge h).le
  have he : (∫ u in (0 : ℝ)..R, (palmTwoGapVoid 0 u : ℂ) * phase ξ u) =
      ∫ u in (0 : ℝ)..R, ((firstPalmLaw P : Measure ℝ).real (Ioi u) : ℂ) * phase ξ u := by
    apply intervalIntegral.integral_congr_Ioo_of_le hR
    intro u hu
    change (palmTwoGapVoid 0 u : ℂ) * phase ξ u =
      ((firstPalmLaw P : Measure ℝ).real (Ioi u) : ℂ) * phase ξ u
    rw [firstPalm_survival hP hu.1.le]
  rw [fredholmIntegral, he]
  exact probability_tail_integral (firstPalmLaw P) hp ξ hR

theorem fredholmIntegral_tendsto {P : ProbabilityMeasure (ℕ → ℝ)} (hP : SinePalmForwardLaw P)
    (ξ : ℝ) (R : ℝ → ℝ) (hR : Tendsto R atTop atTop) :
    Tendsto (fun T => fredholmIntegral ξ (R T)) atTop
      (𝓝 (charFun (firstPalmLaw P : Measure ℝ) ξ)) := by
  have hc : Continuous (phase ξ) := by unfold phase; fun_prop
  have h : Tendsto (fun T => ∫ g, phase ξ (min g (R T)) ∂(firstPalmLaw P)) atTop
      (𝓝 (∫ g, phase ξ g ∂(firstPalmLaw P))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    · exact Eventually.of_forall fun T =>
        (hc.comp (continuous_id.min continuous_const)).aestronglyMeasurable
    · exact Eventually.of_forall fun _ => ae_of_all _ fun _ => (norm_phase _ _).le
    · exact integrable_const _
    · apply ae_of_all
      intro g
      apply tendsto_const_nhds.congr'
      filter_upwards [hR.eventually_ge_atTop g] with T hT
      rw [min_eq_left hT]
  have he : (∫ g, phase ξ g ∂(firstPalmLaw P)) = charFun (firstPalmLaw P : Measure ℝ) ξ := by
    rw [charFun_apply_real]
    apply integral_congr_ae
    filter_upwards [] with g
    simp only [phase, Complex.ofReal_mul, mul_comm Complex.I]
  rw [he] at h
  apply h.congr'
  filter_upwards [hR.eventually_ge_atTop 0] with T hT
  exact (fredholmIntegral_eq_clipped hP ξ hT).symm

/-- Actual signed survival minus the reduced sine Fredholm survival,
tested at one Fourier frequency and one cutoff. -/
def signedFredholmDifference (T ξ R : ℝ) : ℂ :=
  (ξ : ℂ) * Complex.I * (
    (∫ u in (0 : ℝ)..R, (signedTail T u : ℂ) * phase ξ u) / (Ncount T (2 * T) : ℂ) -
    ∫ u in (0 : ℝ)..R, (palmTwoGapVoid 0 u : ℂ) * phase ξ u)

theorem signedFredholmDifference_eq (T ξ R : ℝ) :
    signedFredholmDifference T ξ R = contourIntegral T ξ R - fredholmIntegral ξ R := by
  unfold signedFredholmDifference contourIntegral fredholmIntegral
  ring

/-- The Fourier discrepancy of the actual first gap equals the signed
Fredholm discrepancy up to a term tending to zero, at any growing cutoff. -/
theorem criticalPower_sinePalm_remainder {P : ProbabilityMeasure (ℕ → ℝ)}
    (hP : SinePalmForwardLaw P) {ξ : ℝ} (k : ℝ → ℤ) (R : ℝ → ℝ)
    (hk : Tendsto (fun T : ℝ => (k T : ℝ) / (Real.log T) ^ 2) atTop (𝓝 (ξ / (2 * Real.pi))))
    (hR : Tendsto R atTop atTop) :
    Tendsto (fun T => powerAverage T (k T) - charFun (firstPalmLaw P : Measure ℝ) ξ -
      signedFredholmDifference T ξ (R T)) atTop (𝓝 0) := by
  have h := (criticalPower_sub_contour_tendsto k R hk hR).add
    ((fredholmIntegral_tendsto hP ξ R hR).sub_const (charFun (firstPalmLaw P : Measure ℝ) ξ))
  rw [sub_self, zero_add] at h
  apply h.congr
  intro T
  rw [signedFredholmDifference_eq]
  ring

/-- At one critical frequency, the arithmetic obligation is the signed
difference of two survival integrals at any growing cutoff. -/
theorem criticalPower_sinePalm_iff_signedFredholm {P : ProbabilityMeasure (ℕ → ℝ)}
    (hP : SinePalmForwardLaw P) {ξ : ℝ} (k : ℝ → ℤ) (R : ℝ → ℝ)
    (hk : Tendsto (fun T : ℝ => (k T : ℝ) / (Real.log T) ^ 2) atTop (𝓝 (ξ / (2 * Real.pi))))
    (hR : Tendsto R atTop atTop) :
    Tendsto (fun T => powerAverage T (k T)) atTop (𝓝 (charFun (firstPalmLaw P : Measure ℝ) ξ)) ↔
      Tendsto (fun T => signedFredholmDifference T ξ (R T)) atTop (𝓝 0) := by
  simp_rw [signedFredholmDifference_eq]
  rw [criticalPower_tendsto_iff_contour k R _ hk hR]
  have hmodel := fredholmIntegral_tendsto hP ξ R hR
  exact ⟨fun h => by simpa only [sub_self] using h.sub hmodel,
    fun h => by simpa only [sub_add_cancel, zero_add] using h.add hmodel⟩

/-- For the full first-gap marginal, the same comparison at every frequency
suffices using only a model-side specification of the target. -/
theorem dyadic_sinePalm_iff_signedFredholm {P : ProbabilityMeasure (ℕ → ℝ)}
    (hP : SinePalmForwardLaw P) (R : ℝ → ℝ) (hR : Tendsto R atTop atTop) :
    Tendsto dyadicLaw atTop (𝓝 (firstPalmLaw P)) ↔ ∀ ξ : ℝ,
      Tendsto (fun T => signedFredholmDifference T ξ (R T)) atTop (𝓝 0) := by
  simp_rw [signedFredholmDifference_eq]
  rw [dyadicLaw_tendsto_iff_contour _ R hR]
  apply forall_congr'
  intro ξ
  have hmodel := fredholmIntegral_tendsto hP ξ R hR
  exact ⟨fun h => by simpa only [sub_self] using h.sub hmodel,
    fun h => by simpa only [sub_add_cancel, zero_add] using h.add hmodel⟩

/-- info: 'RiemannResearch.Analysis.SinePalmFirstGapContour.fredholmIntegral_tendsto' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fredholmIntegral_tendsto
/-- info: 'RiemannResearch.Analysis.SinePalmFirstGapContour.criticalPower_sinePalm_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms criticalPower_sinePalm_remainder
/-- info: 'RiemannResearch.Analysis.SinePalmFirstGapContour.criticalPower_sinePalm_iff_signedFredholm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms criticalPower_sinePalm_iff_signedFredholm
/-- info: 'RiemannResearch.Analysis.SinePalmFirstGapContour.dyadic_sinePalm_iff_signedFredholm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_sinePalm_iff_signedFredholm

end RiemannResearch.Analysis.SinePalmFirstGapContour
