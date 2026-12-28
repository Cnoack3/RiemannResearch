import RiemannResearch.Analysis.DistinctProbeProducts
import RiemannResearch.Analysis.UnitPoissonReadings
import RiemannResearch.Analysis.XiPoissonJoint
import RiemannResearch.Analysis.XiOverlapProfiles
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.PoissonWindowLaplace
import RiemannResearch.Analysis.SinePoissonIntegrability
import RiemannResearch.Probability.SinePalmWindowLaw
import RiemannResearch.Probability.OrderedPalmPositions

/-!
# A countable unit-coefficient form of the width-one joint limit

Source: user-provided argument, *Prime powers, zeta ordinates and the twin-prime
surplus*, p. 12, criterion (G). The reference side uses the Laplace functional
of the ordinary sine process. This file proves an equivalence of arithmetic
limits under RH. It supplies neither of those limits.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe
open XiOverlap MontgomeryPositiveGap AriasRodgersHeight PoissonWindow
open RiemannResearch.Probability.OrderedPalm

/-- Physical height reading with the unit-mass normalization. -/
def xiReading (T u : ℝ) (q : Center) :=
  A (1 / unfoldingScale T) (u + loc q / unfoldingScale T) / (Real.pi * unfoldingScale T)

theorem xiReading_eq (rh : RiemannHypothesis) {T : ℝ} (ht : 1 < T) :
    xiReading T = response (actual T) := by
  funext u q
  unfold response Cloud.value
  rw [(observation rh ht u (basis q)).tsum_eq]
  simp [observe,basis,xiReading,Real.pi_ne_zero]

/-- Every finite subset is tested once with coefficient one at each center. -/
def UnitLimit (P : Measure Config) : Prop :=
  ∀ s : Finset Center,
    Tendsto (fun T => transform (heightMeasure T) (xiReading T) s id (fun _ => 1))
      atTop (𝓝 (transform P (response sineCloud) s id (fun _ => 1)))

/-- General finite lists at the same width, with arbitrary nonnegative real
coefficients and any number of copies of a given center. -/
def WidthOneLimit (P : Measure Config) : Prop :=
  ∀ (J : Type) (s : Finset J) (q : J → Center) (w : J → ℝ), (∀ i, 0 ≤ w i) →
    Tendsto (fun T => transform (heightMeasure T) (xiReading T) s q w)
      atTop (𝓝 (transform P (response sineCloud) s q w))

def heights (T : ℝ) := readings (actual T) (heightMeasure T)

theorem xi_continuous_limit (rh : RiemannHypothesis) {P : Measure Config}
    [IsProbabilityMeasure P] (hf : sineCloud.finite P) (h : UnitLimit P) (f : C(Cube, ℝ)) :
    Converges heights (readings sineCloud P) f := by
  have hx : ∀ᶠ T in atTop, (heights T).Valid :=
    (actual_finite rh).mono fun _ ht => readings_valid _ ht.1 ht.2
  have hy := readings_valid sineCloud (inferInstance : IsProbabilityMeasure P) hf
  refine continuous_limit heights _ hx hy ?_ f
  intro s
  have hs := h s
  rw [unit_transform] at hs
  apply hs.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
  rw [xiReading_eq rh ht,unit_transform]
  rfl

theorem widthOne_of_unit (rh : RiemannHypothesis) {P : Measure Config}
    [IsProbabilityMeasure P] (hf : sineCloud.finite P) (h : UnitLimit P) :
    WidthOneLimit P := by
  intro J s q w hw
  have ht := xi_continuous_limit rh hf h (weighted s q w hw)
  unfold Converges at ht
  rw [weighted_transform sineCloud P s q w hw]
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  rw [xiReading_eq rh hT,weighted_transform _ _ s q w hw]
  rfl

/-- No moment hypothesis on the zeta zeros is needed. The analytic realization
and convergence of the distinct tests are still separate inputs. -/
theorem unit_iff_widthOne (rh : RiemannHypothesis) (sine : SineProcessExists) :
    UnitLimit (ordinarySine sine) ↔ WidthOneLimit (ordinarySine sine) := by
  obtain ⟨law,hc⟩ := ordinarySine_spec sine
  exact ⟨widthOne_of_unit rh (sine_finite law hc),
    fun h s => h Center s id (fun _ => 1) (fun _ => zero_le_one)⟩

end RiemannResearch.Analysis.UnitProbe
