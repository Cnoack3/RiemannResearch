import RiemannResearch.Analysis.WeightedPoissonRecovery
import RiemannResearch.Analysis.XiOverlapKernel
import RiemannResearch.Analysis.XiPoissonUnitCriterion
import RiemannResearch.Analysis.UnitPoissonReadings
import RiemannResearch.Analysis.DistinctProbeProducts
import RiemannResearch.Analysis.PoissonWindowMesh
import RiemannResearch.Analysis.PoissonWindowLaplace
import RiemannResearch.Analysis.XiPoissonJoint
import RiemannResearch.Analysis.XiPoissonSinePalm
import RiemannResearch.Analysis.SinePoissonIntegrability
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Probability.OrderedPalmPositions
import RiemannResearch.Analysis.ActualRationalJointVoid
import RiemannResearch.Analysis.DyadicFirstGapContourTransform
import RiemannResearch.Analysis.SinePalmMarginal
import RiemannResearch.Analysis.SignedPrimeTwoGapPalm
import RiemannResearch.Probability.SinePalmWindowLaw
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Continuous recovery of other widths from unit readings

Source: user's fixed-width Poisson criterion. Only one kernel at a time
needs to be recovered. WeightedPoissonRecovery proves the deterministic
reconstruction on the whole cube. The height limit remains an input.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe
open PoissonWindow AriasRodgersHeight RiemannResearch.Probability.OrderedPalm

/-- A single continuous function of the rational readings must work on
every cloud for which the Poisson sums converge almost surely. -/
def Recovers (p : Probe) (f : C(Cube, ℝ)) : Prop :=
  ∀ {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] (X : Cloud Ω ι) (μ : Measure Ω),
    X.finite μ → ∀ᵐ u ∂μ, Real.exp (-X.value p u) = f ((readings X μ).sample u)

theorem Recovers.add {p q : Probe} {f g : C(Cube, ℝ)}
    (hf : Recovers p f) (hg : Recovers q g) : Recovers (.add p q) (f*g) := by
  intro Ω ι _ _ X μ hx
  filter_upwards [hx p,hx q,hf X μ hx,hg X μ hx] with u hp hq hu hv
  have he : X.value (.add p q) u = X.value p u + X.value q u := by
    unfold Cloud.value
    simp only [Probe.test,mul_add]
    exact hp.tsum_add hq
  rw [he,neg_add,Real.exp_add,hu,hv,ContinuousMap.mul_apply]

theorem recover_width_one (q : Center) (w : ℝ) (hw : 0 ≤ w) :
    ∃ f, Recovers (.atom (loc q) 1 w one_pos hw) f := by
  refine ⟨⟨fun z => (coord q z) ^ (w * Real.pi),
    (coord q).continuous.rpow_const (fun _ => Or.inr (by positivity))⟩, ?_⟩
  intro Ω ι _ _ X μ _
  filter_upwards with u
  change _ = Real.exp (-X.value (basis q) u) ^ (w * Real.pi)
  rw [← Real.exp_mul,neg_mul]
  congr 2
  rw [Cloud.value,Cloud.value,← tsum_mul_right]
  apply tsum_congr
  intro i
  simp only [Probe.test,basis]
  field_simp <;> ring

/-- Deterministic recovery statement for arbitrary centers and widths. -/
def AtomRecovery : Prop :=
  ∀ (x a w : ℝ) (ha : 0 < a) (hw : 0 ≤ w), ∃ f, Recovers (.atom x a w ha hw) f

/-- One continuous function works simultaneously for all summable clouds.
Only the anchor probe at zero is needed for almost sure summability. -/
theorem atomRecovery : AtomRecovery := by
  intro x a c ha hc
  obtain ⟨f,hf⟩ := Weighted.extension x ha hc
  refine ⟨f, ?_⟩
  intro Ω ι _ _ X μ hμ
  filter_upwards [hμ (.atom 0 1 1 one_pos zero_le_one)] with u hu
  have hs : Summable (fun i => X.mass i * Weighted.w (X.x u i)) := by
    simpa [Probe.test,XiOverlap.K,Weighted.w] using hu
  obtain ⟨ν,hν⟩ := Weighted.represent (X.x u) X.mass X.one_le hs
  have he : (readings X μ).sample u = Weighted.observe ν := by
    funext q
    apply Subtype.ext
    change Real.exp (-X.value (basis q) u) =
      Real.exp (-(1/Real.pi * Weighted.total ν.val (loc q) 1))
    rw [← hν _ _ _ one_pos]
    rfl
  rw [he,← hf,← hν _ _ _ ha]
  rfl

theorem AtomRecovery.probe (h : AtomRecovery) (p : Probe) : ∃ f, Recovers p f := by
  induction p with
  | atom x a w ha hw => exact h x a w ha hw
  | add p q hp hq =>
    obtain ⟨f,hf⟩ := hp
    obtain ⟨g,hg⟩ := hq
    exact ⟨_,hf.add hg⟩

theorem Recovers.laplace {p : Probe} {f : C(Cube, ℝ)} (h : Recovers p f)
    {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] (X : Cloud Ω ι)
    {μ : Measure Ω} (hf : X.finite μ) :
    X.laplace μ p = (readings X μ).avg f :=
  integral_congr_ae (h X μ hf)

theorem jointLaplace_of_unit (rh : RiemannHypothesis) {P : Measure Config}
    [IsProbabilityMeasure P] (hf : sineCloud.finite P) (h : UnitLimit P) : JointLaplace P := by
  intro p
  obtain ⟨f,hp⟩ := atomRecovery.probe p
  rw [hp.laplace sineCloud hf]
  have hu := xi_continuous_limit rh hf h f
  unfold Converges at hu
  apply hu.congr'
  filter_upwards [actual_finite rh,eventually_gt_atTop (1:ℝ)] with T ht hT
  exact ((joint_eq rh hT p).trans (hp.laplace _ ht.2)).symm

open DyadicFirstGapContour SinePalmGapBlockSieve PrimeCountingWindow

/-- Reduction of the sine avoidance and first-gap limits. UnitLimit is the
arithmetic input. The deterministic extension is proved above. -/
theorem unit_sine_palm (rh : RiemannHypothesis) (sine : SineProcessExists)
    (h : UnitLimit (ordinarySine sine)) :
    actualRationalHoleLimit ∧ Tendsto dyadicLaw atTop (𝓝 sineFirstGapLaw) ∧
      ∀ s : ℝ, 0 ≤ s → Tendsto (fun T => (dyadicLaw T : Measure ℝ).real (Ioi s))
        atTop (𝓝 (palmTwoGapVoid 0 s)) := by
  obtain ⟨law,hc⟩ := ordinarySine_spec sine
  exact rh_jointLaplace_sine_palm rh sine
    (jointLaplace_of_unit rh (sine_finite law hc) h)

end RiemannResearch.Analysis.UnitProbe
