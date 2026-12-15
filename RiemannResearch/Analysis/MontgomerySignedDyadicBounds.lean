import RiemannResearch.Analysis.SignedDyadicComparison
import RiemannResearch.Analysis.ActualFirstGapMarginal
import RiemannResearch.Analysis.DyadicGapTriangleSecants
import RiemannResearch.Analysis.HighDilationBounds
import RiemannResearch.Analysis.MicroscopicGapDeficitBounds
import RiemannResearch.Analysis.MontgomeryCofinalPrimeProbeTrace
import RiemannResearch.Analysis.MontgomeryGapPrescribedMesh
import RiemannResearch.Analysis.MontgomeryGapMesh
import RiemannResearch.Analysis.MontgomeryPrimeProbeEnergy
import RiemannResearch.Analysis.MontgomerySignedCesaroTrace
import Mathlib.Tactic

/-!
# Signed tests for the actual prime and zero traces

The gap law counts strictly positive differences of occurrences. The
small-width bound uses only positivity and the cubic sine estimate.
The large-width bound uses the unconditional microscopic moment.
Neither the atom at zero nor the off-line contribution is assumed small.
-/
noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open MontgomeryPositiveGap ActualZeroOrdinate MicroscopicSelbergPrimeTrace
open SignedDyadicComparison DyadicGapVarianceDuality

def sharpSignedTrace (T r : ℝ) := sampledArgumentIncrement T r + primeProbeEnergy T r

theorem sharpSignedTrace_bounds : ScaleBounds sharpSignedTrace := by
  obtain ⟨C,hc,he⟩ := energy_envelope
  refine ⟨2*C+1, Real.pi^2/9, by positivity, by positivity, ?_⟩
  intro r hr ε hε
  filter_upwards [he (2*r) (by positivity),eventually_gt_atTop (1:ℝ),
    (Metric.tendsto_nhds.mp (fixed_gap_error_sub_primeProbeTrace hr)) ε hε] with T ht hT hs
  rw [Real.dist_eq,sub_zero,abs_lt] at hs
  have hp := positiveGapMass_nonneg hT r
  have hu := positiveGapMass_le_of_window hT hr.le (show r ≤ 2*r by linarith)
  change _ ≤ unfoldedWindowEnergy T (2*r) at hu
  have hb : positiveGapMass T r ≤ 2*C*(1+r) := by
    apply (mul_le_mul_iff_right₀ hr).mp
    linarith only [ht,hu,mul_nonneg hc hr.le]
  have hm := sineGapMass_increment_bounds hr.le
  rw [show sineGapMass 0 = 0 by simp [sineGapMass]] at hm
  unfold sharpSignedTrace
  refine ⟨?_,?_,?_⟩
  · linarith only [sineGapMass_le_cubic hr.le,hp,hs.2]
  · linarith only [hb,hr,hm.1,hs.1]
  · linarith only [hp,hm.2,hs.2,hc,mul_nonneg hc hr.le]

theorem integratedGapDeficit_cubic {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    integratedGapDeficit T r ≤ Real.pi^2/18*r^3 := by
  have h := sineTriangle_le_quartic hr.le
  rw [sineTriangle,intervalIntegral.integral_const_mul] at h
  have hp := intervalIntegral.integral_nonneg_of_forall
    (μ := MeasureTheory.volume) hr.le (positiveGapMass_nonneg ht)
  rw [integratedGapDeficit,div_mul_eq_mul_div]
  apply (div_le_iff₀ hr).mpr
  linarith only [h,hp]

theorem cesaroSignedTrace_bounds : ScaleBounds cesaroSignedTrace := by
  obtain ⟨K,hk,h⟩ := gapBounds_exist
  refine ⟨K+1,Real.pi^2/18, by positivity,by positivity, ?_⟩
  intro r hr ε hε
  filter_upwards [h r hr,eventually_gt_atTop (1:ℝ),
    (Metric.tendsto_nhds.mp (cesaroSignedTrace_add_gapDeficit_fixed hr)) ε hε] with T ht hT hs
  rw [Real.dist_eq,sub_zero,abs_lt] at hs
  refine ⟨?_,?_,?_⟩
  · linarith only [integratedGapDeficit_cubic hT hr,hs.1]
  · linarith only [ht.2.2.2,hs.2]
  · linarith only [ht.2.1,ht.2.2.1,hs.1,hr,mul_nonneg hk hr.le]

theorem positiveGapPCC_iff_sharpStep : PositiveGapPCC ↔ Upper (step sharpSignedTrace) :=
  positiveGapPCC_iff_primeProbeTrace.trans (vanishes_iff_step sharpSignedTrace_bounds)

theorem positiveGapPCC_iff_cesaroStep : PositiveGapPCC ↔ Upper (step cesaroSignedTrace) :=
  positiveGapPCC_iff_rationalCesaroSignedTrace.trans (vanishes_iff_step cesaroSignedTrace_bounds)

theorem positiveGapPCC_iff_sharpThird : PositiveGapPCC ↔ Upper (third sharpSignedTrace) :=
  positiveGapPCC_iff_primeProbeTrace.trans (vanishes_iff_third sharpSignedTrace_bounds)

theorem positiveGapPCC_iff_cesaroThird : PositiveGapPCC ↔ Upper (third cesaroSignedTrace) :=
  positiveGapPCC_iff_rationalCesaroSignedTrace.trans (vanishes_iff_third cesaroSignedTrace_bounds)

theorem positiveGapPCC_iff_sharpFlexible : PositiveGapPCC ↔ Flexible sharpSignedTrace :=
  positiveGapPCC_iff_primeProbeTrace.trans (vanishes_iff_flexible sharpSignedTrace_bounds)

theorem positiveGapPCC_iff_cesaroFlexible : PositiveGapPCC ↔ Flexible cesaroSignedTrace :=
  positiveGapPCC_iff_rationalCesaroSignedTrace.trans
    (vanishes_iff_flexible cesaroSignedTrace_bounds)

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.positiveGapPCC_iff_sharpFlexible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positiveGapPCC_iff_sharpFlexible
/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.positiveGapPCC_iff_cesaroStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positiveGapPCC_iff_cesaroStep

end RiemannResearch.Analysis.MontgomeryPrimeTrace
