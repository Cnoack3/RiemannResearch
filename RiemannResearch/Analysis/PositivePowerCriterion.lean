import RiemannResearch.Analysis.HighBandPairCriterion
import RiemannResearch.Analysis.PositiveSpectralDilation
import RiemannResearch.Analysis.RetainedBandEstimate
import RiemannResearch.Analysis.UnfoldedRawSpectrum
import RiemannResearch.Analysis.UnfoldedSpectralDilation
import RiemannResearch.Analysis.UnfoldedSpectralTail
import RiemannResearch.Analysis.TentSineSpectrum
import RiemannResearch.Analysis.MarkedFourierTail
import RiemannResearch.Analysis.ExactDyadicUnfolding
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import Mathlib.Tactic

/-! # Upper bounds on two nonnegative powers suffice

Center only the low portion of the retained band. Compare the sum of
the two positive energies to the model integral on exactly the same band.
The raw high power is the squared modulus of a finite exponential sum.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.ExactDyadicUnfolding
open TentSpectralPairing MarkedFourierTail DyadicAnchoredSinePairs

def bandPower (c T r B : ℝ) :=
  (∫ ξ in core 1, positiveWeight c r ξ * periodogram T ξ) +
    ∫ ξ in band 1 B, positiveWeight c r ξ * rawPower T ξ

def bandModel (c r B : ℝ) :=
  ∫ ξ in core B, positiveWeight c r ξ * formFactor ξ

theorem bandPower_nonneg {c : ℝ} (hc : 4 ≤ c) (T r B : ℝ) : 0 ≤ bandPower c T r B :=
  add_nonneg (integral_nonneg fun _ =>
    mul_nonneg (positiveWeight_bounds hc _ _).1 (periodogram_nonneg _ _))
    (integral_nonneg fun _ => mul_nonneg (positiveWeight_bounds hc _ _).1 (rawPower_nonneg _ _))

theorem bandModel_integrable (c r : ℝ) :
    Integrable (fun ξ => positiveWeight c r ξ * formFactor ξ) := by
  simp only [positiveWeight,sub_mul,mul_assoc c]
  exact ((model_integrable r).const_mul c).sub (model_integrable _)

theorem bandPower_identity {T r B : ℝ} (hd : 0 < countD T) (hr : 0 ≤ r) (hb : 1 ≤ B)
    (c : ℝ) : retained c (-1) T r B = bandPower c T r B - bandModel c r B := by
  let m := fun ξ => positiveWeight c r ξ * formFactor ξ
  have hm : Integrable m := bandModel_integrable c r
  have hl : (∫ ξ in core 1, positiveWeight c r ξ * periodogram T ξ) =
      (∫ ξ in core 1, bandDensity c (-1) T r ξ) + ∫ ξ in core 1, m ξ := by
    rw [← integral_add (bandDensity_integrable c (-1) T hr).integrableOn hm.integrableOn]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [bandDensity,twoTents,positiveWeight,m]
    ring
  have hh : (∫ ξ in band 1 B, positiveWeight c r ξ * rawPower T ξ) =
      (∫ ξ in band 1 B, pairDensity c (-1) T r ξ) + ∫ ξ in band 1 B, m ξ := by
    rw [← integral_add (pairDensity_integrable c (-1) hd hr).integrableOn hm.integrableOn]
    refine setIntegral_congr_fun (band_measurable 1 B) fun ξ hx => ?_
    simp only [m,rawPower_eq hd,positiveWeight,pairDensity,twoTents,formFactor,min_eq_right hx.1]
    ring
  have hs : bandModel c r B = (∫ ξ in core 1, m ξ) + ∫ ξ in band 1 B, m ξ :=
    core_split hb hm
  rw [bandPower,retained,hl,hh,hs]
  ring

def PowerUpper (c : ℝ) : Prop :=
  ∀ r : ℚ, 0 < r → ∀ ε : ℝ, 0 < ε → ∀ A : ℝ, ∃ B : ℝ, 1 ≤ B ∧ A ≤ B ∧
    ∀ᶠ T : ℝ in atTop, bandPower c T r B ≤ bandModel c r B + ε

theorem dyadicGUE2_iff_powerUpper {c : ℝ} (h4 : 4 < c) (h16 : c < 16) :
    DyadicGUE2 ↔ PowerUpper c := by
  rw [dyadicGUE2_iff_retainedPositive h4 h16]
  have hp := countD_atTop.eventually (eventually_gt_atTop (0:ℝ))
  constructor
  · intro h r hr ε he A
    obtain ⟨B,hb,hu⟩ := h r hr ε he (max 1 A)
    obtain ⟨h1,hA⟩ := max_le_iff.mp hb
    refine ⟨B,h1,hA,?_⟩
    filter_upwards [hp,hu] with T hd ht
    rw [bandPower_identity hd (by exact_mod_cast hr.le) h1] at ht
    linarith only [ht]
  · intro h r hr ε he A
    obtain ⟨B,h1,hA,hu⟩ := h r hr ε he A
    refine ⟨B,hA,?_⟩
    filter_upwards [hp,hu] with T hd ht
    rw [bandPower_identity hd (by exact_mod_cast hr.le) h1]
    linarith only [ht]

end RiemannResearch.Analysis.ExactDyadicUnfolding
