import RiemannResearch.Analysis.RetainedBandEstimate
import RiemannResearch.Analysis.UnfoldedRawSpectrum
import RiemannResearch.Analysis.PositiveSpectralDilation
import RiemannResearch.Analysis.UnfoldedSpectralTail
import RiemannResearch.Analysis.UnfoldedSpectralDilation
import RiemannResearch.Analysis.UnfoldedSpectralEnergy
import RiemannResearch.Analysis.ExactDyadicUnfolding
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.TentSineSpectrum
import Mathlib.Tactic

/-! # A compact spectral criterion with only raw pairs above one

The error is uniform in the width and in the upper endpoint. Upper
estimates may therefore be proved with either a cofinal sequence of
fixed cutoffs or a single cutoff tending to infinity with height.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.ExactDyadicUnfolding
open TentSpectralPairing DyadicAnchoredSinePairs

def core (A : ℝ) := {ξ : ℝ | |ξ| < A}

theorem core_measurable (A : ℝ) : MeasurableSet (core A) :=
  measurableSet_lt measurable_id.abs measurable_const

theorem core_split {A B : ℝ} (h : A ≤ B) {f : ℝ → ℝ} (hf : Integrable f) :
    (∫ ξ in core B, f ξ) = (∫ ξ in core A, f ξ) + ∫ ξ in band A B, f ξ := by
  have hu : core B = core A ∪ band A B := by
    ext x
    simp only [band,core,mem_union,mem_ofPred_eq]
    grind
  have hd : Disjoint (core A) (band A B) :=
    disjoint_left.mpr fun _ hx hy => (not_lt.mpr hy.1) hx
  rw [hu,setIntegral_union hd (band_measurable _ _) hf.integrableOn hf.integrableOn]

def fullTest (a b T r : ℝ) := ∫ ξ, bandDensity a b T r ξ

def retained (a b T r B : ℝ) := (∫ ξ in core 1, bandDensity a b T r ξ) +
    ∫ ξ in band 1 B, pairDensity a b T r ξ

theorem retained_change :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ a b r : ℝ, 0 ≤ r → ∀ B : ℝ, 1 ≤ B →
      |(∫ ξ in core B, bandDensity a b T r ξ) - retained a b T r B| ≤
        (|a|+|b|)*C / Real.sqrt (countD T) := by
  obtain ⟨C,hC,h⟩ := high_band_replacement
  refine ⟨C,hC,?_⟩
  filter_upwards [h,countD_atTop.eventually (eventually_gt_atTop 0)] with T ht hd
  intro a b r hr B hb
  have hu := ht a b r hr 1 le_rfl (band 1 B) (fun _ hx => hx.1)
  rw [one_pow,one_mul] at hu
  rw [core_split hb (bandDensity_integrable a b T hr),retained,add_sub_add_left_eq_sub,
    ← integral_sub (bandDensity_integrable a b T hr).integrableOn
      (pairDensity_integrable a b hd hr).integrableOn,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Real.norm_eq_abs]
  exact hu

theorem retained_error :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ a b r : ℝ, 0 ≤ r → ∀ B : ℝ, 1 ≤ B →
      |fullTest a b T r - retained a b T r B| ≤
        (|a|+|b|)*C*(1/B + 1/Real.sqrt (countD T)) := by
  obtain ⟨C,hC,h⟩ := twoMajorant_tail
  obtain ⟨D,hD,k⟩ := retained_change
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [h,k] with T ht hk
  intro a b r hr B hb
  have hi := bandDensity_integrable a b T hr
  have he := integral_add_compl (core_measurable B) hi
  rw [show (core B)ᶜ = {ξ : ℝ | B ≤ |ξ|} by ext; simp [core]] at he
  refine (abs_sub_le _ (∫ ξ in core B, bandDensity a b T r ξ) _).trans ?_
  have hf : |fullTest a b T r - ∫ ξ in core B, bandDensity a b T r ξ| ≤
      (|a|+|b|)*C/B := by
    rw [fullTest,← he,add_sub_cancel_left,← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [Real.norm_eq_abs]
    refine (setIntegral_mono_of_nonneg (fun _ _ => abs_nonneg _)
      (fun ξ _ => density_bound a b T r ξ) (twoMajorant_integrable a b T hr).integrableOn).trans
      (ht a b r hr B hb _ Subset.rfl)
  have hp : 0 < B := zero_lt_one.trans_le hb
  refine (add_le_add hf (hk a b r hr B hb)).trans ?_
  rw [mul_add,mul_one_div,mul_one_div]
  exact add_le_add
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hD.le)
      (by positivity)) hp.le)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hC.le)
      (by positivity)) (Real.sqrt_nonneg _))

def RetainedUpper (a b : ℝ) : Prop :=
  ∀ r : ℚ, 0 < r → ∀ ε : ℝ, 0 < ε → ∀ A : ℝ, ∃ B : ℝ, A ≤ B ∧
    ∀ᶠ T : ℝ in atTop, retained a b T r B ≤ ε

def FullUpper (a b : ℝ) : Prop :=
  ∀ r : ℚ, 0 < r → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, fullTest a b T r ≤ ε

theorem fullUpper_iff_retainedUpper (a b : ℝ) : FullUpper a b ↔ RetainedUpper a b := by
  obtain ⟨C,hC,h⟩ := retained_error
  let M := (|a|+|b|)*C
  have hc : Tendsto (fun B : ℝ => M/B) atTop (𝓝 0) := tendsto_id.const_div_atTop M
  have hd : Tendsto (fun T => M/Real.sqrt (countD T)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp countD_atTop).const_div_atTop M
  have close (r : ℚ) (hr : 0 < r) (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ B : ℝ in atTop, ∀ᶠ T : ℝ in atTop,
        |fullTest a b T r - retained a b T r B| < ε := by
    filter_upwards [eventually_ge_atTop 1,hc.eventually_lt_const (half_pos he)] with B hb h1
    filter_upwards [h,hd.eventually_lt_const (half_pos he)] with T ht h2
    refine (ht a b r (by exact_mod_cast hr.le) B hb).trans_lt ?_
    change M*(1/B+1/Real.sqrt (countD T)) < ε
    rw [mul_add,mul_one_div,mul_one_div]
    linarith only [h1,h2]
  constructor
  · intro hu r hr ε he A
    obtain ⟨B,hb,hc'⟩ := ((eventually_ge_atTop A).and (close r hr _ (half_pos he))).exists
    refine ⟨B,hb,?_⟩
    filter_upwards [hu r hr _ (half_pos he),hc'] with T ht hs
    linarith only [ht,(abs_lt.mp hs).1]
  · intro hu r hr ε he
    obtain ⟨A,ha⟩ := eventually_atTop.1 (close r hr _ (half_pos he))
    obtain ⟨B,hb,hc'⟩ := hu r hr _ (half_pos he) A
    filter_upwards [ha B hb,hc'] with T hs ht
    linarith only [ht,(abs_lt.mp hs).2]

theorem dyadicGUE2_iff_retainedPositive {c : ℝ} (h4 : 4 < c) (h16 : c < 16) :
    DyadicGUE2 ↔ RetainedUpper c (-1) := by
  rw [← fullUpper_iff_retainedUpper,dyadicGUE2_iff_positiveUpper h4 h16]
  simp only [FullUpper,fullTest,bandDensity,twoTents,PositiveUpper,positiveTest,
    positiveDensity,positiveWeight,neg_one_mul,sub_eq_add_neg]

theorem dyadicGUE2_iff_retainedSigned :
    DyadicGUE2 ↔ RetainedUpper (-(3/2)) 1 := by
  rw [← fullUpper_iff_retainedUpper,dyadicGUE2_iff_spectralUpper]
  simp only [FullUpper,fullTest,bandDensity,twoTents,SpectralUpper,spectralDilation,
    signedDensity,weight,one_mul,neg_mul,sub_eq_add_neg,add_comm]

end RiemannResearch.Analysis.ExactDyadicUnfolding
