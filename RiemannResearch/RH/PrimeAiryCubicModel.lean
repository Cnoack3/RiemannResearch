import RiemannResearch.RH.PrimeAiryThreshold
import RiemannResearch.RH.PrimeAiryClocks
import RiemannResearch.RH.PrimeAiryGrid
import RiemannResearch.RH.PrimeAiryCost
import RiemannResearch.Analysis.ArithmeticKPZ
import RiemannResearch.Analysis.ParabolicGrowth
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# An explicit probability model for the finite composition hypotheses

Source: companion calculation for C. Noack, A Conditional Proof of the
Riemann Hypothesis via the Airy Sheet, Theorem 6. A single uniform variable
realizes the entire array. This comparison process has the correct cubic
left-tail constant but does not identify any Airy or Fredholm law.
-/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
open RiemannResearch.Analysis.PrimeMomentBlocks
open RiemannResearch.RH.Burnol.PrimeMomentCapacity
open RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open RiemannResearch.RH.Burnol RiemannResearch.RH.Pareto.PrimePowerSchur
namespace RiemannResearch.RH.Burnol.PrimeAiryGrid

open RiemannResearch.Analysis.ArithmeticKPZ

def unitLaw : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

instance unitLaw_probability : IsProbabilityMeasure unitLaw := by
  constructor
  simp [unitLaw,Real.volume_Ioc]

def cubeNoise (u : ℝ) : ℝ := -((max 0 (-12 * Real.log u)) ^ (1/3 : ℝ))

def cubeCDF (a : ℝ) : ℝ := Real.exp ((min a 0)^3 / 12)

def cubeSlice (u _ : ℝ) : ℝ := cubeNoise u

theorem cubeNoise_measurable : Measurable cubeNoise := by
  unfold cubeNoise
  fun_prop

private theorem cubeThird {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1/3 : ℝ))^3 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

theorem cubeNoise_law (a : ℝ) :
    unitLaw.real {u | cubeNoise u ≤ a} = cubeCDF a := by
  have hf : cubeCDF a ≤ 1 := by
    unfold cubeCDF
    apply Real.exp_le_one_iff.mpr
    have hh := min_le_right a 0
    exact div_nonpos_of_nonpos_of_nonneg (by
      rw [pow_succ]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hh) (by norm_num)
  have hpos : 0 < cubeCDF a := Real.exp_pos _
  have he : {u | cubeNoise u ≤ a} ∩ Ioc (0:ℝ) 1 = Ioc 0 (cubeCDF a) := by
    ext u
    simp only [mem_inter_iff,mem_ofPred_eq,mem_Ioc]
    by_cases hu : 0 < u
    · by_cases hu1 : u ≤ 1
      · simp only [hu,hu1,and_true,true_and]
        have hl : Real.log u ≤ 0 := Real.log_nonpos hu.le hu1
        have hk : 0 ≤ -12 * Real.log u := by linarith
        let X := (-12 * Real.log u) ^ (1/3 : ℝ)
        have hx : 0 ≤ X := Real.rpow_nonneg hk _
        have hx3 : X^3 = -12 * Real.log u := cubeThird hk
        have hn : cubeNoise u = -X := by simp only [cubeNoise,max_eq_right hk,X]
        rw [hn,cubeCDF,← Real.log_le_iff_le_exp hu]
        by_cases ha : a ≤ 0
        · rw [min_eq_left ha]
          have hpow := (pow_le_pow_iff_left₀ (neg_nonneg.mpr ha) hx
            (by decide : (3:ℕ) ≠ 0))
          rw [hx3] at hpow
          constructor
          · intro h
            have ht := hpow.mpr (by linarith : -a ≤ X)
            linarith only [ht]
          · intro h
            have ht := hpow.mp (by linarith only [h])
            linarith only [ht]
        · rw [min_eq_right (by linarith : 0 ≤ a)]
          constructor <;> intro <;> linarith
      · have hn : ¬ u ≤ cubeCDF a := fun h => hu1 (h.trans hf)
        simp [hu1,hn]
    · simp [hu]
  unfold unitLaw Measure.real
  rw [Measure.restrict_apply (measurableSet_le cubeNoise_measurable measurable_const),
    he,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hpos.le]

theorem cubeTail : TailLimit cubeCDF := by
  unfold TailLimit
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp only [cubeCDF,min_eq_left (neg_nonpos.mpr hx.le),Real.log_exp]
  field_simp

theorem cubeData : LandscapeData unitLaw cubeSlice cubeCDF := by
  intro n _ τ hτ
  let r := τ ^ (1/3 : ℝ)
  let t := (1+τ) ^ (1/3 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos hτ _
  have ht : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have ht3 : t^3 = 1+τ := cubeThird (by positivity)
  have hr3 : r^3 = τ := cubeThird hτ.le
  have hsub : t ≤ 1+r := by
    apply (pow_le_pow_iff_left₀ ht.le (by positivity : 0 ≤ 1+r)
      (by decide : (3:ℕ) ≠ 0)).mp
    nlinarith only [hr,ht3,hr3,sq_nonneg r]
  refine ⟨fun u j => r*cubeNoise u - ((j:ℝ)/n)^2/τ,
    fun u => t*cubeNoise u, ?_,?_,?_,?_⟩
  · intro u j _
    have hx : cubeNoise u ≤ 0 :=
      neg_nonpos.mpr (Real.rpow_nonneg (le_max_left _ _) _)
    have h := mul_le_mul_of_nonpos_right hsub hx
    unfold cubeSlice
    linarith only [h,sq_nonneg ((j:ℝ)/n), div_nonneg (sq_nonneg ((j:ℝ)/n)) hτ.le]
  · intro _ _ a
    exact cubeNoise_law a
  · intro j _ a
    change unitLaw.real {u | r*cubeNoise u - ((j:ℝ)/n)^2/τ ≤ a} = _
    rw [← cubeNoise_law]
    congr 1
    ext u
    simp only [mem_ofPred_eq]
    change r*cubeNoise u - ((j:ℝ)/n)^2/τ ≤ a ↔ cubeNoise u ≤ (a + ((j:ℝ)/n)^2/τ)/r
    rw [le_div_iff₀ hr]
    constructor <;> intro h <;> linarith only [h]
  · intro a
    rw [← cubeNoise_law]
    congr 1
    ext u
    change t*cubeNoise u ≤ a ↔ cubeNoise u ≤ a/t
    rw [le_div_iff₀ ht,mul_comm]

theorem cubeCost_limit :
    Tendsto (outerCost unitLaw cubeSlice) atTop (𝓝 (maximalDisplacement^3)) :=
  cost_displacement _ _ (sharpLeft_of_marginal cubeData cubeTail) cubeData

theorem cubeCost_iff_RH : ScaledCost unitLaw cubeSlice ↔ RiemannHypothesis :=
  scaledCost_of_rates_iff cubeData cubeTail

theorem cubeCost_iff_capacity :
    ScaledCost unitLaw cubeSlice ↔ (⨆ K, normalizedLegalTailMeanCapacity K) = 1 :=
  scaledCost_iff_capacity cubeData cubeTail

theorem cubeCost_iff_parabola :
    ScaledCost unitLaw cubeSlice ↔
      Speed (airy (zeroMass 0) (fun t x => -(x^2/t))) 0 :=
  cubeCost_iff_RH.trans (airy_zero_iff_RH parabola_shape).symm


theorem all_models_iff_RH :
    (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (A : Ω → ℝ → ℝ) (F : ℝ → ℝ),
      LandscapeData μ A F → TailLimit F → ScaledCost μ A) ↔ RiemannHypothesis := by
  constructor
  · intro h
    exact cubeCost_iff_RH.mp (h unitLaw cubeSlice cubeCDF cubeData cubeTail)
  · intro h Ω _ μ _ A F ext ht
    exact (scaledCost_of_rates_iff ext ht).mpr h

theorem cost_model_invariance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : Ω → ℝ → ℝ} {F : ℝ → ℝ}
    (ext : LandscapeData μ A F) (ht : TailLimit F) :
    ScaledCost μ A ↔ ScaledCost unitLaw cubeSlice :=
  (scaledCost_of_rates_iff ext ht).trans cubeCost_iff_RH.symm

/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.cubeNoise_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cubeNoise_measurable
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.cubeNoise_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cubeNoise_law
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.cubeTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cubeTail
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.cubeData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cubeData
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.cubeCost_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cubeCost_limit
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.cubeCost_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cubeCost_iff_RH
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.cubeCost_iff_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cubeCost_iff_capacity
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.cubeCost_iff_parabola' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cubeCost_iff_parabola
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.all_models_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms all_models_iff_RH
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.cost_model_invariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cost_model_invariance

end RiemannResearch.RH.Burnol.PrimeAiryGrid
