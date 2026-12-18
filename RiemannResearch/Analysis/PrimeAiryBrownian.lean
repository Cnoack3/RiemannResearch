import RiemannResearch.Analysis.PrimeAiryCorrection
import RiemannResearch.Probability.Wiener.BrownianMotion.Gaussian.BrownianMotion
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A concrete Wiener reference for the common Airy correction

Use only the countable trace of variance-two Brownian motion at
1/(k+1). The reference is constructed from the project's continuous
Brownian realization, with independence from the erased path provided
by Mathlib's IsPreBrownianReal.indepFun_shift. Absolute continuity of
the pinned Airy trace is a separate input.
-/

open ProbabilityTheory MeasureTheory TopologicalSpace Filter Topology
open scoped NNReal
noncomputable section
namespace RiemannResearch.Analysis.PrimeAiryBrownian
open RiemannResearch.Analysis.PrimeAiryCorrection

abbrev Trace := ℕ → ℝ
local instance : MetricSpace Trace := metrizableSpaceMetric Trace

def clock (k : ℕ) : ℝ≥0 := 2 / ((k : ℝ≥0) + 1)

def sample (ω : ℝ≥0 → ℝ) (k : ℕ) := brownian (clock k) ω

theorem sample_meas : Measurable sample := measurable_pi_iff.mpr fun i => measurable_brownian (clock i)

def W : Measure Trace := gaussianLimit.map sample

instance : IsProbabilityMeasure W := Measure.isProbabilityMeasure_map sample_meas.aemeasurable

def Z (k : ℕ) (x : Trace) := scale k * x k

def erase (k : ℕ) (x : Trace) (i : ℕ) := if i ≤ k then x i - x k else 0

theorem mz (k : ℕ) : Measurable (Z k) := measurable_const.mul (measurable_pi_apply k)

theorem me (k : ℕ) : Measurable (erase k) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases h : i ≤ k
  · simp only [erase,if_pos h]
    exact (measurable_pi_apply i).sub (measurable_pi_apply k)
  · simp only [erase,if_neg h]
    exact measurable_const

theorem normal (k : ℕ) : W.map (Z k) = gaussianReal 0 2 := by
  have eq : Z k ∘ sample = (scale k * ·) ∘ brownian (clock k) := rfl
  have hn : (NNReal.mk ((scale k)^2) (sq_nonneg _) : ℝ≥0) * clock k = 2 := by
    ext
    simp only [clock,scale,NNReal.coe_mul,NNReal.coe_mk,NNReal.coe_div,NNReal.coe_add,
      NNReal.coe_ofNat,NNReal.coe_natCast,NNReal.coe_one, Real.sq_sqrt (by positivity : 0 ≤ (k:ℝ)+1)]
    field_simp
  unfold W
  rw [Measure.map_map (mz k) sample_meas,eq,← Measure.map_map (by fun_prop) (measurable_brownian _),
    (isBrownianReal_brownian.hasLaw_eval _).map_eq,gaussianReal_map_const_mul,hn,mul_zero]

theorem clock_zero : Tendsto clock atTop (𝓝 0) := by
  apply NNReal.tendsto_coe.mp
  simp only [clock,NNReal.coe_div, NNReal.coe_add,NNReal.coe_ofNat,NNReal.coe_natCast,
    NNReal.coe_one,NNReal.coe_zero]
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_mono (fun k => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop (R := ℝ)))

theorem recover : ∀ᵐ x ∂W, Tendsto (fun k => erase k x) atTop (𝓝 x) := by
  have hz : ∀ᵐ x ∂W, Tendsto x atTop (𝓝 0) := by
    have hm : MeasurableSet {x : Trace | Tendsto x atTop (𝓝 0)} := by
      exact measurableSet_tendsto _ (fun i => measurable_pi_apply i)
    apply (ae_map_iff sample_meas.aemeasurable hm).mpr
    filter_upwards [isBrownianReal_brownian.tendsto_nhds_zero] with ω h
    exact h.comp clock_zero
  filter_upwards [hz] with x hx
  apply tendsto_pi_nhds.mpr
  intro i
  have h := (tendsto_const_nhds (x := x i)).sub hx
  rw [sub_zero] at h
  exact h.congr' ((eventually_ge_atTop i).mono fun k h => (if_pos h).symm)

theorem fresh (k : ℕ) : IndepFun (Z k) (erase k) W := by
  let f := fun (v : Set.Iic (clock k) → ℝ) => scale k * v ⟨clock k, Set.mem_Iic.mpr le_rfl⟩
  let g := fun (v : ℝ≥0 → ℝ) (i : ℕ) => if i ≤ k then v (clock i - clock k) else 0
  have hf : Measurable f := measurable_const.mul (measurable_pi_apply _)
  have hg : Measurable g := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i ≤ k
    · simp only [g,if_pos hi]
      exact measurable_pi_apply _
    · simp only [g,if_neg hi]
      exact measurable_const
  have hh : IndepFun (Z k ∘ sample) (erase k ∘ sample) gaussianLimit := by
    have h := (isBrownianReal_brownian.toIsPreBrownianReal.indepFun_shift (clock k)).symm.comp hf hg
    have he : erase k ∘ sample =
        g ∘ fun ω t => brownian (clock k + t) ω - brownian (clock k) ω := by
      funext ω i
      by_cases hi : i ≤ k
      · have ht : clock k ≤ clock i := by unfold clock; gcongr
        simp only [Function.comp_apply,erase,sample,g,hi,if_true,add_tsub_cancel_of_le ht]
      · simp [g,erase,hi]
    rw [he]
    exact h
  apply (indepFun_iff_map_prod_eq_prod_map_map (mz k).aemeasurable (me k).aemeasurable).mpr
  unfold W
  rw [Measure.map_map ((mz k).prodMk (me k)) sample_meas,
    Measure.map_map (mz k) sample_meas, Measure.map_map (me k) sample_meas]
  exact hh.map_prod_eq_prod_map_map ((mz k).comp sample_meas).aemeasurable
    ((me k).comp sample_meas).aemeasurable

def reference : Reference W := ⟨Z,erase,mz,me,recover,fresh,normal⟩

end RiemannResearch.Analysis.PrimeAiryBrownian
