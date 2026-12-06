import RiemannResearch.RH.BurnolDiagonalDPP
import RiemannResearch.RH.LegalTailMeanCapacityDilation
import RiemannResearch.RH.ParetoConductor241Covariance
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Finite legal capacity bounds for the diagonal Burnol trace

Burnol's projection formula (Theorem 1.2, https://arxiv.org/abs/math/9910055)
identifies the limiting capacity with the zero product. The exact logarithmic
accounting below separates the finite-stage error from the difference between
the logarithm of a determinant and a trace. An existing arithmetic certificate
with conductors through 241 provides an unconditional numerical bound.
-/

noncomputable section
open Filter
open scoped Topology BigOperators

namespace RiemannResearch.RH.Burnol.DiagonalDPP
open RiemannResearch.RH.Pareto
open CoefficientStabilization PrimePowerSchur
open Volterra.NymanRange

/-- Trace of the diagonal law with one site for each distinct right zero. -/
def totalTrace : ℝ := ∑' r : RightZero, inclusion r

theorem totalTrace_nonneg : 0 ≤ totalTrace := tsum_nonneg fun r => (inclusion_mem r).1

/-- The higher-order contribution of a site to the negative logarithm of the gap. -/
def logRemainder (r : RightZero) : ℝ := -Real.log (weightedFactorSq r) - inclusion r

theorem logRemainder_nonneg (r : RightZero) : 0 ≤ logRemainder r := by
  unfold logRemainder inclusion
  linarith only [Real.log_le_sub_one_of_pos (weightedFactorSq_pos r)]

theorem logRemainder_summable : Summable logRemainder :=
  summable_log_weightedFactorSq.neg.sub inclusion_summable

theorem neg_log_product_eq :
    -Real.log productSq = totalTrace + ∑' r, logRemainder r := by
  rw [productSq_eq_exp_tsum_log, Real.log_exp, totalTrace]
  simp only [logRemainder, Summable.tsum_sub summable_log_weightedFactorSq.neg inclusion_summable,
    tsum_neg]
  ring

theorem stage_capacity_pos (K : ℕ) : 0 < normalizedLegalTailMeanCapacity K := by
  exact mul_pos (by positivity) (legalTailMeanCapacity_pos K)

theorem stage_capacity_le_product (K : ℕ) : normalizedLegalTailMeanCapacity K ≤ productSq := by
  rw [← capacity_eq_product]
  exact le_ciSup (show BddAbove (Set.range normalizedLegalTailMeanCapacity) from
    ⟨1, by rintro _ ⟨k,rfl⟩; exact (legalTailMeanCapacity_normalized_bounds k).2⟩) K

/-- Both remainders are nonnegative. Only the last one is known to vanish
as K grows without a saturation hypothesis. -/
theorem neg_log_stage_eq (K : ℕ) :
    -Real.log (normalizedLegalTailMeanCapacity K) =
      totalTrace + (∑' r, logRemainder r) +
        Real.log (productSq / normalizedLegalTailMeanCapacity K) := by
  rw [← neg_log_product_eq, Real.log_div productSq_pos.ne' (stage_capacity_pos K).ne']
  ring

theorem stage_log_ratio_nonneg (K : ℕ) :
    0 ≤ Real.log (productSq / normalizedLegalTailMeanCapacity K) :=
  Real.log_nonneg ((one_le_div (stage_capacity_pos K)).mpr (stage_capacity_le_product K))

theorem stage_log_ratio_tendsto_zero :
    Tendsto (fun K => Real.log (productSq / normalizedLegalTailMeanCapacity K)) atTop (𝓝 0) := by
  have h := normalizedLegalTailMeanCapacity_tendsto
  rw [capacity_eq_product] at h
  have hd : Tendsto (fun K => productSq / normalizedLegalTailMeanCapacity K) atTop (𝓝 1) := by
    have he : (fun K : ℕ => productSq / normalizedLegalTailMeanCapacity K) =
        ((fun _ : ℕ => productSq) / normalizedLegalTailMeanCapacity) := by funext K; rfl
    rw [he]
    simpa only [div_self productSq_pos.ne'] using
      (tendsto_const_nhds (x := productSq)).div h productSq_pos.ne'
  simpa only [Real.log_one, Function.comp_def] using
    (Real.continuousAt_log (one_ne_zero : (1:ℝ) ≠ 0)).tendsto.comp hd

theorem totalTrace_le_neg_log_stage (K : ℕ) :
    totalTrace ≤ -Real.log (normalizedLegalTailMeanCapacity K) := by
  rw [neg_log_stage_eq]
  have hr : 0 ≤ ∑' r, logRemainder r := tsum_nonneg logRemainder_nonneg
  linarith only [hr, stage_log_ratio_nonneg K]

theorem neg_log_stage_tendsto :
    Tendsto (fun K => -Real.log (normalizedLegalTailMeanCapacity K)) atTop
      (𝓝 (-Real.log productSq)) := by
  have h := normalizedLegalTailMeanCapacity_tendsto
  rw [capacity_eq_product] at h
  exact ((Real.continuousAt_log productSq_pos.ne').tendsto.comp h).neg

theorem neg_log_stage_tendsto_zero_iff :
    Tendsto (fun K => -Real.log (normalizedLegalTailMeanCapacity K)) atTop (𝓝 0) ↔
      totalTrace = 0 := by
  constructor
  · intro h
    exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds h
      totalTrace_le_neg_log_stage) totalTrace_nonneg
  · intro ht
    have hp := productSq_eq_one_of_rh (trace_zero_iff_RH.mp ht)
    simpa only [hp, Real.log_one, neg_zero] using neg_log_stage_tendsto

/-- Error of the existing finite 241-conductor arithmetic trial. -/
def conductor241Error : ℝ := 2093945167971946997 / 238620217000000000000

theorem stage_capacity_lower_241 (K : ℕ) :
    1 - conductor241Error ≤ normalizedLegalTailMeanCapacity K := by
  have h : limitEnergy ≤ conductor241Error :=
    RiemannResearch.RH.GroupedResidueMass.Conductor241.limitEnergy_le_conductor_241_covariance
  exact (sub_le_sub_left h 1).trans (legalTailMeanCapacity_normalized_bounds K).1

theorem totalTrace_le_conductor241_log : totalTrace ≤ -Real.log (1 - conductor241Error) :=
  (totalTrace_le_neg_log_stage 0).trans
    (neg_le_neg (Real.log_le_log (by norm_num [conductor241Error]) (stage_capacity_lower_241 0)))

/-- A rational certificate with no assertions about zeros below a numerical height. -/
theorem totalTrace_lt_441_div_50000 : totalTrace < 441/50000 := by
  let a : ℝ := 1 + (441/50000)/8
  have ha : 0 < a := by norm_num [a]
  have hp : 0 < (1 - conductor241Error)⁻¹ := by norm_num [conductor241Error]
  have hpow : (1 - conductor241Error)⁻¹ < a^8 := by norm_num [a, conductor241Error]
  calc
    totalTrace ≤ -Real.log (1 - conductor241Error) := totalTrace_le_conductor241_log
    _ = Real.log ((1 - conductor241Error)⁻¹) := (Real.log_inv _).symm
    _ < Real.log (a^8) := Real.log_lt_log hp hpow
    _ = (8:ℝ)*Real.log a := by rw [Real.log_pow]; norm_num
    _ ≤ (8:ℝ)*(a-1) := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ha) (by norm_num)
    _ = _ := by norm_num [a]

/-- A uniform linear version convenient for passing from a finite arithmetic
residual to the trace. The constant follows from the 241-conductor trial. -/
theorem totalTrace_le_stage_deficit (K : ℕ) :
    totalTrace ≤ (100/99) * (1-normalizedLegalTailMeanCapacity K) := by
  let c := normalizedLegalTailMeanCapacity K
  have hc : 0 < c := stage_capacity_pos K
  have h99 : (99/100:ℝ) ≤ c :=
    le_trans (by norm_num [conductor241Error] : (99/100:ℝ) ≤ 1-conductor241Error)
      (stage_capacity_lower_241 K)
  have h1 : c ≤ 1 := (legalTailMeanCapacity_normalized_bounds K).2
  have hinv : c⁻¹ ≤ 100/99 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hc (by norm_num : (0:ℝ)<99)]
    linarith only [h99]
  calc
    totalTrace ≤ -Real.log c := totalTrace_le_neg_log_stage K
    _ = Real.log c⁻¹ := (Real.log_inv _).symm
    _ ≤ c⁻¹-1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hc)
    _ = c⁻¹*(1-c) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hinv (sub_nonneg.mpr h1)

/-- A legal trial at the initial scale supplies an error bound at every
finite stage, by the legal dilation lower bound. -/
theorem stage_deficit_le_legal_trial (K : ℕ) {f : ThresholdHilbert}
    (hf : f ∈ CoefficientStabilization.closedSpace) :
    1 - normalizedLegalTailMeanCapacity K ≤ ‖hilbertOne - f‖^2 := by
  have hmin := Metric.infDist_le_dist_of_mem (x := hilbertOne) hf
  rw [CoefficientStabilization.closedSpace.infDist_eq_norm_sub_starProjection, dist_eq_norm] at hmin
  have hE : limitEnergy ≤ ‖hilbertOne-f‖^2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hmin
  have hcap : 1 - limitEnergy ≤ normalizedLegalTailMeanCapacity K :=
    (legalTailMeanCapacity_normalized_bounds K).1
  linarith only [hcap,hE]

end RiemannResearch.RH.Burnol.DiagonalDPP

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.neg_log_stage_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.DiagonalDPP.neg_log_stage_eq

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.stage_log_ratio_tendsto_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.DiagonalDPP.stage_log_ratio_tendsto_zero

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.neg_log_stage_tendsto_zero_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.DiagonalDPP.neg_log_stage_tendsto_zero_iff

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.totalTrace_lt_441_div_50000'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.DiagonalDPP.totalTrace_lt_441_div_50000

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.totalTrace_le_stage_deficit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.DiagonalDPP.totalTrace_le_stage_deficit

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.stage_deficit_le_legal_trial'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.DiagonalDPP.stage_deficit_le_legal_trial
