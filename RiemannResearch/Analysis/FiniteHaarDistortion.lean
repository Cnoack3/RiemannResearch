import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A lower bound for empirical phase distortion

For each fixed label the vector of wrapped discrepancies against a Haar
target has product uniform law in radians. The selected label may depend
on the whole target. Different labels need no independence. The penalty
scale can depend on the mass of each distinct phase vector.

This tests the full phase transport budget for prime passage. A lower
bound here does not lower-bound the error after the field projection.
For the related Shannon lower bound with a common Laplace parameter see
Riegler, Koliander and Bölcskei, arXiv:1804.08980, Lemma 2.
-/

noncomputable section
open MeasureTheory Set Real
open scoped ENNReal

namespace RiemannResearch.Analysis.FiniteHaarDistortion

variable {Ω κ ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [Fintype κ] [Fintype ι]

/-- One wrapped coordinate, in radians. -/
def angleLaw : Measure ℝ :=
  ENNReal.ofReal ((2 * π)⁻¹) • volume.restrict (Ioc (-π) π)

def energy (x : κ → ℝ) := ∑ j, (x j) ^ 2

def factor (t : ℝ) := (2 * π)⁻¹ * Real.sqrt (π / t)

theorem laplace_le (X : Ω → κ → ℝ) (hm : Measurable X)
    (hl : μ.map X = Measure.pi (fun _ : κ => angleLaw)) {t : ℝ} (ht : 0 < t) :
    (∫ ω, Real.exp (-t * energy (X ω)) ∂μ) ≤ factor t ^ Fintype.card κ := by
  have : IsFiniteMeasure angleLaw := by
    constructor
    rw [angleLaw, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  let g (x : ℝ) := Real.exp (-t * x ^ 2)
  have h : (∫ x, g x ∂angleLaw) ≤ factor t := by
    unfold angleLaw factor
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)
      (integrable_exp_neg_mul_sq ht)).trans_eq (integral_gaussian t)
  let F (x : κ → ℝ) := ∏ j, g (x j)
  have he (ω : Ω) : Real.exp (-t * energy (X ω)) = F (X ω) := by
    unfold energy F g
    rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [he]
  have hc : Continuous F := by unfold F g; fun_prop
  rw [← integral_map hm.aemeasurable hc.aestronglyMeasurable, hl]
  unfold F
  rw [integral_fintype_prod_eq_pow]
  exact pow_le_pow_left₀ (integral_nonneg fun x => (Real.exp_pos _).le) h _

/-- A family of dual bounds on the expected squared distance. The map X i
is the error relative to a *fixed* label i before selection. The integral
on the left uses the actual selector law, retaining repeated occurrences. -/
theorem weighted_lower [IsProbabilityMeasure μ] (X : ι → Ω → κ → ℝ)
    (hm : ∀ i, Measurable (X i))
    (hl : ∀ i, μ.map (X i) = Measure.pi (fun _ : κ => angleLaw))
    (pick : Ω → ι) (h t : ι → ℝ) (ht : ∀ i, 0 < t i)
    (hc : Integrable (fun ω => (h (pick ω) + 1) / t (pick ω)) μ)
    (hz : Integrable (fun ω => energy (X (pick ω) ω)) μ) :
    (∫ ω, (h (pick ω) + 1) / t (pick ω) ∂μ) -
      (∑ i, Real.exp (h i) / t i * factor (t i) ^ Fintype.card κ) ≤
        ∫ ω, energy (X (pick ω) ω) ∂μ := by
  classical
  let G (i : ι) (ω : Ω) := Real.exp (-(t i) * energy (X i ω))
  let A (i : ι) (ω : Ω) := Real.exp (h i) / t i * G i ω
  have hi (i : ι) : Integrable (A i) μ := by
    have hG : Integrable (G i) μ := by
      have hmeas : Measurable (G i) := by
        have hmi := hm i
        unfold G energy
        fun_prop
      refine (integrable_const (μ := μ) (1 : ℝ)).mono' hmeas.aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun ω => ?_
      unfold G
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ht i).le)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    exact hG.const_mul _
  have hpoint (ω : Ω) :
      (h (pick ω) + 1) / t (pick ω) - energy (X (pick ω) ω) ≤ ∑ i, A i ω := by
    let i := pick ω
    refine le_trans (b := A i ω) ?_ (Finset.single_le_sum
      (f := fun j => A j ω) (fun j _ => mul_nonneg
        (div_nonneg (Real.exp_pos _).le (ht j).le) (Real.exp_pos _).le) (Finset.mem_univ i))
    change (h i + 1) / t i - energy (X i ω) ≤ Real.exp (h i) / t i * G i ω
    rw [div_mul_eq_mul_div, div_sub' (ht i).ne', div_le_div_iff_of_pos_right (ht i)]
    unfold G
    rw [← Real.exp_add]
    linarith only [Real.add_one_le_exp (h i + -(t i) * energy (X i ω))]
  rw [sub_le_comm, ← integral_sub hc hz]
  refine (integral_mono (hc.sub hz) (integrable_finsetSum _ fun i _ => hi i) hpoint).trans ?_
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold A
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (laplace_le (X i) (hm i) (hl i) (ht i))
    (div_nonneg (Real.exp_pos _).le (ht i).le)

/--
info: 'RiemannResearch.Analysis.FiniteHaarDistortion.laplace_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms laplace_le

/--
info: 'RiemannResearch.Analysis.FiniteHaarDistortion.weighted_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weighted_lower

end RiemannResearch.Analysis.FiniteHaarDistortion
