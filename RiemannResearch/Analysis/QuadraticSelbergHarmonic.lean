/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TorusCollisionReconstruction
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Harmonic recovery from a summable cosine series

Integer sampling retains every phase agreeing with the test frequency
up to sign modulo a full turn. Both agreements are counted if they
coincide, so the result includes the constant and alternating modes.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow
open TorusCollisionReconstruction

def harmonic (b : ℕ → ℝ) (θ : ℝ) (M : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (M + 1), b j * Real.cos (j * θ)) / ((M + 1 : ℕ) : ℝ)

open Classical in
def aliasWeight (θ φ : ℝ) : ℝ :=
  ((if Circle.exp (θ - φ) = 1 then 1 else 0) +
    (if Circle.exp (θ + φ) = 1 then 1 else 0)) / 2

theorem alias_nonneg (θ φ : ℝ) : 0 ≤ aliasWeight θ φ := by
  unfold aliasWeight
  split_ifs <;> norm_num

theorem alias_le_one (θ φ : ℝ) : aliasWeight θ φ ≤ 1 := by
  unfold aliasWeight
  split_ifs <;> norm_num

theorem half_le_self (θ : ℝ) : 1 / 2 ≤ aliasWeight θ θ := by
  unfold aliasWeight
  rw [sub_self, Circle.exp_zero, if_pos rfl]
  split_ifs <;> norm_num

private def cosMean (θ : ℝ) (M : ℕ) :=
  (∑ j ∈ Finset.range (M + 1), Real.cos (j * θ)) / ((M + 1 : ℕ) : ℝ)

open Classical in
private theorem cosMean_limit (θ : ℝ) :
    Tendsto (cosMean θ) atTop (𝓝 (if Circle.exp θ = 1 then 1 else 0)) := by
  let z : ℂ := Circle.exp θ
  have hz : ‖z‖ = 1 := by simp [z]
  have hpow (n : ℕ) : (z ^ n).re = Real.cos (n * θ) := by
    change ((Circle.exp θ : ℂ) ^ n).re = _
    rw [Circle.coe_exp, ← Complex.exp_nat_mul]
    simp [Complex.exp_re]
  have he (M : ℕ) : (modeMean M z).re = cosMean θ M := by
    simp only [modeMean, cosMean, ← Complex.ofReal_natCast, Complex.div_ofReal_re,
      Complex.re_sum, hpow]
  have hh := (Complex.continuous_re.tendsto _).comp (modeMean_tendsto z hz)
  have hz' : z = 1 ↔ Circle.exp θ = 1 := by
    constructor
    · intro h
      exact Subtype.ext h
    · intro h
      exact congrArg (fun x : Circle => (x : ℂ)) h
  simpa only [Function.comp_def, he, hz', apply_ite Complex.re,
    Complex.one_re, Complex.zero_re] using hh

private theorem product_mean (θ φ : ℝ) :
    Tendsto (harmonic (fun j => Real.cos (j * θ)) φ) atTop (𝓝 (aliasWeight θ φ)) := by
  have h := ((cosMean_limit (θ - φ)).add (cosMean_limit (θ + φ))).div_const 2
  refine h.congr' (Eventually.of_forall fun M => ?_)
  unfold cosMean harmonic
  rw [← add_div, ← Finset.sum_add_distrib, div_right_comm]
  rw [div_eq_mul_inv (∑ j ∈ Finset.range (M + 1), (Real.cos (j * (θ - φ)) +
    Real.cos (j * (θ + φ)))) 2, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_sub, mul_add, Real.cos_sub, Real.cos_add]
  ring

private theorem product_bound (θ φ : ℝ) (M : ℕ) :
    ‖harmonic (fun j => Real.cos (j * θ)) φ M‖ ≤ 1 := by
  rw [harmonic, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < ((M + 1 : ℕ) : ℝ)),
    div_le_iff₀ (by positivity), one_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _j ∈ Finset.range (M + 1), (1 : ℝ))
  · refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul]
    exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
  · simp

theorem cesaro_zero {a : ℕ → ℝ} (h : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun M : ℕ => (∑ j ∈ Finset.range (M + 1), a j) / ((M + 1 : ℕ) : ℝ))
      atTop (𝓝 0) := by
  simpa only [Function.comp_def, smul_eq_mul, div_eq_mul_inv, mul_comm] using
    h.cesaro_smul.comp (tendsto_add_atTop_nat 1)

theorem summable_cos {ι : Type} (w θ : ι → ℝ) (hw : Summable w) (j : ℕ) :
    Summable (fun i => w i * Real.cos (j * θ i)) := by
  refine Summable.of_norm_bounded hw.abs fun i => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

private theorem interchange {ι : Type} (w θ : ι → ℝ) (hw : Summable w) (φ : ℝ) (M : ℕ) :
    harmonic (fun j => ∑' i, w i * Real.cos (j * θ i)) φ M =
      ∑' i, w i * harmonic (fun j => Real.cos (j * θ i)) φ M := by
  have hsum := summable_cos w θ hw
  have h (S : Finset ℕ) :
      HasSum (fun i => ∑ j ∈ S, w i * Real.cos (j * θ i) * Real.cos (j * φ))
        (∑ j ∈ S, (∑' i, w i * Real.cos (j * θ i)) * Real.cos (j * φ)) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      simp only [Finset.sum_insert hj]
      exact ((hsum j).hasSum.mul_right (Real.cos (j * φ))).add ih
  unfold harmonic
  rw [← (h (Finset.range (M + 1))).tsum_eq, ← tsum_div_const]
  apply tsum_congr
  intro i
  rw [← mul_div_assoc, Finset.mul_sum]
  simp only [mul_assoc]

/-- The arithmetic readings may include any error tending to zero.
The recovered weight groups all aliases with their original signs. -/
theorem harmonic_limit {ι : Type} (w θ : ι → ℝ) (hw : Summable w) (b : ℕ → ℝ)
    (he : Tendsto (fun j => b j - ∑' i, w i * Real.cos (j * θ i)) atTop (𝓝 0)) (φ : ℝ) :
    Tendsto (harmonic b φ) atTop (𝓝 (∑' i, w i * aliasWeight (θ i) φ)) := by
  let a := fun j : ℕ => ∑' i, w i * Real.cos (j * θ i)
  have hm : Tendsto (harmonic a φ) atTop (𝓝 (∑' i, w i * aliasWeight (θ i) φ)) := by
    have hd : ∀ᶠ M : ℕ in atTop, ∀ i, ‖w i * harmonic
        (fun j => Real.cos (j * θ i)) φ M‖ ≤ |w i| := by
      refine Eventually.of_forall fun M i => ?_
      rw [norm_mul, ← Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (product_bound _ _ _)
    exact (tendsto_tsum_of_dominated_convergence hw.abs
      (fun i => (product_mean (θ i) φ).const_mul (w i)) hd).congr'
        (Eventually.of_forall fun M => (interchange w θ hw φ M).symm)
  have hε : Tendsto (fun j : ℕ => (b j - a j) * Real.cos (j * φ)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun j => ‖b j - a j‖)
    · intro j
      rw [norm_mul, Real.norm_eq_abs (Real.cos _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
    · simpa only [norm_zero] using he.norm
  have hh : Tendsto (fun M => harmonic b φ M - harmonic a φ M) atTop (𝓝 0) := by
    simpa only [harmonic, sub_mul, Finset.sum_sub_distrib, sub_div] using cesaro_zero hε
  simpa only [zero_add, sub_add_cancel] using hh.add hm

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.harmonic_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms harmonic_limit

end RiemannResearch.Analysis.QuadraticSelbergWindow
