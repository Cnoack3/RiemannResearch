/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RunTwinHeat
import RiemannResearch.Analysis.RunPrimeReading
import RiemannResearch.Analysis.RunOddSummable
import RiemannResearch.Analysis.PrimeWordSampling
import RiemannResearch.Analysis.GaussianPrimeReflectedGap
import RiemannResearch.Analysis.GaussianPrimeCancellation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# An exponentially small sufficient variation gap

The ordinate-square floor above 34 permits rate j/10 for slopes through
85. This gives a quantitative form of the fixed-slope RH limit on the
same normalization used in the saturation identity.
-/

noncomputable section
open Filter Zeta23
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.PrimeRuns
open ActualZeroOrdinate PrimeWordSampling

namespace TwinHeat

def variationCost (j : ℕ) : ℝ :=
  cancellationCost ((j:ℝ)/10) + ∑' n : ℕ, oddCost n

theorem variation_rate (hr : RiemannHypothesis) {j : ℕ} (hj : 4 ≤ j) (hu : j ≤ 85)
    {h : ℝ} (hw : 4 ≤ h / (j : ℝ)) :
    |variationReading j h - overlap j h / runScale j h - 1/2| ≤
      variationCost j * Real.exp (-h/10) := by
  have hp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hu' : (j:ℝ) ≤ 85 := by exact_mod_cast hu
  have hg := runReading_gap hr (r := (j:ℝ)/10) (by positivity)
    (fun z => by linarith only [hu',ordinate_sq_oscillation z]) hj (by linarith) hw
  rw [show -((j:ℝ)/10) * (h/j) = -h/10 by field_simp] at hg
  have he := (variation_exponential hj hw).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (show -h/10 - 9*(h/j)/400 ≤ -h/10 by linarith only [hw]))
      (tsum_nonneg oddCost_nonneg))
  rw [variationCost,add_mul]
  conv_rhs => rw [add_comm]
  exact (abs_sub_le _ (runReading j h) _).trans (add_le_add he hg)

/-- The surplus forces a lower bound on the actual overlap even after
the odd powers and both signs of the single-site error have been charged. -/
theorem overlap_exponential (hr : RiemannHypothesis) {j : ℕ} (hj : 4 ≤ j) (hu : j ≤ 85)
    {h : ℝ} (hw : 4 ≤ h / (j : ℝ))
    (hv : 1 / 2 + (variationCost j + 1) * Real.exp (-h / 10) ≤ variationReading j h) :
    Real.exp (2*h/5 + (h/j)/16) ≤ overlap j h := by
  have he := (abs_le.mp (variation_rate hr hj hu hw)).2
  have ht : Real.exp (-h/10) ≤ overlap j h / runScale j h := by linarith only [he,hv]
  rw [le_div_iff₀ (runScale_pos _ _),runScale,← Real.exp_add,
    show -h/10 + (h/2 + h/j/16) = 2*h/5 + (h/j)/16 by ring] at ht
  exact ht

theorem twins_of_exponential_gap (hr : RiemannHypothesis) {j : ℕ} (hj : 4 ≤ j) (hu : j ≤ 85)
    (hv : ∃ᶠ h : ℝ in atTop,
      1 / 2 + (variationCost j + 1) * Real.exp (-h / 10) ≤ variationReading j h) : Twins := by
  by_contra ht
  have hp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have ho := (overlap_vanishes ht hj).eventually_lt_const zero_lt_one
  obtain ⟨h,hv',hh,hlt⟩ :=
    (hv.and_eventually ((eventually_ge_atTop (4*(j:ℝ))).and ho)).exists
  have hw := (le_div_iff₀ hp).mpr hh
  have hn : 0 ≤ h := by linarith
  exact hlt.not_ge ((Real.one_le_exp (by positivity)).trans
    (overlap_exponential hr hj hu hw hv'))

#print axioms variation_rate
#print axioms overlap_exponential
#print axioms twins_of_exponential_gap

end TwinHeat

end RiemannResearch.Analysis.PrimeRuns
