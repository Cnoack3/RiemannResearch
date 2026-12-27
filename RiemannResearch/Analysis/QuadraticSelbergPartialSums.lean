/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# A signed summatory bound gives holomorphic continuation

The Mellin integral of the unsmoothed summatory function only needs
cancellation of the signed coefficients. The L-series itself is used on
its original half-plane of absolute convergence. The shift by one puts
the new strip around the imaginary axis.
-/

noncomputable section
open Filter MeasureTheory Asymptotics
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

/-- The exact right-continuous coefficient sum, with no interpolated values. -/
def coefficientSum (f : ℕ → ℂ) (x : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n

private theorem coefficientSum_small (f : ℕ → ℂ) {x : ℝ} (hx : x < 1) :
    coefficientSum f x = 0 := by
  have hlt : ⌊x⌋₊ < 1 := by simpa using (Nat.floor_eq_zero.mpr hx)
  rw [coefficientSum, Finset.Icc_eq_empty_of_lt hlt, Finset.sum_empty]

private theorem coefficientSum_locally (f : ℕ → ℂ) :
    LocallyIntegrableOn (coefficientSum f) (Set.Ioi 0) := by
  have hc : LocallyIntegrableOn (fun _ : ℝ => (1 : ℂ)) (Set.Ici 0) :=
    continuousOn_const.locallyIntegrableOn measurableSet_Ici
  have ht := locallyIntegrableOn_mul_sum_Icc f (m := 1) (le_refl (0 : ℝ)) hc
  unfold coefficientSum
  simpa only [one_mul] using ht.mono_set Set.Ioi_subset_Ici_self

private theorem coefficientSum_differentiable (f : ℕ → ℂ) {r : ℝ}
    (hr : 0 ≤ r)
    (hO : (fun N => ∑ n ∈ Finset.Icc 1 N, f n) =O[atTop] fun N => (N : ℝ) ^ r)
    {w : ℂ} (hw : w.re < -r) :
    DifferentiableAt ℂ (mellin (coefficientSum f)) w := by
  have htop : (coefficientSum f) =O[atTop] fun x => x ^ (-(-r)) := by
    rw [neg_neg]
    exact (hO.comp_tendsto tendsto_nat_floor_atTop).trans <|
      isEquivalent_nat_floor.isBigO.rpow hr (eventually_ge_atTop 0)
  have hbot : (coefficientSum f) =O[𝓝[>] (0 : ℝ)] fun x => x ^ (-(w.re - 1)) := by
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with x hx
    rw [coefficientSum_small f hx, norm_zero, one_mul]
    exact norm_nonneg _
  exact mellin_differentiableAt_of_isBigO_rpow (coefficientSum_locally f)
    htop hw hbot (sub_lt_self _ zero_lt_one)

private theorem coefficientSum_mellin (f : ℕ → ℂ) (s : ℂ) :
    mellin (coefficientSum f) (-s) =
      ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k) * (t : ℂ) ^ (-(s + 1)) := by
  rw [← integral_Ici_eq_integral_Ioi, mellin, ← integral_indicator measurableSet_Ici,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : 1 ≤ t
  · rw [Set.indicator_of_mem (show t ∈ Set.Ioi (0 : ℝ) from lt_of_lt_of_le zero_lt_one ht),
      Set.indicator_of_mem (show t ∈ Set.Ici (1 : ℝ) from ht), smul_eq_mul, mul_comm,
      coefficientSum, show -s - 1 = -(s + 1) by ring]
  · rw [Set.indicator_of_notMem (show t ∉ Set.Ici (1 : ℝ) from ht)]
    by_cases hp : 0 < t
    · rw [Set.indicator_of_mem (show t ∈ Set.Ioi (0 : ℝ) from hp),
        coefficientSum_small f (lt_of_not_ge ht), smul_zero]
    · exact Set.indicator_of_notMem hp _

/-- Abel's identity and the Mellin differentiation theorem on the exact
half-plane Re z > r - 1. No convergence claim about the raw series on
the enlarged region is needed. -/
theorem signed_abel_continuation (f : ℕ → ℂ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (ha : ∀ z : ℂ, 0 < z.re → LSeriesSummable f (1 + z))
    (hO : (fun N => ∑ n ∈ Finset.Icc 1 N, f n) =O[atTop] fun N => (N : ℝ) ^ r) :
    ∃ D : ℂ → ℂ, (∀ z : ℂ, r - 1 < z.re → AnalyticAt ℂ D z) ∧
      ∀ z : ℂ, 0 < z.re → LSeries f (1 + z) = D z := by
  refine ⟨fun z => (1 + z) * mellin (coefficientSum f) (-(1 + z)), ?_, ?_⟩
  · intro z hz
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
    have hw' : (-(1 + w)).re < -r := by
      rw [Complex.neg_re, Complex.add_re, Complex.one_re]
      linarith
    have hd : DifferentiableAt ℂ (fun u : ℂ => 1 + u) w :=
      differentiableAt_id.const_add 1
    have hb := (coefficientSum_differentiable f hr hO hw').comp w hd.neg
    exact hd.mul hb
  · intro z hz
    have hs : r < (1 + z).re := by rw [Complex.add_re, Complex.one_re]; linarith
    dsimp only
    rw [coefficientSum_mellin, LSeries_eq_mul_integral f hr hs (ha z hz) hO]

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.signed_abel_continuation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_abel_continuation

end RiemannResearch.Analysis.QuadraticSelbergWindow
