/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.FiniteStrictTail
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weighted finite sublevel envelopes and first moments

For labels with masses `p i` and marks in the unit interval, split their
mass at a real threshold. Integrating the strict upper part gives exactly
the first moment. Integrating a power envelope for the complementary closed
sublevel gives a lower bound on that moment. The calculus step is the
real-power integral in Mathlib; the single-label strict-cut identity comes
from `FiniteStrictTail`.
-/

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace RiemannResearch.Analysis.FiniteWeightedTail

variable {ι : Type*}

def above (s : Finset ι) (p w : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ s, if t < w i then p i else 0

def atMost (s : Finset ι) (p w : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ s, if w i ≤ t then p i else 0

theorem partition (s : Finset ι) (p w : ι → ℝ) (t : ℝ) :
    above s p w t + atMost s p w t = ∑ i ∈ s, p i := by
  rw [above, atMost, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : t < w i
  · simp only [if_pos h, if_neg h.not_ge, add_zero]
  · simp only [if_neg h, if_pos (le_of_not_gt h), zero_add]

private theorem above_integrable (s : Finset ι) (p w : ι → ℝ) (u v : ℝ) :
    IntervalIntegrable (above s p w) volume u v := by
  apply intervalIntegrable_iff.mpr
  exact integrable_finsetSum s (fun i _ =>
    (FiniteStrictTail.intervalIntegrable_strict_cut (fun _ => p i) continuous_const u v (w i)).def')

/-- Strict tails integrate to the entire selected first moment, including
marks at one. -/
theorem layerCake (s : Finset ι) (p w : ι → ℝ) (hw : ∀ i ∈ s, w i ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, above s p w t) = ∑ i ∈ s, p i * w i := by
  unfold above
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    FiniteStrictTail.intervalIntegrable_strict_cut (fun _ => p i) continuous_const 0 1 (w i))]
  apply Finset.sum_congr rfl
  intro i hi
  have h := FiniteStrictTail.integral_strict_cut (fun x => p i * x) (fun _ => p i)
    continuous_const (fun t => by simpa using (hasDerivAt_id t).const_mul (p i))
    0 1 (w i) zero_le_one (hw i hi).2
  rcases eq_or_lt_of_le (hw i hi).1 with hz | hp
  · simpa [← hz] using h
  · simpa [hp] using h

/-- Integrate the sublevel envelope only as far as the chosen cutoff.
Endpoint masses obey the strict/closed partition, and the envelope is needed
only at strictly interior thresholds. -/
theorem firstMoment_lower_at_cut (s : Finset ι) (p w : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hw : ∀ i ∈ s, w i ∈ Icc (0 : ℝ) 1)
    {K a : ℝ} (ha : 0 < a) (he : ∀ t ∈ Ioo (0 : ℝ) 1, atMost s p w t ≤ K * t ^ a)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    r * (∑ i ∈ s, p i) - K * r ^ (a + 1) / (a + 1) ≤ ∑ i ∈ s, p i * w i := by
  let m := ∑ i ∈ s, p i
  have hpow : Continuous (fun t : ℝ => t ^ a) :=
    Real.continuous_rpow_const ha.le
  have hc : Continuous (fun t : ℝ => K * t ^ a) := continuous_const.mul hpow
  have hm : (∫ t in (0 : ℝ)..r, m - K * t ^ a) ≤ ∫ t in (0 : ℝ)..r, above s p w t := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hr.1
      ((continuous_const.sub hc).intervalIntegrable _ _) (above_integrable _ _ _ _ _)
    intro t ht
    have hb := he t ⟨ht.1, ht.2.trans_le hr.2⟩
    have ht' := partition s p w t
    change above s p w t + atMost s p w t = m at ht'
    change m - K * t ^ a ≤ above s p w t
    linarith only [hb, ht']
  have ht : (∫ t in r..1, above s p w t) ≥ 0 := by
    apply intervalIntegral.integral_nonneg hr.2
    intro t _
    exact Finset.sum_nonneg fun i hi => by split_ifs <;> first | exact hp i hi | rfl
  rw [← layerCake s p w hw, ← intervalIntegral.integral_add_adjacent_intervals
    (above_integrable s p w 0 r) (above_integrable s p w r 1)]
  have hi : (∫ t in (0 : ℝ)..r, m - K * t ^ a) =
      r * m - K * r ^ (a + 1) / (a + 1) := by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), intervalIntegral.integral_const_mul, integral_rpow
      (Or.inl (show -1 < a by linarith)), Real.zero_rpow (by linarith : a + 1 ≠ 0),
      sub_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_div_assoc]
  rw [hi] at hm
  change r * m - K * r ^ (a + 1) / (a + 1) ≤ _
  linarith only [hm, ht]

/-- Optimal interior cutoff at `r = (m/K)^(1/a)`. Normalized total mass at
most one and a constant `K ≥ 1` imply the required condition `m ≤ K`. -/
theorem firstMoment_power_lower (s : Finset ι) (p w : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hw : ∀ i ∈ s, w i ∈ Icc (0 : ℝ) 1)
    {K a : ℝ} (hK : 0 < K) (ha : 0 < a) (hm : (∑ i ∈ s, p i) ≤ K)
    (he : ∀ t ∈ Ioo (0 : ℝ) 1, atMost s p w t ≤ K * t ^ a) :
    let m := ∑ i ∈ s, p i
    a / (a + 1) * m * (m / K) ^ a⁻¹ ≤ ∑ i ∈ s, p i * w i := by
  intro m
  have hm0 : 0 ≤ m := Finset.sum_nonneg hp
  let r := (m / K) ^ a⁻¹
  have hq := div_nonneg hm0 hK.le
  have hr0 : 0 ≤ r := Real.rpow_nonneg hq _
  have hr1 : r ≤ 1 := Real.rpow_le_one hq ((div_le_one hK).mpr hm) (inv_nonneg.mpr ha.le)
  have hrpow : r ^ a = m / K := Real.rpow_inv_rpow hq ha.ne'
  have h := firstMoment_lower_at_cut s p w hp hw ha he (r := r) ⟨hr0, hr1⟩
  change r * m - K * r ^ (a + 1) / (a + 1) ≤ _ at h
  rw [Real.rpow_add_of_nonneg hr0 ha.le zero_le_one, Real.rpow_one, hrpow] at h
  apply le_trans _ h
  change a / (a + 1) * m * r ≤ r * m - K * (m / K * r) / (a + 1)
  apply le_of_eq
  field_simp [hK.ne', show a + 1 ≠ 0 by linarith]
  ring

/-- At the unit cutoff the variational bound gives the linear continuation
even when the selected mass is larger than K. -/
theorem firstMoment_unit_lower (s : Finset ι) (p w : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hw : ∀ i ∈ s, w i ∈ Icc (0 : ℝ) 1)
    {K a : ℝ} (ha : 0 < a) (he : ∀ t ∈ Ioo (0 : ℝ) 1, atMost s p w t ≤ K * t ^ a) :
    (∑ i ∈ s, p i) - K / (a + 1) ≤ ∑ i ∈ s, p i * w i := by
  simpa using firstMoment_lower_at_cut s p w hp hw ha he (r := 1) ⟨zero_le_one, le_rfl⟩

/--
info: 'RiemannResearch.Analysis.FiniteWeightedTail.layerCake' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms layerCake

/--
info: 'RiemannResearch.Analysis.FiniteWeightedTail.firstMoment_lower_at_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms firstMoment_lower_at_cut

/--
info: 'RiemannResearch.Analysis.FiniteWeightedTail.firstMoment_power_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms firstMoment_power_lower

/--
info: 'RiemannResearch.Analysis.FiniteWeightedTail.firstMoment_unit_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms firstMoment_unit_lower

end RiemannResearch.Analysis.FiniteWeightedTail
