/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinMobiusScreen
import RiemannResearch.Analysis.OneSidedTwin
import RiemannResearch.Analysis.OneOrdinateTwinCriterion
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Uniform error for the rough negative Möbius screen

The primorial increment divides the central binomial coefficient.
Apply this bound to each coordinate in the ordered triple estimate.
The weights may depend on the entire window. No sign cancellation is used.
-/

noncomputable section
open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.OneOrdinate.MobiusScreen

theorem band_pow_le (m : ℕ) :
    m ^ (band m (2 * m)).card ≤ 4 ^ m := by
  have he : band m (2 * m) = (Ico (m + 1) (m + m + 1)).filter Nat.Prime := by
    ext p
    simp only [band, mem_filter, mem_Ioc, mem_Ico, two_mul]
    constructor
    · rintro ⟨⟨hl, hu⟩, hp⟩
      exact ⟨⟨Nat.succ_le_of_lt hl, Nat.lt_succ_of_le hu⟩, hp⟩
    · rintro ⟨⟨hl, hu⟩, hp⟩
      exact ⟨⟨Nat.lt_of_succ_le hl, Nat.le_of_lt_succ hu⟩, hp⟩
  have h := primorial_add_le (le_refl m)
  rw [primorial_add] at h
  have hc := Nat.le_of_mul_le_mul_left h (primorial_pos m)
  calc
    _ = ∏ _p ∈ band m (2 * m), m := by rw [prod_const]
    _ ≤ ∏ p ∈ band m (2 * m), p :=
      Finset.prod_le_prod' fun p hp => (mem_Ioc.mp (mem_filter.mp hp).1).1.le
    _ ≤ Nat.centralBinom m := by
      rw [he, Nat.centralBinom_eq_two_mul_choose, two_mul]
      exact hc
    _ ≤ _ := Nat.centralBinom_le_four_pow m

theorem band_log_le {m : ℕ} (hm : 2 ≤ m) :
    ((band m (2 * m)).card : ℝ) * Real.log m ≤ (m : ℝ) * Real.log 4 := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h : (m : ℝ) ^ (band m (2 * m)).card ≤ (4 : ℝ) ^ m := by
    exact_mod_cast band_pow_le m
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) h

/-- A natural sequence of left endpoints. The endpoint shift accounts for p + 2. -/
def cubeWindow (m : ℕ) : ℝ := (m : ℝ) ^ 3 - 1

theorem cubeWindow_rows {m p : ℕ} (hm : 2 ≤ m) (hp : p ∈ primeRows (cubeWindow m)) :
    m < p + 2 ∧ p + 2 ≤ m ^ 2 * (2 * m) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : (m : ℝ) ≤ cubeWindow m := by
    unfold cubeWindow
    nlinarith [mul_nonneg (show 0 ≤ (m : ℝ) - 2 by linarith) (sq_nonneg (m : ℝ))]
  have hw : p ∈ Ioc ⌊cubeWindow m⌋₊ ⌊2 * cubeWindow m⌋₊ := (mem_filter.mp hp).1
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hw
  have hlo := (Nat.le_floor hx).trans_lt hl
  have hhi : (p : ℝ) ≤ 2 * cubeWindow m :=
    (Nat.cast_le.mpr hu).trans (Nat.floor_le (by linarith))
  refine ⟨by omega, ?_⟩
  unfold cubeWindow at hhi
  have hc : (p : ℝ) + 2 ≤ (m : ℝ) ^ 2 * (2 * m) := by linarith
  exact_mod_cast hc

theorem rough_cost_log {m : ℕ} (hm : 2 ≤ m) {y : ℕ → ℝ}
    (hy : ∀ p ∈ primeRows (cubeWindow m), y p ≤ 1) :
    cost (cubeWindow m) (rough m y) * (Real.log m) ^ 3 ≤
      (m : ℝ) ^ 3 * (Real.log 4) ^ 3 := by
  have hl : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  have ht := rough_cost (x := cubeWindow m) (y := y) (z := m) (u := 2 * m) (by omega) (by nlinarith)
    (fun _ hp => (cubeWindow_rows hm hp).2) hy
  refine (mul_le_mul_of_nonneg_right ht (pow_nonneg hl 3)).trans ?_
  rw [← mul_pow, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (band_log_le hm) 3

theorem rough_credit_gap {m : ℕ} (hm : 2 ≤ m) {y : ℕ → ℝ}
    (hy : ∀ p ∈ primeRows (cubeWindow m), 0 ≤ y p ∧ y p ≤ 1) :
    credit (cubeWindow m) (rough m y) -
        (credit (cubeWindow m) y - cost (cubeWindow m) y) =
      cost (cubeWindow m) (rough m y) := by
  rw [← rough_surplus (fun _ hp => (cubeWindow_rows hm hp).1) hy]
  ring

/-- Little-o on the pair scale, uniform over the choice of readings. -/
theorem rough_cost_limit (y : ℕ → ℕ → ℝ)
    (hy : ∀ m ≥ 2, ∀ p ∈ primeRows (cubeWindow m), y m p ≤ 1) :
    Tendsto (fun m : ℕ => cost (cubeWindow m) (rough m (y m)) *
      (Real.log m) ^ 2 / (m : ℝ) ^ 3) atTop (𝓝 0) := by
  have ht : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun m : ℕ => (Real.log 4) ^ 3 / Real.log m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards with m
    have hc : 0 ≤ cost (cubeWindow m) (rough m (y m)) :=
      sum_nonneg fun _ _ => le_max_right _ _
    exact div_nonneg (mul_nonneg hc (sq_nonneg (Real.log m))) (pow_nonneg (Nat.cast_nonneg m) 3)
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with m hm
    have hm' : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    have hl := Real.log_pos hm'
    rw [div_le_div_iff₀ (by positivity) hl]
    linarith only [rough_cost_log hm (hy m hm)]

/-- The tower, threshold and original signed readings may all vary with m. -/
theorem screened_credit_limit (y : ℕ → ℕ → ℝ) (f : ℕ → ℕ → ℕ → ℝ) (t : ℕ → ℝ) :
    let w := fun m => screened (y m) (f m) (t m)
    Tendsto (fun m : ℕ => (credit (cubeWindow m) (rough m (w m)) -
      (credit (cubeWindow m) (w m) - cost (cubeWindow m) (w m))) *
        (Real.log m) ^ 2 / (m : ℝ) ^ 3) atTop (𝓝 0) := by
  let w := fun m => screened (y m) (f m) (t m)
  have hw (m p : ℕ) : 0 ≤ w m p ∧ w m p ≤ 1 := by
    unfold w screened
    split
    · exact ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩
    · exact ⟨le_rfl, zero_le_one⟩
  change Tendsto (fun m : ℕ => (credit (cubeWindow m) (rough m (w m)) -
    (credit (cubeWindow m) (w m) - cost (cubeWindow m) (w m))) *
      (Real.log m) ^ 2 / (m : ℝ) ^ 3) atTop (𝓝 0)
  apply (rough_cost_limit w (fun m _ p _ => (hw m p).2)).congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with m hm
  rw [rough_credit_gap hm (y := w m) (fun p _ => hw m p)]

end RiemannResearch.Analysis.OneOrdinate.MobiusScreen
