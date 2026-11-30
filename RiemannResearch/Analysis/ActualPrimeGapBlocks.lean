/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.ActualInfinitePrimeTorus
import RiemannResearch.Analysis.ActualThreePrimeAdjacentGaps
import RiemannResearch.Analysis.InfiniteTorusCharacters
import RiemannResearch.Analysis.OrdinateLagPhase
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fourier tests of consecutive zeta gaps from one prime

A block contains only genuine successive zero occurrences through the cutoff.
An integer power of one prime coordinate is sampled at each end of each
gap. Independent rounding of the gap frequencies costs at most half the
logarithm of that prime per coordinate times the height divided by the count.

Arias de Reyna and Rodgers, arXiv:2311.13441, Theorem 2(iv) and Section 5.2,
identify convergence of all joint spacing laws with the GUE hypothesis.
The results below recover the empirical Fourier tests. The sine Palm values
of the moving character averages remain an arithmetic obligation.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.ActualInfinitePrimeTorus
open ActualZeroOrdinate CompactCharacter

/-- Fourier average of genuine blocks, with physical frequencies and one
unit of mass per anchor divided by the full number of occurrences. -/
def gapBlockTransform (T : ℝ) {d : ℕ} (u : Fin d → ℝ) : ℂ :=
  (∑ j ∈ Finset.range (Ncount 0 T - d),
    OrdinateLagPhase.phase 1 (∑ r : Fin d, u r * cutoffGap T (j + r.val))) /
      (Ncount 0 T : ℂ)

/-- The two observations for each gap use opposite powers of the same prime. -/
def primeGapBlock (T : ℝ) (p : Nat.Primes) {d : ℕ} (k : Fin d → ℤ) : ℂ :=
  (∑ j ∈ Finset.range (Ncount 0 T - d), ∏ r : Fin d,
    (character [(p, -k r)] (phasePoint (cutoffOrdinate T (j + r.val))) *
     character [(p, k r)] (phasePoint (cutoffOrdinate T (j + r.val + 1))))) /
      (Ncount 0 T : ℂ)

private theorem prime_gap_phase (T : ℝ) (p : Nat.Primes) (k : ℤ) (j : ℕ) :
    character [(p, -k)] (phasePoint (cutoffOrdinate T j)) *
      character [(p, k)] (phasePoint (cutoffOrdinate T (j + 1))) =
        OrdinateLagPhase.phase 1 ((k : ℝ) * Real.log (p : ℕ) * cutoffGap T j) := by
  simp only [character_phasePoint, wordFrequency, add_zero, Int.cast_neg,
    ZeroOrdinate.phase, OrdinateLagPhase.phase, one_mul, cutoffGap, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem prod_phase_one {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∏ i ∈ s, OrdinateLagPhase.phase 1 (a i)) =
      OrdinateLagPhase.phase 1 (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [OrdinateLagPhase.phase]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
    simp [OrdinateLagPhase.phase, mul_add, Complex.exp_add]

theorem primeGapBlock_eq (T : ℝ) (p : Nat.Primes) {d : ℕ} (k : Fin d → ℤ) :
    primeGapBlock T p k = gapBlockTransform T (fun r => (k r : ℝ) * Real.log (p : ℕ)) := by
  unfold primeGapBlock gapBlockTransform
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [prime_gap_phase]
  exact prod_phase_one _ _

private theorem shifted_gap_sum_le {T : ℝ} (hT : 0 ≤ T) (J r : ℕ) :
    (∑ j ∈ Finset.range J, cutoffGap T (j + r)) ≤ T := by
  have htel : (∑ j ∈ Finset.range J, cutoffGap T (j + r)) =
      cutoffOrdinate T (J + r) - cutoffOrdinate T r := by
    simpa [cutoffGap, Nat.add_right_comm]
      using Finset.sum_range_sub (fun j => cutoffOrdinate T (j + r)) J
  have hr : 0 ≤ cutoffOrdinate T r := by
    by_cases h : r < Ncount 0 T
    · exact (cutoffOrdinate_bounds h).1.le
    · rwa [cutoffOrdinate_of_count_le (le_of_not_gt h)]
  rw [htel]
  linarith only [hr, cutoffOrdinate_le T (J + r)]

theorem gapBlockTransform_lipschitz {T : ℝ} (hT : 0 ≤ T) {d : ℕ} (u v : Fin d → ℝ) :
    ‖gapBlockTransform T u - gapBlockTransform T v‖ ≤
      (∑ r : Fin d, |u r - v r|) * (T / (Ncount 0 T : ℝ)) := by
  let J := Ncount 0 T - d
  have hrow (j : ℕ) :
      ‖OrdinateLagPhase.phase 1 (∑ r, u r * cutoffGap T (j + r.val)) -
        OrdinateLagPhase.phase 1 (∑ r, v r * cutoffGap T (j + r.val))‖ ≤
          ∑ r, |u r - v r| * cutoffGap T (j + r.val) := by
    calc
      _ ≤ |(∑ r, u r * cutoffGap T (j + r.val)) -
            ∑ r, v r * cutoffGap T (j + r.val)| := by
              simpa only [abs_one, one_mul] using OrdinateLagPhase.phase_norm_sub_le 1 _ _
      _ = |∑ r, (u r - v r) * cutoffGap T (j + r.val)| := by
            simp only [sub_mul, Finset.sum_sub_distrib]
      _ ≤ ∑ r, |(u r - v r) * cutoffGap T (j + r.val)| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := by simp only [abs_mul, abs_of_nonneg (cutoffGap_nonneg T _)]
  unfold gapBlockTransform
  rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (_root_.norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.range J, ∑ r, |u r - v r| * cutoffGap T (j + r.val) :=
      Finset.sum_le_sum fun j _ => hrow j
    _ = ∑ r, |u r - v r| * ∑ j ∈ Finset.range J, cutoffGap T (j + r.val) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ r, |u r - v r| * T := Finset.sum_le_sum fun r _ =>
      mul_le_mul_of_nonneg_left (shifted_gap_sum_le hT J r.val) (abs_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm

/-- Integer orders for a target vector in units of the mean zero spacing. -/
def roundedPrimeGapBlock (T : ℝ) (p : Nat.Primes) {d : ℕ} (ξ : Fin d → ℝ) : ℂ :=
  primeGapBlock T p (fun r => roundedOrder (Real.log (p : ℕ))
    ((Real.log T / (2 * Real.pi)) * ξ r))

/-- Uniform in the target frequencies, including frequencies depending on height. -/
theorem roundedPrimeGapBlock_error {T : ℝ} (hT : 0 ≤ T) (p : Nat.Primes)
    {d : ℕ} (ξ : Fin d → ℝ) :
    ‖roundedPrimeGapBlock T p ξ -
      gapBlockTransform T (fun r => (Real.log T / (2 * Real.pi)) * ξ r)‖ ≤
        ((d : ℝ) * (Real.log (p : ℕ) / 2)) * (T / (Ncount 0 T : ℝ)) := by
  have hp : 0 < Real.log (p : ℕ) := Real.log_pos (by exact_mod_cast p.property.one_lt)
  unfold roundedPrimeGapBlock
  rw [primeGapBlock_eq]
  apply (gapBlockTransform_lipschitz hT _ _).trans
  apply mul_le_mul_of_nonneg_right _ (div_nonneg hT (Nat.cast_nonneg _))
  calc
    _ ≤ ∑ _r : Fin d, Real.log (p : ℕ) / 2 :=
      Finset.sum_le_sum fun r _ => roundedOrder_error hp _
    _ = _ := by simp

/-- For any specified complex limit, moving powers of one fixed prime give
the same limit test as the physical joint gap transform. -/
theorem tendsto_roundedPrimeGapBlock_iff (p : Nat.Primes) {d : ℕ}
    (ξ : ℝ → Fin d → ℝ) (z : ℂ) :
    Tendsto (fun T => roundedPrimeGapBlock T p (ξ T)) atTop (𝓝 z) ↔
      Tendsto (fun T => gapBlockTransform T
        (fun r => (Real.log T / (2 * Real.pi)) * ξ T r)) atTop (𝓝 z) := by
  have hd : Tendsto (fun T => roundedPrimeGapBlock T p (ξ T) -
      gapBlockTransform T (fun r => (Real.log T / (2 * Real.pi)) * ξ T r))
      atTop (𝓝 0) := by
    have hz := tendsto_height_div_zero_count.const_mul ((d : ℝ) * (Real.log (p : ℕ) / 2))
    simp only [mul_zero] at hz
    apply squeeze_zero_norm' _ hz
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact roundedPrimeGapBlock_error hT p _
  constructor
  · intro h
    simpa only [sub_sub_cancel, sub_zero] using h.sub hd
  · intro h
    simpa only [sub_add_cancel, zero_add] using hd.add h

end RiemannResearch.Analysis.ActualInfinitePrimeTorus
