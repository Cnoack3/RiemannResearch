/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Complex.BigOperators
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Splitting a finite weighted second moment by pairs of coefficients

The motivating example is the middle inverse on [2S/3,3S], with weight
|ζM|² and one complex Dirichlet monomial per coefficient. A Boolean mask
can select both short additive shifts and short logarithmic frequencies.
The near-pair budget is explicit in the transfer, leaving a one-sided
signed estimate on its complement.
-/

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace RiemannResearch.Analysis.MiddleInverse

/-- The real part of the integrated product of one monomial and the conjugate
of the other, written in coordinates to retain its sign. -/
def pairEntry {ι : Type*} (w : ℝ → ℝ) (f : ι → ℝ → ℂ)
    (A B : ℝ) (i j : ι) : ℝ :=
  ∫ t in A..B, w t * ((f i t).re * (f j t).re + (f i t).im * (f j t).im)

/-- Expand the weighted square before choosing the pairs to keep. -/
theorem integral_square_eq_pair_sum {ι : Type*} (s : Finset ι)
    (w : ℝ → ℝ) (f : ι → ℝ → ℂ) (A B : ℝ)
    (hw : Continuous w) (hf : ∀ i, Continuous (f i)) :
    (∫ t in A..B, w t * ‖∑ i ∈ s, f i t‖ ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, pairEntry w f A B i j := by
  classical
  let e := fun i j t => w t * ((f i t).re * (f j t).re + (f i t).im * (f j t).im)
  have he (i j : ι) : Continuous (e i j) := by
    dsimp [e]
    fun_prop
  have hs (i : ι) : Continuous (fun t => ∑ j ∈ s, e i j t) := by
    fun_prop
  have point (t : ℝ) :
      w t * ‖∑ i ∈ s, f i t‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, e i j t := by
    simp only [e, Complex.sq_norm, Complex.normSq_apply, Complex.re_sum,
      Complex.im_sum, Finset.sum_mul, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  simp_rw [point]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hs i).continuousOn.intervalIntegrable)]
  apply Finset.sum_congr rfl
  intro i hi
  exact intervalIntegral.integral_finsetSum (fun j _ => (he i j).continuousOn.intervalIntegrable)

/-- The signed sum on an arbitrary selected family of pairs. -/
def maskedPairSum {ι : Type*} (s : Finset ι) (keep : ι → ι → Bool)
    (e : ι → ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, if keep i j then e i j else 0

theorem pair_sum_eq_mask_add_complement {ι : Type*} (s : Finset ι)
    (near : ι → ι → Bool) (e : ι → ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, e i j) =
      maskedPairSum s near e + maskedPairSum s (fun i j => !(near i j)) e := by
  simp only [maskedPairSum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have split (b : Bool) (v : ℝ) : v = (if b then v else 0) + (if !b then v else 0) := by
    cases b <;> simp
  exact split (near i j) (e i j)

theorem abs_maskedPairSum_le {ι : Type*} (s : Finset ι)
    (near : ι → ι → Bool) (e : ι → ι → ℝ) :
    |maskedPairSum s near e| ≤ maskedPairSum s near (fun i j => |e i j|) := by
  apply abs_le.mpr
  constructor
  · simp only [maskedPairSum, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    cases h : near i j <;> simp [h, neg_abs_le]
  · apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    cases h : near i j <;> simp [h, le_abs_self]

/-- A linear absolute budget on the selected pairs allows a one-sided estimate
on the remaining signed pairs, with the same order on the actual interval. -/
theorem middle_second_iff_remote_upper {ι : Type*}
    (s : ℝ → Finset ι) (near : ℝ → ι → ι → Bool)
    (w : ℝ → ℝ → ℝ) (f : ℝ → ι → ℝ → ℂ)
    (hw : ∀ S, Continuous (w S)) (hf : ∀ S i, Continuous (f S i))
    {C S₀ : ℝ}
    (hbudget : ∀ S ≥ S₀, maskedPairSum (s S) (near S) (fun i j =>
      |pairEntry (w S) (f S) (2 * S / 3) (3 * S) i j|) ≤ C * S) :
    (∃ K : ℝ, ∀ S ≥ S₀, (∫ t in 2 * S / 3..3 * S,
      w S t * ‖∑ i ∈ s S, f S i t‖ ^ 2) ≤ K * S) ↔
    (∃ K : ℝ, ∀ S ≥ S₀, maskedPairSum (s S) (fun i j => !(near S i j))
      (pairEntry (w S) (f S) (2 * S / 3) (3 * S)) ≤ K * S) := by
  let e := fun S => pairEntry (w S) (f S) (2 * S / 3) (3 * S)
  have hsplit (S : ℝ) :
      (∫ t in 2 * S / 3..3 * S, w S t * ‖∑ i ∈ s S, f S i t‖ ^ 2) =
      maskedPairSum (s S) (near S) (e S) +
        maskedPairSum (s S) (fun i j => !(near S i j)) (e S) :=
    (integral_square_eq_pair_sum (s S) (w S) (f S) _ _ (hw S) (hf S)).trans
      (pair_sum_eq_mask_add_complement (s S) (near S) (e S))
  have habs (S : ℝ) (hS : S₀ ≤ S) : |maskedPairSum (s S) (near S) (e S)| ≤ C * S :=
    (abs_maskedPairSum_le (s S) (near S) (e S)).trans (hbudget S hS)
  constructor
  · rintro ⟨K, hk⟩
    refine ⟨K + C, ?_⟩
    intro S hS
    have h := hk S hS
    rw [hsplit S] at h
    change maskedPairSum (s S) (fun i j => !(near S i j)) (e S) ≤ (K + C) * S
    linarith only [h, (abs_le.mp (habs S hS)).1]
  · rintro ⟨K, hk⟩
    refine ⟨K + C, ?_⟩
    intro S hS
    rw [hsplit S]
    have h : maskedPairSum (s S) (fun i j => !(near S i j)) (e S) ≤ K * S := hk S hS
    linarith only [h, (abs_le.mp (habs S hS)).2]

end RiemannResearch.Analysis.MiddleInverse
