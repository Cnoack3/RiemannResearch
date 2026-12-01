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

/-- The total absolute contribution of a packet mask is at most its maximum
row/column degree times the sum of packet energies. Frequencies and packet
locations are unrestricted. -/
theorem masked_pair_abs_sum_le_degree {ι : Type*} (s : Finset ι) (keep : ι → ι → Bool)
    (w : ℝ → ℝ) (f : ι → ℝ → ℂ) {A B : ℝ} (hAB : A ≤ B)
    (hw : Continuous w) (hn : ∀ t ∈ Icc A B, 0 ≤ w t) (hf : ∀ i, Continuous (f i))
    (degree : ℕ) (hrow : ∀ i ∈ s, (s.filter (fun j => keep i j)).card ≤ degree)
    (hcol : ∀ j ∈ s, (s.filter (fun i => keep i j)).card ≤ degree) :
    maskedPairSum s keep (fun i j => |pairEntry w f A B i j|) ≤
      degree * ∑ i ∈ s, pairEntry w f A B i i := by
  classical
  let e (i j : ι) (t : ℝ) :=
    w t * ((f i t).re * (f j t).re + (f i t).im * (f j t).im)
  let E (i : ι) := pairEntry w f A B i i
  have hc (i j : ι) : Continuous (e i j) := by dsimp [e]; fun_prop
  have hE (i : ι) : 0 ≤ E i := by
    apply intervalIntegral.integral_nonneg hAB
    intro t ht
    exact mul_nonneg (hn t ht) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  have hpair (i j : ι) : 2 * |pairEntry w f A B i j| ≤ E i + E j := by
    have hsign (σ : ℝ) (hσ : σ ^ 2 = 1) :
        (2 * σ) * pairEntry w f A B i j ≤ E i + E j := by
      change (2 * σ) * (∫ t in A..B, e i j t) ≤
        (∫ t in A..B, e i i t) + (∫ t in A..B, e j j t)
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
        (hc i i).continuousOn.intervalIntegrable (hc j j).continuousOn.intervalIntegrable]
      apply intervalIntegral.integral_mono_on hAB
        (continuous_const.mul (hc i j)).continuousOn.intervalIntegrable
        ((hc i i).add (hc j j)).continuousOn.intervalIntegrable
      intro t ht
      change (2 * σ) * e i j t ≤ e i i t + e j j t
      dsimp only [e]
      rw [mul_left_comm (2 * σ), ← mul_add]
      apply mul_le_mul_of_nonneg_left _ (hn t ht)
      have hsq (x y : ℝ) : 2 * σ * (x * y) ≤ x * x + y * y := by
        have h := sq_nonneg (x - σ * y)
        rw [sub_sq, mul_pow, hσ, one_mul] at h
        nlinarith only [h]
      linarith only [hsq (f i t).re (f j t).re, hsq (f i t).im (f j t).im,
        mul_add (2 * σ) ((f i t).re * (f j t).re) ((f i t).im * (f j t).im)]
    rcases le_total 0 (pairEntry w f A B i j) with hp | hp
    · rw [abs_of_nonneg hp]
      simpa using hsign 1 (by norm_num)
    · rw [abs_of_nonpos hp]
      have h := hsign (-1) (by norm_num)
      linarith
  have rowBound (mask : ι → ι → Bool)
      (hm : ∀ i ∈ s, (s.filter (fun j => mask i j)).card ≤ degree) :
      (∑ i ∈ s, ∑ j ∈ s, if mask i j then E i else 0) ≤
        (degree : ℝ) * ∑ i ∈ s, E i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [← Finset.sum_filter]
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      mul_le_mul_of_nonneg_right (show ((s.filter (fun j => mask i j)).card : ℝ) ≤ degree by
        exact_mod_cast hm i hi) (hE i)
  have colBound : (∑ i ∈ s, ∑ j ∈ s, if keep i j then E j else 0) ≤
      (degree : ℝ) * ∑ j ∈ s, E j := by
    rw [Finset.sum_comm]
    exact rowBound (fun j i => keep i j) hcol
  have htotal : 2 * maskedPairSum s keep (fun i j => |pairEntry w f A B i j|) ≤
      (∑ i ∈ s, ∑ j ∈ s, if keep i j then E i else 0) +
      ∑ i ∈ s, ∑ j ∈ s, if keep i j then E j else 0 := by
    simp only [maskedPairSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    cases h : keep i j <;> simp [h, hpair i j]
  change _ ≤ (degree : ℝ) * ∑ i ∈ s, E i
  linarith only [htotal, rowBound keep hrow, colBound]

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
