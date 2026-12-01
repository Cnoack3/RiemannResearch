/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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

/-- The equal-label mask sums the complete quadratic form on each fiber. -/
theorem maskedPairSum_same_label {ι κ : Type*} [DecidableEq κ] (s : Finset ι)
    (label : ι → κ) (e : ι → ι → ℝ) :
    maskedPairSum s (fun i j => decide (label i = label j)) e =
      ∑ k ∈ s.image label, ∑ i ∈ s.filter (fun i => label i = k),
        ∑ j ∈ s.filter (fun j => label j = k), e i j := by
  classical
  let row (i : ι) := ∑ j ∈ s.filter (fun j => label j = label i), e i j
  calc
    _ = ∑ i ∈ s, row i := by simp [maskedPairSum, row, Finset.sum_filter, eq_comm]
    _ = ∑ k ∈ s.image label, ∑ i ∈ s.filter (fun i => label i = k), row i :=
      (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem label hi) row).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i hi
      simp only [row, (Finset.mem_filter.mp hi).2]

/-- If every restricted quadratic form lies between zero and a per-index
budget, the signed sum between distinct packets has that same budget.
The number of labels is unrestricted. -/
theorem abs_cross_packet_sum_le_of_subset_budget {ι κ : Type*} [DecidableEq κ]
    (s : Finset ι) (label : ι → κ) (e : ι → ι → ℝ) (c : ℝ)
    (h : ∀ b ⊆ s, 0 ≤ (∑ i ∈ b, ∑ j ∈ b, e i j) ∧
      (∑ i ∈ b, ∑ j ∈ b, e i j) ≤ c * b.card) :
    |maskedPairSum s (fun i j => !(decide (label i = label j))) e| ≤ c * s.card := by
  classical
  let fiber (k : κ) := s.filter (fun i => label i = k)
  let E (b : Finset ι) := ∑ i ∈ b, ∑ j ∈ b, e i j
  have hsplit := pair_sum_eq_mask_add_complement s (fun i j => decide (label i = label j)) e
  rw [maskedPairSum_same_label] at hsplit
  have hfull := h s (fun _ hi => hi)
  change 0 ≤ E s ∧ E s ≤ c * s.card at hfull
  have hf (k : κ) := h (fiber k) (Finset.filter_subset _ _)
  have hn : 0 ≤ ∑ k ∈ s.image label, E (fiber k) := Finset.sum_nonneg (fun k _ => (hf k).1)
  have hcard : (∑ k ∈ s.image label, ((fiber k).card : ℝ)) = s.card := by
    simpa [fiber] using Finset.sum_fiberwise_of_maps_to
      (fun i hi => Finset.mem_image_of_mem label (s := s) hi) (fun _ => (1 : ℝ))
  have hu : (∑ k ∈ s.image label, E (fiber k)) ≤ c * s.card := by
    calc
      _ ≤ ∑ k ∈ s.image label, c * (fiber k).card := Finset.sum_le_sum (fun k _ => (hf k).2)
      _ = _ := by rw [← Finset.mul_sum, hcard]
  change E s = (∑ k ∈ s.image label, E (fiber k)) + _ at hsplit
  exact abs_le.mpr ⟨by linarith only [hsplit, hfull.1, hu], by linarith only [hsplit, hfull.2, hn]⟩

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

/-- Distinct logarithms of rational numbers with numerator times denominator at most H
are separated even when the two fractions have very different aspect ratios. -/
theorem log_fraction_product_separation {a b c d : ℕ} {H : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : (a : ℝ) * b ≤ H) (hcd : (c : ℝ) * d ≤ H) (hne : a * d ≠ c * b) :
    Real.log (1 + 1 / H) ≤ |Real.log ((a : ℝ) / b) - Real.log ((c : ℝ) / d)| := by
  have ordered {u v x y : ℕ} (hu : 0 < u) (hv : 0 < v) (hx : 0 < x) (hy : 0 < y)
      (huv : (u : ℝ) * v ≤ H) (hxy : (x : ℝ) * y ≤ H) (hlt : x * v < u * y) :
      Real.log (1 + 1 / H) ≤ Real.log ((u : ℝ) / v) - Real.log ((x : ℝ) / y) := by
    have U : (0 : ℝ) < u := by exact_mod_cast hu
    have V : (0 : ℝ) < v := by exact_mod_cast hv
    have X : (0 : ℝ) < x := by exact_mod_cast hx
    have Y : (0 : ℝ) < y := by exact_mod_cast hy
    have HH : 0 < H := (mul_pos U V).trans_le huv
    have hstep : (x : ℝ) * v + 1 ≤ (u : ℝ) * y := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hsq : ((x : ℝ) * v) * ((x : ℝ) * v) ≤ H * H := calc
      _ ≤ ((u : ℝ) * y) * ((x : ℝ) * v) :=
        mul_le_mul_of_nonneg_right (by linarith only [hstep]) (mul_pos X V).le
      _ = ((u : ℝ) * v) * ((x : ℝ) * y) := by ring
      _ ≤ H * H := mul_le_mul huv hxy (mul_pos X Y).le HH.le
    have hden : (x : ℝ) * v ≤ H := by
      by_contra! h
      exact (not_lt_of_ge hsq) (mul_lt_mul_of_pos_left h HH |>.trans
        (mul_lt_mul_of_pos_right h (mul_pos X V)))
    have hfrac : 1 + 1 / H ≤ ((u : ℝ) * y) / ((x : ℝ) * v) := by
      apply (le_div_iff₀ (mul_pos X V)).mpr
      rw [add_mul, one_mul, one_div, ← div_eq_inv_mul]
      linarith only [hstep, (div_le_one HH).mpr hden]
    have hlog := Real.log_le_log (show 0 < 1 + 1 / H by positivity) hfrac
    rw [Real.log_div (ne_of_gt (mul_pos U Y)) (ne_of_gt (mul_pos X V)),
      Real.log_mul U.ne' Y.ne', Real.log_mul X.ne' V.ne'] at hlog
    rw [Real.log_div U.ne' V.ne', Real.log_div X.ne' Y.ne']
    linarith only [hlog]
  rcases lt_or_gt_of_ne hne with h | h
  · have h₁ := ordered hc hd ha hb hcd hab h
    linarith only [h₁, neg_le_abs (Real.log ((a : ℝ) / b) - Real.log ((c : ℝ) / d))]
  · exact (ordered ha hb hc hd hab hcd h).trans (le_abs_self _)

/-- Group repeated frequencies before applying Cauchy–Schwarz. In the detector
application, each index is an ordered pair, its label is its reduced ratio, and
both factors can be replaced by their absolute values. -/
theorem grouped_frequency_sampling_sq_le {ι κ : Type*} [DecidableEq κ]
    (s : Finset ι) (label : ι → κ) (w : ι → ℝ) (F : κ → ℝ) :
    (∑ i ∈ s, w i * F (label i)) ^ 2 ≤
      (∑ k ∈ s.image label, (∑ i ∈ s.filter (fun i => label i = k), w i) ^ 2) *
      (∑ k ∈ s.image label, (F k) ^ 2) := by
  classical
  let A (k : κ) := ∑ i ∈ s.filter (fun i => label i = k), w i
  have hre : (∑ k ∈ s.image label, A k * F k) = ∑ i ∈ s, w i * F (label i) := by
    calc
      _ = ∑ k ∈ s.image label, ∑ i ∈ s.filter (fun i => label i = k), w i * F (label i) := by
        apply Finset.sum_congr rfl
        intro k hk
        dsimp only [A]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        rw [(Finset.mem_filter.mp hi).2]
      _ = _ := Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem label hi)
        (fun i => w i * F (label i))
  rw [← hre]
  exact Finset.sum_mul_sq_le_sq_mul_sq (s.image label) A F

end RiemannResearch.Analysis.MiddleInverse
