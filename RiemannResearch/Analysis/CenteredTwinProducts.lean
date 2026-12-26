import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace RiemannResearch.Analysis.CenteredTwinProducts

theorem polarization_and_centers {ι : Type*} (I : Finset ι) (w r s c d : ι → ℝ) :
    (∑ i ∈ I, w i * (r i * s i)) =
      (∑ i ∈ I, w i * (((r i - c i) + (s i - d i)) ^ 2 -
        ((r i - c i) - (s i - d i)) ^ 2)) / 4 +
      (∑ i ∈ I, w i * (d i * r i)) + (∑ i ∈ I, w i * (c i * s i)) -
      ∑ i ∈ I, w i * (c i * d i) := by
  calc
    _ = ∑ i ∈ I, (w i * (((r i - c i) + (s i - d i)) ^ 2 -
        ((r i - c i) - (s i - d i)) ^ 2) / 4 +
        w i * (d i * r i) + w i * (c i * s i) - w i * (c i * d i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]

theorem centered_product_error (a b r s c d B e : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hc : |c| ≤ B) (hd : |d| ≤ B)
    (hr : |r - a| ≤ e) (hs : |s - b| ≤ e) :
    |(r - c) * (s - d) - (a - c) * (b - d)| ≤ 2 * e * (1 + B) + e ^ 2 := by
  have hA : |a - c| ≤ 1 + B := by
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by
      rw [abs_of_nonneg ha, abs_neg]
      exact add_le_add ha1 hc)
  have hB : |b - d| ≤ 1 + B := by
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by
      rw [abs_of_nonneg hb, abs_neg]
      exact add_le_add hb1 hd)
  have he : 0 ≤ e := (abs_nonneg _).trans hr
  have hB0 : 0 ≤ 1 + B := (abs_nonneg _).trans hB
  calc
    _ = |(r - a) * (b - d) + ((a - c) * (s - b) + (r - a) * (s - b))| := by
      congr 1
      ring
    _ ≤ |(r - a) * (b - d)| + (|(a - c) * (s - b)| + |(r - a) * (s - b)|) :=
      (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ ≤ e * (1 + B) + ((1 + B) * e + e * e) := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul hr hB (abs_nonneg _) he)
        (add_le_add (mul_le_mul hA hs (abs_nonneg _) hB0)
          (mul_le_mul hr hs (abs_nonneg _) he))
    _ = _ := by ring

/-- info: 'RiemannResearch.Analysis.CenteredTwinProducts.polarization_and_centers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms polarization_and_centers

/-- info: 'RiemannResearch.Analysis.CenteredTwinProducts.centered_product_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms centered_product_error

end RiemannResearch.Analysis.CenteredTwinProducts
