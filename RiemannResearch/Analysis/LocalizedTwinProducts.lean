import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace RiemannResearch.Analysis.LocalizedTwinProducts

theorem product_reading_error (a b r s e : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hr : |r - a| ≤ e) (hs : |s - b| ≤ e) :
    |r * s - a * b| ≤ 2 * e + e ^ 2 := by
  have he : 0 ≤ e := (abs_nonneg _).trans hr
  rw [show r * s - a * b =
    (r - a) * b + a * (s - b) + (r - a) * (s - b) by ring]
  calc
    _ ≤ |(r - a) * b + a * (s - b)| + |(r - a) * (s - b)| := abs_add_le _ _
    _ ≤ (|(r - a) * b| + |a * (s - b)|) + |(r - a) * (s - b)| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ e * 1 + 1 * e + e * e := by
      simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      exact add_le_add
        (add_le_add (mul_le_mul hr hb1 hb he)
          (mul_le_mul ha1 hs (abs_nonneg _) zero_le_one))
        (mul_le_mul hr hs (abs_nonneg _) he)
    _ = _ := by ring

theorem weighted_product_reading_error {ι : Type*}
    (I : Finset ι) (a b r s w : ι → ℝ) (M e : ℝ)
    (ha : ∀ i ∈ I, 0 ≤ a i) (ha1 : ∀ i ∈ I, a i ≤ 1)
    (hb : ∀ i ∈ I, 0 ≤ b i) (hb1 : ∀ i ∈ I, b i ≤ 1)
    (hr : ∀ i ∈ I, |r i - a i| ≤ e) (hs : ∀ i ∈ I, |s i - b i| ≤ e)
    (hw : ∀ i ∈ I, |w i| ≤ M) :
    |(∑ i ∈ I, w i * (r i * s i)) - ∑ i ∈ I, w i * (a i * b i)| ≤
      (I.card : ℝ) * (M * (2 * e + e ^ 2)) := by
  have hp : ∀ i ∈ I, |w i * (r i * s i - a i * b i)| ≤ M * (2 * e + e ^ 2) := by
    intro i hi
    rw [abs_mul]
    exact mul_le_mul (hw i hi)
      (product_reading_error _ _ _ _ _ (ha i hi) (ha1 i hi) (hb i hi) (hb1 i hi)
        (hr i hi) (hs i hi))
      (abs_nonneg _) ((abs_nonneg _).trans (hw i hi))
  rw [← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  calc
    _ ≤ ∑ i ∈ I, |w i * (r i * s i - a i * b i)| := by
      simpa only [Real.norm_eq_abs] using
        (norm_sum_le I (fun i => w i * (r i * s i - a i * b i)))
    _ ≤ ∑ _i ∈ I, M * (2 * e + e ^ 2) := Finset.sum_le_sum hp
    _ = _ := by simp [nsmul_eq_mul]

/--
info: 'RiemannResearch.Analysis.LocalizedTwinProducts.weighted_product_reading_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weighted_product_reading_error

end RiemannResearch.Analysis.LocalizedTwinProducts
