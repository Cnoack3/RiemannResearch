import RiemannResearch.Analysis.FMZPrimeQuantitativeEndpoint
import RiemannResearch.Analysis.FourierBoxTranslation
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A translated Fourier block controls the critical lattice tail

Average a nonnegative row over small lattice shifts, then use the inverse
Sobolev weight outside the inner cube. The shifts can lie in a single
coordinate or in the whole lattice.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.FMZQuantitativeEndpoint
open RiemannResearch.Fourier FMZCriticalSobolev

/-- The tail strictly beyond twice the shift radius is bounded by one
uniform translated block estimate. The coefficient of the tail is the
actual number of shifts. -/
theorem finite_lattice_block_tail {d h : ℕ} (hh : 1 ≤ h) (C : Finset (Mode d))
    (hC : ∀ j ∈ C, ‖j‖ ≤ (h : ℝ)) (f : Mode d → ℝ) (hf : ∀ k, 0 ≤ f k)
    {B : ℝ} (hblock : ∀ q, ∑ j ∈ C, f (q + j) ≤ B)
    (s : Finset (Mode d)) (hs : ∀ k ∈ s, 2 * (h : ℝ) < ‖k‖) :
    (C.card : ℝ) * (∑ k ∈ s, f k / weight k) ≤
      (2 : ℝ) ^ (d + 2) * (B * (2 * 5 ^ d / (h : ℝ) ^ 2)) := by
  classical
  let S := (s.product C).image (fun x => x.1 - x.2)
  let K := (2 : ℝ) ^ (d + 2)
  have hK : 0 ≤ K := by positivity
  have hB : 0 ≤ B := (Finset.sum_nonneg (fun j _ => hf (0 + j))).trans (hblock 0)
  have memS {k j : Mode d} (hk : k ∈ s) (hj : j ∈ C) : k - j ∈ S :=
    Finset.mem_image.mpr ⟨(k, j), Finset.mem_product.mpr ⟨hk, hj⟩, rfl⟩
  have hi := inverse_weight_sum_le hh S (by
    intro q hq
    obtain ⟨⟨k, j⟩, hkj, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hk, hj⟩ := Finset.mem_product.mp hkj
    have hn : ‖k‖ ≤ ‖k - j‖ + ‖j‖ := by
      simpa only [sub_add_cancel] using norm_add_le (k - j) j
    change (h : ℝ) < ‖k - j‖
    linarith [hs k hk, hC j hj])
  have hsum (j : Mode d) (hj : j ∈ C) :
      (∑ k ∈ s, f k / weight k) ≤ K * ∑ q ∈ S, f (q + j) / weight q := by
    calc
      _ ≤ ∑ k ∈ s, K * (f ((k - j) + j) / weight (k - j)) := by
        apply Finset.sum_le_sum
        intro k hk
        have hw : weight (k - j) ≤ K * weight k := by
          change (1 + ‖k - j‖) ^ (d + 2) ≤ (2 : ℝ) ^ (d + 2) * (1 + ‖k‖) ^ (d + 2)
          rw [← mul_pow]
          apply pow_le_pow_left₀ (by positivity)
          linarith [norm_sub_le k j, hC j hj, hs k hk, Nat.cast_nonneg (α := ℝ) h]
        rw [sub_add_cancel, ← mul_div_assoc, div_le_div_iff₀ (weight_pos _) (weight_pos _)]
        nlinarith only [mul_le_mul_of_nonneg_left hw (hf k)]
      _ = K * ∑ k ∈ s, f ((k - j) + j) / weight (k - j) := (Finset.mul_sum ..).symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hK
        simpa only [sub_eq_add_neg] using sum_add_le_of_mapsTo s S
          (fun q => f (q + j) / weight q) (fun q => div_nonneg (hf _) (weight_pos _).le)
          (-j) (fun k hk => by simpa only [sub_eq_add_neg] using memS hk hj)
  calc
    _ = ∑ _j ∈ C, ∑ k ∈ s, f k / weight k := by simp
    _ ≤ ∑ j ∈ C, K * ∑ q ∈ S, f (q + j) / weight q := Finset.sum_le_sum hsum
    _ = K * ∑ q ∈ S, (∑ j ∈ C, f (q + j)) / weight q := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [Finset.sum_div]
    _ ≤ K * (B * ∑ q ∈ S, (weight q)⁻¹) := by
      apply mul_le_mul_of_nonneg_left _ hK
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro q hq
      simpa only [div_eq_mul_inv] using
        div_le_div_of_nonneg_right (hblock q) (weight_pos q).le
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hB) hK

end RiemannResearch.Analysis.FMZQuantitativeEndpoint
