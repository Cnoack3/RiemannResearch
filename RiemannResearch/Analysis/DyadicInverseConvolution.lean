/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Divisor-weighted energy of the square of a finite Dirichlet polynomial

The divisor-fiber bound is used for the truncated inverse in the dyadic
Ingham detector. It keeps the inverse coefficients arbitrary.
-/
noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.InghamInverse

theorem divisor_count_submultiplicative {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (m * n).divisors.card ≤ m.divisors.card * n.divisors.card := by
  let f : ℕ × ℕ → ℕ := fun p => p.1 * p.2
  have hsub : (m * n).divisors ⊆ (m.divisors ×ˢ n.divisors).image f := by
    intro k hk
    obtain ⟨a, b, ha, hb, hab⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hk).1
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨ha, hm⟩, Nat.mem_divisors.mpr ⟨hb, hn⟩⟩, hab.symm⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- The square of a finite inverse has unweighted coefficient energy
bounded by the square of the divisor-weighted energy of the inverse. -/
theorem inverse_convolution_energy (s : Finset ℕ) (hpos : ∀ n ∈ s, n ≠ 0) (q : ℕ → ℂ) :
    let ps := s ×ˢ s
    let f : ℕ × ℕ → ℕ := fun p => p.1 * p.2
    (∑ k ∈ ps.image f,
      ‖∑ p ∈ ps.filter (fun p => f p = k), q p.1 * q p.2‖ ^ 2) ≤
      (∑ n ∈ s, (n.divisors.card : ℝ) * ‖q n‖ ^ 2) ^ 2 := by
  classical
  dsimp only
  let ps := s ×ˢ s
  let f : ℕ × ℕ → ℕ := fun p => p.1 * p.2
  let d (n : ℕ) : ℝ := n.divisors.card
  let F (k : ℕ) := ps.filter (fun p => f p = k)
  let D (p : ℕ × ℕ) : ℝ := d p.1 * ‖q p.1‖ ^ 2 * (d p.2 * ‖q p.2‖ ^ 2)
  have hrow (k : ℕ) (_hk : k ∈ ps.image f) :
      ‖∑ p ∈ F k, q p.1 * q p.2‖ ^ 2 ≤ ∑ p ∈ F k, D p := by
    have hc (p : ℕ × ℕ) (hp : p ∈ F k) : ((F k).card : ℝ) ≤ d p.1 * d p.2 := by
      obtain ⟨hp',hp''⟩ := Finset.mem_filter.mp hp
      obtain ⟨hm, hn⟩ := Finset.mem_product.mp hp'
      have hk0 : k ≠ 0 := by rw [← hp'']; exact Nat.mul_ne_zero (hpos _ hm) (hpos _ hn)
      have he : F k ⊆ k.divisorsAntidiagonal := fun x hx =>
        Nat.mem_divisorsAntidiagonal.mpr ⟨(Finset.mem_filter.mp hx).2, hk0⟩
      have hcard : k.divisorsAntidiagonal.card = k.divisors.card := by
        rw [← Nat.map_div_right_divisors]; simp
      have hh := (Finset.card_le_card he).trans (le_of_eq hcard)
      have hediv : k.divisors.card ≤ p.1.divisors.card * p.2.divisors.card := by
        rw [← hp'']
        exact divisor_count_submultiplicative (hpos _ hm) (hpos _ hn)
      dsimp [d]
      exact_mod_cast hh.trans hediv
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (F k) (fun _ => (1 : ℝ))
      (fun p => ‖q p.1 * q p.2‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    calc
      _ ≤ (∑ p ∈ F k, ‖q p.1 * q p.2‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ ((F k).card : ℝ) * ∑ p ∈ F k, ‖q p.1 * q p.2‖ ^ 2 := hcs
      _ = ∑ p ∈ F k, ((F k).card : ℝ) * ‖q p.1 * q p.2‖ ^ 2 := Finset.mul_sum _ _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro p hp
        have hw := mul_le_mul_of_nonneg_right (hc p hp) (sq_nonneg ‖q p.1 * q p.2‖)
        simpa only [D, norm_mul, mul_pow, mul_assoc, mul_left_comm, mul_comm] using hw
  change (∑ k ∈ ps.image f, ‖∑ p ∈ F k, q p.1 * q p.2‖ ^ 2) ≤ _
  calc
    _ ≤ ∑ k ∈ ps.image f, ∑ p ∈ F k, D p := Finset.sum_le_sum hrow
    _ = ∑ p ∈ ps, D p := Finset.sum_fiberwise_of_maps_to
      (fun p hp => Finset.mem_image_of_mem f hp) D
    _ = _ := by
      simp [ps, D, d, Finset.sum_product, Finset.sum_mul, Finset.mul_sum, pow_two,
        mul_assoc, mul_left_comm, mul_comm]

end RiemannResearch.Analysis.InghamInverse
