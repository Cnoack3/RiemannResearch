/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

/-!
# The log-gcd main term for a finite real twist

Bettin--Chandee--Radziwill, Theorem 1, https://arxiv.org/abs/1411.7764,
and Pascadi, Corollary 1.3, https://arxiv.org/abs/2611.34917, use the same
log-gcd main term for an unshifted twisted zeta second moment. This file
gives its log-lcm identity and the two-scale estimates used to bound it.
The harmonic expansions, coefficient energies and twisted moment estimate
are separate analytic inputs.
-/
noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.InghamInverse

/-- The exact arithmetic logarithm in the published main term. Use
`x = t / (2 * pi)`. All diagonal and off-diagonal signs are preserved. -/
theorem log_gcd_main_weight {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {x : ℝ} (hx : 0 < x) :
    Real.log (x * (m.gcd n : ℝ) ^ 2 / ((m : ℝ) * n)) =
      Real.log x + Real.log (m : ℝ) + Real.log (n : ℝ) - 2 * Real.log (m.lcm n : ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hg0 : 0 < m.gcd n := Nat.gcd_pos_of_pos_left _ hm
  have hl0 : 0 < m.lcm n := Nat.lcm_pos hm hn
  have hg : (0 : ℝ) < m.gcd n := by exact_mod_cast hg0
  have hl : (0 : ℝ) < m.lcm n := by exact_mod_cast hl0
  have hprod : (m.gcd n : ℝ) * (m.lcm n : ℝ) = (m : ℝ) * (n : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm m n
  have he := congrArg Real.log hprod
  rw [Real.log_mul hg.ne' hl.ne', Real.log_mul hm'.ne' hn'.ne'] at he
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul hx.ne' (by positivity), Real.log_pow, Real.log_mul hm'.ne' hn'.ne']
  push_cast
  linarith

/-- The harmonic expansion at Y=S^5 and S^6 isolates the positive gcd
form. H5 and H6 are the actual harmonic coefficient energies. The two
analytic truncation remainders retain their respective signs. -/
theorem extract_gcd_at_two_scales {L gamma G K H5 H6 r5 r6 C E : ℝ}
    (hL : 1 ≤ L) (hgamma : gamma ∈ Set.Icc (0 : ℝ) 1) (hG : 0 ≤ G)
    (h5 : H5 ∈ Set.Icc (0 : ℝ) C) (h6 : H6 ∈ Set.Icc (0 : ℝ) C)
    (he5 : |r5| ≤ E) (he6 : |r6| ≤ E)
    (h5eq : H5 = (5 * L + gamma) * G - K + r5)
    (h6eq : H6 = (6 * L + gamma) * G - K + r6) :
    L * G ≤ C + 2 * E ∧ |K| ≤ 6 * (C + 2 * E) + C + E := by
  obtain ⟨he5lo, he5hi⟩ := abs_le.mp he5
  obtain ⟨he6lo, he6hi⟩ := abs_le.mp he6
  have hA : L * G ≤ C + 2 * E := by nlinarith only [h6.2, h5.1, h5eq, h6eq, he5hi, he6lo]
  have hg : gamma * G ≤ L * G := mul_le_mul_of_nonneg_right (hgamma.2.trans hL) hG
  have hLG : 0 ≤ L * G := mul_nonneg (by linarith) hG
  have hgg : 0 ≤ gamma * G := mul_nonneg hgamma.1 hG
  constructor
  · exact hA
  · apply abs_le.mpr
    constructor <;> nlinarith only [h5eq, h5.1, h5.2, he5lo, he5hi, hA, hg, hLG, hgg]

/-- Positivity of the gcd form bounds both log-derivative cross terms
with the same constant as the two diagonal budgets. -/
theorem scaled_gcd_cross {L G D B z : ℝ}
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hg : L * G ≤ B) (hd : L * D ≤ B) (hz : z ^ 2 ≤ G * D) :
    |L * z| ≤ B := by
  have hs : (L * z) ^ 2 ≤ B ^ 2 := by
    calc
      _ = L ^ 2 * z ^ 2 := by ring
      _ ≤ L ^ 2 * (G * D) := mul_le_mul_of_nonneg_left hz (sq_nonneg L)
      _ = (L * G) * (L * D) := by ring
      _ ≤ B * B := mul_le_mul hg hd (mul_nonneg hL hD) hB
      _ = _ := by ring
  exact (sq_le_sq₀ (abs_nonneg _) hB).mp (by simpa only [sq_abs] using hs)

/-- The signed main-term density on t comparable to S. Here V includes
log(t / (2 * pi)) + 2 * EulerGamma, K is the log-lcm form, and z is the real
gcd cross form of b'=(log n / log S)b with b. -/
theorem log_gcd_main_density_bound {L V G D B J K z M : ℝ}
    (hL : 1 ≤ L) (hG : 0 ≤ G) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (hv : |V| ≤ L + M)
    (hg : L * G ≤ B) (hd : L * D ≤ B)
    (hz : z ^ 2 ≤ G * D) (hk : |K| ≤ J) :
    |V * G + 2 * L * z - 2 * K| ≤ (1 + M) * B + 2 * B + 2 * J := by
  have hc := scaled_gcd_cross (show 0 ≤ L by linarith) hD hB hg hd hz
  have hg' : G ≤ B := (by nlinarith only [mul_le_mul_of_nonneg_right hL hG, hg])
  have hv' : |V * G| ≤ (1 + M) * B := by
    rw [abs_mul, abs_of_nonneg hG]
    calc
      _ ≤ (L + M) * G := mul_le_mul_of_nonneg_right hv hG
      _ = L * G + M * G := by ring
      _ ≤ B + M * B := add_le_add hg (mul_le_mul_of_nonneg_left hg' hM)
      _ = _ := by ring
  have hneg := (abs_le.mp hv').1
  have hpos := (abs_le.mp hv').2
  obtain ⟨hc1, hc2⟩ := abs_le.mp hc
  obtain ⟨hk1, hk2⟩ := abs_le.mp hk
  exact abs_le.mpr ⟨by linarith only [hneg, hc1, hk2], by linarith only [hpos, hc2, hk1]⟩


/-- In the real coefficient case the two cross sums are equal. This
identity expands the actual finite published main term, including the
diagonal, and leaves the entire signed log-lcm sum intact. -/
theorem finite_log_gcd_main_expansion (s : Finset ℕ) (b : ℕ → ℝ)
    (hs : ∀ n ∈ s, 0 < n) {x : ℝ} (hx : 0 < x) (gamma : ℝ) :
    let g := fun m n : ℕ => b m * b n / (m.lcm n : ℝ)
    (∑ m ∈ s, ∑ n ∈ s, g m n *
      (Real.log (x * (m.gcd n : ℝ) ^ 2 / ((m : ℝ) * n)) + 2 * gamma)) =
      (Real.log x + 2 * gamma) * (∑ m ∈ s, ∑ n ∈ s, g m n) +
      2 * (∑ m ∈ s, ∑ n ∈ s, g m n * Real.log (m : ℝ)) -
      2 * (∑ m ∈ s, ∑ n ∈ s, g m n * Real.log (m.lcm n : ℝ)) := by
  let g := fun m n : ℕ => b m * b n / (m.lcm n : ℝ)
  change (∑ m ∈ s, ∑ n ∈ s, g m n *
    (Real.log (x * (m.gcd n : ℝ) ^ 2 / ((m : ℝ) * n)) + 2 * gamma)) = _
  have hsym (m n : ℕ) : g m n = g n m := by simp [g, Nat.lcm_comm m n, mul_comm]
  have hcross : (∑ m ∈ s, ∑ n ∈ s, g m n * Real.log (n : ℝ)) =
      ∑ m ∈ s, ∑ n ∈ s, g m n * Real.log (m : ℝ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun m hm => Finset.sum_congr rfl (fun n hn =>
      congrArg (fun r => r * Real.log (m : ℝ)) (hsym n m)))
  have hsum : (∑ m ∈ s, ∑ n ∈ s, g m n *
      (Real.log (x * (m.gcd n : ℝ) ^ 2 / ((m : ℝ) * n)) + 2 * gamma)) =
      ∑ m ∈ s, ∑ n ∈ s, ((Real.log x + 2 * gamma) * g m n +
        g m n * Real.log (m : ℝ) + g m n * Real.log (n : ℝ) -
        2 * (g m n * Real.log (m.lcm n : ℝ))) := by
    apply Finset.sum_congr rfl
    intro m hm
    apply Finset.sum_congr rfl
    intro n hn
    rw [log_gcd_main_weight (hs m hm) (hs n hn) hx]
    ring
  rw [hsum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hcross]
  dsimp [g]
  ring

end RiemannResearch.Analysis.InghamInverse
