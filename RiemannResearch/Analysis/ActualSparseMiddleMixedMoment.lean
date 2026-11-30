/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SparseMiddleDivisorEnergy
import RiemannResearch.Analysis.DyadicInversePointwise

/-!
# Sparse middle blocks of the actual tapered Dirichlet inverse
-/

noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace RiemannResearch.Analysis.InghamInverse
open DirichletMeanSquare

/-- A power saving for any S^κ selected middle coefficients with κ<0.4982 of the actual
short tapered detector inverse, for each fixed positive taper plateau exponent. -/
theorem actual_tapered_sparse_middle_second {plateauExponent κ : ℝ} (hPlateau : 0 < plateauExponent) (hκ : κ < 4982 / 10000) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : ℝ) (D : ℕ) (w : ℕ → ℂ)
      (hD : 1 ≤ D) (hw1 : w 1 = 1) (P : Finset ℕ),
      1 ≤ S → (D : ℝ) ≤ S ^ (1 / 1000 : ℝ) →
      ⌊S ^ plateauExponent⌋₊ ≤ D → (∀ n ≤ ⌊S ^ plateauExponent⌋₊, w n = 1) → (∀ n, ‖w n‖ ≤ 1) →
      (∀ n ∈ P, ⌊S ^ (53 / 100 : ℝ)⌋₊ < n ∧ (n : ℝ) ≤ S) →
      (P.card : ℝ) ≤ S ^ κ →
      let m := taperedMobiusMollifier D w
      let q := detectorInverse m (taperedMobiusMollifier_one hD hw1)
      (∫ t in 2 * S / 3..3 * S, ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * t) *
        tailPartial m (1 / 2) 0 D t * selectedCriticalPolynomial P q t‖ ^ 2) ≤
        K * S ^ (9994 / 10000 : ℝ) := by
  let δ : ℝ := (4982 / 10000 - κ) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨Cq, hCq, hq⟩ := tapered_detector_inverse_subpower_of_pos plateauExponent δ hPlateau hδ
  obtain ⟨Cd, hCd, hd⟩ := divisor_count_subpower (2 * δ) (by positivity)
  obtain ⟨K, hK, bound⟩ := sparse_middle_second_of_divisor_energy (Cd * Cq ^ 2) 1 (by positivity) (by norm_num)
  refine ⟨K, hK, ?_⟩
  intro S D w hD hw1 P hS hDS hXD hpl hw hP hcard
  dsimp only
  let m := taperedMobiusMollifier D w
  let q := detectorInverse m (taperedMobiusMollifier_one hD hw1)
  have hs : 0 < S := by linarith
  have hcut : 0 < S ^ (53 / 100 : ℝ) := by positivity
  have hpos (n : ℕ) (hn : n ∈ P) : n ≠ 0 := by
    have := (hP n hn).1
    omega
  have hprod (i : ℕ) (hi : i ∈ P) (j : ℕ) (hj : j ∈ P) : S ≤ (i : ℝ) * (j : ℝ) := by
    have hI := (Nat.floor_lt hcut.le).mp (hP i hi).1
    have hJ := (Nat.floor_lt hcut.le).mp (hP j hj).1
    have hpower : S ≤ S ^ (53 / 100 : ℝ) * S ^ (53 / 100 : ℝ) := by
      rw [← Real.rpow_add hs]
      simpa using Real.rpow_le_rpow_of_exponent_le hS (show (1 : ℝ) ≤ 53 / 100 + 53 / 100 by norm_num)
    exact hpower.trans (mul_le_mul hI.le hJ.le hcut.le (Nat.cast_nonneg i))
  apply bound S hS D hDS m q P
  · exact fun n _ _ => taper_norm_le_one D hw n
  · exact hpos
  · exact hprod
  · have each (n : ℕ) (hn : n ∈ P) : (n.divisors.card : ℝ) * ‖q n‖ ^ 2 ≤
        (Cd * Cq ^ 2) * S ^ (4 * δ) := by
      have hd' : (n.divisors.card : ℝ) ≤ Cd * S ^ (2 * δ) :=
        (hd n (hpos n hn)).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (hP n hn).2 (by positivity)) hCd.le)
      have hq' : ‖q n‖ ≤ Cq * S ^ δ :=
        (hq S D n w hD hw1 hS hXD hpl hw (hpos n hn) (hP n hn).2).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (hP n hn).2 (by positivity)) hCq.le)
      calc
        _ ≤ (Cd * S ^ (2 * δ)) * (Cq * S ^ δ) ^ 2 :=
          mul_le_mul hd' (pow_le_pow_left₀ (norm_nonneg _) hq' 2) (sq_nonneg _) (by positivity)
        _ = _ := by
          rw [mul_pow, ← Real.rpow_natCast (S ^ δ) 2, ← Real.rpow_mul hs.le,
            mul_mul_mul_comm, ← Real.rpow_add hs]
          congr 2
          push_cast
          ring
    calc
      _ ≤ P.card • ((Cd * Cq ^ 2) * S ^ (4 * δ)) := Finset.sum_le_card_nsmul _ _ _ each
      _ ≤ S ^ κ * ((Cd * Cq ^ 2) * S ^ (4 * δ)) := by
        rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by rw [mul_left_comm, ← Real.rpow_add hs]; congr 2; dsimp [δ]; ring

/-- Arbitrarily positioned prime subsets satisfy the bound at the endpoint cardinality S^0.4982,
using exact prime coefficients of the actual finite inverse. No plateau is needed. -/
theorem actual_tapered_sparse_prime_middle_second :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : ℝ) (D : ℕ) (w : ℕ → ℂ)
      (hD : 1 ≤ D) (hw1 : w 1 = 1) (P : Finset ℕ),
      1 ≤ S → (D : ℝ) ≤ S ^ (1 / 1000 : ℝ) → (∀ n, ‖w n‖ ≤ 1) →
      (∀ n ∈ P, n.Prime) → (∀ n ∈ P, ⌊S ^ (53 / 100 : ℝ)⌋₊ < n) →
      (P.card : ℝ) ≤ S ^ (4982 / 10000 : ℝ) →
      let m := taperedMobiusMollifier D w
      let q := detectorInverse m (taperedMobiusMollifier_one hD hw1)
      (∫ t in 2 * S / 3..3 * S, ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * t) *
        tailPartial m (1 / 2) 0 D t * selectedCriticalPolynomial P q t‖ ^ 2) ≤
        K * S ^ (9994 / 10000 : ℝ) := by
  obtain ⟨K, hK, hb⟩ := sparse_prime_middle_mixed_second 1 (by norm_num)
  refine ⟨K, hK, ?_⟩
  intro S D w hD hw1 P hS hDS hw hp hlo hc
  let m := taperedMobiusMollifier D w
  let q := detectorInverse m (taperedMobiusMollifier_one hD hw1)
  apply hb S hS D hDS m q P (fun n _ _ => taper_norm_le_one D hw n) hp hlo _ hc
  intro n hn
  have hpow : S ^ (1 / 1000 : ℝ) ≤ S ^ (53 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hS (by norm_num)
  have hs : 0 < S := by linarith
  have hcut : 0 < S ^ (53 / 100 : ℝ) := by positivity
  have hDn : D < n := by exact_mod_cast hDS.trans_lt (hpow.trans_lt ((Nat.floor_lt hcut.le).mp (hlo n hn)))
  have he : q n = -1 := detectorInverse_apply_large_prime m (taperedMobiusMollifier_one hD hw1)
    (fun d hd => taperedMobiusMollifier_support D w hd) (hp _ hn) hDn
  rw [he]; norm_num

end RiemannResearch.Analysis.InghamInverse
