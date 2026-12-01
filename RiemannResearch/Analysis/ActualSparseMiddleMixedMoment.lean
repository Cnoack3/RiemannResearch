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

/-- A normalized flat taper at a fixed positive exponent gives a uniform sparse
estimate on original indices `d*k`. When the divided indices are at least
`sqrt S`, extracting the common Dirichlet monomial saves the factor `1/d`. -/
theorem actual_tapered_dilated_middle_second {plateauExponent ε : ℝ}
    (hPlateau : 0 < plateauExponent) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : ℝ) (D d : ℕ) (w : ℕ → ℂ)
      (hD : 1 ≤ D) (hw1 : w 1 = 1) (P : Finset ℕ),
      1 ≤ S → 0 < d → ⌊S ^ plateauExponent⌋₊ ≤ D →
      (∀ n ≤ ⌊S ^ plateauExponent⌋₊, w n = 1) → (∀ n, ‖w n‖ ≤ 1) →
      (∀ k ∈ P, Real.sqrt S ≤ (k : ℝ) ∧ ((d * k : ℕ) : ℝ) ≤ S) →
      let m := taperedMobiusMollifier D w
      let q := detectorInverse m (taperedMobiusMollifier_one hD hw1)
      (∫ t in 2 * S / 3..3 * S, ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * t) *
        tailPartial m (1 / 2) 0 D t * selectedCriticalPolynomial (P.image (d * ·)) q t‖ ^ 2) ≤
        C * D * S ^ (1 / 2 + ε) * P.card / d := by
  let δ := ε / 5
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨Cq, hCq, hq⟩ := tapered_detector_inverse_subpower_of_pos plateauExponent δ hPlateau hδ
  obtain ⟨Cd, hCd, htau⟩ := divisor_count_subpower δ hδ
  obtain ⟨K, hK, hfourth⟩ := short_mollifier_fourth_sqrt_le
  let cL : ℝ := (3 : ℝ) ^ δ / δ
  have hcL : 0 < cL := by dsimp [cL]; positivity
  refine ⟨K * cL ^ 2 * Real.sqrt 55 * (Cd * Cq ^ 2), by positivity, ?_⟩
  intro S D d w hD hw1 P hS hd hXD hflat hw hP
  let m := taperedMobiusMollifier D w
  let q := detectorInverse m (taperedMobiusMollifier_one hD hw1)
  let W (t : ℝ) := riemannZeta ((1 / 2 : ℂ) + Complex.I * t) * tailPartial m (1 / 2) 0 D t
  have hW : Continuous W := InghamMollifier.continuous_critical_zeta.mul (continuous_tailPartial _ _ _ _)
  have hs : 0 < S := by linarith
  have hp (k : ℕ) (hk : k ∈ P) : k ≠ 0 := by
    have : 0 < (k : ℝ) := (Real.sqrt_pos.mpr hs).trans_le (hP k hk).1
    exact_mod_cast this.ne'
  have hprod (i : ℕ) (hi : i ∈ P) (j : ℕ) (hj : j ∈ P) : S ≤ (i : ℝ) * (j : ℝ) := by
    calc
      S = Real.sqrt S * Real.sqrt S := (Real.mul_self_sqrt hs.le).symm
      _ ≤ _ := mul_le_mul (hP i hi).1 (hP j hj).1 (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  have hsquare : (S ^ δ) ^ 2 = S ^ (2 * δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    congr 1
    push_cast
    ring
  have hlog : Real.log (3 * S) ≤ cL * S ^ δ := by
    have h := Real.log_le_rpow_div (show 0 ≤ 3 * S by positivity) hδ
    rw [Real.mul_rpow (by norm_num : 0 ≤ (3 : ℝ)) hs.le] at h
    simpa only [cL, div_eq_mul_inv, mul_right_comm] using h
  have hlog2 := pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ 3 * S)) hlog 2
  rw [mul_pow, hsquare] at hlog2
  have each (k : ℕ) (hk : k ∈ P) :
      (k.divisors.card : ℝ) * ‖q (d * k)‖ ^ 2 ≤ (Cd * Cq ^ 2) * S ^ (3 * δ) := by
    have hdpos : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d from hd)
    have hks : (k : ℝ) ≤ S :=
      (show (k : ℝ) ≤ ((d * k : ℕ) : ℝ) by
        push_cast
        nlinarith only [mul_nonneg (sub_nonneg.mpr hdpos) (Nat.cast_nonneg k)]).trans (hP k hk).2
    have ht : (k.divisors.card : ℝ) ≤ Cd * S ^ δ :=
      (htau k (hp k hk)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hks hδ.le) hCd.le)
    have hv : ‖q (d * k)‖ ≤ Cq * S ^ δ :=
      (hq S D (d * k) w hD hw1 hS hXD hflat hw (Nat.mul_ne_zero hd.ne' (hp k hk)) (hP k hk).2).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (hP k hk).2 hδ.le) hCq.le)
    calc
      _ ≤ (Cd * S ^ δ) * (Cq * S ^ δ) ^ 2 :=
        mul_le_mul ht (pow_le_pow_left₀ (norm_nonneg _) hv 2) (sq_nonneg _) (by positivity)
      _ = _ := by
        rw [mul_pow, hsquare, mul_mul_mul_comm, ← Real.rpow_add hs]
        congr 2
        ring
  have henergy : (∑ k ∈ P, (k.divisors.card : ℝ) * ‖q (d * k)‖ ^ 2) ≤
      (P.card : ℝ) * ((Cd * Cq ^ 2) * S ^ (3 * δ)) := by
    simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ each
  have hroot := hfourth S D m hS (fun n _ _ => taper_norm_le_one D hw n)
  have hroot' : Real.sqrt (∫ t in 2 * S / 3..3 * S, ‖W t‖ ^ 4) ≤
      K * D * Real.sqrt S * (cL ^ 2 * S ^ (2 * δ)) :=
    hroot.trans (mul_le_mul_of_nonneg_left hlog2 (by positivity))
  have hpows : Real.sqrt S * S ^ (2 * δ) * S ^ (3 * δ) = S ^ (1 / 2 + ε) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs, ← Real.rpow_add hs]
    congr 1
    dsimp [δ]
    ring
  calc
    _ ≤ (d : ℝ)⁻¹ * (Real.sqrt (∫ t in 2 * S / 3..3 * S, ‖W t‖ ^ 4) *
        (Real.sqrt 55 * ∑ k ∈ P, (k.divisors.card : ℝ) * ‖q (d * k)‖ ^ 2)) :=
      dilated_middle_second_of_fourth W hW P q hs hd hp hprod
    _ ≤ (d : ℝ)⁻¹ * ((K * D * Real.sqrt S * (cL ^ 2 * S ^ (2 * δ))) *
        (Real.sqrt 55 * ((P.card : ℝ) * ((Cd * Cq ^ 2) * S ^ (3 * δ))))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul hroot' (mul_le_mul_of_nonneg_left henergy (Real.sqrt_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
        (mul_nonneg (mul_nonneg (mul_nonneg hK.le (Nat.cast_nonneg D)) (Real.sqrt_nonneg _))
          (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hs.le _)))
    _ = _ := by rw [← hpows]; ring

/-- A power saving for any S^κ selected middle coefficients with κ<0.4984 of the actual
short tapered detector inverse, for each fixed positive taper plateau exponent. -/
theorem actual_tapered_sparse_middle_second {plateauExponent κ : ℝ} (hPlateau : 0 < plateauExponent) (hκ : κ < 4984 / 10000) :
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
  let ε : ℝ := 4984 / 10000 - κ
  have hε : 0 < ε := sub_pos.mpr hκ
  obtain ⟨C, hC, bound⟩ := actual_tapered_dilated_middle_second hPlateau hε
  refine ⟨C, hC.le, ?_⟩
  intro S D w hD hw1 P hS hDS hXD hflat hw hP hcard
  have hs : 0 < S := by linarith
  have hdiv (k : ℕ) (hk : k ∈ P) : Real.sqrt S ≤ (k : ℝ) ∧ ((1 * k : ℕ) : ℝ) ≤ S := by
    refine ⟨?_, by simpa using (hP k hk).2⟩
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hS (by norm_num : (1 : ℝ) / 2 ≤ 53 / 100)).trans
      ((Nat.floor_lt (Real.rpow_nonneg hs.le _)).mp (hP k hk).1).le
  have hb := bound S D 1 w hD hw1 P hS (by decide) hXD hflat hw hdiv
  simp only [one_mul, Finset.image_id', Nat.cast_one, div_one] at hb
  apply hb.trans
  calc
    _ ≤ C * S ^ (1 / 1000 : ℝ) * S ^ (1 / 2 + ε) * S ^ κ :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDS hC.le) (by positivity))
        hcard (Nat.cast_nonneg _) (by positivity)
    _ = _ := by
      rw [mul_assoc (C * _), ← Real.rpow_add hs, mul_assoc, ← Real.rpow_add hs]
      congr 2
      dsimp [ε]
      ring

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
