/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotMovingRowCost
import RiemannResearch.Analysis.ConreyBaluyotLateDiscrepancy

/-!
# A movable product split for the signed rows

Keep the complete divisor sums below T H. The paired constant term there
costs at most two pole masses times a harmonic cube. Above T H use the
late progression discrepancy and the two Lambert bounds.
-/

noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate


theorem principalRows_prefix {T σ y : ℝ} (ht : 0 < T) (hs : 1 / 2 < σ) (hy : 0 < y)
    (N : ℕ) {J X : ℕ} (hx : (X : ℝ) ≤ T * J) :
    |principalRows T σ y N J X| ≤
      2 * poleZeta σ * reciprocalMass N ^ 3 := by
  have hz := poleZeta_pos hs
  have hp (M : ℕ) (hm : M ≤ X) : |completePower T (2 * σ) J M| ≤ 2 * poleZeta σ := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (rowPowerHead_pole hs M) (by norm_num : (0 : ℝ) ≤ 2))
    unfold completePower rowPowerHead
    rw [Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro r hr
    have h := shiftWeight_sum ht (Finset.mem_Icc.mp hr).1
      ((Nat.cast_le.mpr ((Finset.mem_Icc.mp hr).2.trans hm)).trans hx)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (r : ℝ) ^ (-(2 * σ))),
      mul_comm 2 ((r : ℝ) ^ (-(2 * σ)))]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨h.1, h.2.trans (by norm_num)⟩)
      (by positivity : 0 ≤ (r : ℝ) ^ (-(2 * σ)))
  let F := fun g d e : ℕ => (1 / (g : ℝ) * (1 / ((d / g : ℕ) : ℝ) *
    (1 / ((e / g : ℕ) : ℝ))))
  trans ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N, 2 * poleZeta σ * F (Nat.gcd d e) d e
  · unfold principalRows
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro d hd
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro e he
    have hd0 : 0 < d := (Finset.mem_Icc.mp hd).1
    have he0 : 0 < e := (Finset.mem_Icc.mp he).1
    have ha (n : ℕ) (hn : 0 < n) : |mellinRealCoeff σ y n| ≤ 1 := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using norm_mellinRealCoeff_le_one hs hy hn
    rw [abs_mul, abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _)
      (mul_le_one₀ (ha d hd0) (abs_nonneg _) (ha e he0))).trans
    have hg : (1 : ℝ) ≤ Nat.gcd d e := Nat.one_le_cast.mpr (Nat.gcd_pos_of_pos_left _ hd0)
    have hg' : (Nat.gcd d e : ℝ) ^ (-(2 * σ)) ≤ 1 / (Nat.gcd d e : ℝ) := by
      apply (Real.rpow_le_rpow_of_exponent_le hg (by linarith : -(2 * σ) ≤ -1)).trans_eq
      rw [Real.rpow_neg (by positivity), Real.rpow_one, one_div]
    unfold completeEntry F
    dsimp only
    rw [reduced_density hd0 he0, Nat.cast_mul, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (Nat.gcd d e : ℝ) ^ (-(2 * σ))),
      abs_of_nonneg (by positivity : 0 ≤ 1 /
        (((d / Nat.gcd d e : ℕ) : ℝ) * ((e / Nat.gcd d e : ℕ) : ℝ)))]
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul hg' (hp _ (Nat.div_le_self X (Nat.gcd d e))) (abs_nonneg _) (by positivity))
      (by positivity)).trans_eq
    ring
  simp_rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sum_gcd_classes N F]
  trans ∑ g ∈ Finset.Icc 1 N, 1 / (g : ℝ) * (reciprocalMass N * reciprocalMass N)
  · apply Finset.sum_le_sum
    intro g hg
    have hg' : 0 < g := (Finset.mem_Icc.mp hg).1
    have hsub : Finset.Icc 1 (N / g) ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc le_rfl
      (Nat.div_le_self N g)
    unfold reciprocalMass
    rw [Finset.sum_mul, Finset.mul_sum]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity))
    apply Finset.sum_le_sum
    intro D _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity))
    apply Finset.sum_le_sum
    intro E _
    unfold F
    rw [Nat.mul_div_cancel _ hg', Nat.mul_div_cancel _ hg']
    split
    · exact le_rfl
    · positivity
  rw [← Finset.sum_mul]
  change reciprocalMass N * (reciprocalMass N * reciprocalMass N) ≤ _
  exact le_of_eq (by ring)

theorem movingResidueRows_split_bound {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
    ∀ H : ℕ, 1 ≤ H → H ≤ movingLength T k →
      |movingResidueRows T k| ≤
        4 * H * ((8 * Real.exp 2 + 8) * Real.exp (-2 * (k : ℝ))) +
        2 * poleZeta (movingSigma T k) * reciprocalMass (movingLength T k) ^ 3 +
        26112 * movingCost T k * Real.exp (-2 * (k : ℝ)) * (H : ℝ) ^ (1 - 2 * movingSigma T k) := by
  filter_upwards [eventually_ge_atTop (8 : ℝ), movingSharp_lengths hB,
      movingLength_bounds hB, moving_firstPole_bound hB] with T ht hl hy hp
  intro k hk hb H hH hHN
  obtain ⟨hs, hs1, hn, hy0, _, hlo, _⟩ := hl k hk hb
  have ht0 : 0 < T := by linarith
  have ht1 : 1 < T := by linarith
  have hw := moving_weight_half ht1 hk (hy k hk hb).1
  let N := movingLength T k
  let M := ⌊T * H⌋₊
  let X := eulerProductCut T N
  let σ := movingSigma T k
  let y := movingScale T k
  have hh : H ≤ 2 * (9 * N) := by change H ≤ N at hHN; omega
  have hM : (M : ℝ) ≤ T * H := Nat.floor_le (by positivity)
  have hX : M ≤ X := Nat.cast_le.mp (hM.trans
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hHN) ht0.le).trans hlo))
  have hj : (M : ℝ) ≤ T * ((9 * N : ℕ) : ℝ) := hM.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by change H ≤ N at hHN; omega)) ht0.le)
  have hf : firstPoleFactor σ y N - 1 ≤ (8 * Real.exp 2 + 8) * Real.exp (-2 * (k : ℝ)) := by
    apply le_of_mul_le_mul_left _ ht0
    have ha := hp k hk hb
    unfold movingFirstPole at ha
    unfold σ y N
    linarith only [ha]
  have he : |residueRows T σ y N (9 * N) M| ≤
      4 * H * ((8 * Real.exp 2 + 8) * Real.exp (-2 * (k : ℝ))) +
      2 * poleZeta σ * reciprocalMass N ^ 3 := by
    rw [← sub_eq_iff_eq_add'.mpr (divisorShifts_decomp (by linarith : 2 ≤ T) σ y N hj)]
    apply (abs_sub _ _).trans
    exact add_le_add ((divisorShifts_prefix (J := 9 * N) ht hs hs1.le hy0 hn hM).trans
      (mul_le_mul_of_nonneg_left hf (by positivity))) (principalRows_prefix ht0 hs hy0 N hj)
  have hlate := residueRows_late ht0 hs hs1.le hy0 hw N hH hh hX
  have heq : 26112 * T ^ (-(2 * σ)) * y ^ 2 * (2 * σ - 1) * (H : ℝ) ^ (1 - 2 * σ) =
      26112 * movingCost T k * Real.exp (-2 * (k : ℝ)) * (H : ℝ) ^ (1 - 2 * σ) := by
    rw [movingCost, ← moving_exponential_power ht1]
    unfold σ y
    field_simp
  rw [heq] at hlate
  change |residueRows T σ y N (9 * N) X| ≤ _
  apply le_trans _ (add_le_add he hlate)
  have h := abs_add_le (residueRows T σ y N (9 * N) M)
    (residueRows T σ y N (9 * N) X - residueRows T σ y N (9 * N) M)
  rw [add_sub_cancel] at h
  exact h

end RiemannResearch.Analysis.ConreyBaluyot
