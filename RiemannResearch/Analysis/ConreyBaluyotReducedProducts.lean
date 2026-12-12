/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotWeightedResidue
import RiemannResearch.Analysis.ConreyBaluyotGcdMass

/-!
# Counting pairs by their reduced product

Group by g = gcd(d,e), then count D E ≤ Y inside the square
D,E ≤ N/g. Keep the full negative powers of g and the shift.
The finite bound permits a cutoff depending on the moving depth.
-/

noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ConreyBaluyot

def reducedProduct (d e : ℕ) : ℕ :=
  d / Nat.gcd d e * (e / Nat.gcd d e)

theorem sum_gcd_classes (N : ℕ) (F : ℕ → ℕ → ℕ → ℝ) :
    (∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N, F (Nat.gcd d e) d e) =
      ∑ g ∈ Finset.Icc 1 N, ∑ D ∈ Finset.Icc 1 (N / g), ∑ E ∈ Finset.Icc 1 (N / g),
        if D.Coprime E then F g (D * g) (E * g) else 0 := by
  let S := Finset.Icc 1 N
  let f := fun g d e => if Nat.gcd d e = g then F g d e else 0
  have hs (d : ℕ) (hd : d ∈ S) (e : ℕ) :
      F (Nat.gcd d e) d e = ∑ g ∈ S, f g d e := by
    have hg : Nat.gcd d e ∈ S := Finset.mem_Icc.mpr
      ⟨Nat.gcd_pos_of_pos_left e (Finset.mem_Icc.mp hd).1,
        (Nat.gcd_le_left e (Finset.mem_Icc.mp hd).1).trans (Finset.mem_Icc.mp hd).2⟩
    simp [f, hg]
  trans ∑ d ∈ S, ∑ e ∈ S, ∑ g ∈ S, f g d e
  · exact Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e _ => hs d hd e
  have hswap (d : ℕ) : (∑ e ∈ S, ∑ g ∈ S, f g d e) = ∑ g ∈ S, ∑ e ∈ S, f g d e :=
    Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g hg
  have hg0 : 0 < g := (Finset.mem_Icc.mp hg).1
  have h1 (d : ℕ) : (∑ e ∈ S, f g d e) =
      if g ∣ d then ∑ E ∈ Finset.Icc 1 (N / g), f g d (E * g) else 0 := by
    split_ifs with h
    · rw [← sum_on_multiples hg0 (f g d)]
      apply Finset.sum_congr rfl
      intro e _
      split_ifs with he
      · rfl
      · apply if_neg
        exact fun eq => he (eq ▸ Nat.gcd_dvd_right d e)
    · apply Finset.sum_eq_zero
      intro e _
      unfold f
      exact if_neg (fun eq : Nat.gcd d e = g => h (eq ▸ Nat.gcd_dvd_left d e))
  simp_rw [h1]
  unfold S
  rw [sum_on_multiples hg0 (fun d => ∑ E ∈ Finset.Icc 1 (N / g), f g d (E * g))]
  apply Finset.sum_congr rfl
  intro D _
  apply Finset.sum_congr rfl
  intro E _
  have he : Nat.gcd (D * g) (E * g) = g ↔ D.Coprime E := by
    rw [Nat.gcd_mul_right]
    exact ⟨fun h => Nat.eq_of_mul_eq_mul_right hg0 (h.trans (one_mul g).symm),
      fun h => by rw [h.gcd_eq_one, one_mul]⟩
  simp only [f, he]

theorem count_reduced_pairs {Y : ℝ} (hY : 0 ≤ Y) {M N : ℕ} (hm : M ≤ N) :
    (∑ D ∈ Finset.Icc 1 M, ∑ E ∈ Finset.Icc 1 M,
      if D.Coprime E ∧ ((D * E : ℕ) : ℝ) ≤ Y then (1 : ℝ) else 0) ≤
      Y * reciprocalMass N := by
  unfold reciprocalMass
  rw [Finset.mul_sum]
  trans ∑ D ∈ Finset.Icc 1 M, Y * (1 / (D : ℝ))
  · apply Finset.sum_le_sum
    intro D hD
    have hd : (0 : ℝ) < D := Nat.cast_pos.mpr (Finset.mem_Icc.mp hD).1
    let A := (Finset.Icc 1 M).filter fun E => D.Coprime E ∧ ((D * E : ℕ) : ℝ) ≤ Y
    have hsub : A ⊆ Finset.Icc 1 ⌊Y / D⌋₊ := by
      intro E he
      obtain ⟨he1, _, he'⟩ := Finset.mem_filter.mp he
      refine Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp he1).1, Nat.le_floor ?_⟩
      rw [le_div_iff₀ hd, mul_comm]
      exact_mod_cast he'
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, mul_one_div]
    have hh := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hh
    exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (by positivity))
  · exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ h => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h).1, (Finset.mem_Icc.mp h).2.trans hm⟩)
      (fun _ _ _ => by positivity)

theorem reduced_product_mass {Y : ℝ} (hY : 0 ≤ Y) (s : ℝ) (N : ℕ) :
    (∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
      if (reducedProduct d e : ℝ) ≤ Y then (Nat.gcd d e : ℝ) ^ (-s) else 0) ≤
      Y * reciprocalMass N * rowPowerHead s N := by
  let F := fun g d e : ℕ =>
    if ((d / g * (e / g) : ℕ) : ℝ) ≤ Y then (g : ℝ) ^ (-s) else 0
  change (∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N, F (Nat.gcd d e) d e) ≤ _
  rw [sum_gcd_classes N F, rowPowerHead, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro g hg
  have hg' : 0 < g := (Finset.mem_Icc.mp hg).1
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (count_reduced_pairs hY (Nat.div_le_self N g)) (by positivity : 0 ≤ (g : ℝ) ^ (-s)))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro D _
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro E _
  unfold F
  rw [Nat.mul_div_cancel _ hg', Nat.mul_div_cancel _ hg']
  by_cases hc : D.Coprime E
  · rw [if_pos hc]
    by_cases h : ((D * E : ℕ) : ℝ) ≤ Y
    · rw [if_pos h, if_pos ⟨hc, h⟩, one_mul]
    · rw [if_neg h, if_neg (fun h' => h h'.2), zero_mul]
  · rw [if_neg hc, if_neg (fun h => hc h.1), zero_mul]

theorem rowPowerHead_nonneg (s : ℝ) (N : ℕ) : 0 ≤ rowPowerHead s N :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem rowPowerHead_le_harmonic {s : ℝ} (hs : 1 ≤ s) (N : ℕ) :
    rowPowerHead s N ≤ reciprocalMass N := by
  apply Finset.sum_le_sum
  intro n hn
  apply (Real.rpow_le_rpow_of_exponent_le
    (Nat.one_le_cast.mpr (Finset.mem_Icc.mp hn).1) (neg_le_neg hs)).trans_eq
  rw [Real.rpow_neg (by positivity), Real.rpow_one, one_div]

theorem rowPowerHead_one_le (s : ℝ) {N : ℕ} (hN : 1 ≤ N) : 1 ≤ rowPowerHead s N := by
  have h1 : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  apply le_trans _ (Finset.single_le_sum (f := fun n : ℕ => (n : ℝ) ^ (-s))
    (fun _ _ => by positivity) h1)
  simp

def reducedCut (T s : ℝ) (N J : ℕ) : ℝ :=
  T / (reciprocalMass N * rowPowerHead s N * rowPowerHead s (2 * J))

theorem reducedCut_denom_pos (s : ℝ) {N J : ℕ} (hN : 1 ≤ N) (hj : 1 ≤ J) :
    0 < reciprocalMass N * rowPowerHead s N * rowPowerHead s (2 * J) := by
  have h1 : 0 < reciprocalMass N := zero_lt_one.trans_le
    ((rowPowerHead_one_le 1 hN).trans (rowPowerHead_le_harmonic le_rfl N))
  exact mul_pos (mul_pos h1 (zero_lt_one.trans_le (rowPowerHead_one_le s hN)))
    (zero_lt_one.trans_le (rowPowerHead_one_le s (by omega)))

theorem reducedCut_lower {T s : ℝ} (ht : 0 < T) (hs : 1 ≤ s)
    {N J : ℕ} (hN : 1 ≤ N) (hj : 1 ≤ J) :
    T / ((1 + Real.log N) ^ 2 * (1 + Real.log ((2 * J : ℕ) : ℝ))) ≤ reducedCut T s N J := by
  apply div_le_div_of_nonneg_left ht.le (reducedCut_denom_pos s hN hj)
  rw [sq]
  have hn := reciprocalMass_le N
  exact mul_le_mul (mul_le_mul hn ((rowPowerHead_le_harmonic hs N).trans hn)
    (rowPowerHead_nonneg _ _) ((reciprocalMass_nonneg _).trans hn))
    ((rowPowerHead_le_harmonic hs _).trans (reciprocalMass_le _))
    (rowPowerHead_nonneg _ _) (mul_self_nonneg _)

def smallResidues (T σ y Y : ℝ) (N J X : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
    if (reducedProduct d e : ℝ) ≤ Y then
      mellinRealCoeff σ y d * mellinRealCoeff σ y e * residueError T (2 * σ) J X d e
    else 0

theorem smallResidues_bound {T σ y Y : ℝ} (ht : 0 < T) (hs : 1 / 2 < σ) (hs' : σ ≤ 1)
    (hy : 0 < y) (hY : 0 ≤ Y) (N J X : ℕ) :
    |smallResidues T σ y Y N J X| ≤ 24 * T ^ (-(2 * σ)) *
      rowPowerHead (2 * σ) (2 * J) * (Y * reciprocalMass N * rowPowerHead (2 * σ) N) := by
  have hh := rowPowerHead_nonneg (2 * σ) (2 * J)
  apply le_trans _ (mul_le_mul_of_nonneg_left (reduced_product_mass hY (2 * σ) N)
    (by positivity : 0 ≤ 24 * T ^ (-(2 * σ)) * rowPowerHead (2 * σ) (2 * J)))
  rw [Finset.mul_sum]
  unfold smallResidues
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro d hd
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro e he
  split_ifs with hm
  · have ha (i : ℕ) (hi : 0 < i) : |mellinRealCoeff σ y i| ≤ 1 := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using norm_mellinRealCoeff_le_one hs hy hi
    have hd0 := (Finset.mem_Icc.mp hd).1
    have he0 := (Finset.mem_Icc.mp he).1
    rw [abs_mul, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (mul_le_one₀ (ha d hd0) (abs_nonneg _) (ha e he0))).trans
      (residueError_le ht (by linarith) (by linarith) hd0 he0 J X)
  · simp

theorem smallResidues_at_cut {T σ y : ℝ} (ht : 0 < T) (hs : 1 / 2 < σ) (hs' : σ ≤ 1)
    (hy : 0 < y) {N J : ℕ} (hn : 1 ≤ N) (hj : 1 ≤ J) (X : ℕ) :
    |smallResidues T σ y (reducedCut T (2 * σ) N J) N J X| ≤ 24 * T ^ (1 - 2 * σ) := by
  have h := reducedCut_denom_pos (2 * σ) hn hj
  apply (smallResidues_bound ht hs hs' hy (div_pos ht h).le N J X).trans_eq
  rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_one]
  calc
    _ = 24 * T ^ (-(2 * σ)) *
        (T / (reciprocalMass N * rowPowerHead (2 * σ) N * rowPowerHead (2 * σ) (2 * J)) *
        (reciprocalMass N * rowPowerHead (2 * σ) N * rowPowerHead (2 * σ) (2 * J))) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ h.ne']; ring

end RiemannResearch.Analysis.ConreyBaluyot
