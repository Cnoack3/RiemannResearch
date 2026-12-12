/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotReducedProducts
import RiemannResearch.Analysis.ConreyBaluyotShiftDifferences
import RiemannResearch.Analysis.ConreyBaluyotPrincipalBound

/-!
# Reduction to the large squarefree moduli

For coprime D,E the sign of the product at gD,gE depends only on
P = D E whenever the Möbius factors are nonzero. We remove the
entire centered discrepancy below the adaptive reduced cutoff.
The final large-modulus bound is an explicit open hypothesis.
-/

noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ConreyBaluyot

open ArithmeticFunction SelbergMollifier

theorem moebius_common_factor {D E : ℕ} (hc : D.Coprime E) (g : ℕ) :
    moebius (D * g) * moebius (E * g) =
      if D.Coprime g ∧ E.Coprime g ∧ Squarefree g then moebius (D * E) else 0 := by
  by_cases hd : D.Coprime g
  · by_cases he : E.Coprime g
    · rw [isMultiplicative_moebius.map_mul_of_coprime hd,
        isMultiplicative_moebius.map_mul_of_coprime he,
        isMultiplicative_moebius.map_mul_of_coprime hc,
        show moebius D * moebius g * (moebius E * moebius g) =
          moebius D * moebius E * moebius g ^ 2 by ring, moebius_sq]
      by_cases hg : Squarefree g <;> simp [hd, he, hg]
    · have hz := moebius_eq_zero_of_not_squarefree
        (show ¬ Squarefree (E * g) from fun h => he (Nat.coprime_of_squarefree_mul h))
      simp [hz, he]
  · have hz := moebius_eq_zero_of_not_squarefree
      (show ¬ Squarefree (D * g) from fun h => hd (Nat.coprime_of_squarefree_mul h))
    simp [hz, hd]

def mellinRatio (σ y : ℝ) (d : ℕ) : ℝ :=
  (weight σ (y / d)).re / (weight σ y).re

theorem mellinRealCoeff_common_factor (σ y : ℝ) {D E : ℕ} (hc : D.Coprime E) (g : ℕ) :
    mellinRealCoeff σ y (D * g) * mellinRealCoeff σ y (E * g) =
      if D.Coprime g ∧ E.Coprime g ∧ Squarefree g ∧ Squarefree (D * E) then
        (moebius (D * E) : ℝ) * (mellinRatio σ y (D * g) * mellinRatio σ y (E * g))
      else 0 := by
  unfold mellinRealCoeff mellinRatio
  rw [mul_mul_mul_comm, ← Int.cast_mul, moebius_common_factor hc]
  by_cases hs : Squarefree (D * E)
  · simp only [hs, and_true]
    split <;> simp
  · simp [hs, moebius_eq_zero_of_not_squarefree hs]

/-- All large-modulus terms. The Möbius sign is constant on each
reduced product P, independent of the common divisor g. -/
def largeModuli (T σ y Y : ℝ) (N J X : ℕ) : ℝ :=
  ∑ g ∈ Finset.Icc 1 N, ∑ D ∈ Finset.Icc 1 (N / g), ∑ E ∈ Finset.Icc 1 (N / g),
    if D.Coprime E ∧ D.Coprime g ∧ E.Coprime g ∧ Squarefree g ∧
        Squarefree (D * E) ∧ Y < ((D * E : ℕ) : ℝ) then
      (moebius (D * E) : ℝ) * (mellinRatio σ y (D * g) * mellinRatio σ y (E * g)) *
        residueError T (2 * σ) J X (D * g) (E * g)
    else 0

theorem residueRows_split (T σ y Y : ℝ) (N J X : ℕ) :
    residueRows T σ y N J X =
      smallResidues T σ y Y N J X + largeModuli T σ y Y N J X := by
  let F := fun g d e : ℕ =>
    if Y < ((d / g * (e / g) : ℕ) : ℝ) then
      mellinRealCoeff σ y d * mellinRealCoeff σ y e * residueError T (2 * σ) J X d e
    else 0
  rw [← sub_eq_iff_eq_add']
  trans ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N, F (Nat.gcd d e) d e
  · rw [residueRows, smallResidues, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    unfold F reducedProduct
    by_cases h : Y < ((d / Nat.gcd d e * (e / Nat.gcd d e) : ℕ) : ℝ)
    · rw [if_pos h, if_neg (not_le.mpr h), sub_zero]
    · rw [if_neg h, if_pos (le_of_not_gt h), sub_self]
  rw [sum_gcd_classes, largeModuli]
  apply Finset.sum_congr rfl
  intro g hg
  have hg' : 0 < g := (Finset.mem_Icc.mp hg).1
  apply Finset.sum_congr rfl
  intro D _
  apply Finset.sum_congr rfl
  intro E _
  by_cases hc : D.Coprime E
  · unfold F
    rw [if_pos hc, Nat.mul_div_cancel _ hg', Nat.mul_div_cancel _ hg',
      mellinRealCoeff_common_factor σ y hc]
    by_cases h : Y < ((D * E : ℕ) : ℝ)
    · rw [if_pos h]
      by_cases h0 : D.Coprime g ∧ E.Coprime g ∧ Squarefree g ∧ Squarefree (D * E)
      · rw [if_pos h0, if_pos ⟨hc, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, h⟩]
      · rw [if_neg h0, zero_mul, if_neg (fun ha =>
          h0 ⟨ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1⟩)]
    · simp only [h, and_false, if_false]
  · simp [hc]

def movingLargeModuli (T : ℝ) (k : ℕ) : ℝ :=
  let N := movingLength T k
  let σ := movingSigma T k
  largeModuli T σ (movingScale T k) (reducedCut T (2 * σ) N (9 * N))
    N (9 * N) (eulerProductCut T N)

theorem movingResidueRows_error {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      |movingResidueRows T k - movingLargeModuli T k| ≤ 24 * Real.exp (-2 * (k : ℝ)) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), movingSharp_lengths hB] with T ht hl
  intro k hk hb
  obtain ⟨hs, hs1, hn, hy, _, _, _⟩ := hl k hk hb
  have ht0 := zero_lt_one.trans ht
  have hlog := Real.log_pos ht
  let N := movingLength T k
  let Y := reducedCut T (2 * movingSigma T k) N (9 * N)
  have hT : T ^ (1 - 2 * movingSigma T k) = Real.exp (-2 * (k : ℝ)) := by
    rw [Real.rpow_def_of_pos ht0]
    congr 1
    unfold movingSigma
    field_simp
    ring
  have hj : 1 ≤ 9 * movingLength T k := by omega
  unfold movingResidueRows movingLargeModuli
  dsimp only
  rw [residueRows_split _ _ _ Y, add_sub_cancel_right, ← hT]
  exact smallResidues_at_cut ht0 hs hs1.le hy hn hj _

theorem shiftDifferences_le_largeModuli {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      shiftDifferences T k ≤ movingLargeModuli T k +
        (163 * (8 * Real.exp 2 + 8) + 58) * Real.exp (-2 * (k : ℝ)) := by
  filter_upwards [shiftDifferences_le_residueRows hB, movingResidueRows_error hB] with T hh he
  intro k hk hb
  linarith only [hh k hk hb, (abs_le.mp (he k hk hb)).2]

theorem linearShifts_principal_large_error {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      |linearShifts T k - (movingPrincipalRows T k + movingLargeModuli T k)| ≤
        (160 * (8 * Real.exp 2 + 8) + 24) * Real.exp (-2 * (k : ℝ)) := by
  filter_upwards [eventually_ge_atTop (2 : ℝ), movingSharp_lengths hB, movingDivisorShifts_error hB,
    movingResidueRows_error hB] with T ht hl he hr
  intro k hk hb
  obtain ⟨_, _, _, _, _, _, hx⟩ := hl k hk hb
  have hdec : movingDivisorShifts T k = movingPrincipalRows T k + movingResidueRows T k :=
    divisorShifts_decomp ht _ _ _ hx
  have h1 := abs_le.mp (he k hk hb)
  have h2 := abs_le.mp (hr k hk hb)
  rw [abs_le]
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hdec]

/-- Keep the complete term with its sign when asking for an equivalence. -/
def MovingPrincipalLargeUpper (B : ℝ) : Prop :=
  ∃ K U : ℝ, 0 ≤ K ∧ ∀ T : ℝ, U ≤ T →
    T ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) →
    ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      movingPrincipalRows T k + movingLargeModuli T k ≤ K * Real.exp (-2 * (k : ℝ))

theorem moving_difference_iff_principal_large {B : ℝ} (hB : 0 < B) :
    MovingDifferenceUpper B ↔ MovingPrincipalLargeUpper B := by
  rw [← moving_linearShifts_iff_differences hB]
  obtain ⟨V, hV⟩ := eventually_atTop.mp (linearShifts_principal_large_error hB)
  constructor
  · rintro ⟨K, U, hK, hh⟩
    refine ⟨K + (160 * (8 * Real.exp 2 + 8) + 24), max U V, by positivity, ?_⟩
    intro T ht hd k hk hb
    obtain ⟨hu, hv⟩ := max_le_iff.mp ht
    linarith only [hh T hu hd k hk hb, (abs_le.mp (hV T hv k hk hb)).1]
  · rintro ⟨K, U, hK, hh⟩
    refine ⟨K + (160 * (8 * Real.exp 2 + 8) + 24), max U V, by positivity, ?_⟩
    intro T ht hd k hk hb
    obtain ⟨hu, hv⟩ := max_le_iff.mp ht
    linarith only [hh T hu hd k hk hb, (abs_le.mp (hV T hv k hk hb)).2]

/-- A sufficient one-sided bound on squarefree reduced moduli above
the cutoff. This arithmetic estimate remains open. -/
def MovingLargeModuliUpper (B : ℝ) : Prop :=
  ∃ K U : ℝ, 0 ≤ K ∧ ∀ T : ℝ, U ≤ T →
    T ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) →
    ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      movingLargeModuli T k ≤ K * Real.exp (-2 * (k : ℝ))

theorem moving_difference_of_largeModuli {B : ℝ} (hB : 0 < B) (hm : MovingLargeModuliUpper B) :
    MovingDifferenceUpper B := by
  obtain ⟨K, U, hK, hh⟩ := hm
  obtain ⟨V, hV⟩ := eventually_atTop.mp (shiftDifferences_le_largeModuli hB)
  refine ⟨K + (163 * (8 * Real.exp 2 + 8) + 58), max U V, by positivity, ?_⟩
  intro T ht hd k hk hb
  obtain ⟨hu, hv⟩ := max_le_iff.mp ht
  linarith only [hh T hu hd k hk hb, hV T hv k hk hb]

theorem moving_energy_three_sevenths_of_largeModuli (hm : MovingLargeModuliUpper (3 / 7)) :
    MovingEnergyUpper (3 / 7) :=
  moving_energy_three_sevenths_of_differences (moving_difference_of_largeModuli (by norm_num) hm)

end RiemannResearch.Analysis.ConreyBaluyot
