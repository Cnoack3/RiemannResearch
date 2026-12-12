/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotFreezeShifts
import RiemannResearch.Analysis.ConreyBaluyotCompleteRows
import Mathlib.Data.Nat.ModEq
import RiemannResearch.NumberTheory.DivisorIncidence

/-!
# The signed residue discrepancy in the Möbius shift problem

The two divisors d,e force their gcd g to divide the separation.
Writing m = g r, h = g j leaves the two coprime congruences
r = 0 (mod d/g) and r = j (mod e/g). Subtract their exact uniform
density inside the shift sum. The removed term is precisely the
complete principal term estimated in ConreyBaluyotPrincipalBound.
-/

noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ConreyBaluyot

open RiemannResearch.NumberTheory.DivisorIncidence HaarLogWindow

def rawResidue (T s : ℝ) (J X d e : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 X, ∑ h ∈ Finset.Icc 1 (2 * J),
    if d ∣ m ∧ e ∣ m - h then (m : ℝ) ^ (-s) * shiftWeight T m h else 0

theorem divisorShifts_expand (T σ y : ℝ) (N J X : ℕ) :
    divisorShifts T σ y N J X = ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
      mellinRealCoeff σ y d * mellinRealCoeff σ y e * rawResidue T (2 * σ) J X d e := by
  let D := Finset.Icc 1 N
  let H := Finset.Icc 1 (2 * J)
  let F (m h d e : ℕ) := mellinRealCoeff σ y d * mellinRealCoeff σ y e *
    (if d ∣ m ∧ e ∣ m - h then (m : ℝ) ^ (-(2 * σ)) * shiftWeight T m h else 0)
  have he (m : ℕ) : (∑ i ∈ Finset.range (2 * J), divisorRow T σ y N m (i + 1)) =
      ∑ d ∈ D, ∑ e ∈ D, ∑ h ∈ H, F m h d e := by
    have hh (h : ℕ) : divisorRow T σ y N m h = ∑ d ∈ D, ∑ e ∈ D, F m h d e := by
      unfold divisorRow productDivisorCoeff
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      unfold F
      by_cases hd : d ∣ m <;> by_cases he : e ∣ m - h <;> simp [hd, he, mul_assoc]
    have hi : (∑ i ∈ Finset.range (2 * J), divisorRow T σ y N m (i + 1)) =
        ∑ h ∈ H, divisorRow T σ y N m h := by unfold H; rw [sum_Icc_one]
    rw [hi]
    simp_rw [hh]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_comm
  unfold divisorShifts rawResidue
  simp_rw [he, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_comm]

private theorem weight_vanish {T : ℝ} (ht : 2 ≤ T) {m h : ℕ} (hm : 0 < m) (hh : m ≤ h) :
    shiftWeight T m h = 0 := by
  apply kernel_vanish
  apply le_trans _ (le_abs_self _)
  rw [le_div_iff₀ (by positivity : 0 < (m : ℝ))]
  exact mul_le_mul ht (Nat.cast_le.mpr hh) (by positivity) (by linarith)

private theorem weight_dilate (T : ℝ) {g : ℕ} (hg : 0 < g) (r j : ℕ) :
    shiftWeight T (r * g) (j * g) = shiftWeight T r j := by
  unfold shiftWeight
  rw [Nat.cast_mul, Nat.cast_mul, ← mul_assoc, mul_div_mul_right _ _ (by positivity : (g : ℝ) ≠ 0)]

private theorem no_large_shift {T : ℝ} {J X r j g : ℕ}
    (ht : 2 ≤ T) (hx : (X : ℝ) ≤ T * J) (hg : 0 < g)
    (hr : r ∈ Finset.Icc 1 (X / g)) (hj : 2 * J / g < j) :
    shiftWeight T r j = 0 := by
  obtain ⟨hr0, hr1⟩ := Finset.mem_Icc.mp hr
  have hr' : (r : ℝ) * g ≤ X := by exact_mod_cast (Nat.le_div_iff_mul_le hg).mp hr1
  have hj' : 2 * (J : ℝ) < (j : ℝ) * g := by
    exact_mod_cast lt_of_not_ge (fun h => (not_le.mpr hj) ((Nat.le_div_iff_mul_le hg).mpr h))
  apply kernel_vanish
  apply le_trans _ (le_abs_self _)
  rw [le_div_iff₀ (by positivity : 0 < (r : ℝ))]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (g : ℝ))
  linarith only [hr', hx, mul_lt_mul_of_pos_left hj' (by linarith : 0 < T)]

private theorem residual_class {g d e r j : ℕ} (hg : 0 < g) (hd : g ∣ d) (he : g ∣ e) (hj : j ≤ r) :
    (d ∣ r * g ∧ e ∣ r * g - j * g) ↔ (d / g ∣ r ∧ r ≡ j [MOD e / g]) := by
  rw [← Nat.sub_mul, show (r ≡ j [MOD e / g]) ↔ (j ≡ r [MOD e / g]) from
    ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩, Nat.modEq_iff_dvd' hj]
  have h (a b : ℕ) (ha : g ∣ a) : a ∣ b * g ↔ a / g ∣ b := by
    calc
      _ ↔ a / g * g ∣ b * g := by rw [Nat.div_mul_cancel ha]
      _ ↔ _ := Nat.mul_dvd_mul_iff_right hg
  rw [h d _ hd, h e _ he]

def classMark (D E j r : ℕ) : ℝ := if D ∣ r ∧ r ≡ j [MOD E] then 1 else 0

def classWeight (T s : ℝ) (r j : ℕ) : ℝ :=
  (r : ℝ) ^ (-s) * shiftWeight T r j

theorem rawResidue_scaled {T : ℝ} (ht : 2 ≤ T) (s : ℝ) {J X d e : ℕ}
    (hx : (X : ℝ) ≤ T * J) (hd : 0 < d) (_he : 0 < e) :
    let g := Nat.gcd d e
    rawResidue T s J X d e =
      (g : ℝ) ^ (-s) * ∑ r ∈ Finset.Icc 1 (X / g), ∑ j ∈ Finset.Icc 1 (2 * J),
        classMark (d / g) (e / g) j r * classWeight T s r j := by
  let g := Nat.gcd d e
  have hg : 0 < g := Nat.gcd_pos_of_pos_left e hd
  have hgd : g ∣ d := Nat.gcd_dvd_left d e
  have hge : g ∣ e := Nat.gcd_dvd_right d e
  let f := fun m h : ℕ =>
    if d ∣ m ∧ e ∣ m - h then (m : ℝ) ^ (-s) * shiftWeight T m h else 0
  let F := fun r j => classMark (d / g) (e / g) j r * classWeight T s r j
  have hzero (m h : ℕ) (hm : 0 < m) (h' : ¬g ∣ h) : f m h = 0 := by
    by_cases hh : m ≤ h
    · simp [f, weight_vanish ht hm hh]
    unfold f
    rw [if_neg]
    rintro ⟨hdm, hem⟩
    apply h'
    have hh' := Nat.dvd_sub (hgd.trans hdm) (hge.trans hem)
    rwa [Nat.sub_sub_self (by omega : h ≤ m)] at hh'
  have hrow (r : ℕ) (hr : r ∈ Finset.Icc 1 (X / g)) :
      (∑ h ∈ Finset.Icc 1 (2 * J), f (r * g) h) =
        (g : ℝ) ^ (-s) * ∑ j ∈ Finset.Icc 1 (2 * J), F r j := by
    have hr0 := (Finset.mem_Icc.mp hr).1
    have heq : (∑ h ∈ Finset.Icc 1 (2 * J), f (r * g) h) =
        ∑ j ∈ Finset.Icc 1 (2 * J / g), f (r * g) (j * g) := by
      rw [← sum_on_multiples hg (f (r * g))]
      apply Finset.sum_congr rfl
      intro h _
      split_ifs with hh
      · rfl
      · exact hzero _ _ (Nat.mul_pos hr0 hg) hh
    have hsub : Finset.Icc 1 (2 * J / g) ⊆ Finset.Icc 1 (2 * J) :=
      fun j hj => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        (Finset.mem_Icc.mp hj).2.trans (Nat.div_le_self _ _)⟩
    have hcut : (∑ j ∈ Finset.Icc 1 (2 * J / g), F r j) =
        ∑ j ∈ Finset.Icc 1 (2 * J), F r j := by
      apply Finset.sum_subset hsub
      intro j hj hj'
      have hh : 2 * J / g < j :=
        lt_of_not_ge (fun h => hj' (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, h⟩))
      simp [F, classWeight, no_large_shift ht hx hg hr hh]
    rw [heq, ← hcut, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j ≤ r
    · unfold f F classMark classWeight
      simp only [residual_class hg hgd hge h]
      rw [weight_dilate T hg, Nat.cast_mul,
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      split_ifs <;> ring
    · simp [f, F, classWeight, weight_dilate T hg, weight_vanish ht hr0 (by omega : r ≤ j)]
  change (∑ m ∈ Finset.Icc 1 X, ∑ h ∈ Finset.Icc 1 (2 * J), f m h) =
    (g : ℝ) ^ (-s) * ∑ r ∈ Finset.Icc 1 (X / g), ∑ j ∈ Finset.Icc 1 (2 * J), F r j
  rw [Finset.mul_sum]
  trans ∑ r ∈ Finset.Icc 1 (X / g), ∑ h ∈ Finset.Icc 1 (2 * J), f (r * g) h
  · rw [← sum_on_multiples hg (fun m => ∑ h ∈ Finset.Icc 1 (2 * J), f m h)]
    apply Finset.sum_congr rfl
    intro m _
    split_ifs with hm
    · rfl
    · apply Finset.sum_eq_zero
      exact fun _ _ => if_neg (fun h => hm (hgd.trans h.1))
  · exact Finset.sum_congr rfl hrow

def residueError (T s : ℝ) (J X d e : ℕ) : ℝ :=
  let g := Nat.gcd d e
  (g : ℝ) ^ (-s) * ∑ r ∈ Finset.Icc 1 (X / g), ∑ j ∈ Finset.Icc 1 (2 * J),
    (classMark (d / g) (e / g) j r - (g : ℝ) / Nat.lcm d e) * classWeight T s r j

theorem residueError_eq {T : ℝ} (ht : 2 ≤ T) (s : ℝ) {J X d e : ℕ}
    (hx : (X : ℝ) ≤ T * J) (hd : 0 < d) (he : 0 < e) :
    residueError T s J X d e = rawResidue T s J X d e - completeEntry T s J X d e := by
  have h (r : ℕ) : (∑ j ∈ Finset.Icc 1 (2 * J), classWeight T s r j) =
      (r : ℝ) ^ (-s) * pairedMass T J r := by
    unfold classWeight pairedMass
    rw [← Finset.mul_sum, sum_Icc_one]
  rw [rawResidue_scaled ht s hx hd he]
  unfold residueError completeEntry completePower
  dsimp only
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h]
  ring

def residueRows (T σ y : ℝ) (N J X : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
    mellinRealCoeff σ y d * mellinRealCoeff σ y e * residueError T (2 * σ) J X d e

theorem divisorShifts_decomp {T : ℝ} (ht : 2 ≤ T) (σ y : ℝ) (N : ℕ) {J X : ℕ}
    (hx : (X : ℝ) ≤ T * J) :
    divisorShifts T σ y N J X = principalRows T σ y N J X + residueRows T σ y N J X := by
  rw [divisorShifts_expand, principalRows, residueRows, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  rw [residueError_eq ht _ hx (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp he).1]
  ring

def movingResidueRows (T : ℝ) (k : ℕ) : ℝ :=
  let N := movingLength T k
  residueRows T (movingSigma T k) (movingScale T k) N (9 * N) (eulerProductCut T N)

/-- The entire signed difference sum is bounded above by the centered
residue discrepancies plus an error of the target order. -/
theorem shiftDifferences_le_residueRows {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      shiftDifferences T k ≤ movingResidueRows T k +
        (163 * (8 * Real.exp 2 + 8) + 34) * Real.exp (-2 * (k : ℝ)) := by
  filter_upwards [eventually_ge_atTop (8 : ℝ), movingSharp_lengths hB, principalRows_uniform hB,
    movingDivisorShifts_error hB, movingBandDiagonal_bound hB] with T ht hl hp he hd
  intro k hk hb
  have h2 : 2 ≤ T := by linarith
  have ht0 : 0 < T := by linarith
  obtain ⟨_, _, _, _, _, _, hx⟩ := hl k hk hb
  have hdec : movingDivisorShifts T k = movingPrincipalRows T k + movingResidueRows T k :=
    divisorShifts_decomp h2 _ _ _ hx
  have h := (hd k hk hb).2
  unfold movingBandDiagonal at h
  have hs : (∑ n ∈ movingBandSet T k, ‖movingBandCoeff T k n‖ ^ 2) ≤
      2 * (4 * Real.exp 2 + 4) * Real.exp (-2 * (k : ℝ)) := by
    apply le_of_mul_le_mul_left _ ht0
    linarith only [h]
  linarith only [hs, (shiftConstant_bounds h2 k).1, linearShifts_split T k,
    hdec, hp k hk hb, (abs_le.mp (he k hk hb)).2]

end RiemannResearch.Analysis.ConreyBaluyot
