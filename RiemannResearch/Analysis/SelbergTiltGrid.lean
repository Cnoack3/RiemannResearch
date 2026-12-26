/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergTilt
import RiemannResearch.Analysis.FZGridCollision
import RiemannResearch.Analysis.FZDyadicCertificate
import RiemannResearch.Analysis.FZDyadicMoments
import RiemannResearch.Analysis.DyadicCosineScore
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.MontgomeryMiddleFloor
import RiemannResearch.Analysis.MontgomerySignedCesaroTrace
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counting the gain from positive moments beyond the unit band

The lower envelope on [1, 3 / 2] is (11) of Chirre, Gonçalves and de Laat,
https://arxiv.org/abs/1810.08843, citing Goldston, Gonek, Özlük and Snyder.
`BandFloor` records the required triangular averages as an explicit analytic
input. `SelbergTiltTransfer` proves this input from the uniform lower line.
All lags outside the chosen extension are charged as in `FZGridCollision`.
-/

noncomputable section
open Filter Finset Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.SelbergTiltGrid
open ActualZeroOrdinate ActualZeroCollisionCertificate CosineCertificate
open AnnularPairs MontgomeryPrimeTrace MontgomeryPositiveGap

/-- Convert from the asymptotic main term to the actual occurrence count. -/
theorem boundary_of_grid (rh : RiemannHypothesis) {c d : ℝ} (hcd : c < d)
    (hc : ∀ᶠ T : ℝ in atTop, normalizedOrdinateCollision T < c) :
    ∀ᶠ T : ℝ in atTop, ∀ b : ℝ, quadraticSelbergTilt T b 0 < d := by
  have hi : Tendsto copyIntensity atTop (𝓝 1) := tendsto_count_div_mainTerm
  have hp := (hi.const_mul d).eventually_const_lt (show c < d * 1 by simpa using hcd)
  filter_upwards [hc, hp, eventually_count_pos, eventually_gt_atTop (1 : ℝ)] with T ht hm hn hT b
  rw [quadratic_boundary rh hn]
  have h := ht.trans hm
  change (actualCollision T : ℝ) / unfoldedLength T <
    d * ((Ncount 0 T : ℝ) / unfoldedLength T) at h
  rw [← mul_div_assoc] at h
  exact (div_lt_iff₀ (Nat.cast_pos.mpr hn : 0 < (Ncount 0 T : ℝ))).mpr
    ((div_lt_div_iff_of_pos_right (unfoldedLength_pos hT)).mp h)

/-- For an even grid denominator this gives 3n times the height of the
linear lower envelope at k / n. Only tents supported in [1, 3 / 2] are used. -/
def floorWeight (n k : ℕ) : ℤ := 3 * ((3 * n / 2 - k : ℕ) : ℤ)

def floorValue (n k : ℕ) : ℝ := (floorWeight n k : ℝ) / (3 * (n : ℝ) ^ 3)

/-- Clipping from above asks only for a lower bound up to a vanishing error. -/
def BandFloor (n : ℕ) : Prop :=
  ∀ k : ℕ, n < k → k < 3 * n / 2 →
    Tendsto (fun T => min (gridMoment T (1 / n) k) (floorValue n k))
      atTop (𝓝 (floorValue n k))

def bonus (n : ℕ) (u : List ℤ) (k : ℕ) : ℤ :=
  if n < k ∧ k < 3 * n / 2 then max (remainder n 0 u k) 0 * floorWeight n k else 0

def bonusScore (n : ℕ) (u : List ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => bonusScore n u k + bonus n u k

theorem bonusScore_eq (n m : ℕ) (u : List ℤ) :
    bonusScore n u m = ∑ k ∈ range m, bonus n u k := by
  induction m with
  | zero => simp [bonusScore]
  | succ k ih => rw [bonusScore, ih, sum_range_succ]

def credit (T : ℝ) (n : ℕ) (u : List ℤ) (k : ℕ) : ℝ :=
  gridCredit T n 0 u k +
    if n < k ∧ k < 3 * n / 2 then
      (↑(max (remainder n 0 u k) 0) : ℝ) * min (gridMoment T (1 / n) k) (floorValue n k)
    else 0

theorem credit_le {T : ℝ} (ht : 1 < T) {n : ℕ} (hn : 0 < n) (u : List ℤ) (k : ℕ) :
    credit T n u k ≤ (remainder n 0 u k : ℝ) * gridMoment T (1 / n) k := by
  rw [credit]
  split_ifs with hk
  · rcases le_total (remainder n 0 u k) 0 with h | h
    · rw [max_eq_right h, Int.cast_zero, zero_mul, add_zero]
      exact gridCredit_le ht hn 0 u k
    · simp only [gridCredit, if_neg (not_lt.mpr hk.1.le), min_eq_right h, Int.cast_zero,
        zero_mul, zero_add, max_eq_left h]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by exact_mod_cast h)
  · rw [add_zero]
    exact gridCredit_le ht hn 0 u k

theorem credit_limit (rh : RiemannHypothesis) {n : ℕ} (hn : 0 < n) (hb : BandFloor n)
    (u : List ℤ) (k : ℕ) :
    Tendsto (fun T => credit T n u k) atTop
      (𝓝 (((gain n 0 u k + bonus n u k : ℤ) : ℝ) / (3 * (n : ℝ) ^ 3))) := by
  rw [Int.cast_add, add_div]
  unfold credit
  apply (gridCredit_limit rh hn 0 u k).add
  by_cases hk : n < k ∧ k < 3 * n / 2
  · simp only [bonus, if_pos hk, Int.cast_mul, mul_div_assoc]
    exact (hb k hk.1 hk.2).const_mul _
  · simp only [bonus, if_neg hk, Int.cast_zero, zero_div]
    exact tendsto_const_nhds

/-- Finite bound before taking limits. The unequal-ordinate contribution
is retained in full, even if the high-band input is unavailable. -/
theorem grid_with_remainder {T : ℝ} (ht : 1 < T) {n m : ℕ} (hn : 0 < n)
    (hm : 2 * n ≤ m) (u : List ℤ) (hu : u.length ≤ m) :
    ((u.sum : ℝ) ^ 2 * (1 / (n : ℝ)) ^ 2) * normalizedOrdinateCollision T +
      strictGridEnergy T (1 / n) u ≤ -∑ k ∈ range m, credit T n u k := by
  rw [← gridEnergy_collision_split]
  have hz := dyadic_grid_exact T hn hm 0 u hu
  rw [Int.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul] at hz
  have h := Finset.sum_le_sum (s := range m) fun k _ => credit_le ht hn u k
  linarith only [hz, h]

theorem collision_of_bonus (rh : RiemannHypothesis)
    {n m : ℕ} (hn : 0 < n) (hm : 2 * n ≤ m) (hb : BandFloor n)
    {u : List ℤ} (hu : u.length ≤ m) {c : ℝ}
    (hc : -((score n 0 u m + bonusScore n u m : ℤ) : ℝ) / (3 * (n : ℝ) ^ 3) <
      ((u.sum : ℝ) ^ 2 * (1 / (n : ℝ)) ^ 2) * c) :
    ∀ᶠ T : ℝ in atTop, normalizedOrdinateCollision T < c := by
  have hlim : Tendsto (fun T => ∑ k ∈ range m, credit T n u k) atTop
      (𝓝 (∑ k ∈ range m, ((gain n 0 u k + bonus n u k : ℤ) : ℝ) / (3 * (n : ℝ) ^ 3))) :=
    tendsto_finsetSum _ fun k _ => credit_limit rh hn hb u k
  rw [← Finset.sum_div, ← Int.cast_sum, Finset.sum_add_distrib, ← score_eq, ← bonusScore_eq] at hlim
  rw [neg_div] at hc
  filter_upwards [hlim.neg.eventually_lt_const hc, eventually_gt_atTop (1 : ℝ)] with T hs ht
  have h := lt_of_le_of_lt (grid_with_remainder ht hn hm u hu) hs
  by_contra! hge
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hge (by positivity)).trans
    (le_add_of_nonneg_right (strictGridEnergy_nonneg ht (1 / n) u)))) h

end RiemannResearch.Analysis.SelbergTiltGrid
