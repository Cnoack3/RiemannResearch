/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.ActualPrimeChronologicalJointLaw
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.MicroscopicDyadicMoments
import RiemannResearch.Analysis.MicroscopicRankCover
import RiemannResearch.Analysis.MontgomeryPolynomialRankTail
import RiemannResearch.Analysis.UnfoldedBlockCompactness
import RiemannResearch.Analysis.ZeroDPPCollisionLoss
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A lower bound on the clipped first moment of actual gaps

Source: nontriviality of the Compact Orbit critical three-prime limits.
A block of D gaps either spans more than one unfolded unit, or contributes
one ordered pair beyond rank D-1. The end loss is D+2 starts.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualInfinitePrimeTorus
open ActualZeroOrdinate MicroscopicRankCover VerticalDisk ZeroDPPCollisionLoss

def scaledGap (T : ℝ) (j : ℕ) : ℝ :=
  Real.log T / (2 * Real.pi) * cutoffGap T j

theorem scaledGap_nonneg {T : ℝ} (ht : 1 ≤ T) (j : ℕ) : 0 ≤ scaledGap T j :=
  mul_nonneg (div_nonneg (Real.log_nonneg ht) (by positivity)) (cutoffGap_nonneg T j)

private theorem clip_lower (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (D : ℕ)
    (h : 1 ≤ ∑ i ∈ Finset.range D, f i) :
    1 ≤ ∑ i ∈ Finset.range D, min 1 (f i) := by
  by_cases hx : ∀ i ∈ Finset.range D, f i ≤ 1
  · exact h.trans_eq (Finset.sum_congr rfl (fun i hi => (min_eq_right (hx i hi)).symm))
  push Not at hx
  obtain ⟨i,hi,hu⟩ := hx
  exact (min_eq_left hu.le).symm.le.trans (Finset.single_le_sum
    (f := fun j => min 1 (f j)) (fun j _ => le_min zero_le_one (hf j)) hi)

private theorem shifted_mass (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i)
    (n m D : ℕ) (h : n + D ≤ m) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range D, g (i + j) ≤
      D * ∑ i ∈ Finset.range m, g i := by
  rw [Finset.sum_comm]
  have hs (j : ℕ) (hj : j ∈ Finset.range D) :
      ∑ i ∈ Finset.range n, g (i + j) ≤ ∑ i ∈ Finset.range m, g i := by
    have hj' := Finset.mem_range.mp hj
    have hb : ∑ i ∈ Finset.range (j + n), g i ≤ ∑ i ∈ Finset.range m, g i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun i _ _ => hg i)
    rw [Finset.sum_range_add] at hb
    simpa only [Nat.add_comm j] using
      (le_add_of_nonneg_left (Finset.sum_nonneg (s := Finset.range j)
        (fun i _ => hg i))).trans hb
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
    (Finset.sum_le_sum hs)

/-- The two costs are the clipped mass on valid starts and the exact
ordered pair count above the rank cutoff. -/
theorem clipped_gap_cover {T : ℝ} (ht : 1 < T) {D : ℕ} (hd : 0 < D)
    (hn : D + 2 ≤ Ncount 0 T) :
    ((Ncount 0 T - (D + 2) : ℕ) : ℝ) ≤
      D * (∑ i ∈ Finset.range (Ncount 0 T - 2), min 1 (scaledGap T i)) +
      rankTailCount (Ncount 0 T) (D - 1) (cutoffOrdinate T)
        (1 / (Real.log T / (2 * Real.pi))) := by
  let N := Ncount 0 T
  let n := N - (D + 2)
  let L := Real.log T / (2 * Real.pi)
  let x := cutoffOrdinate T
  let g := fun i => min 1 (scaledGap T i)
  let a := fun i j => if i + (D - 1) < j ∧ x j - x i ≤ 1 / L then (1 : ℝ) else 0
  have hl : 0 < L := div_pos (Real.log_pos ht) (by positivity)
  have hg (i : ℕ) : 0 ≤ g i := le_min zero_le_one (scaledGap_nonneg ht.le i)
  have ha (i j : ℕ) : 0 ≤ a i j := by unfold a; split <;> norm_num
  have hb (i : ℕ) : 0 ≤ ∑ j ∈ Finset.range N, a i j := Finset.sum_nonneg fun j _ => ha i j
  have hrow (i : ℕ) (hi : i ∈ Finset.range n) :
      1 ≤ (∑ j ∈ Finset.range D, g (i + j)) + ∑ j ∈ Finset.range N, a i j := by
    have hi' := Finset.mem_range.mp hi
    by_cases h : x (i + D) - x i ≤ 1 / L
    · have hmem : i + D ∈ Finset.range N := Finset.mem_range.mpr (by unfold n at hi'; omega)
      have he : a i (i + D) = 1 := if_pos ⟨by omega, h⟩
      exact he.symm.le.trans ((Finset.single_le_sum (fun j _ => ha i j) hmem).trans
        (le_add_of_nonneg_left (Finset.sum_nonneg (fun j _ => hg (i + j)))))
    · refine le_add_of_le_of_nonneg (clip_lower (fun j => scaledGap T (i + j))
        (fun j => scaledGap_nonneg ht.le _) D ?_) (hb i)
      have ht' := (div_lt_iff₀ hl).mp (lt_of_not_ge h)
      simp only [scaledGap, ← Finset.mul_sum]
      have he : ∑ j ∈ Finset.range D, cutoffGap T (i + j) = x (i + D) - x i := by
        simpa only [x, cutoffGap, Nat.add_assoc, Nat.add_zero] using
          Finset.sum_range_sub (fun j => cutoffOrdinate T (i + j)) D
      rw [he, mul_comm]
      exact ht'.le
  have he := Finset.sum_le_sum hrow
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at he
  change D + 2 ≤ N at hn
  exact he.trans (add_le_add (shifted_mass g hg n (N - 2) D (by unfold n; omega))
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (show n ≤ N by unfold n; omega))
      (fun i _ _ => hb i)))

theorem eventual_normalizer_upper :
    ∀ᶠ T : ℝ in atTop, normalizer T ≤ 2 * (Ncount 0 T : ℝ) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    tendsto_count_div_mainTerm.eventually_const_lt (by norm_num : (1 : ℝ)/2 < 1)] with T ht h
  have hl := Real.log_pos ht
  have hp := zero_lt_one.trans ht
  have h' := (lt_div_iff₀ (by positivity : 0 < T * Real.log T / (2 * Real.pi))).mp h
  unfold normalizer
  linarith only [h']

/-- A fixed positive fraction of clipped gap mass, with no spacing or
simplicity assumption. The scale is common to all ordinates up to T. -/
theorem clipped_gap_mass :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ T : ℝ in atTop,
      4 * δ * (Ncount 0 T : ℝ) ≤
        ∑ i ∈ Finset.range (Ncount 0 T - 2), min 1 (scaledGap T i) := by
  obtain ⟨C,hc,h⟩ := eventually_rankTail_le_power (Q := 1) zero_lt_one 1
    (rank_window_moments (by norm_num) 1)
  obtain ⟨J,hj⟩ := exists_nat_gt (8 * C)
  have hjp : (0 : ℝ) < J := by linarith only [hc, hj]
  have hj' : 0 < J := by exact_mod_cast hjp
  let D := J + 1
  have hd : 0 < D := Nat.succ_pos J
  have hd' : (1 : ℝ) ≤ D := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < D := zero_lt_one.trans_le hd'
  refine ⟨1 / (8 * D), by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith), ?_⟩
  have hv := validFraction_fixed_limit (D + 2)
  filter_upwards [h, hv.eventually_const_lt (by norm_num : (3 : ℝ)/4 < 1),
    valid_eventually (fun _ => D + 2) hv, eventual_normalizer_upper,
    eventually_gt_atTop (1 : ℝ), eventually_count_pos] with T hT hfrac hn hnorm ht hN
  have hn' : D + 2 ≤ Ncount 0 T := by omega
  have hcount : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hN
  have hh := (lt_div_iff₀ hcount).mp hfrac
  have htail := hT J hj'
  rw [actualRankTail, one_mul, pow_one] at htail
  have hp : 0 < normalizer T := by
    have hl := Real.log_pos ht
    have ht0 := zero_lt_one.trans ht
    unfold normalizer
    positivity
  have hu := (div_le_iff₀ hp).mp (htail.trans
    ((div_le_iff₀ hjp).mpr (by linarith only [hj]) : C / J ≤ 1 / 8))
  have hb := clipped_gap_cover ht hd hn'
  rw [show D - 1 = J by unfold D; omega] at hb
  apply le_of_mul_le_mul_left _ hd0
  rw [show (D : ℝ) * (4 * (1 / (8 * (D : ℝ))) * (Ncount 0 T : ℝ)) =
    (Ncount 0 T : ℝ) / 2 by field_simp; ring]
  linarith only [hh, hu, hb, hnorm]

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.clipped_gap_cover'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms clipped_gap_cover

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.clipped_gap_mass'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms clipped_gap_mass

end RiemannResearch.Analysis.ActualInfinitePrimeTorus
