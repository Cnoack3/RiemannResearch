/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.GLSSZeroCounts
import RiemannResearch.Analysis.ActualPrimeGapBlockCounts
import RiemannResearch.Analysis.MontgomeryLocalMass
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.Analysis.ActualZeroCountUpper

/-!
# The zero bin in Part II of Goldston–Lee–Schettler–Suriajaya

The half-open bins, analytic multiplicities and lower height cutoff follow
equations (1.9)–(1.11) of https://arxiv.org/abs/2507.06823. For interior bins
the surrounding cutoff on the ordinate difference is redundant. The central
bin contains every equal-height ordered pair above the lower cutoff. The exact
finite identity keeps both the unequal-height pairs and the low-height ties.
The local Cauchy row gives a sufficient vanishing bound for the latter.
-/

noncomputable section
open Filter Set Asymptotics Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GLSSAlternative

open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open MontgomeryPositiveGap MontgomeryLocalMass MontgomeryPoisson

def lowerHeight (T : ℝ) : ℝ := T / (Real.log T)^2

private def inBin (T c : ℝ) (i j : Copies T) : Prop :=
  lowerHeight T < copyOrdinate T i ∧ lowerHeight T < copyOrdinate T j ∧
    (copyOrdinate T i - copyOrdinate T j) * unfoldingScale T ∈ Ioc (c-1/4) (c+1/4)

open scoped Classical in
def pairBinCount (T c : ℝ) : ℕ :=
  ∑ i : Copies T, ∑ j : Copies T, if inBin T c i j then 1 else 0

def pairBinDensity (T c : ℝ) : ℝ :=
  (pairBinCount T c : ℝ) / (T * Real.log T / (2 * Real.pi))

open scoped Classical in
def lowHeightCollision (T : ℝ) : ℕ :=
  ∑ i : Copies T, ∑ j : Copies T,
    if copyOrdinate T i ≤ lowerHeight T ∧ copyOrdinate T i = copyOrdinate T j then 1 else 0

open scoped Classical in
def unequalZeroBinCount (T : ℝ) : ℕ :=
  ∑ i : Copies T, ∑ j : Copies T,
    if inBin T 0 i j ∧ copyOrdinate T i ≠ copyOrdinate T j then 1 else 0

/-- Restoring low-height ties and subtracting unequal heights in the bin
recovers the full horizontal collision count. -/
theorem zeroBin_collision_identity (T : ℝ) :
    pairBinCount T 0 + lowHeightCollision T = actualCollision T + unequalZeroBinCount T := by
  classical
  unfold pairBinCount lowHeightCollision actualCollision occurrenceCollision unequalZeroBinCount
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : copyOrdinate T i = copyOrdinate T j
  · by_cases h : copyOrdinate T j ≤ lowerHeight T
    · simp [inBin, he, h, not_lt.mpr h]
    · have hh := lt_of_not_ge h
      norm_num [inBin, he, h, hh, Set.mem_Ioc]
  · by_cases h : inBin T 0 i j <;> simp [h, he]

private theorem lowLabels_card (T b : ℝ) :
    ((Finset.univ : Finset (Copies T)).filter (fun i => copyOrdinate T i ≤ b)).card =
      Ncount 0 (min T b) := by
  classical
  rw [← cutoffPrefixCount_eq T b, Finset.card_filter, Finset.card_filter]
  exact (cutoffOrdinate_sum T (fun x => if x ≤ b then (1 : ℕ) else 0)).symm

private theorem lowHeightCollision_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 ≤ T →
      (lowHeightCollision T : ℝ) ≤ (Ncount 0 (min T (lowerHeight T)) : ℝ) *
        (C * Real.log (T+3)) := by
  classical
  obtain ⟨C,hC,hrow⟩ := exists_actual_cauchy_row_bound
  refine ⟨C,hC,?_⟩
  intro T hT
  unfold lowHeightCollision
  push_cast
  calc
    _ ≤ ∑ i : Copies T, if copyOrdinate T i ≤ lowerHeight T then C * Real.log (T+3) else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : copyOrdinate T i ≤ lowerHeight T
      · simp only [h, true_and, if_true, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        apply le_trans _ (hrow T hT (copyOrdinate T i))
        apply Finset.sum_le_sum
        intro j _
        by_cases e : copyOrdinate T i = copyOrdinate T j
        · simp [e, cauchyWeight]
        · simpa [e] using cauchyWeight_nonneg (copyOrdinate T i - copyOrdinate T j)
      · simp [h]
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, lowLabels_card]

/-- Unconditionally the contribution of ties below the paper's cutoff
is at most a constant divided by log T after the TL normalization. -/
theorem eventually_lowHeightCollision_le :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      (lowHeightCollision T : ℝ) / (T * Real.log T / (2 * Real.pi)) ≤ C / Real.log T := by
  obtain ⟨A,hA,hcount⟩ := exists_count_le_height_log
  obtain ⟨B,hB,hrow⟩ := lowHeightCollision_bound
  have hratio : Tendsto (fun T : ℝ => (Real.log T)^2 / T) atTop (𝓝 0) := by
    apply ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp Real.tendsto_log_atTop).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
    simp [Real.exp_neg, Real.exp_log ht, div_eq_mul_inv]
  refine ⟨4 * Real.pi * A * B, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hratio.eventually_le_const (by norm_num : (0 : ℝ) < 1/9)] with T ht hL hr
  have ht0 : 0 < T := by linarith
  have hl : 0 < Real.log T := zero_lt_one.trans_le hL
  have hs9 : 9 ≤ lowerHeight T := by
    apply (le_div_iff₀ (sq_pos_of_pos hl)).2
    have h := (div_le_iff₀ ht0).1 hr
    linarith
  have hs : lowerHeight T ≤ T := by
    apply (div_le_iff₀ (sq_pos_of_pos hl)).2
    have h1 : (1 : ℝ) ≤ (Real.log T)^2 := by nlinarith [sq_nonneg (Real.log T - 1)]
    simpa using mul_le_mul_of_nonneg_left h1 ht0.le
  have hs0 : 0 < lowerHeight T := by linarith
  have hn := (hcount (lowerHeight T) hs9).trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log hs0 hs) (mul_nonneg hA.le hs0.le))
  have hh : Real.log (T+3) ≤ 2 * Real.log T := by
    calc
      _ ≤ Real.log (T*T) := Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (T-3)])
      _ = _ := by rw [Real.log_mul ht0.ne' ht0.ne']; ring
  have hb := hrow T ht0.le
  rw [min_eq_right hs] at hb
  have hV : 0 < T * Real.log T / (2 * Real.pi) := by positivity
  calc
    _ ≤ (A * lowerHeight T * Real.log T) * (B * (2 * Real.log T)) /
        (T * Real.log T / (2 * Real.pi)) := by
      apply div_le_div_of_nonneg_right _ hV.le
      exact hb.trans (mul_le_mul hn (mul_le_mul_of_nonneg_left hh hB.le)
        (mul_nonneg hB.le (Real.log_nonneg (by linarith))) (by positivity))
    _ = _ := by unfold lowerHeight; field_simp [ht0.ne', hl.ne', Real.pi_ne_zero]; ring

/-- The central-bin limit alone implies HMH. AH-Pairs is needed in the paper
to establish the input by its alternative spacing model. -/
theorem glss_counts_of_zeroBin_tendsto (hzero : Tendsto (fun T => pairBinDensity T 0) atTop (𝓝 1)) :
    GLSSCountAsymptotics := by
  let V := fun T : ℝ => T * Real.log T / (2 * Real.pi)
  have hv : ∀ᶠ T : ℝ in atTop, 0 < V T := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T h
    exact div_pos (mul_pos (zero_lt_one.trans h) (Real.log_pos h)) (by positivity)
  obtain ⟨C,_,hb⟩ := eventually_lowHeightCollision_le
  have hlim : Tendsto (fun T : ℝ => C / Real.log T) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul C
  have hlow : Tendsto (fun T : ℝ => (lowHeightCollision T : ℝ) / V T) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (hv.mono fun T h => div_nonneg (Nat.cast_nonneg _) h.le) hb
  have hc : Tendsto (fun T : ℝ => (actualCollision T : ℝ) / V T) atTop (𝓝 1) := by
    have hu := hzero.add hlow
    rw [add_zero] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_count_div_mainTerm hu
    · filter_upwards [hv] with T h
      have hn : Ncount 0 T ≤ actualCollision T := by
        rw [actualCollision_eq_count_add_excess]
        omega
      exact div_le_div_of_nonneg_right (by exact_mod_cast hn) h.le
    · filter_upwards [hv] with T h
      change (actualCollision T : ℝ) / V T ≤ (pairBinCount T 0 : ℝ) / V T + (lowHeightCollision T : ℝ) / V T
      rw [← add_div]
      have he := zeroBin_collision_identity T
      have hn : actualCollision T ≤ pairBinCount T 0 + lowHeightCollision T := by omega
      exact div_le_div_of_nonneg_right (by exact_mod_cast hn) h.le
  have hcounts : (fun T : ℝ => (Ncount 0 T : ℝ)) ~[atTop] V :=
    isEquivalent_of_tendsto_one tendsto_count_div_mainTerm
  have hcol : (fun T : ℝ => (actualCollision T : ℝ)) ~[atTop] V := isEquivalent_of_tendsto_one hc
  apply glss_counts_of_horizontal_multiplicity
  simpa only [actualCollision_eq_sum_multiplicity_sq, Nat.cast_sum, Nat.cast_pow] using
    hcol.trans hcounts.symm

/--
info: 'RiemannResearch.Analysis.GLSSAlternative.glss_counts_of_zeroBin_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms glss_counts_of_zeroBin_tendsto

end RiemannResearch.Analysis.GLSSAlternative
