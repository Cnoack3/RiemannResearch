/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.FMZSievedBands
import RiemannResearch.Analysis.FMZPrimeRHComparison
import RiemannResearch.Analysis.PrimeSpectrumHeight
import RiemannResearch.Analysis.PrimeWordSampling
import RiemannResearch.Analysis.PrimeWordTowerMoments
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.OneOrdinateTwinCriterion
import RiemannResearch.Analysis.OneSidedTwin
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# A common ordinate cutoff for the integer-root Möbius screen

The first channel uses the unmasked sieved estimate. All proper roots
fit in the square-root range of the same height. No partner primality
test is used to form the tower. Positive screened credit remains open.
-/
set_option autoImplicit false
noncomputable section
open Zeta23 Filter Finset
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.OneOrdinate
open PrimeWordSampling ActualZeroOrdinate GeneralFrequencyFMZ ZeroOrdinate

def spectralRoots (H : ℝ) : ℕ → ℕ → ℝ :=
  rootChannel (fun _ m => spectralScore H m * Real.log m)

/-- At most one integer root contributes in each positive channel. -/
theorem spectral_root_error {H e : ℝ} {A k : ℕ} (ha : 1 < A) (hk : 0 < k)
    (he : 0 ≤ e)
    (h : ∀ m : ℕ, 1 < m → m ≤ A → m ^ k = A → |spectralScore H m - score m| ≤ e) :
    |spectralRoots H A k - towerCenter (towerDepth A) A k| ≤ e * Real.log A := by
  have hl := Real.log_pos (show (1 : ℝ) < A by exact_mod_cast ha)
  rw [← rootChannel_center ha hk, spectralRoots, rootChannel, rootChannel,
    ← sum_sub_distrib]
  let S := (Icc 2 A).filter (fun m => m ^ k = A)
  by_cases hs : S.Nonempty
  · obtain ⟨m,hm⟩ := hs
    obtain ⟨hi,heq⟩ := mem_filter.mp hm
    obtain ⟨hm2,hma⟩ := mem_Icc.mp hi
    rw [sum_eq_single_of_mem m hm]
    · have hlm := Real.log_pos (show (1 : ℝ) < m by exact_mod_cast hm2)
      have hh := mul_le_mul (h m hm2 hma heq)
        (Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < m)) (Nat.cast_le.mpr hma)) hlm.le he
      rw [← abs_of_pos hlm, ← abs_mul, score, sub_mul, div_mul_cancel₀ _ hlm.ne'] at hh
      exact hh
    · intro b hb hne
      exact (hne (Nat.pow_left_injective hk.ne' ((mem_filter.mp hb).2.trans heq.symm))).elim
  · rw [show (Icc 2 A).filter (fun m => m ^ k = A) = ∅ from not_nonempty_iff_eq_empty.mp hs,
      sum_empty, abs_zero]
    exact mul_nonneg he hl.le

private theorem depth_le {A : ℕ} {Y : ℝ} (ha : 1 < A) (hy : 2 ≤ Y)
    (haY : (A : ℝ) ≤ Y ^ 2) : (towerDepth A : ℝ) ≤ 6 * Real.log Y := by
  have hb : (2 : ℝ) ^ towerDepth A ≤ 2 * (A : ℝ) := by
    unfold towerDepth
    exact_mod_cast Nat.pow_log_le_self 2 (show 2 * A ≠ 0 by omega)
  have hu : 2 * (A : ℝ) ≤ Y ^ 3 := by
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hy (sq_nonneg Y)]
  have hh := Real.log_le_log (by positivity) (hb.trans hu)
  rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hh
  have ht : (1:ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (towerDepth A))]

private theorem proper_root_limit (K : ℝ) :
    Tendsto (fun y : ℝ => 6 * Real.log y * (K * Real.log y / y)) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    Real.tendsto_log_atTop).const_mul (6 * K)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  simp only [Function.comp_apply, Real.exp_neg, Real.exp_log hy, div_eq_mul_inv]
  ring

/-- Error allowance before inversion, uniform in the target and height. -/
theorem spectral_roots_budget (rh : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, 3 * X ≤ H →
      C * X * (1 + Real.log (Real.log (3 * X))) ≤ H →
      Real.log (H + 3) ≤ 4 * Real.log X →
      ∀ A : ℕ, X ≤ A → (A : ℝ) ≤ 3 * X →
      (∑ k ∈ Icc 1 (towerDepth A),
        |spectralRoots H A k - towerCenter (towerDepth A) A k|) ≤ ε * Real.log A := by
  obtain ⟨B,hB,hb⟩ := FMZBands.sieved_spectral_score rh
  obtain ⟨K,hK,hk⟩ := spectral_bound
  obtain ⟨U,hU⟩ := eventually_atTop.1
    ((proper_root_limit K).eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨B / (ε / 2), by positivity, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (3 : ℝ), eventually_ge_atTop (U ^ 2)]
    with X hs hx hu
  intro H hHX hbig hlog A hxa hau
  have hH : 9 ≤ H := by linarith
  have hH0 : 0 < H := by linarith
  have ha : 1 < A := by exact_mod_cast (show (1 : ℝ) < A by linarith)
  have hl := Real.log_pos (show (1 : ℝ) < A by linarith)
  let Y := Real.sqrt H
  have hy : 2 ≤ Y := (Real.le_sqrt (by norm_num) hH0.le).mpr (by linarith)
  have hy0 : 0 < Y := by linarith
  have hysq : Y ^ 2 = H := Real.sq_sqrt hH0.le
  have huy : U ≤ Y := by nlinarith
  have hly := Real.log_pos (show 1 < Y by linarith)
  let e := K * Real.log Y / Y
  have he : 0 ≤ e := by unfold e; positivity
  have he' : (towerDepth A : ℝ) * e ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_right (depth_le ha hy (by linarith)) he).trans (hU Y huy).le
  have hfirst : |spectralScore H A - score A| ≤ ε / 2 := by
    have h := hs H (.inr hH) hlog A hxa hau
    rw [← mul_sub, abs_mul, abs_of_pos hH0] at h
    apply le_of_mul_le_mul_left _ hH0
    refine h.trans ?_
    have hh := mul_le_mul_of_nonneg_right hbig (half_pos hε).le
    calc
      _ = B / (ε / 2) * X * (1 + Real.log (Real.log (3 * X))) * (ε / 2) := by
        field_simp
      _ ≤ _ := hh
  have hproper (m : ℕ) (hm : 1 < m) (hmY : (m : ℝ) ≤ Y) :
      |spectralScore H m - score m| ≤ e := by
    have h := hk Y H (by linarith) hysq.ge
      (fun ρ hr => RH_implies_on_line rh (mem_cutoff.mp hr).1) m hm hmY
    apply le_of_mul_le_mul_right _ hH0
    refine h.trans (le_of_eq ?_)
    unfold e
    rw [← hysq]
    field_simp
  have hd : 1 ≤ towerDepth A := Nat.le_log_of_pow_le (by decide) (by rw [pow_one]; omega)
  calc
    _ ≤ ∑ k ∈ Icc 1 (towerDepth A),
        ((if k = 1 then ε / 2 else 0) + e) * Real.log A := by
      apply sum_le_sum
      intro k hmem
      have hpos : 0 < k := (mem_Icc.mp hmem).1
      apply spectral_root_error ha hpos (by split <;> positivity)
      intro m hm _ hmk
      by_cases hone : k = 1
      · rw [if_pos hone]
        rw [hone, pow_one] at hmk
        rw [hmk]
        exact hfirst.trans (le_add_of_nonneg_right he)
      rw [if_neg hone, zero_add]
      have hm2 : m ^ 2 ≤ A := (Nat.pow_le_pow_right (by omega : 0 < m)
        (by omega : 2 ≤ k)).trans_eq hmk
      apply hproper m hm
      exact (Real.le_sqrt (by positivity) hH0.le).mpr
        ((show (m : ℝ) ^ 2 ≤ (A : ℝ) by exact_mod_cast hm2).trans (hau.trans hHX))
    _ ≤ _ := by
      rw [← sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc]
      have hmem : 1 ∈ Icc 1 (towerDepth A) := mem_Icc.mpr ⟨le_rfl,hd⟩
      simp only [Nat.add_sub_cancel, sum_ite_eq', if_pos hmem]
      exact mul_le_mul_of_nonneg_right (by linarith only [he']) hl.le

/-- The actual signed tail is uniformly small. The same cutoff is used for
every root, every exponent and every row. -/
theorem spectral_screen (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ H : ℝ, 3 * (X : ℝ) ≤ H →
      C * X * (1 + Real.log (Real.log (3 * X))) ≤ H →
      Real.log (H + 3) ≤ 4 * Real.log X →
      (∀ p ∈ primeRows X, |signedTail (spectralRoots H) (p + 2)| ≤ 1 / 4) ∧
      (∀ y, leaks X y (spectralRoots H) (1 / 2) = ∅) ∧
      (∀ y, ∀ p ∈ primeRows X, screened y (spectralRoots H) (1 / 2) p =
        max (capRow y p) 0 * primeBit (p + 2)) := by
  obtain ⟨C,hC,h⟩ := spectral_roots_budget rh (show (0:ℝ) < 1 / 4 by norm_num)
  refine ⟨C,hC,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 2]
    with X hs hx
  intro H hHX hb hl
  have htail (p : ℕ) (hp : p ∈ primeRows X) :
      |signedTail (spectralRoots H) (p + 2)| ≤ 1 / 4 := by
    have hw := (mem_filter.mp hp).1
    rw [window, Nat.floor_natCast, show 2 * (X : ℝ) = ((2 * X : ℕ) : ℝ) by norm_cast,
      Nat.floor_natCast] at hw
    obtain ⟨ha,hu⟩ := mem_Ioc.mp hw
    have hd : 1 ≤ towerDepth (p + 2) :=
      Nat.le_log_of_pow_le (by decide) (by rw [pow_one]; omega)
    rw [signedTail_eq _ (by omega : 1 < p + 2)]
    exact towerError hd (by omega) _ (hs H hHX hb hl (p + 2)
      (by exact_mod_cast (show X ≤ p + 2 by omega))
      (by exact_mod_cast (show p + 2 ≤ 3 * X by omega)))
  refine ⟨htail, ?_, ?_⟩
  · intro y
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hrow,_,ht⟩ := mem_filter.mp hp
    linarith only [ht,(abs_le.mp (htail p hrow)).2]
  · intro y p hp
    have he := htail p hp
    rw [signedTail_eq _ (by omega : 1 < p + 2)] at he
    unfold screened
    by_cases hq : (p + 2).Prime
    · rw [primeBit, if_pos hq] at he ⊢
      rw [if_pos (by linarith [abs_le.mp he] :
        1 / 2 < towerReading (spectralRoots H) (p + 2)), mul_one]
    · rw [primeBit, if_neg hq] at he ⊢
      rw [if_neg (by linarith [abs_le.mp he] :
        ¬ 1 / 2 < towerReading (spectralRoots H) (p + 2)), mul_zero]

/--
info: 'RiemannResearch.Analysis.OneOrdinate.spectral_screen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms spectral_screen

end RiemannResearch.Analysis.OneOrdinate
