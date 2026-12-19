/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinRootScreen
import RiemannResearch.Analysis.OneSidedTwin
import RiemannResearch.Analysis.OneOrdinateTwinCriterion
import RiemannResearch.Analysis.PrimeWordSampling
import RiemannResearch.Analysis.PrimeWordTowerMoments
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Polynomial recovery without thresholding the root reading

Use the upper half of the binomial expansion algebraically. The input
may lie outside [0,1]. With 2k+1 factors and 2^k ≥ X, the aggregate
error on prime rows is at most 2 / X² at a common cutoff under RH.
This does not bound the signed credit from below.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset Zeta23
namespace RiemannResearch.Analysis.OneOrdinate
open PrimeWordSampling

def rootVote (k : ℕ) (z : ℝ) : ℝ :=
  ∑ j ∈ (range (2*k+1+1)).filter (fun j => k < j),
    z^j * (1-z)^(2*k+1-j) * ((2*k+1).choose j : ℝ)

private theorem small_leg {u v : ℝ} {i j k : ℕ} (hi : k ≤ i) (hj : j ≤ k)
    (hu : |u| ≤ 1 / 64) (hv : |v| ≤ 2) :
    |u^i * v^j| ≤ (1 / 32 : ℝ)^k := by
  rw [abs_mul, abs_pow, abs_pow, show (1 / 32 : ℝ) = 1 / 64 * 2 by norm_num, mul_pow]
  exact mul_le_mul
    ((pow_le_pow_left₀ (abs_nonneg u) hu i).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hi))
    ((pow_le_pow_left₀ (abs_nonneg v) hv j).trans
      (pow_le_pow_right₀ (by norm_num) hj)) (by positivity) (by positivity)

/-- Exact signed complementary tail, including endpoint overshoot. -/
theorem rootVote_split (k : ℕ) (z : ℝ) :
    rootVote k z - 1 =
      -(∑ j ∈ (range (2*k+1+1)).filter (fun j => ¬ k < j),
        z^j * (1-z)^(2*k+1-j) * ((2*k+1).choose j : ℝ)) := by
  unfold rootVote
  have h := sum_filter_add_sum_filter_not (range (2*k+1+1)) (fun j => k < j)
    (fun j => z^j * (1-z)^(2*k+1-j) * ((2*k+1).choose j : ℝ))
  rw [← add_pow, show z + (1-z) = 1 by ring, one_pow] at h
  linarith only [h]

private theorem vote_tail (k : ℕ) (z : ℝ) (S : Finset ℕ)
    (h : ∀ j ∈ S, |z^j * (1-z)^(2*k+1-j)| ≤ (1 / 32 : ℝ)^k)
    (hs : S ⊆ range (2*k+1+1)) :
    |∑ j ∈ S, z^j * (1-z)^(2*k+1-j) * ((2*k+1).choose j : ℝ)| ≤
      2 * (1 / 8 : ℝ)^k := by
  have hc : (∑ j ∈ range (2*k+1+1), ((2*k+1).choose j : ℝ)) = 2^(2*k+1) := by
    simpa only [one_pow, one_mul, one_add_one_eq_two] using
      (add_pow (1 : ℝ) 1 (2*k+1)).symm
  calc
    _ ≤ ∑ j ∈ S, (1 / 32 : ℝ)^k * ((2*k+1).choose j : ℝ) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro j hj
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ((2*k+1).choose j))]
      exact mul_le_mul_of_nonneg_right (h j hj) (Nat.cast_nonneg _)
    _ ≤ ∑ j ∈ range (2*k+1+1), (1 / 32 : ℝ)^k * ((2*k+1).choose j : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
    _ = _ := by
      rw [← mul_sum, hc, pow_succ, pow_mul, ← mul_assoc, ← mul_pow,
        show (1 / 32 : ℝ) * 2^2 = 1 / 8 by norm_num, mul_comm]

theorem rootVote_error (k n : ℕ) (z : ℝ) (hz : |z - primeBit n| ≤ 1 / 64) :
    |rootVote k z - primeBit n| ≤ 2 * (1 / 8 : ℝ)^k := by
  by_cases hn : n.Prime
  · rw [primeBit, if_pos hn] at hz ⊢
    rw [rootVote_split, abs_neg]
    refine vote_tail _ _ _ ?_ (filter_subset _ _)
    intro j hj
    have h := (mem_filter.mp hj).2
    rw [mul_comm]
    exact small_leg (by omega) (by omega) (by rw [abs_sub_comm]; exact hz)
      (by apply abs_le.mpr; constructor <;> linarith [abs_le.mp hz])
  · rw [primeBit, if_neg hn, sub_zero] at hz ⊢
    unfold rootVote
    refine vote_tail _ _ _ ?_ (filter_subset _ _)
    intro j hj
    have h := (mem_filter.mp hj).2
    exact small_leg (by omega) (by omega) hz
      (by apply abs_le.mpr; constructor <;> linarith [abs_le.mp hz])

def voteRow (H : ℝ) (k p : ℕ) :=
  rootVote k (towerReading (spectralRoots H) (p + 2))

/-- One height for every occurrence. The degree parameter is free above
the binary size threshold. Both the cost and the opposite error are paid. -/
theorem spectral_vote_budget (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ H : ℝ, 3 * (X : ℝ) ≤ H →
      C * X * (1 + Real.log (Real.log (3 * X))) ≤ H →
      Real.log (H + 3) ≤ 4 * Real.log X → ∀ k : ℕ, X ≤ 2^k →
      (X : ℝ)^2 * (cost X (voteRow H k) +
        ∑ p ∈ primeRows X, max (primeBit (p+2) - voteRow H k p) 0) ≤ 2 := by
  obtain ⟨C,hC,h⟩ := spectral_roots_budget rh (show (0:ℝ) < 1 / 64 by norm_num)
  refine ⟨C,hC,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 2]
    with X hs hx
  intro H hHX hb hl k hk
  have hw : window X = Ioc X (2 * X) := by
    rw [window, Nat.floor_natCast, show 2 * (X : ℝ) = ((2 * X : ℕ) : ℝ) by norm_cast,
      Nat.floor_natCast]
  have hcard : ((primeRows X).card : ℝ) ≤ (X : ℝ) := by
    have hh : (primeRows X).card ≤ (window X).card := card_filter_le _ _
    rw [hw, Nat.card_Ioc] at hh
    exact_mod_cast (show (primeRows X).card ≤ X by omega)
  have hrow (p : ℕ) (hp : p ∈ primeRows X) :
      |voteRow H k p - primeBit (p+2)| ≤ 2 * (1 / 8 : ℝ)^k := by
    have hm := (mem_filter.mp hp).1
    rw [hw] at hm
    obtain ⟨ha,hu⟩ := mem_Ioc.mp hm
    have hd : 1 ≤ towerDepth (p + 2) :=
      Nat.le_log_of_pow_le (by decide) (by rw [pow_one]; omega)
    apply rootVote_error
    exact towerError hd (by omega) _ (hs H hHX hb hl (p + 2)
      (by exact_mod_cast (show X ≤ p + 2 by omega))
      (by exact_mod_cast (show p + 2 ≤ 3 * X by omega)))
  have hxk : (X : ℝ) ≤ 2^k := by exact_mod_cast hk
  rw [cost, ← sum_add_distrib]
  calc
    _ ≤ (X : ℝ)^2 * ∑ _p ∈ primeRows X, 2 * (1 / 8 : ℝ)^k := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (sq_nonneg _)
      intro p hp
      unfold excess
      refine le_trans (le_of_eq ?_) (hrow p hp)
      rcases le_total (voteRow H k p) (primeBit (p+2)) with hle|hle
      · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle),
          abs_of_nonpos (sub_nonpos.mpr hle)]
        ring
      · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle),
          abs_of_nonneg (sub_nonneg.mpr hle), add_zero]
    _ ≤ ((2 : ℝ)^k)^2 * (2^k * (2 * (1 / 8 : ℝ)^k)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hxk 2)
        (mul_le_mul_of_nonneg_right (hcard.trans hxk) (by positivity))
        (by positivity) (by positivity)
    _ = 2 := by
      calc
        _ = 2 * ((2 : ℝ)^3 * (1 / 8))^k := by
          rw [mul_pow, ← pow_mul (2 : ℝ) 3 k, Nat.mul_comm 3 k, pow_mul]
          ring
        _ = 2 := by norm_num

/-- A frequently strict polynomial-credit crossing at one admissible common
height per dyadic block forces actual twins. The value 2 is exactly the
aggregate two-sided reconstruction budget; no positivity, simplicity, GUE,
or ratios estimate is used to manufacture the crossing. -/
theorem twins_of_spectral_vote_crossing (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : ℕ → ℝ) (k : ℕ → ℕ),
      (∀ᶠ X : ℕ in atTop,
        3 * (X : ℝ) ≤ H X ∧
        C * X * (1 + Real.log (Real.log (3 * X))) ≤ H X ∧
        Real.log (H X + 3) ≤ 4 * Real.log X ∧ X ≤ 2 ^ k X) →
      (∃ᶠ X : ℕ in atTop,
        2 < (X : ℝ)^2 * credit X (voteRow (H X) (k X))) →
      ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p+2).Prime := by
  obtain ⟨C,hC,hbudget⟩ := spectral_vote_budget rh
  refine ⟨C,hC,?_⟩
  intro H k hadm hcross
  have hsurplus : ∃ᶠ X : ℕ in atTop,
      cost X (voteRow (H X) (k X)) < credit X (voteRow (H X) (k X)) := by
    apply (hcross.and_eventually ((hbudget.and hadm).and
      (eventually_ge_atTop 2))).mono
    intro X hx
    obtain ⟨hcross,⟨hbudget,hadm⟩,hX⟩ := hx
    have hb := hbudget (H X) hadm.1 hadm.2.1 hadm.2.2.1 (k X) hadm.2.2.2
    have hneg : 0 ≤ ∑ p ∈ primeRows X,
        max (primeBit (p+2) - voteRow (H X) (k X) p) 0 :=
      sum_nonneg fun _ _ => le_max_right _ _
    have hsquare : 0 < (X : ℝ)^2 :=
      sq_pos_of_pos (by exact_mod_cast (show 0 < X by omega))
    have hcost : (X : ℝ)^2 * cost X (voteRow (H X) (k X)) ≤ 2 := by
      nlinarith [mul_nonneg hsquare.le hneg]
    nlinarith
  intro N
  obtain ⟨X,hsc,hXN⟩ := (hsurplus.and_eventually (eventually_ge_atTop N)).exists
  have ht := sub_pos.mpr hsc
  rw [surplus_exact] at ht
  by_contra hn
  apply (not_le.mpr ht)
  apply sum_nonpos
  intro p hp
  obtain ⟨hw,hp'⟩ := mem_filter.mp hp
  have hpX : X < p := by
    simpa [window, Nat.floor_natCast] using (mem_Ioc.mp hw).1
  have hg : N < p := lt_of_le_of_lt hXN hpX
  have hq : ¬ (p+2).Prime := fun hq => hn ⟨p,hg,hp',hq⟩
  exact (min_le_right _ _).trans (by simp [primeBit,hq])

/--
info: 'RiemannResearch.Analysis.OneOrdinate.twins_of_spectral_vote_crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twins_of_spectral_vote_crossing

/--
info: 'RiemannResearch.Analysis.OneOrdinate.spectral_vote_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms spectral_vote_budget

end RiemannResearch.Analysis.OneOrdinate
