/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinForwardFilter
import RiemannResearch.Analysis.OneSidedTwin
import RiemannResearch.Analysis.OneOrdinateTwinCriterion
import RiemannResearch.Analysis.FMZSievedBands
import RiemannResearch.Analysis.FMZBandReconstruction
import RiemannResearch.Analysis.FMZDistinctComparison
import RiemannResearch.Analysis.FMZTwinFrequencies
import RiemannResearch.Analysis.PrimeWordTowerMoments
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import RiemannResearch.Analysis.FMZSparseLag
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# One-sided error from actual masked ordinate readings

Use the sieved Landau estimate in FMZSievedBands and the single-prime
marginal in FMZDistinctComparison. No second primality test is used to
evaluate the proxy cost. All bounds precede any assumption of positivity.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.OneOrdinate
open PrimeWordSampling FMZSampling MobiusScreen

def partnerRead (H : ℝ) (p : ℕ) := FMZBands.reading H (p + 2)

def proxyExcess (X : ℕ) (H : ℝ) (y : ℕ → ℝ) :=
  ∑ p ∈ primeRows X, max (y p - partnerRead H p) 0

def heightRatio (X : ℕ) (H : ℝ) :=
  (X : ℝ) ^ 2 * (1 + Real.log (Real.log (3 * X))) / (H * Real.log X)

/-- Positive and negative parts of the raw row error, before any cancellation. -/
theorem partner_split (X : ℕ) (H : ℝ) :
    (∑ p ∈ primeRows X, |partnerRead H p - primeBit (p + 2)|) =
      cost X (partnerRead H) +
        ∑ p ∈ primeRows X, max (primeBit (p + 2) - partnerRead H p) 0 := by
  rw [cost, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  unfold excess
  rcases le_total (primeBit (p + 2)) (partnerRead H p) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr h),
      max_eq_right (sub_nonpos.mpr h), add_zero]
  · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr h),
      max_eq_left (sub_nonneg.mpr h), zero_add, neg_sub]

theorem proxy_excess_error (X : ℕ) (H : ℝ) (y : ℕ → ℝ) :
    |cost X y - proxyExcess X H y| ≤
      ∑ p ∈ primeRows X, |partnerRead H p - primeBit (p + 2)| := by
  rw [cost, proxyExcess, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro p _
  unfold excess
  let a := y p - primeBit (p + 2)
  let b := y p - partnerRead H p
  change |max a 0 - max b 0| ≤ _
  rw [show partnerRead H p - primeBit (p + 2) = a - b by unfold a b; ring]
  apply abs_le.mpr
  constructor
  · have h : max b 0 ≤ max a 0 + |a - b| :=
      max_le (by linarith only [le_max_left a (0 : ℝ), neg_le_abs (a - b)])
        (add_nonneg (le_max_right _ _) (abs_nonneg _))
    linarith only [h]
  · have h : max a 0 ≤ max b 0 + |a - b| :=
      max_le (by linarith only [le_max_left b (0 : ℝ), le_abs_self (a - b)])
        (add_nonneg (le_max_right _ _) (abs_nonneg _))
    linarith only [h]

private theorem window_block (X : ℕ) : window X = block X := by
  unfold window block
  rw [Nat.floor_natCast, show 2 * (X : ℝ) = ((2 * X : ℕ) : ℝ) by norm_cast,
    Nat.floor_natCast]

private theorem primeRows_bound {X : ℕ} (hX : 2 ≤ X) :
    ((primeRows X).card : ℝ) ≤ Real.log 4 * (3 * X) / Real.log X := by
  have h := marginal hX (d := 0) (by decide)
  simpa only [primeRows, window_block, Nat.add_zero, FMZBands.primeBit_sum_card] using h

/-- A single error allowance works simultaneously for every bounded row
error on every subset of the prime starts. -/
theorem sieved_row_budget (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ H : ℝ, 9 ≤ H →
      Real.log (H + 3) ≤ 4 * Real.log X →
      ∃ e : ℝ, 0 ≤ e ∧
        (∀ n : ℕ, X ≤ n → n ≤ 3 * X → |FMZBands.reading H n - primeBit n| ≤ e) ∧
        ((primeRows X).card : ℝ) * e ≤ C * heightRatio X H := by
  obtain ⟨K,hK,h⟩ := FMZBands.sieved_reading rh
  have hl : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨3 * Real.log 4 * K, by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 2] with X hs hx
  intro H ht hlog
  have ht0 : 0 < H := by linarith
  have he (n : ℕ) (hn : X ≤ n) (hu : n ≤ 3 * X) :
      |FMZBands.reading H n - primeBit n| ≤ discrepancy X H K := by
    have hz := hs H (.inr ht) hlog n (by exact_mod_cast hn) (by exact_mod_cast hu)
    rw [← mul_sub, abs_mul, abs_of_pos ht0, mul_comm H] at hz
    exact (le_div_iff₀ ht0).mpr hz
  have hp := (abs_nonneg _).trans (he X le_rfl (by omega))
  refine ⟨_, hp, he, (mul_le_mul_of_nonneg_right (primeRows_bound hx) hp).trans ?_⟩
  apply le_of_eq
  unfold discrepancy heightRatio
  rw [div_mul_div_comm, mul_comm (Real.log X) H, ← mul_div_assoc]
  congr 1
  ring

/-- Uniform even for signed rows chosen using the very same zeros. -/
theorem sieved_partner_error (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ H : ℝ, 9 ≤ H →
      Real.log (H + 3) ≤ 4 * Real.log X →
      (∑ p ∈ primeRows X, |partnerRead H p - primeBit (p + 2)|) ≤ C * heightRatio X H ∧
      (∀ y : ℕ → ℝ, |cost X y - proxyExcess X H y| ≤ C * heightRatio X H) := by
  obtain ⟨C,hC,h⟩ := sieved_row_budget rh
  refine ⟨C,hC,?_⟩
  filter_upwards [h, eventually_ge_atTop 2] with X hs hx
  intro H ht hlog
  obtain ⟨e,_,he,hcard⟩ := hs H ht hlog
  have hab : (∑ p ∈ primeRows X, |partnerRead H p - primeBit (p + 2)|) ≤
      C * heightRatio X H := by
    refine le_trans ?_ hcard
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hp
    have hw := (mem_filter.mp hp).1
    rw [window_block] at hw
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hw
    exact he (p + 2) (by omega) (by omega)
  exact ⟨hab, fun y => (proxy_excess_error X H y).trans hab⟩

/-- Subquadratic heights are allowed. Only the displayed ratio must vanish. -/
theorem partner_cost_zero (rh : RiemannHypothesis) (H : ℕ → ℝ)
    (hh : ∀ᶠ X : ℕ in atTop, 9 ≤ H X ∧ Real.log (H X + 3) ≤ 4 * Real.log X)
    (hr : Tendsto (fun X => heightRatio X (H X)) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => cost X (partnerRead (H X))) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := sieved_partner_error rh
  have ht := hr.const_mul C
  rw [mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [h, hh] with X hs hx
  have hu := (hs (H X) hx.1 hx.2).1
  rw [partner_split] at hu
  have hn : 0 ≤ cost X (partnerRead (H X)) :=
    sum_nonneg fun _ _ => le_max_right _ _
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  refine le_trans (le_add_of_nonneg_right ?_) hu
  exact sum_nonneg fun _ _ => le_max_right _ _

/-- Keep both possible upper endpoints for lag two. -/
def endCut (X : ℕ) (b : ℕ → ℝ) (n : ℕ) := if n ≤ 2 * X + 2 then b n else 0

/-- The allowance is uniform in the retained starts, shift support and
signed coefficients. Only their absolute sum multiplies the error. -/
theorem sieved_forward_error (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ H : ℝ, 9 ≤ H →
      Real.log (H + 3) ≤ 4 * Real.log X →
      ∀ A D : Finset ℕ, A ⊆ primeRows X → ∀ y k : ℕ → ℝ, (∀ p ∈ A, |y p| ≤ 1) →
      |forwardSum A D y k (endCut X (FMZBands.reading H)) -
        forwardSum A D y k (endCut X primeBit)| ≤
        (∑ d ∈ D, |k d|) * (C * heightRatio X H) := by
  obtain ⟨C,hC,h⟩ := sieved_row_budget rh
  refine ⟨C,hC,?_⟩
  filter_upwards [h, eventually_ge_atTop 2] with X hs hx
  intro H ht hlog A D hA y k hy
  obtain ⟨e,he₀,he,hcard⟩ := hs H ht hlog
  have hc : (A.card : ℝ) * e ≤ C * heightRatio X H :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hA) he₀).trans hcard
  have flip (b : ℕ → ℝ) : forwardSum A D y k b =
      ∑ d ∈ D, ∑ p ∈ A, y p * k d * b (p + d) := sum_comm
  rw [flip, flip, ← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro d _
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ A, |k d| * e := by
      apply sum_le_sum
      intro p hp
      rw [← mul_sub, abs_mul, abs_mul]
      have hw := (mem_filter.mp (hA hp)).1
      rw [window_block] at hw
      have hlow := (mem_Ioc.mp hw).1
      have herr : |endCut X (FMZBands.reading H) (p + d) -
          endCut X primeBit (p + d)| ≤ e := by
        unfold endCut
        split
        · exact he _ (by omega) (by omega)
        · simpa using he₀
      exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) (hy p hp)) herr
        (abs_nonneg _) (abs_nonneg _)
    _ = |k d| * ((A.card : ℝ) * e) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (abs_nonneg _)

/--
info: 'RiemannResearch.Analysis.OneOrdinate.sieved_partner_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sieved_partner_error

/--
info: 'RiemannResearch.Analysis.OneOrdinate.partner_cost_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms partner_cost_zero

/--
info: 'RiemannResearch.Analysis.OneOrdinate.sieved_forward_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sieved_forward_error

end RiemannResearch.Analysis.OneOrdinate
