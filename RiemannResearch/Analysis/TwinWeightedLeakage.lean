/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinPowerLeakage
import RiemannResearch.Analysis.OneSidedTwin
import RiemannResearch.Analysis.OneOrdinateTwinCriterion
import RiemannResearch.Analysis.PrimeWordTowerMoments
import RiemannResearch.Analysis.PrimeWordSampling
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Weighted leakage at shift two

Veto exact perfect powers at the center of each arithmetic row. This uses
only integer powers, with no primality condition on the base. The resulting
fourth-power tap sum has small total error. The final estimate charges
positive discrepancies with the weights actually retained by the screen.
Lower bounds on the credit of an analytic reading remain open.
-/

noncomputable section
open Finset ArithmeticFunction
namespace RiemannResearch.Analysis.OneOrdinate
open PrimeWordSampling

def powerVeto (v : ℕ → ℝ) (p : ℕ) : ℝ := by
  classical
  exact if ∃ q e : ℕ, 1 < q ∧ 2 ≤ e ∧ q^e = p+2 then 0 else v p

theorem powerVeto_score (p : ℕ) :
    powerVeto (fun j => score (j+2)) p = primeBit (p+2) := by
  unfold powerVeto primeBit
  by_cases hp : (p+2).Prime
  · have hn : ¬ ∃ q e : ℕ, 1 < q ∧ 2 ≤ e ∧ q^e = p+2 := by
      rintro ⟨q,e,hq,he,heq⟩
      have hd : p+2 ∣ q := hp.dvd_of_dvd_pow (show p+2 ∣ q^e by rw [heq])
      have h := Nat.le_of_dvd (by omega : 0 < q) hd
      have hlt := pow_lt_pow_right₀ hq (by omega : 1 < e)
      rw [pow_one,heq] at hlt
      exact hlt.not_ge h
    have hl := Real.log_pos (show (1:ℝ) < ((p+2:ℕ):ℝ) by exact_mod_cast hp.one_lt)
    rw [if_neg hn,if_pos hp]
    change score (p+2) = 1
    rw [score,vonMangoldt_apply_prime hp,div_self hl.ne']
  rw [if_neg hp]
  split
  · rfl
  next hn =>
    have hw : ¬ IsPrimePow (p+2) := by
      intro h
      obtain ⟨q,e,hq,he,heq⟩ := (isPrimePow_nat_iff (p+2)).mp h
      have hne : e ≠ 1 := by
        intro h1
        rw [h1,pow_one] at heq
        exact hp (heq ▸ hq)
      exact hn ⟨q,e,hq.one_lt,by omega,heq⟩
    simp [score,vonMangoldt_eq_zero_iff.mpr hw]

/-- Exact error on the surviving rows and zero error elsewhere. -/
theorem powerVeto_error (v : ℕ → ℝ) (p : ℕ) :
    powerVeto v p - primeBit (p+2) =
      powerVeto (fun j => v j - score (j+2)) p := by
  rw [← powerVeto_score p]
  unfold powerVeto
  split <;> simp

def fourthProxy (I : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) :=
  powerVeto (tapProxy I w 4)

/-- At most twice the square root of x off-center samples per prime row. -/
structure TapWindow (x : ℝ) (I : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) : Prop where
  center : ∀ p ∈ primeRows x, p+2 ∈ I p
  unit : ∀ p ∈ primeRows x, w p (p+2) = 1
  pos : ∀ p ∈ primeRows x, ∀ m ∈ I p, 0 < m
  size : ∀ p ∈ primeRows x, (((I p).erase (p+2)).card : ℝ) ≤ 2 * Real.sqrt x
  band : ∀ p ∈ primeRows x, ∀ m ∈ (I p).erase (p+2),
    m ≤ (p+2)^2 ∧ |w p m| ≤ 1 ∧
      |(m:ℝ) - ((p+2:ℕ):ℝ)| / ((p+2:ℕ):ℝ) ≤ 1 / Real.sqrt x

variable {x : ℝ} {I : ℕ → Finset ℕ} {w : ℕ → ℕ → ℝ}

theorem fourthProxy_error (h : TapWindow x I w) (p : ℕ) (hp : p ∈ primeRows x) :
    |fourthProxy I w p - primeBit (p+2)| ≤
      2 * (2 * Real.sqrt x) * (1 / Real.sqrt x) ^ 4 := by
  rw [fourthProxy,powerVeto_error]
  unfold powerVeto
  split
  · rw [abs_zero]
    positivity
  · exact tapProxy_error I w 4 p (by positivity) (h.center p hp) (h.unit p hp)
      (h.pos p hp) (h.size p hp) (h.band p hp)

theorem fourthProxy_total (hx : 0 < x) (h : TapWindow x I w) :
    (∑ p ∈ primeRows x, |fourthProxy I w p - primeBit (p+2)|) ≤ 8 / Real.sqrt x := by
  have hc : ((primeRows x).card : ℝ) ≤ 2 * x := by
    have hc' : (primeRows x).card ≤ ⌊2*x⌋₊ := by
      unfold primeRows window
      exact (card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
    exact (Nat.cast_le.mpr hc').trans (Nat.floor_le (by positivity))
  calc
    _ ≤ ∑ _p ∈ primeRows x, 2 * (2 * Real.sqrt x) * (1 / Real.sqrt x) ^ 4 :=
      sum_le_sum (fourthProxy_error h)
    _ ≤ (2*x) * (2 * (2 * Real.sqrt x) * (1 / Real.sqrt x) ^ 4) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by
      have hs := Real.sqrt_pos.2 hx
      calc
        _ = (2*(Real.sqrt x)^2) * (2 * (2 * Real.sqrt x) * (1 / Real.sqrt x) ^ 4) := by
          rw [Real.sq_sqrt hx.le]
        _ = _ := by
          field_simp
          ring

/-- A one-sided comparison for any signed reading, including readRow. -/
theorem fourthProxy_cost (hx : 0 < x) (h : TapWindow x I w) (y : ℕ → ℝ) :
    cost x y ≤ (∑ p ∈ primeRows x, max (y p - fourthProxy I w p) 0) +
      8 / Real.sqrt x := by
  refine le_trans ?_ (add_le_add le_rfl (fourthProxy_total hx h))
  rw [← sum_add_distrib,cost]
  apply sum_le_sum
  intro p _
  unfold excess
  apply max_le
  · linarith only [le_max_left (y p - fourthProxy I w p) 0,
      le_abs_self (fourthProxy I w p - primeBit (p+2))]
  · exact add_nonneg (le_max_right _ _) (abs_nonneg _)

/-- A composite contributes only when its signed error clears the margin.
The upper bound clips each row at its actual screened weight. -/
theorem weighted_screen_cost (h : TapWindow x I w)
    (y : ℕ → ℝ) (f : ℕ → ℕ → ℝ) {t u g : ℝ} (hg : 0 ≤ g)
    (ht : u + g + 2 * (2 * Real.sqrt x) * (1 / Real.sqrt x) ^ 4 ≤ t) :
    g * cost x (screened y f t) ≤
      ∑ p ∈ primeRows x, screened y f t p *
        min g (max (towerReading f (p+2) - fourthProxy I w p - u) 0) := by
  rw [cost,mul_sum]
  apply sum_le_sum
  intro p hp
  have hb : 0 ≤ screened y f t p ∧ screened y f t p ≤ 1 := by
    unfold screened capRow
    split
    · exact ⟨le_max_right _ _,max_le (min_le_right _ _) zero_le_one⟩
    · exact ⟨le_rfl,zero_le_one⟩
  by_cases ha : (p+2).Prime
  · rw [excess,primeBit,if_pos ha,max_eq_right (sub_nonpos.mpr hb.2),mul_zero]
    exact mul_nonneg hb.1 (le_min hg (le_max_right _ _))
  rw [excess,primeBit,if_neg ha,sub_zero,max_eq_left hb.1]
  by_cases hz : t < towerReading f (p+2)
  · have he := (abs_le.mp (fourthProxy_error h p hp)).2
    rw [primeBit,if_neg ha,sub_zero] at he
    have hm : g ≤ towerReading f (p+2) - fourthProxy I w p - u := by
      linarith only [he,ht,hz]
    rw [min_eq_left (hm.trans (le_max_left _ _)),mul_comm]
  · simp [screened,hz]

#print axioms powerVeto_score
#print axioms powerVeto_error
#print axioms fourthProxy_error
#print axioms fourthProxy_total
#print axioms fourthProxy_cost
#print axioms weighted_screen_cost

end RiemannResearch.Analysis.OneOrdinate
