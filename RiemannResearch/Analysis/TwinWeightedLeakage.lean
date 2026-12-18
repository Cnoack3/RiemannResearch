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

/-- A degree-eight lower polynomial. The sign at scores up to 5/8
handles prime powers without an arithmetic test on the center. -/
def tapMinor (z : ℝ) : ℝ :=
  z ^ 4 * (1 + 4 * (1-z) + 10 * (1-z)^2 + 20 * (1-z)^3 - 256 * (1-z)^4)

theorem tapMinor_complement (z : ℝ) :
    1 - tapMinor z = tapMinor (1-z) + 512 * (z * (1-z))^4 := by
  unfold tapMinor
  ring

theorem tapMinor_nonpos {z : ℝ} (hz : z ≤ 5/8) : tapMinor z ≤ 0 := by
  let s := 1-z
  have hs : 3/8 ≤ s := by unfold s; linarith
  have h0 : 0 ≤ s := by linarith
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  change 1 + 4*s + 10*s^2 + 20*s^3 - 256*s^4 ≤ 0
  have h := mul_nonneg (sub_nonneg.mpr hs)
    (show 0 ≤ 256*s^3 + 76*s^2 + 37/2*s + 47/16 by positivity)
  linarith only [h]

theorem tapMinor_le_one (z : ℝ) : tapMinor z ≤ 1 := by
  by_cases hz : z ≤ 5/8
  · exact (tapMinor_nonpos hz).trans zero_le_one
  have hp : 0 ≤ z := by linarith
  apply sub_nonneg.mp
  rw [show 1 - tapMinor z = (1-z)^4 * (1 + 4*z + 10*z^2 + 20*z^3 + 256*z^4)
    by unfold tapMinor; ring]
  positivity

theorem quadraticTap_error (hx : 1024 ≤ x) (h : TapWindow x I w)
    (p : ℕ) (hp : p ∈ primeRows x) :
    |tapProxy I w 2 p - score (p+2)| ≤ 4 / Real.sqrt x ∧
      4 / Real.sqrt x ≤ 1/8 := by
  have hx' : 0 < x := by linarith
  have hs := Real.sqrt_pos.2 hx'
  have hs' : 32 ≤ Real.sqrt x := by nlinarith [Real.sq_sqrt hx'.le]
  refine ⟨?_, (div_le_iff₀ hs).mpr (by linarith)⟩
  refine (tapProxy_error I w 2 p (by positivity : 0 ≤ 1 / Real.sqrt x)
    (h.center p hp) (h.unit p hp) (h.pos p hp) (h.size p hp) (h.band p hp)).trans_eq ?_
  field_simp
  <;> ring

/-- A one-sided bound on every prime row before applying any power veto. -/
theorem tapMinor_raw (hx : 1024 ≤ x) (h : TapWindow x I w)
    (p : ℕ) (hp : p ∈ primeRows x) :
    tapMinor (tapProxy I w 2 p) ≤ primeBit (p+2) := by
  by_cases ha : (p+2).Prime
  · rw [primeBit,if_pos ha]
    exact tapMinor_le_one _
  rw [primeBit,if_neg ha]
  have hm : 1 < p+2 := by omega
  have hl := Real.log_pos (show (1:ℝ) < ((p+2:ℕ):ℝ) by exact_mod_cast hm)
  have hh : score (p+2) ≤ 1/2 := (div_le_iff₀ hl).mpr (by linarith [nonprime_half hm ha])
  have ht := (abs_le.mp ((quadraticTap_error hx h p hp).1.trans
    (quadraticTap_error hx h p hp).2)).2
  exact tapMinor_nonpos (by linarith)

/-- The true signed surplus of a bounded screen is a weighted sum of bits. -/
theorem screen_bit_sum (x : ℝ) (y : ℕ → ℝ) (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    credit x y - cost x y = ∑ p ∈ primeRows x, y p * primeBit (p+2) := by
  rw [surplus_exact]
  apply sum_congr rfl
  intro p hp
  by_cases ha : (p+2).Prime
  · rw [primeBit,if_pos ha,min_eq_left (hy p hp).2,mul_one]
  · rw [primeBit,if_neg ha,min_eq_right (hy p hp).1,mul_zero]

theorem tapMinor_cost (hx : 1024 ≤ x) (h : TapWindow x I w)
    (y : ℕ → ℝ) (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    cost x y ≤ ∑ p ∈ primeRows x, y p * (1 - tapMinor (tapProxy I w 2 p)) := by
  have hb : (∑ p ∈ primeRows x, y p * tapMinor (tapProxy I w 2 p)) ≤
      credit x y - cost x y := by
    rw [screen_bit_sum x y hy]
    exact sum_le_sum fun p hp =>
      mul_le_mul_of_nonneg_left (tapMinor_raw hx h p hp) (hy p hp).1
  simp only [mul_sub, mul_one, sum_sub_distrib]
  unfold credit at hb
  linarith only [hb]

def quadraticTap (I : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) :=
  powerVeto (tapProxy I w 2)

/-- After removing exact powers the lower polynomial has a computable
upper companion. Both ends have fourth-order contact with the bit. -/
theorem quadraticTap_gap (hx : 1024 ≤ x) (h : TapWindow x I w)
    (p : ℕ) (hp : p ∈ primeRows x) :
    let z := quadraticTap I w p
    0 ≤ primeBit (p+2) - tapMinor z ∧
      primeBit (p+2) - tapMinor z ≤ 512 * (z * (1-z))^4 ∧
      |z * (1-z)| ≤ (4 / Real.sqrt x) * (9/8) := by
  intro z
  have he : |z - primeBit (p+2)| ≤ 4 / Real.sqrt x := by
    unfold z quadraticTap
    rw [powerVeto_error]
    unfold powerVeto
    split
    · rw [abs_zero]; positivity
    · exact (quadraticTap_error hx h p hp).1
  have hd := he.trans (quadraticTap_error hx h p hp).2
  have hm : tapMinor z ≤ primeBit (p+2) ∧ tapMinor (1-z) ≤ 1 - primeBit (p+2) := by
    by_cases ha : (p+2).Prime
    · rw [primeBit,if_pos ha] at hd ⊢
      rw [sub_self]
      exact ⟨tapMinor_le_one _,tapMinor_nonpos (by linarith [(abs_le.mp hd).1])⟩
    · rw [primeBit,if_neg ha] at hd ⊢
      rw [sub_zero]
      exact ⟨tapMinor_nonpos (by linarith [(abs_le.mp hd).2]),tapMinor_le_one _⟩
  refine ⟨sub_nonneg.mpr hm.1, by linarith only [hm.2, tapMinor_complement z], ?_⟩
  rw [abs_mul]
  by_cases ha : (p+2).Prime
  · rw [primeBit,if_pos ha] at he hd
    rw [abs_sub_comm, mul_comm]
    exact mul_le_mul he (abs_le.mpr (by constructor <;> linarith [abs_le.mp hd]))
      (abs_nonneg _) (by positivity)
  · rw [primeBit,if_neg ha,sub_zero] at he hd
    exact mul_le_mul he (abs_le.mpr (by constructor <;> linarith [abs_le.mp hd]))
      (abs_nonneg _) (by positivity)

def tapMargin (x : ℝ) (I : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (y : ℕ → ℝ) :=
  ∑ p ∈ primeRows x, y p * tapMinor (quadraticTap I w p)

/-- No independence is required between the screen and the taps. -/
theorem tapMargin_bounds (hx : 1024 ≤ x) (h : TapWindow x I w)
    (y : ℕ → ℝ) (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    let gap := credit x y - cost x y - tapMargin x I w y
    0 ≤ gap ∧ gap ≤ (209952 / x^2) * credit x y := by
  intro gap
  let d := fun p => y p * (primeBit (p+2) - tapMinor (quadraticTap I w p))
  have he : gap = ∑ p ∈ primeRows x, d p := by
    unfold gap tapMargin d
    rw [screen_bit_sum x y hy]
    simp only [mul_sub,sum_sub_distrib]
  rw [he]
  refine ⟨sum_nonneg fun p hp => mul_nonneg (hy p hp).1 (quadraticTap_gap hx h p hp).1, ?_⟩
  rw [credit,mul_sum]
  apply sum_le_sum
  intro p hp
  unfold d
  rw [mul_comm (209952 / x^2)]
  apply mul_le_mul_of_nonneg_left _ (hy p hp).1
  obtain ⟨_,hu,ha⟩ := quadraticTap_gap hx h p hp
  have hx' : 0 < x := by linarith
  have hs := Real.sqrt_pos.2 hx'
  refine hu.trans ?_
  calc
    _ ≤ 512 * ((4 / Real.sqrt x) * (9/8))^4 := by
      rw [show ∀ t : ℝ, t^4 = |t|^4 from fun t => by
        rw [show 4 = 2 * 2 by decide, pow_mul, pow_mul, sq_abs]]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ha 4) (by norm_num)
    _ = 209952 / x^2 := by
      conv_rhs => rw [← Real.sq_sqrt hx'.le]
      field_simp
      <;> ring

#print axioms tapMinor_cost
#print axioms tapMargin_bounds

#print axioms powerVeto_score
#print axioms powerVeto_error
#print axioms fourthProxy_error
#print axioms fourthProxy_total
#print axioms fourthProxy_cost
#print axioms weighted_screen_cost

end RiemannResearch.Analysis.OneOrdinate
