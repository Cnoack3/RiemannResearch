/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.OneSidedTwin
import RiemannResearch.Analysis.OneOrdinateTwinCriterion
import RiemannResearch.Analysis.PrimeWordTowerMoments
import RiemannResearch.Analysis.PrimeWordSampling
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Higher powers in one-sided lag-two detection

The shifted dyadic window contains at most one power of any given prime.
This bounds the cost of using the von Mangoldt score instead of the prime
indicator, before any estimates for the reading or its analytic residual.
-/

noncomputable section
open Filter Finset ArithmeticFunction
namespace RiemannResearch.Analysis.OneOrdinate
open PrimeWordSampling

def powerRows (x : ℝ) := (primeRows x).filter fun p =>
  IsPrimePow (p+2) ∧ ¬ (p+2).Prime

def smallBases (x : ℝ) := (Icc 1 (Nat.sqrt (⌊2*x⌋₊ + 2))).filter Nat.Prime

private theorem shifted_lt_twice {x : ℝ} (hx : 0 ≤ x) {p q : ℕ}
    (hp : p ∈ primeRows x) (hq : q ∈ primeRows x) : p+2 < 2*(q+2) := by
  have h₁ := (mem_Ioc.mp (mem_filter.mp hp).1).2
  have h₂ := (mem_Ioc.mp (mem_filter.mp hq).1).1
  have hq' : x < (q : ℝ) := by
    by_contra! h
    exact h₂.not_ge (Nat.le_floor h)
  have hp' : (p : ℝ) ≤ 2*x :=
    (Nat.cast_le.mpr h₁).trans (Nat.floor_le (by linarith : 0 ≤ 2*x))
  have h : p < 2*q := by exact_mod_cast (by linarith only [hp',hq'] : (p:ℝ) < 2*q)
  omega

private theorem base_power {n : ℕ} (h : IsPrimePow n) :
    ∃ e : ℕ, n.minFac ^ e = n := by
  obtain ⟨b,e,hb,he,rfl⟩ := (isPrimePow_nat_iff n).mp h
  exact ⟨e, by rw [Nat.pow_minFac he.ne',hb.minFac_eq]⟩

private theorem power_gap {b m n : ℕ} (hb : 2 ≤ b) (hm : b^m < b^n) :
    2*b^m ≤ b^n := by
  have h : m < n := by
    by_contra! he
    exact hm.not_ge (Nat.pow_le_pow_right (by omega) he)
  calc
    _ ≤ b^m * b := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hb
    _ = b^(m+1) := (pow_succ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) h

theorem powerRows_card {x : ℝ} (hx : 0 ≤ x) :
    (powerRows x).card ≤ (smallBases x).card := by
  apply Finset.card_le_card_of_injOn (fun p : ℕ => (p+2).minFac)
  · intro p hp
    obtain ⟨hr,_,hn⟩ := mem_filter.mp hp
    have h := (mem_Ioc.mp (mem_filter.mp hr).1).2
    have hs := Nat.minFac_sq_le_self (by omega : 0 < p+2) hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.minFac_pos _,Nat.le_sqrt.mpr (by
      rw [← pow_two]
      exact hs.trans (Nat.add_le_add_right h 2))⟩,Nat.minFac_prime (by omega)⟩
  · intro p hp q hq he
    obtain ⟨hr,hp',_⟩ := mem_filter.mp hp
    obtain ⟨hs,hq',_⟩ := mem_filter.mp hq
    obtain ⟨m,hm⟩ := base_power hp'
    obtain ⟨n,hn⟩ := base_power hq'
    change (p+2).minFac = (q+2).minFac at he
    rw [← he] at hn
    have hb := (Nat.minFac_prime (by omega : p+2 ≠ 1)).two_le
    have h₁ := shifted_lt_twice hx hr hs
    have h₂ := shifted_lt_twice hx hs hr
    rcases lt_trichotomy ((p+2).minFac ^ m) ((p+2).minFac ^ n) with h|h|h
    · have := power_gap hb h
      omega
    · omega
    · have := power_gap hb h
      omega

def scoreLoss (x : ℝ) (y : ℕ → ℝ) :=
  ∑ p ∈ primeRows x, max (y p - score (p+2)) 0

def powerCharge (x : ℝ) (y : ℕ → ℝ) :=
  ∑ p ∈ powerRows x, min (max (y p) 0) (score (p+2))

/-- The correction only charges the portion of the arithmetic score used by y. -/
theorem cost_score_exact (x : ℝ) (y : ℕ → ℝ) :
    cost x y = scoreLoss x y + powerCharge x y := by
  unfold cost scoreLoss powerCharge powerRows
  rw [sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  have hl := Real.log_pos (show (1:ℝ) < ((p+2:ℕ):ℝ) by exact_mod_cast (by omega : 1 < p+2))
  unfold excess primeBit
  by_cases hp : (p+2).Prime
  · have hs : score (p+2) = 1 := by
      rw [score,vonMangoldt_apply_prime hp,div_self hl.ne']
    simp [hp,hs]
  rw [if_neg hp,sub_zero]
  by_cases hw : IsPrimePow (p+2)
  · rw [if_pos ⟨hw,hp⟩]
    have hs : 0 ≤ score (p+2) := div_nonneg vonMangoldt_nonneg hl.le
    rcases le_total (y p) (score (p+2)) with h|h
    · rw [max_eq_right (sub_nonpos.mpr h),min_eq_left (max_le h hs),zero_add]
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_left (hs.trans h),min_eq_right h]
      ring
  · simp [hw,score,vonMangoldt_eq_zero_iff.mpr hw]

theorem powerCharge_le {x : ℝ} (hx : 0 ≤ x) (y : ℕ → ℝ) :
    powerCharge x y ≤ ((smallBases x).card : ℝ) / 2 := by
  calc
    _ ≤ ∑ _p ∈ powerRows x, (1:ℝ)/2 := by
      apply sum_le_sum
      intro p hp
      have ha : 1 < p+2 := by omega
      have hl := Real.log_pos (show (1:ℝ) < ((p+2:ℕ):ℝ) by exact_mod_cast ha)
      refine (min_le_right _ _).trans ?_
      rw [score,div_le_iff₀ hl]
      linarith only [nonprime_half ha (mem_filter.mp hp).2.2]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have h : ((powerRows x).card : ℝ) ≤ (smallBases x).card :=
        Nat.cast_le.mpr (powerRows_card hx)
      linarith

theorem cost_score_le {x : ℝ} (hx : 0 ≤ x) (y : ℕ → ℝ) :
    cost x y ≤ scoreLoss x y + ((smallBases x).card : ℝ)/2 := by
  rw [cost_score_exact]
  exact add_le_add le_rfl (powerCharge_le hx y)

/-- Only positive errors relative to the normalized von Mangoldt axis enter. -/
theorem screened_score_le {x : ℝ} (hx : 0 ≤ x) (y : ℕ → ℝ)
    (f : ℕ → ℕ → ℝ) (t : ℝ) :
    t * ((leaks x y f t).card : ℝ) ≤
      scoreLoss x (fun p => towerReading f (p+2)) + ((smallBases x).card : ℝ)/2 := by
  refine le_trans ?_ (cost_score_le hx (fun p => towerReading f (p+2)))
  have heq : t * ((leaks x y f t).card : ℝ) = ∑ _p ∈ leaks x y f t, t := by
    rw [sum_const,nsmul_eq_mul,mul_comm]
  rw [heq,leaks,sum_filter,cost]
  apply sum_le_sum
  intro p _
  split
  next h =>
    have he := h.2
    rw [signedTail_eq f (by omega : 1 < p+2)] at he
    exact he.le.trans (le_max_left _ _)
  next => exact le_max_right _ _

theorem cosine_score_surplus (b : Experiment) (labels : ℝ → Finset ℕ)
    (h : ∃ᶠ x in atTop, (∀ i ∈ labels x, (b x i).sites ⊆ window x) ∧
      scoreLoss x (readRow b labels x) + ((smallBases x).card : ℝ)/2 < moment b labels x) :
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p+2).Prime := by
  apply cosine_surplus b labels
  exact (h.and_eventually (eventually_ge_atTop (0:ℝ))).mono fun x hx =>
    ⟨hx.1.1,(cost_score_le hx.2 _).trans_lt hx.1.2⟩

/-- The arithmetic proxy for a lag-two reading, normalized at the shifted site. -/
def tapProxy (I : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (r p : ℕ) : ℝ :=
  (∑ m ∈ I p, Λ m * tap (p+2) m r (w p)) / Real.log (p+2 : ℕ)

theorem proxy_split (I : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (r p : ℕ) (z : ℝ)
    (hi : p+2 ∈ I p) (hw : w p (p+2) = 1) :
    z - score (p+2) = z - tapProxy I w r p +
      (∑ m ∈ (I p).erase (p+2), Λ m * tap (p+2) m r (w p)) / Real.log (p+2 : ℕ) := by
  rw [← tap_residual (I p) (by omega : 0 < p+2) hi r (w p) hw,sub_div]
  unfold score tapProxy
  ring

/-- Positive analytic residual and arithmetic side lobes are charged separately. -/
theorem proxy_cost {x : ℝ} (hx : 0 ≤ x) (y : ℕ → ℝ)
    (I : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (r : ℕ)
    (hi : ∀ p ∈ primeRows x, p+2 ∈ I p)
    (hm : ∀ p ∈ primeRows x, ∀ m ∈ I p, 0 < m)
    (hw : ∀ p ∈ primeRows x, w p (p+2) = 1) :
    cost x y ≤ (∑ p ∈ primeRows x, max (y p - tapProxy I w r p) 0) +
      (∑ p ∈ primeRows x, (∑ m ∈ (I p).erase (p+2),
        Λ m * (|w p m| * (|(m:ℝ) - ((p+2:ℕ):ℝ)| / ((p+2:ℕ):ℝ)) ^ r)) /
          Real.log (p+2 : ℕ)) + ((smallBases x).card : ℝ)/2 := by
  refine (cost_score_le hx y).trans (add_le_add ?_ le_rfl)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have hl := Real.log_pos (show (1:ℝ) < ((p+2:ℕ):ℝ) by exact_mod_cast (by omega : 1 < p+2))
  have he := tap_error (I p) (by omega : 0 < p+2) (hi p hp) (hm p hp) r (w p) (hw p hp)
  rw [tap_residual (I p) (by omega : 0 < p+2) (hi p hp) r (w p) (hw p hp)] at he
  rw [proxy_split I w r p (y p) (hi p hp) (hw p hp)]
  apply max_le
  · exact add_le_add (le_max_left _ _) (div_le_div_of_nonneg_right
      ((le_abs_self _).trans he) hl.le)
  · exact add_nonneg (le_max_right _ _) (div_nonneg ((abs_nonneg _).trans he) hl.le)

/-- Uniform arithmetic estimate at one shifted site. K counts only noncentral taps. -/
theorem tapProxy_error (I : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (r p : ℕ)
    {ρ K : ℝ} (hr : 0 ≤ ρ) (hi : p+2 ∈ I p) (hw : w p (p+2) = 1)
    (hm : ∀ m ∈ I p, 0 < m)
    (hk : (((I p).erase (p+2)).card : ℝ) ≤ K)
    (hb : ∀ m ∈ (I p).erase (p+2), m ≤ (p+2)^2 ∧ |w p m| ≤ 1 ∧
      |(m:ℝ) - ((p+2:ℕ):ℝ)| / ((p+2:ℕ):ℝ) ≤ ρ) :
    |tapProxy I w r p - score (p+2)| ≤ 2*K*ρ^r := by
  have hl := Real.log_pos (show (1:ℝ) < ((p+2:ℕ):ℝ) by exact_mod_cast (by omega : 1 < p+2))
  rw [tapProxy,score,← sub_div,abs_div,abs_of_pos hl,div_le_iff₀ hl]
  refine (tap_error (I p) (by omega : 0 < p+2) hi hm r (w p) hw).trans ?_
  calc
    _ ≤ ∑ _m ∈ (I p).erase (p+2), 2 * Real.log (p+2 : ℕ) * ρ^r := by
      apply sum_le_sum
      intro m hmem
      obtain ⟨hs,hw',hd⟩ := hb m hmem
      have hpos : (0:ℝ) < m := by exact_mod_cast hm m (mem_erase.mp hmem).2
      have hlog := Real.log_le_log hpos
        (show (m:ℝ) ≤ ((p+2:ℕ):ℝ)^2 by exact_mod_cast hs)
      rw [Real.log_pow] at hlog
      norm_num only [Nat.cast_ofNat] at hlog
      have hpow := pow_le_pow_left₀ (by positivity) hd r
      exact mul_le_mul (vonMangoldt_le_log.trans hlog)
        ((mul_le_mul_of_nonneg_left hpow (abs_nonneg (w p m))).trans
          (mul_le_of_le_one_left (by positivity : 0 ≤ ρ^r) hw'))
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hk (by positivity :
        0 ≤ 2 * Real.log (p+2 : ℕ) * ρ^r)).trans_eq (by ring)

/-- Shift the whole half-unit prime-power margin into the threshold.
The right side tests only the signed discrepancy against a finite tap sum. -/
theorem leaks_subset_proxy (x : ℝ) (y : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (t : ℝ)
    (I : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (r : ℕ) {ρ K : ℝ} (hr : 0 ≤ ρ)
    (hi : ∀ p ∈ primeRows x, p+2 ∈ I p)
    (hw : ∀ p ∈ primeRows x, w p (p+2) = 1)
    (hm : ∀ p ∈ primeRows x, ∀ m ∈ I p, 0 < m)
    (hk : ∀ p ∈ primeRows x, (((I p).erase (p+2)).card : ℝ) ≤ K)
    (hb : ∀ p ∈ primeRows x, ∀ m ∈ (I p).erase (p+2),
      m ≤ (p+2)^2 ∧ |w p m| ≤ 1 ∧ |(m:ℝ) - ((p+2:ℕ):ℝ)| / ((p+2:ℕ):ℝ) ≤ ρ) :
    leaks x y f t ⊆ (primeRows x).filter fun p => 0 < y p ∧
      t - 1/2 - 2*K*ρ^r < towerReading f (p+2) - tapProxy I w r p := by
  intro p hp
  obtain ⟨hrow,hy,ht⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hrow,hy,?_⟩
  have ha : 1 < p+2 := by omega
  have hl := Real.log_pos (show (1:ℝ) < ((p+2:ℕ):ℝ) by exact_mod_cast ha)
  have hs : score (p+2) - primeBit (p+2) ≤ 1/2 := by
    by_cases h : (p+2).Prime
    · rw [score,vonMangoldt_apply_prime h,div_self hl.ne',primeBit,if_pos h]
      norm_num
    rw [primeBit,if_neg h,sub_zero,score,div_le_iff₀ hl]
    linarith only [nonprime_half ha h]
  rw [signedTail_eq f ha] at ht
  have he := (abs_le.mp (tapProxy_error I w r p hr (hi p hrow) (hw p hrow)
    (hm p hrow) (hk p hrow) (hb p hrow))).2
  linarith only [hs,ht,he]

#print axioms tapProxy_error
#print axioms leaks_subset_proxy
#print axioms proxy_cost
#print axioms powerRows_card
#print axioms cost_score_exact
#print axioms screened_score_le
#print axioms cosine_score_surplus

end RiemannResearch.Analysis.OneOrdinate
