/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinSurvivorSieve
import RiemannResearch.Analysis.TwinSignedRough
import RiemannResearch.Analysis.TwinMobiusScreen
import RiemannResearch.Analysis.OneSidedTwin
import RiemannResearch.Analysis.TwinWeightedLeakage
import RiemannResearch.Analysis.PrimeWordTowerMoments
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Logarithmic votes on a polynomial roughness interval

Source: user-provided argument for the fifth-power scale.
The general hypotheses M ≤ z⁵ and M ≤ z²u permit retuning u and L.
Use the distinct prime factors for the charge and retain the Möbius zero rows.
For the strategy behind the auxiliary minorant and margin see Matomäki and
Zuniga-Alterman, Weighted sieves with switching, (4.17),
https://doi.org/10.1017/S0305004125000258. No analytic input is formalized here.
-/

noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace RiemannResearch.Analysis.OneOrdinate.MobiusScreen
open PrimeWordSampling

variable {p z u M R : ℕ} {x L : ℝ} {y : ℕ → ℝ}

private lemma survivor_few_factors (hz : 2 ≤ z) (h5 : p + 2 ≤ z ^ 5)
    (hk : hits z p = 0) : (p + 2).primeFactors.card < 5 := by
  by_contra! hc
  have hl : z ^ 5 < ∏ q ∈ (p + 2).primeFactors, q := by
    calc
      z ^ 5 ≤ z ^ (p + 2).primeFactors.card := Nat.pow_le_pow_right (by omega) hc
      _ = ∏ _q ∈ (p + 2).primeFactors, z := by rw [prod_const]
      _ < _ := prod_lt_prod_of_nonempty (fun _ _ => by omega)
        (fun q hq => survivor_factor_gt hk (Nat.prime_of_mem_primeFactors hq)
          (Nat.dvd_of_mem_primeFactors hq)) (card_pos.mp (by omega))
  exact (not_lt_of_ge ((Nat.le_of_dvd (by omega : 0 < p + 2)
    (Nat.prod_primeFactors_dvd _)).trans h5)) hl

/-- A squarefree negative-sign composite has exactly three distinct prime divisors
as soon as the fifth power of the screen covers the partner. -/
theorem survivor_neg_three (hz : 2 ≤ z) (h5 : p + 2 ≤ z ^ 5)
    (hk : hits z p = 0) (hc : ¬ (p + 2).Prime) (hm : μ (p + 2) = -1) :
    (p + 2).primeFactors.card = 3 := by
  have hsf := moebius_ne_zero_iff_squarefree.mp (show μ (p + 2) ≠ 0 by rw [hm]; norm_num)
  have hcard : (p + 2).primeFactors.card = cardFactors (p + 2) :=
    List.toFinset_card_of_nodup ((Nat.squarefree_iff_nodup_primeFactorsList
      (by omega : p + 2 ≠ 0)).mp hsf)
  rw [moebius_apply_of_squarefree hsf, ← hcard] at hm
  have hlt := survivor_few_factors hz h5 hk
  have hne : (p + 2).primeFactors.card ≠ 1 := by
    intro h
    obtain ⟨q,hq⟩ := card_eq_one.mp h
    have hprime := Nat.prime_of_mem_primeFactors (show q ∈ (p + 2).primeFactors by simp [hq])
    have he := Nat.prod_primeFactors_of_squarefree hsf
    rw [hq, prod_singleton] at he
    exact hc (he ▸ hprime)
  rcases (show (p + 2).primeFactors.card = 0 ∨ (p + 2).primeFactors.card = 2 ∨
      (p + 2).primeFactors.card = 3 ∨ (p + 2).primeFactors.card = 4 by omega) with h|h|h|h
  · norm_num [h] at hm
  · norm_num [h] at hm
  · exact h
  · norm_num [h] at hm

/-- Each other factor is > z, so no log term is truncated. -/
theorem survivor_neg_charge (hz : 2 ≤ z) (h5 : p + 2 ≤ z ^ 5) (h2 : p + 2 ≤ z ^ 2 * u)
    (hk : hits z p = 0) (hc : ¬ (p + 2).Prime) (hm : μ (p + 2) = -1) :
    factorCharge u (p + 2) = 3 * Real.log u - Real.log (p + 2 : ℕ) := by
  have hsf := moebius_ne_zero_iff_squarefree.mp (show μ (p + 2) ≠ 0 by rw [hm]; norm_num)
  have ht := survivor_neg_three hz h5 hk hc hm
  have hp := Nat.prod_primeFactors_of_squarefree hsf
  have hs : (band 1 u).filter (fun q => q ∣ p + 2) = (p + 2).primeFactors := by
    ext q
    constructor
    · intro h
      obtain ⟨hi,hd⟩ := mem_filter.mp h
      exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hi).2,hd,by omega⟩
    · intro h
      obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp h
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq.one_lt,?_⟩,hq⟩,hd⟩
      apply Nat.le_of_mul_le_mul_left _ (show 0 < z ^ 2 by
        have : 0 < z := by omega
        positivity)
      calc
        z ^ 2 * q = (∏ _r ∈ (p + 2).primeFactors.erase q, z) * q := by
          rw [prod_const, card_erase_of_mem h, ht]
        _ ≤ (∏ r ∈ (p + 2).primeFactors.erase q, r) * q := by
          apply Nat.mul_le_mul_right
          apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
          intro r hr
          have hr' := (mem_erase.mp hr).2
          exact (survivor_factor_gt hk (Nat.prime_of_mem_primeFactors hr')
            (Nat.dvd_of_mem_primeFactors hr')).le
        _ = p + 2 := (prod_erase_mul _ (fun r : ℕ => r) h).trans hp
        _ ≤ _ := h2
  have hlog : (∑ q ∈ (p + 2).primeFactors, Real.log q) = Real.log (p + 2 : ℕ) := by
    rw [← Real.log_prod (s := (p + 2).primeFactors) (f := fun q : ℕ => (q : ℝ))
      (fun q hq => (Nat.cast_pos.mpr
      (Nat.prime_of_mem_primeFactors hq).pos : (0 : ℝ) < ↑q).ne'), ← Nat.cast_prod, hp]
  rw [factorCharge, hs, sum_sub_distrib, sum_const, nsmul_eq_mul, ht, hlog]
  norm_num

/-- Exact signed contribution, with no discarded row weight. -/
theorem logVote_negative_exact (hz : 2 ≤ z) (h5 : p + 2 ≤ z ^ 5) (h2 : p + 2 ≤ z ^ 2 * u)
    (hk : hits z p = 0) (hc : ¬ (p + 2).Prime) (hm : μ (p + 2) = -1)
    (hM : 0 < M) (hL : 0 < L) (he : L = 3 * Real.log u - Real.log M) (y : ℕ → ℝ) :
    logVote z u L y p = y p * (Real.log ((↑(p + 2 : ℕ) : ℝ) / M) / L) := by
  rw [logVote, if_pos hk, logReading, survivor_neg_charge hz h5 h2 hk hc hm,
    hm, Real.log_div (by positivity) (by positivity)]
  push_cast
  field_simp
  rw [he]
  ring

private lemma survivor_reading_abs (hz : 2 ≤ z) (hu : 0 < u) (hM : 0 < M)
    (h5 : p + 2 ≤ z ^ 5) (h2 : M ≤ z ^ 2 * u) (hk : hits z p = 0)
    (hL : 0 < L) (he : L = 3 * Real.log u - Real.log M) (hy : 0 ≤ y p ∧ y p ≤ 1) :
    |logReading u L y p| ≤ 1 := by
  have hz' : 0 < (z : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu' : 0 < (u : ℝ) := Nat.cast_pos.mpr hu
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hM) (Nat.cast_le.mpr h2)
  rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) hu'.ne', Real.log_pow] at hlog
  push_cast at hlog
  have hbound : Real.log u - Real.log z ≤ L/2 := by linarith
  let A := (band 1 u).filter fun q => q ∣ p + 2
  have hsub : A ⊆ (p + 2).primeFactors := by
    intro q hq
    obtain ⟨hi,hd⟩ := mem_filter.mp hq
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hi).2,hd,by omega⟩
  have hcount : (A.card : ℝ) ≤ 4 := by
    have h := (card_le_card hsub).trans_lt (survivor_few_factors hz h5 hk)
    exact_mod_cast (show A.card ≤ 4 by omega)
  have hb : factorCharge u (p + 2) ≤ 2 * L := by
    calc
      _ ≤ ∑ _q ∈ A, L/2 := by
        apply sum_le_sum
        intro q hq
        obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp (hsub hq)
        have h := Real.log_le_log hz' (Nat.cast_le.mpr (survivor_factor_gt hk hp hd).le)
        linarith
      _ = A.card * (L/2) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 4 * (L/2) := mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = _ := by ring
  have hc : |1 - factorCharge u (p + 2) / L| ≤ 1 := by
    have ha := (div_le_iff₀ hL).mpr hb
    have hd := div_nonneg (charge_nonneg u (p + 2)) hL.le
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [logReading,abs_mul,abs_of_nonneg hy.1]
  exact (mul_le_of_le_one_right hy.1 hc).trans hy.2

private lemma survivor_row_bound (hp : p ∈ primeRows x)
    (hz : 2 ≤ z) (hu : 0 < u) (hM : 0 < M)
    (h5 : M ≤ z ^ 5) (h2 : M ≤ z ^ 2 * u)
    (hn : z < p + 2 ∧ u < p + 2 ∧ M ≤ 2 * (p + 2) ∧ p + 2 ≤ M)
    (hL : 0 < L) (he : L = 3 * Real.log u - Real.log M) (hy : 0 ≤ y p ∧ y p ≤ 1) :
    |logVote z u L y p - y p * primeBit (p + 2)| ≤
      (if p ∈ survivorRows x z then Real.log 2 / L else 0) +
      (if p ∈ squareRows x z then (1:ℝ)/2 else 0) := by
  classical
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hs : 0 ≤ (if p ∈ squareRows x z then (1:ℝ)/2 else 0) := by split <;> norm_num
  have hr : 0 ≤ (if p ∈ survivorRows x z then Real.log 2 / L else 0) := by
    split <;> positivity
  have h0 := add_nonneg hr hs
  obtain ⟨hzp,hup,hlo,hhi⟩ := hn
  by_cases hc : (p + 2).Prime
  · rw [primeBit, if_pos hc, logVote, if_pos (hits_zero hzp hc),
      logReading_prime y hup hc, moebius_apply_prime hc]
    have hv : y p * (1 - ((-1:ℤ) : ℝ)) / 2 - y p * 1 = 0 := by push_cast; ring
    rw [hv,abs_zero]
    exact h0
  rw [primeBit,if_neg hc,mul_zero,sub_zero]
  by_cases hk : hits z p = 0
  · have hsurv : p ∈ survivorRows x z := mem_filter.mpr ⟨hp,hk⟩
    rcases moebius_eq_or (p + 2) with hm|hm|hm
    · have hns : ¬ Squarefree (p + 2) := fun h => moebius_ne_zero_iff_squarefree.mpr h hm
      rw [Nat.squarefree_iff_prime_squarefree] at hns
      push Not at hns
      obtain ⟨q,hq,hd⟩ := hns
      have hsq : p ∈ squareRows x z := mem_filter.mpr
        ⟨hp,q,hq,survivor_factor_gt hk hq ((dvd_mul_right q q).trans hd),hd⟩
      refine le_trans ?_ (le_add_of_nonneg_left hr)
      rw [if_pos hsq,logVote,if_pos hk,hm,Int.cast_zero,sub_zero,mul_one,abs_div,
        abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact div_le_div_of_nonneg_right
        (survivor_reading_abs hz hu hM (hhi.trans h5) h2 hk hL he hy) (by norm_num)
    · simpa [logVote,hk,hm] using h0
    · refine le_trans ?_ (le_add_of_nonneg_right hs)
      rw [if_pos hsurv, logVote_negative_exact hz (hhi.trans h5) (hhi.trans h2) hk hc hm
        hM hL he,abs_mul,abs_of_nonneg hy.1,abs_div,abs_of_pos hL]
      refine (mul_le_of_le_one_left (by positivity) hy.2).trans ?_
      apply div_le_div_of_nonneg_right _ hL.le
      have hlow : (M : ℝ) ≤ 2*↑(p + 2 : ℕ) := by exact_mod_cast hlo
      have hl' := Real.log_le_log (Nat.cast_pos.mpr hM) hlow
      rw [Real.log_mul (by norm_num) (by positivity)] at hl'
      have hu' := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < p + 2)) (Nat.cast_le.mpr hhi)
      rw [Real.log_div (by positivity) (by positivity)]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  · simpa [logVote,hk] using h0

/-- Uniform two-sided approximation on all weighted prime rows.
The square term keeps the logarithmic saving of square_tail. -/
theorem logVote_credit_transfer (hr : 2 ≤ R) (hrz : R ≤ z) (hu : 0 < u) (hM : 0 < M)
    (h5 : M ≤ z ^ 5) (h2 : M ≤ z ^ 2 * u)
    (hn : ∀ p ∈ primeRows x, R < p ∧ z < p + 2 ∧ u < p + 2 ∧ M ≤ 2 * (p + 2) ∧ p + 2 ≤ M)
    (hL : 0 < L) (he : L = 3 * Real.log u - Real.log M)
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    |credit x (logVote z u L y) - ∑ p ∈ primeRows x, y p * primeBit (p + 2)| ≤
      (64 * (M : ℝ) / (Real.log R)^2 +
        2048 * (R : ℝ)^2 * ((R : ℝ)+1)^2 / (Real.log R)^4) * (Real.log 2 / L) +
      (M : ℝ) * Real.log 4 / (z * Real.log z) := by
  classical
  have hz := hr.trans hrz
  have hz' : (1:ℝ) < z := by exact_mod_cast (show 1 < z by omega)
  have hlz := Real.log_pos hz'
  have hl2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hm (p) (hp : p ∈ primeRows x) := (hn p hp).2.2.2.2
  have hsurv := survivorRows_log_bound hr hrz (fun p hp => ⟨(hn p hp).1,hm p hp⟩)
  have hsq : ((squareRows x z).card : ℝ) * (1/2) ≤
      M * Real.log 4 / (z * Real.log z) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [square_tail hz hm]
  have hsum (T : Finset ℕ) (hT : T ⊆ primeRows x) (c : ℝ) :
      (∑ p ∈ primeRows x, if p ∈ T then c else 0) = T.card * c := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hT,sum_const,nsmul_eq_mul]
  rw [credit, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p hp =>
    survivor_row_bound hp hz hu hM h5 h2 (hn p hp).2 hL he (hy p hp)).trans ?_)
  rw [sum_add_distrib,hsum _ (show survivorRows x z ⊆ primeRows x from filter_subset _ _),
    hsum _ (show squareRows x z ⊆ primeRows x from filter_subset _ _)]
  exact add_le_add (mul_le_mul_of_nonneg_right hsurv (by positivity)) hsq

/-- The actual window (x,2x] and normalization by M/(log M)² with M=t⁵.
Here c=1 corresponds to u=t² and c=4 to u=t³. -/
theorem fifth_normalized_transfer {t : ℕ} {c : ℝ}
    (ht : 2 ≤ t) (hz : t ≤ z) (hm : t ^ 5 ≤ z ^ 2 * u)
    (hz' : 2 * z ≤ t ^ 5) (hu : 0 < u) (hu' : 2 * u ≤ t ^ 5)
    (hx : x = ((t : ℝ) ^ 5 - 2) / 2) (hc : 0 < c)
    (he : c * Real.log t = 3 * Real.log u - 5 * Real.log t)
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    |credit x (logVote z u (c*Real.log t) y) - ∑ p ∈ primeRows x, y p * primeBit (p + 2)| *
        (5 * Real.log t)^2 / (t : ℝ)^5 ≤
      (1600 + 51200 * (1 + 1/(t : ℝ))^2 / ((t : ℝ)*(Real.log t)^2)) *
        (Real.log 2 / (c * Real.log t)) +
      25 * (Real.log t)^2 * Real.log 4 / (z * Real.log z) := by
  have ht0 : 0 < t := by omega
  have ht1 : (1:ℝ) < t := by exact_mod_cast (show 1 < t by omega)
  have hlt := Real.log_pos ht1
  have htz : (1:ℝ) < z := ht1.trans_le (Nat.cast_le.mpr hz)
  have hlz := Real.log_pos htz
  have hl : 0 < c * Real.log t := by positivity
  have hbig : 2*t+2 ≤ t ^ 5 := by
    have h := Nat.pow_le_pow_left ht 4
    rw [show t ^ 5 = t^4*t by ring]
    nlinarith
  have hb : 2*(t : ℝ)+2 ≤ (t : ℝ)^5 := by exact_mod_cast hbig
  have hn (p) (hp : p ∈ primeRows x) :
      t < p ∧ z < p + 2 ∧ u < p + 2 ∧ t ^ 5 ≤ 2 * (p + 2) ∧ p + 2 ≤ t ^ 5 := by
    obtain ⟨ha,hd⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    have hp' : x < (p:ℝ) := by
      by_contra! h
      exact ha.not_ge (Nat.le_floor h)
    have hp'' : (p:ℝ) ≤ 2*x :=
      (Nat.cast_le.mpr hd).trans (Nat.floor_le (by linarith : 0 ≤ 2*x))
    have lo : t ^ 5 < 2*p + 2 := by exact_mod_cast (show (t : ℝ)^5 < 2*p + 2 by linarith)
    have hi : p + 2 ≤ t ^ 5 := by exact_mod_cast (show (p:ℝ)+2 ≤ (t : ℝ)^5 by linarith)
    omega
  have hlog : c * Real.log t = 3*Real.log u - Real.log (t ^ 5 : ℕ) := by
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    exact he
  have hh := logVote_credit_transfer ht hz hu (by positivity : 0 < t ^ 5)
    (Nat.pow_le_pow_left hz 5) hm hn hl hlog hy
  rw [Nat.cast_pow] at hh
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (sq_nonneg (5 * Real.log t)))
    (by positivity : (0:ℝ) ≤ (t : ℝ)^5)).trans_eq ?_
  field_simp
  ring

/-- Progressions of the nonnegative sequence y(p)(1-μ(p + 2)). -/
def shiftedMass (x : ℝ) (y : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ p ∈ primeRows x, if d ∣ p + 2 then y p * (1 - (μ (p + 2) : ℝ)) else 0

/-- A finite sieve minorant with an arbitrary reference mass A.
The signed remainder is preserved. No distribution estimate is assumed. -/
theorem signed_progression_minorant (D : Finset ℕ) (g A : ℕ → ℝ)
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p)
    (hg : ∀ p ∈ primeRows x, (∑ d ∈ D, if d ∣ p + 2 then g d else 0) ≤
      if hits z p = 0 then 1 - factorCharge u (p + 2) / L else 0) :
    (∑ d ∈ D, g d * A d) + (∑ d ∈ D, g d * (shiftedMass x y d - A d)) ≤
      2 * credit x (logVote z u L y) := by
  rw [← sum_add_distrib, logVote_credit]
  have hid (d : ℕ) : g d * A d + g d * (shiftedMass x y d - A d) =
      g d * shiftedMass x y d := by ring
  simp_rw [hid, shiftedMass, mul_sum]
  rw [sum_comm, signedRough]
  apply sum_le_sum
  intro p hp
  have hm : 0 ≤ 1 - (μ (p + 2) : ℝ) := by
    rcases moebius_eq_or (p + 2) with h|h|h <;> norm_num [h]
  have h := mul_le_mul_of_nonneg_right (hg p hp) (mul_nonneg (hy p hp) hm)
  rw [sum_mul] at h
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · apply sum_congr rfl
    intro d _
    by_cases h : d ∣ p + 2 <;> simp [h]
  · unfold logReading
    split <;> ring

/-- A second reading can serve as a one-sided lower bound even when its
parameters are outside the two-sided transfer range. -/
theorem logVote_aux_lower {w v : ℕ} {K E : ℝ}
    (hw : 2 ≤ w) (hv : 0 < v) (hK : 0 < K)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ M ∧ K ≤ 3*Real.log v - Real.log (p + 2 : ℕ))
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1)
    (herr : |credit x (logVote z u L y) - ∑ p ∈ primeRows x, y p * primeBit (p + 2)| ≤ E) :
    credit x (logVote w v K y) - M * Real.log 4 / (w * Real.log w) - E ≤
      credit x (logVote z u L y) := by
  have h := signed_log_error hw hv hK hn hy
  rw [← logVote_credit, screen_bit_sum x y hy] at h
  rw [show 2 * (M : ℝ) * Real.log 4 / (w * Real.log w) =
    2 * ((M : ℝ) * Real.log 4 / (w * Real.log w)) by ring] at h
  linarith only [h, (abs_le.mp herr).1]

/-- Exact sign of the Richert sieve margin at exponents (60,15,54)/110.
No estimate for prime sums is contained in this arithmetic identity. -/
theorem signed_sieve_margin :
    Real.log 3 - (54 * Real.log (18/5) - 6 * Real.log (15/2)) / 52 =
      5/26 * Real.log (15625/15552) ∧
    0 < 5/26 * Real.log (15625/15552) := by
  constructor
  · rw [show (18:ℝ) = 2*3^2 by norm_num, show (15:ℝ) = 3*5 by norm_num,
      show (15625:ℝ) = 5^6 by norm_num, show (15552:ℝ) = 2^6*3^5 by norm_num]
    simp only [Real.log_div (by norm_num : (2:ℝ)*3^2 ≠ 0) (by norm_num : (5:ℝ) ≠ 0),
      Real.log_div (by norm_num : (3:ℝ)*5 ≠ 0) (by norm_num : (2:ℝ) ≠ 0),
      Real.log_div (by norm_num : (5:ℝ)^6 ≠ 0) (by norm_num : (2:ℝ)^6*3^5 ≠ 0),
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (3:ℝ)^2 ≠ 0),
      Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (5:ℝ) ≠ 0),
      Real.log_mul (by norm_num : (2:ℝ)^6 ≠ 0) (by norm_num : (3:ℝ)^5 ≠ 0),
      Real.log_pow]
    push_cast
    ring
  · exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

/-- Strict numerical margin for the extended linear sieve interval s = 9/2.
See TwinLogTransfer.md for the paper bound of θ/96 on the correction and
the independent distribution hypothesis. No sieve asymptotic is assumed here. -/
theorem signed_sieve_margin_nine_halves :
    0 < 27/50 * Real.log (371/36) - Real.log (7/2) - (27/50)/96 := by
  have h := Real.log_le_sub_one_of_pos
    (show (0 : ℝ) < (7/2)^50 / (371/36)^27 by positivity)
  have hr : (7/2 : ℝ)^50 / (371/36)^27 < 1 - 27/96 := by norm_num
  rw [Real.log_div (by positivity : (7/2 : ℝ)^50 ≠ 0)
    (by positivity : (371/36 : ℝ)^27 ≠ 0), Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith only [h,hr]

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.signed_sieve_margin_nine_halves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signed_sieve_margin_nine_halves

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.signed_progression_minorant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signed_progression_minorant

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.logVote_aux_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logVote_aux_lower

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.fifth_normalized_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fifth_normalized_transfer

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.signed_sieve_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signed_sieve_margin

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.survivor_neg_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms survivor_neg_three

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.logVote_negative_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logVote_negative_exact

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.logVote_credit_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logVote_credit_transfer

end RiemannResearch.Analysis.OneOrdinate.MobiusScreen
