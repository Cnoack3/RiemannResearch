/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PrimeWordSampling
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Squarefree
import RiemannResearch.Analysis.OneSidedTwin
import RiemannResearch.Analysis.TwinMobiusScreen
import RiemannResearch.Analysis.TwinMobiusRate
import RiemannResearch.Analysis.TwinSignedRough
import RiemannResearch.Analysis.TwinSieveGram
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

/-!
# Total positive excess of the logarithmic vote

Sum the complete-period estimate from TwinSieveGram. The inverse-square
term uses the distance from the lower edge in log coordinates. The uniform
remainder uses the distance from the upper edge. Two telescoping differences
pay for the two terms without a loss proportional to the number of bands.
No positive signed credit is assumed or proved.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.OneOrdinate.MobiusScreen

private lemma band_telescope {t u D : ℕ} (hu : u = t * 2 ^ D)
    (f F : ℕ → ℝ)
    (hs : ∀ m : ℕ, t ≤ m → 2*m ≤ u → ∑ q ∈ band m (2*m), f q ≤ F (2*m) - F m) :
    ∑ q ∈ band t u, f q ≤ F u - F t := by
  suffices h : ∀ n : ℕ, t * 2^n ≤ u →
      ∑ q ∈ band t (t * 2^n), f q ≤ F (t * 2^n) - F t by
    simpa only [← hu] using h D hu.ge
  intro n
  induction n with
  | zero => simp [band]
  | succ k ih =>
    let m := t * 2^k
    rw [show t * 2^(k+1) = 2*m by unfold m; ring]
    intro h
    have hm : t ≤ m := Nat.le_mul_of_pos_right _ (by positivity)
    have he : band t (2*m) = band t m ∪ band m (2*m) := by
      ext q
      simp only [band, mem_filter, mem_union, mem_Ioc]
      by_cases hq : q.Prime <;> simp [hq]
      omega
    have hd : Disjoint (band t m) (band m (2*m)) := by
      apply disjoint_left.mpr
      intro q h1 h2
      exact (not_lt_of_ge (mem_Ioc.mp (mem_filter.mp h1).1).2)
        (mem_Ioc.mp (mem_filter.mp h2).1).1
    rw [he, sum_union hd]
    exact (add_le_add (ih (show m ≤ u by omega)) (hs m hm h)).trans_eq (by dsimp [m]; ring)

/-- The tent weight absorbs both an inverse-square term and a constant
error across a prime band of any dyadic length. -/
theorem band_tent_bound {t u D : ℕ} (ht : 2 ≤ t) (hu : u = t * 2 ^ D)
    (f : ℕ → ℝ) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hf : ∀ q ∈ band t u, f q ≤ A / (q : ℝ) ^ 2 + B) :
    ∑ q ∈ band t u, f q * min (Real.log q - Real.log t) (Real.log u - Real.log q) ≤
      Real.log 2 * Real.log 4 / Real.log t * (4*A/t + 2*B*u) := by
  let C := Real.log 4 / Real.log t
  let a := Real.log 2
  let F := fun m : ℕ => C * (B*m*(Real.log u - Real.log m + 2*a) -
    A*(2*(Real.log m - Real.log t) + 4*a)/m)
  have ht' : 1 < (t : ℝ) := by exact_mod_cast (show 1 < t by omega)
  have hl := Real.log_pos ht'
  have hac : 0 < a := Real.log_pos (by norm_num)
  have hc : 0 ≤ C := div_nonneg (Real.log_nonneg (by norm_num)) hl.le
  have htu : t ≤ u := by rw [hu]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hlog := Real.log_le_log (by linarith : (0 : ℝ) < t) (Nat.cast_le.mpr htu)
  refine (band_telescope hu _ F ?_).trans ?_
  · intro m hm hmu
    have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hlm := Real.log_le_log (by linarith : (0 : ℝ) < t) (Nat.cast_le.mpr hm)
    have hml := Real.log_le_log hm0 (Nat.cast_le.mpr (show m ≤ u by omega))
    have hdouble : Real.log (↑(2*m) : ℝ) = a + Real.log m := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hm0.ne']
    let V := A/(m : ℝ)^2 * (a + Real.log m - Real.log t) + B*(Real.log u - Real.log m)
    have hv : 0 ≤ V := add_nonneg (mul_nonneg (by positivity) (by linarith))
      (mul_nonneg hb (by linarith))
    have hcard : ((band m (2*m)).card : ℝ) ≤ m*C := by
      unfold C
      rw [← mul_div_assoc, le_div_iff₀ hl]
      exact (mul_le_mul_of_nonneg_left hlm (Nat.cast_nonneg _)).trans
        (band_log_le (ht.trans hm))
    calc
      _ ≤ ∑ _q ∈ band m (2*m), V := by
        apply sum_le_sum
        intro q hq
        obtain ⟨hi,hp⟩ := mem_filter.mp hq
        obtain ⟨h1,h2⟩ := mem_Ioc.mp hi
        have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr hp.pos
        have hmq : (m : ℝ) ≤ q := Nat.cast_le.mpr h1.le
        have hlog1 := Real.log_le_log hm0 hmq
        have hlog2 := Real.log_le_log hq0 (Nat.cast_le.mpr h2)
        rw [hdouble] at hlog2
        have hlog3 := Real.log_le_log hq0 (Nat.cast_le.mpr (h2.trans hmu))
        have hq' : q ∈ band t u := mem_filter.mpr
          ⟨mem_Ioc.mpr ⟨hm.trans_lt h1,h2.trans hmu⟩,hp⟩
        let w := min (Real.log q - Real.log t) (Real.log u - Real.log q)
        have hw : 0 ≤ w := le_min (by linarith) (by linarith)
        have hdiv := div_le_div_of_nonneg_left ha (by positivity : 0 < (m : ℝ)^2)
          (pow_le_pow_left₀ hm0.le hmq 2)
        refine (mul_le_mul_of_nonneg_right (hf q hq') hw).trans ?_
        rw [add_mul]
        exact add_le_add
          (mul_le_mul hdiv ((min_le_left _ _).trans (sub_le_sub hlog2 le_rfl)) hw
            (by positivity))
          (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (sub_le_sub le_rfl hlog1)) hb)
      _ = ((band m (2*m)).card : ℝ) * V := by rw [sum_const, nsmul_eq_mul]
      _ ≤ m*C*V := mul_le_mul_of_nonneg_right hcard hv
      _ = F (2*m) - F m := by
        dsimp only [V, F]
        rw [hdouble, Nat.cast_mul, Nat.cast_ofNat]
        field_simp
        ring
  · have h1 : 0 ≤ C * (A*(2*(Real.log u - Real.log t) + 4*a)/u) :=
      mul_nonneg hc (div_nonneg (mul_nonneg ha (by linarith)) (by positivity))
    have h2 : 0 ≤ C * (B*t*(Real.log u - Real.log t + 2*a)) :=
      mul_nonneg hc (mul_nonneg (by positivity) (by linarith))
    have he : Real.log 2 * Real.log 4 / Real.log t = a*C := by unfold a C; ring
    rw [he]
    dsimp only [F]
    simp only [div_eq_mul_inv] at h1 ⊢
    linarith only [h1,h2]

private lemma power_count {x : ℝ} {t R : ℕ} (hrt : t = R ^ 2)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ t ^ 5) :
    ((powerLeaks x t).card : ℝ) ≤ 3 * (t : ℝ)^2 * R := by
  classical
  let S := Icc 1 (t^2*R) ×ˢ Icc 2 (4 : ℕ)
  have hs : powerLeaks x t ⊆ S.image (fun v => v.1^v.2 - 2) := by
    intro p hp
    obtain ⟨hr,q,hq,_,h⟩ := mem_filter.mp hp
    obtain ⟨j,hj,he⟩ : ∃ j ∈ Icc 2 (4 : ℕ), p + 2 = q^j := by
      rcases h with h | h | h
      · exact ⟨2, by decide, h⟩
      · exact ⟨3, by decide, h⟩
      · exact ⟨4, by decide, h⟩
    have hsq : q^2 ≤ (t^2*R)^2 := by
      calc
        _ ≤ q^j := Nat.pow_le_pow_right hq.pos (mem_Icc.mp hj).1
        _ = p + 2 := he.symm
        _ ≤ t ^ 5 := hn p hr
        _ = _ := by rw [hrt]; ring
    have hle : q ≤ t^2*R := by
      apply Nat.mul_self_le_mul_self_iff.mp
      simpa only [sq] using hsq
    exact mem_image.mpr ⟨(q,j), mem_product.mpr ⟨mem_Icc.mpr ⟨hq.pos,hle⟩,hj⟩,
      by change q^j - 2 = p; omega⟩
  have hc := (card_le_card hs).trans card_image_le
  have he : S.card = t^2*R*3 := by simp [S, card_product, Nat.card_Icc]
  rw [he] at hc
  calc
    _ ≤ (S.card : ℝ) := Nat.cast_le.mpr (by rw [he]; exact hc)
    _ = _ := by rw [he]; push_cast; ring

private lemma uniform_count {x : ℝ} {q t R : ℕ} (hq : q.Prime) (htq : t < q)
    (hr : 2 ≤ R) (hrt : t = R ^ 2) (hn : ∀ p ∈ primeRows x, p + 2 ≤ t ^ 5) :
    ((mixedLeaks x t (t*t) q).card : ℝ) ≤
      (256 * (t : ℝ)^5 / (Real.log t)^2) / (q : ℝ)^2 +
      73728 * (t : ℝ)^2 / (Real.log t)^4 := by
  have hr' : (2 : ℝ) ≤ R := by exact_mod_cast hr
  have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hl : 0 < Real.log R := Real.log_pos (by linarith)
  have he : Real.log t = 2 * Real.log R := by rw [hrt, Nat.cast_pow, Real.log_pow]; norm_num
  have ht' : (t : ℝ) = (R : ℝ)^2 := by exact_mod_cast hrt
  have hj : (↑(t ^ 5/(q*q)) : ℝ) ≤ (t : ℝ)^5 / (q : ℝ)^2 := by
    rw [le_div_iff₀ (by positivity), sq]
    exact_mod_cast Nat.div_mul_le_self (t ^ 5) (q*q)
  refine (mixedLeaks_log_bound (u := t*t) hq htq (by nlinarith : R ≤ t) hr hn).trans ?_
  rw [he]
  apply add_le_add
  · refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj
      (by norm_num : (0 : ℝ) ≤ 64)) (by positivity : 0 ≤ (Real.log R)^2)).trans_eq ?_
    field_simp
    ring
  · rw [ht']
    have hsq := pow_le_pow_left₀ (show 0 ≤ (R : ℝ)+1 by positivity)
      (show (R : ℝ)+1 ≤ 3*R/2 by linarith) 2
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq
      (by positivity : 0 ≤ 2048 * (R : ℝ)^2)) (by positivity : 0 ≤ (Real.log R)^4)).trans_eq ?_
    field_simp
    ring

/-- Total upper bound on positive excess. The power and mixed terms
are both independent of the twin count and the choice of screen. -/
theorem logVote_cost_dyadic {x : ℝ} {t R D : ℕ} (z : ℕ) {y : ℕ → ℝ}
    (hr : 2 ≤ R) (hrt : t = R ^ 2) (hd : t = 2 ^ D)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ t ^ 5)
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    cost x (logVote z (t*t) (Real.log t) y) ≤
      3 * (t : ℝ)^2 * R / 2 + Real.log 2 * Real.log 4 * (t : ℝ)^4 *
        (512 / (Real.log t)^4 + 73728 / (Real.log t)^6) := by
  have ht : 2 ≤ t := by nlinarith
  have ht0 : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hl : 0 < Real.log t := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
  have hu : t*t = t * 2 ^ D := congrArg (t * ·) hd
  have hn' : ∀ p ∈ primeRows x, p + 2 ≤ t*t*(t*t)*t := by
    intro p hp
    exact (hn p hp).trans_eq (by ring)
  have h := logVote_cost_shapes (z := z) ht (by nlinarith : t < t*t) le_rfl hn' hy
  dsimp only at h
  have he : Real.log (↑(t*t) : ℝ) - Real.log t = Real.log t := by
    rw [Nat.cast_mul, Real.log_mul ht0.ne' ht0.ne']
    ring
  rw [he] at h
  have hm := band_tent_bound ht hu (fun q => ((mixedLeaks x t (t*t) q).card : ℝ))
    (A := 256 * (t : ℝ)^5 / (Real.log t)^2) (B := 73728 * (t : ℝ)^2 / (Real.log t)^4)
    (by positivity) (by positivity) (by
      intro q hq
      obtain ⟨hi,hp⟩ := mem_filter.mp hq
      exact uniform_count hp (mem_Ioc.mp hi).1 hr hrt hn)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * Real.log t)
  have hpow := mul_le_mul_of_nonneg_right (power_count hrt hn) hl.le
  refine (h.trans (add_le_add hpow hm)).trans_eq ?_
  rw [Nat.cast_mul]
  field_simp
  ring

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.band_tent_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms band_tent_bound

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.logVote_cost_dyadic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logVote_cost_dyadic

open ArithmeticFunction PrimeWordSampling
open scoped ArithmeticFunction.Moebius

/-- Sum a constant plus an inverse square on dyadic prime bands. -/
theorem band_reciprocal_bound {z v D : ℕ} (hz : 2 ≤ z) (hv : v = z * 2 ^ D)
    (f : ℕ → ℝ) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hf : ∀ q ∈ band z v, f q ≤ A / (q : ℝ) ^ 2 + B) :
    ∑ q ∈ band z v, f q ≤ Real.log 4 / Real.log z * (2*A/z + B*v) := by
  let C := Real.log 4 / Real.log z
  let F := fun m : ℕ => C * (B*m - 2*A/m)
  have hz' : 1 < (z : ℝ) := by exact_mod_cast (show 1 < z by omega)
  have hl := Real.log_pos hz'
  have hc : 0 ≤ C := div_nonneg (Real.log_nonneg (by norm_num)) hl.le
  refine (band_telescope hv f F ?_).trans ?_
  · intro m hm hmv
    have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hcard : ((band m (2*m)).card : ℝ) ≤ m*C := by
      unfold C
      rw [← mul_div_assoc, le_div_iff₀ hl]
      have hlog := Real.log_le_log (by linarith : (0 : ℝ) < z) (Nat.cast_le.mpr hm)
      exact (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)).trans
        (band_log_le (hz.trans hm))
    calc
      _ ≤ ∑ _q ∈ band m (2*m), (A / (m : ℝ)^2 + B) := by
        apply sum_le_sum
        intro q hq
        obtain ⟨hi,hp⟩ := mem_filter.mp hq
        obtain ⟨h1,h2⟩ := mem_Ioc.mp hi
        have hq' : q ∈ band z v := mem_filter.mpr
          ⟨mem_Ioc.mpr ⟨hm.trans_lt h1,h2.trans hmv⟩,hp⟩
        exact (hf q hq').trans (add_le_add
          (div_le_div_of_nonneg_left ha (by positivity : 0 < (m : ℝ)^2)
            (pow_le_pow_left₀ hm0.le (Nat.cast_le.mpr h1.le) 2)) le_rfl)
      _ = ((band m (2*m)).card : ℝ) * (A / (m : ℝ)^2 + B) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ m*C*(A / (m : ℝ)^2 + B) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = F (2*m) - F m := by
        dsimp only [F]
        rw [Nat.cast_mul, Nat.cast_ofNat]
        field_simp
        ring
  · dsimp only [F]
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ hc
    linarith only [show 0 ≤ 2 * A / v by positivity, show 0 ≤ B * z by positivity]

private lemma screened_factor {z p q : ℕ} (hk : hits z p = 0) (hq : q.Prime)
    (hd : q ∣ p + 2) : z < q := by
  by_contra! h
  have hh : 0 < hits z p := card_pos.mpr
    ⟨q,mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.two_le,h⟩,hq,hd⟩⟩
  omega

private lemma half_payment {p q z t : ℕ} {y : ℕ → ℝ} (ht : 2 ≤ t)
    (hy : 0 ≤ y p ∧ y p ≤ 1) (hk : hits z p = 0) (hq : q.Prime) (hd : q*q ∣ p+2) :
    2 * excess (logVote z (t*t) (Real.log t) y) p ≤ 1 := by
  have hs : ¬ Squarefree (p + 2) := fun hsf =>
    Nat.squarefree_iff_prime_squarefree.mp hsf q hq hd
  have hm : μ (p + 2) = 0 := by
    by_contra hne
    exact hs (moebius_ne_zero_iff_squarefree.mp hne)
  have hc : ¬ (p + 2).Prime := fun hp => hs hp.squarefree
  have hl := Real.log_pos (by exact_mod_cast (show 1 < t by omega) : 1 < (t : ℝ))
  have hw : logReading (t*t) (Real.log t) y p ≤ 1 :=
    (mul_le_of_le_one_right hy.1
      (sub_le_self _ (div_nonneg (charge_nonneg _ _) hl.le))).trans hy.2
  simp only [excess,primeBit,if_neg hc,logVote,if_pos hk,hm,Int.cast_zero,
    sub_zero,mul_one]
  rcases le_total (logReading (t*t) (Real.log t) y p / 2) 0 with h | h
  · rw [max_eq_right h]
    norm_num
  · rw [max_eq_left h]
    linarith only [hw]

/-- The screen forces the cofactor above z too, so only q in (z,v]
can occur in a mixed leak if every shifted row is at most v² z. -/
theorem logVote_cost_band {x : ℝ} {z t v : ℕ} {y : ℕ → ℝ}
    (ht : 2 ≤ t) (hn : ∀ p ∈ primeRows x, p + 2 ≤ t ^ 5)
    (hv : ∀ p ∈ primeRows x, p + 2 ≤ v * v * z)
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    2 * cost x (logVote z (t*t) (Real.log t) y) ≤ ((powerLeaks x t).card : ℝ) +
      ∑ q ∈ band z v, ((mixedLeaks x t (t*t) q).card : ℝ) := by
  classical
  have hid (S : Finset ℕ) (hs : S ⊆ primeRows x) :
      (S.card : ℝ) = ∑ p ∈ primeRows x, if p ∈ S then (1 : ℝ) else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul,mul_one]
  have hm (q : ℕ) := hid (mixedLeaks x t (t*t) q) (filter_subset _ _)
  rw [cost,Finset.mul_sum,hid (powerLeaks x t) (filter_subset _ _)]
  simp_rw [hm]
  rw [sum_comm (s := band z v),← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have ha : 0 ≤ (if p ∈ powerLeaks x t then (1 : ℝ) else 0) := by split <;> norm_num
  have hb (q : ℕ) (_ : q ∈ band z v) :
      0 ≤ (if p ∈ mixedLeaks x t (t*t) q then (1 : ℝ) else 0) := by split <;> norm_num
  have hsum := sum_nonneg hb
  by_cases he : 0 < 2 * excess (logVote z (t*t) (Real.log t) y) p
  · have ht0 : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    have hi := logVote_excess_iff (z := z) (u := t*t) ht (by nlinarith) le_rfl
      ((hn p hp).trans_eq (by ring)) (hy p hp)
    rw [show Real.log (↑(t*t) : ℝ) - Real.log t = Real.log t by
      rw [Nat.cast_mul, Real.log_mul ht0.ne' ht0.ne']; ring] at hi
    obtain ⟨hk,_,q,hq,htq,hs⟩ := hi.mp (pos_of_mul_pos_right he (by norm_num))
    have hd : q*q ∣ p+2 := by
      rcases hs with h | h | h | ⟨a,_,_,_,_,h⟩
      · exact ⟨1,by rw [h]; ring⟩
      · exact ⟨q,by rw [h]; ring⟩
      · exact ⟨q*q,by rw [h]; ring⟩
      · exact ⟨a,h⟩
    refine (half_payment ht (hy p hp) hk hq hd).trans ?_
    by_cases hpow : p ∈ powerLeaks x t
    · rw [if_pos hpow]
      exact le_add_of_nonneg_right hsum
    have hnq : ¬ (p + 2 = q^2 ∨ p + 2 = q^3 ∨ p + 2 = q^4) :=
      fun h => hpow (mem_filter.mpr ⟨hp,q,hq,htq,h⟩)
    obtain ⟨a,hap,hne,hta,hprod,he'⟩ :
        ∃ a : ℕ, a.Prime ∧ a ≠ q ∧ t < a ∧ t*t*t < q * a ∧ p + 2 = q * q * a := by
      rcases hs with h | h | h | h
      · exact (hnq (Or.inl h)).elim
      · exact (hnq (Or.inr (Or.inl h))).elim
      · exact (hnq (Or.inr (Or.inr h))).elim
      · exact h
    have hzq := screened_factor hk hq ((dvd_mul_right q q).trans hd)
    have hza := screened_factor hk hap (by rw [he']; exact dvd_mul_left _ _)
    have hqv : q ≤ v := by
      by_contra! h
      have hh := (Nat.mul_le_mul_right z (Nat.mul_le_mul h.le h.le)).trans_lt
        (Nat.mul_lt_mul_of_pos_left hza (Nat.mul_pos hq.pos hq.pos))
      exact (not_lt_of_ge (hv p hp)) (he'.symm ▸ hh : v*v*z < p+2)
    have hmem : q ∈ band z v := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hzq,hqv⟩,hq⟩
    have hm' : p ∈ mixedLeaks x t (t*t) q :=
      mem_filter.mpr ⟨hp,a,hap,hne,hta,hprod,he'⟩
    have hsingle := single_le_sum (f := fun b => if p ∈ mixedLeaks x t (t*t) b then
      (1 : ℝ) else 0) hb hmem
    rw [if_pos hm'] at hsingle
    exact hsingle.trans (le_add_of_nonneg_left ha)
  · exact (le_of_not_gt he).trans (add_nonneg ha hsum)

/-- Screen-sensitive estimate with a free sieve radius r and dyadic upper
endpoint v for the repeated factor. No signed-credit assumption is used. -/
theorem logVote_cost_screened {x : ℝ} {t R r z v D : ℕ} {y : ℕ → ℝ}
    (hrt : t = R ^ 2) (hr : 2 ≤ r) (hrt' : r ≤ t) (hz : t ≤ z)
    (hd : v = z * 2 ^ D) (hn : ∀ p ∈ primeRows x, p + 2 ≤ t ^ 5)
    (hv : ∀ p ∈ primeRows x, p + 2 ≤ v * v * z)
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    2 * cost x (logVote z (t*t) (Real.log t) y) ≤
      3 * (t : ℝ)^2 * R + Real.log 4 / Real.log z *
        (2 * (64 * (t : ℝ)^5 / (Real.log r)^2) / z +
          2048 * (r : ℝ)^2 * ((r : ℝ)+1)^2 / (Real.log r)^4 * v) := by
  have ht := hr.trans hrt'
  refine (logVote_cost_band ht hn hv hy).trans (add_le_add (power_count hrt hn)
    (band_reciprocal_bound (ht.trans hz) hd
      (fun q => ((mixedLeaks x t (t*t) q).card : ℝ))
      (A := 64 * (t : ℝ)^5 / (Real.log r)^2)
      (B := 2048 * (r : ℝ)^2 * ((r : ℝ)+1)^2 / (Real.log r)^4)
      (by positivity) (by positivity) ?_))
  intro q hq
  obtain ⟨hi,hp⟩ := mem_filter.mp hq
  have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr hp.pos
  have hj : (↑(t ^ 5/(q*q)) : ℝ) ≤ (t : ℝ)^5 / (q : ℝ)^2 := by
    rw [le_div_iff₀ (by positivity), sq]
    exact_mod_cast Nat.div_mul_le_self (t ^ 5) (q*q)
  refine (mixedLeaks_log_bound (u := t*t) hp (hz.trans_lt (mem_Ioc.mp hi).1)
    hrt' hr hn).trans (add_le_add ?_ le_rfl)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj
    (by norm_num : (0 : ℝ) ≤ 64)) (by positivity : 0 ≤ (Real.log r)^2)).trans_eq ?_
  ring

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.band_reciprocal_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms band_reciprocal_bound

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.logVote_cost_band' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logVote_cost_band

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.logVote_cost_screened' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logVote_cost_screened

end RiemannResearch.Analysis.OneOrdinate.MobiusScreen
