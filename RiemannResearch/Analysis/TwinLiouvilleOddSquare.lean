/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinLiouvilleScreen
import RiemannResearch.Analysis.TwinLiouvillePowers
import RiemannResearch.Analysis.TwinSieveExcess
import RiemannResearch.Analysis.TwinSignedRough
import RiemannResearch.Analysis.TwinMobiusScreen
import RiemannResearch.Analysis.OneSidedTwin
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Odd screened squares at shift two

The parity restriction forces a nontrivial cofactor after removing a prime
square. A nonempty family therefore absorbs the additive sieve error, with
no lower bound on the window size. For the signed credit use the exact
correction in TwinLiouvillePowers and pay separately for higher powers.
Adapted from the December 20 paper dispatch, section 2, using the local
finite two-form sieve throughout. Signed positivity remains open.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.OneOrdinate.MobiusScreen
open PrimeWordSampling

variable {x L : ℝ} {w z u M R q : ℕ} {y : ℕ → ℝ}

/-- Count only the rows that pass the parity test. -/
def oddSquareRows (x : ℝ) (w q : ℕ) : Finset ℕ :=
  (screenedSquareRows x w q).filter fun p => (p + 2).primeFactorsList.length % 2 = 1

/-- Dividing by q² cannot leave 1 on an odd row. -/
theorem oddSquareRows_size {p : ℕ} (hq : q.Prime) (hp : p ∈ oddSquareRows x w q) :
    q*q*w < p + 2 := by
  obtain ⟨hs,ho⟩ := mem_filter.mp hp
  obtain ⟨hr,a,ha⟩ := mem_filter.mp hs
  have hk := (mem_filter.mp hr).2
  have ha0 : 0 < a := by
    by_contra! h
    simp [show a = 0 by omega] at ha
  have ha1 : a ≠ 1 := by
    intro h
    have he : p + 2 = q^2 := by rw [ha,h,mul_one,pow_two]
    rw [he,hq.primeFactorsList_pow,List.length_replicate] at ho
    omega
  have hd : a ∣ p + 2 := by rw [ha]; exact dvd_mul_left _ _
  have hg := survivor_factor_gt hk (Nat.minFac_prime ha1) ((Nat.minFac_dvd a).trans hd)
  have haw := hg.trans_le (Nat.le_of_dvd ha0 (Nat.minFac_dvd a))
  rw [ha]
  exact Nat.mul_lt_mul_of_pos_left haw (Nat.mul_pos hq.pos hq.pos)

def squareSieveLoss (R w : ℕ) : ℝ :=
  64 / (Real.log R)^2 + (2048 * (R : ℝ)^2 * ((R : ℝ)+1)^2 / (Real.log R)^4) / w

/-- Absorb the complete-period error on nonempty bands only. -/
theorem oddSquareRows_cap (hr : 2 ≤ R) (hw : R ≤ w)
    (hq : q.Prime) (hqw : w < q) (hn : ∀ p ∈ primeRows x, p + 2 ≤ M) :
    ((oddSquareRows x w q).card : ℝ) ≤
      (M : ℝ) * squareSieveLoss R w / (q : ℝ)^2 := by
  have hw0 : 0 < (w : ℝ) := by exact_mod_cast (show 0 < w by omega)
  have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hlog : 0 < Real.log R := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  by_cases hh : (oddSquareRows x w q).Nonempty
  · obtain ⟨p,hp⟩ := hh
    have hp' : p ∈ primeRows x := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    have hmw : (w : ℝ) ≤ (M : ℝ) / (q : ℝ)^2 := by
      rw [le_div_iff₀ (by positivity),mul_comm,sq]
      exact_mod_cast (oddSquareRows_size hq hp).le.trans (hn p hp')
    have hJ : (↑(M / (q*q)) : ℝ) ≤ (M : ℝ) / (q : ℝ)^2 := by
      rw [le_div_iff₀ (by positivity),sq]
      exact_mod_cast Nat.div_mul_le_self M (q*q)
    let B := 2048 * (R : ℝ)^2 * ((R : ℝ)+1)^2 / (Real.log R)^4
    have he : B ≤ B / w * ((M : ℝ) / (q : ℝ)^2) := by
      calc
        B = B / w * w := (div_mul_cancel₀ B hw0.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hmw (by unfold B; positivity)
    have hsub : oddSquareRows x w q ⊆ screenedSquareRows x w q := filter_subset _ _
    refine (show ((oddSquareRows x w q).card : ℝ) ≤ (screenedSquareRows x w q).card from
      Nat.cast_le.mpr (card_le_card hsub)).trans
      ((screenedSquareRows_bound hr hw hq hqw hn).trans ?_)
    refine (add_le_add (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hJ (by norm_num : (0 : ℝ) ≤ 64))
      (sq_nonneg _)) he).trans_eq ?_
    unfold squareSieveLoss B
    ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hh,card_empty,Nat.cast_zero]
    unfold squareSieveLoss
    positivity

/-- Only odd rows in the repeated-prime support contribute. -/
theorem oddSurvivor_cost_odd_support (hu : 0 < u) (hL : 0 < L)
    (hw : w ≤ z ∨ L ≤ Real.log u - Real.log w)
    (hn : ∀ p ∈ primeRows x, L ≤ 3 * Real.log u - Real.log (p + 2 : ℕ))
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    cost x (oddSurvivor z (logReading u L y)) =
      ∑ p ∈ (band w u).biUnion (oddSquareRows x w),
        excess (oddSurvivor z (logReading u L y)) p := by
  rw [oddSurvivor_cost_support hu hL hw hn hy]
  symm
  apply sum_subset
  · intro p hp
    obtain ⟨q,hq,hs⟩ := mem_biUnion.mp hp
    exact mem_biUnion.mpr ⟨q,hq,(mem_filter.mp hs).1⟩
  intro p hp h
  obtain ⟨q,hq,hs⟩ := mem_biUnion.mp hp
  have he : ¬ (hits z p = 0 ∧ (p + 2).primeFactorsList.length % 2 = 1) :=
    fun ho => h (mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨hs,ho.2⟩⟩)
  have hb : 0 ≤ primeBit (p + 2) := by unfold primeBit; split <;> norm_num
  rw [excess,oddSurvivor,if_neg he,max_eq_right (sub_nonpos.mpr hb)]

/-- Below the first possible odd product of three surviving factors,
there is no excess even with only distinct-prime charges. -/
theorem oddSurvivor_cost_below_cube (hu : 0 < u) (hL : 0 < L)
    (hw : w ≤ z ∨ L ≤ Real.log u - Real.log w)
    (hn : ∀ p ∈ primeRows x, p + 2 < (w + 1) ^ 3 ∧ L ≤ 3 * Real.log u - Real.log (p + 2 : ℕ))
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    cost x (oddSurvivor z (logReading u L y)) = 0 := by
  rw [oddSurvivor_cost_odd_support hu hL hw (fun p hp => (hn p hp).2) hy]
  apply sum_eq_zero
  intro p hp
  obtain ⟨q,hq,hs⟩ := mem_biUnion.mp hp
  obtain ⟨hi,hqp⟩ := mem_filter.mp hq
  have hl : w + 1 ≤ q := (mem_Ioc.mp hi).1
  have hd := (mem_filter.mp (mem_filter.mp hs).1).2
  obtain ⟨a,ha⟩ := hd
  have hlt := oddSquareRows_size hqp hs
  rw [ha] at hlt
  have haw : w + 1 ≤ a := by
    by_contra! h
    exact hlt.not_ge (Nat.mul_le_mul_left _ (by omega))
  have hn' := (hn p (mem_filter.mp (mem_filter.mp (mem_filter.mp hs).1).1).1).1
  rw [ha, pow_succ, pow_two] at hn'
  exact (hn'.not_ge (Nat.mul_le_mul (Nat.mul_le_mul hl hl) haw)).elim

/-- No condition linking M to w⁶. No surviving tail in the charged band. -/
theorem oddSurvivor_cost_all_scales (hr : 2 ≤ R) (hrw : R ≤ w)
    (hu : 0 < u) (hL : 0 < L) (hw : w ≤ z ∨ L ≤ Real.log u - Real.log w)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ M ∧ L ≤ 3 * Real.log u - Real.log (p + 2 : ℕ))
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    cost x (oddSurvivor z (logReading u L y)) ≤
      Real.log 4 / Real.log w * (2 * ((M : ℝ) * squareSieveLoss R w) / w) := by
  classical
  let v := w * 2^u
  let T := (band w v).biUnion (oddSquareRows x w)
  let e := excess (oddSurvivor z (logReading u L y))
  have huv : u ≤ v := (Nat.lt_two_pow_self (n := u)).le.trans
    (Nat.le_mul_of_pos_left _ (by omega))
  have hm : ∀ p ∈ primeRows x, p + 2 ≤ M := fun p hp => (hn p hp).1
  have hb := band_reciprocal_bound (hr.trans hrw) (D := u) (v := v) rfl
    (fun q => ((oddSquareRows x w q).card : ℝ))
    (A := (M : ℝ) * squareSieveLoss R w) (B := 0)
    (by unfold squareSieveLoss; positivity) (le_refl 0)
    (fun q hq => by
      obtain ⟨hi,hqp⟩ := mem_filter.mp hq
      rw [add_zero]
      exact oddSquareRows_cap hr hrw hqp (mem_Ioc.mp hi).1 hm)
  rw [zero_mul,add_zero] at hb
  have hc : T.card ≤ ∑ q ∈ band w v, (oddSquareRows x w q).card := card_biUnion_le
  have hc' : (T.card : ℝ) ≤ ∑ q ∈ band w v, ((oddSquareRows x w q).card : ℝ) := by
    exact_mod_cast hc
  rw [oddSurvivor_cost_odd_support hu hL hw (fun p hp => (hn p hp).2) hy]
  let U := (band w u).biUnion (oddSquareRows x w)
  have hs : U ⊆ T := by
    intro p hp
    obtain ⟨q,hq,hp'⟩ := mem_biUnion.mp hp
    obtain ⟨hi,hqp⟩ := mem_filter.mp hq
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hi
    exact mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨mem_Ioc.mpr ⟨h1,h2.trans huv⟩,hqp⟩,hp'⟩
  have hrow (p : ℕ) (hp : p ∈ U) : e p ≤ 1 := by
    obtain ⟨q,_,hp'⟩ := mem_biUnion.mp hp
    have hpy := hy p (mem_filter.mp (mem_filter.mp (mem_filter.mp hp').1).1).1
    have h0 : 0 ≤ primeBit (p + 2) := by unfold primeBit; split <;> norm_num
    have ht : logReading u L y p ≤ y p :=
      mul_le_of_le_one_right hpy.1 (sub_le_self _ (div_nonneg (charge_nonneg _ _) hL.le))
    refine max_le ?_ zero_le_one
    refine (sub_le_self _ h0).trans ?_
    unfold oddSurvivor
    split
    · exact ht.trans hpy.2
    · exact zero_le_one
  refine le_trans ?_ (hc'.trans hb)
  calc
    _ ≤ ∑ _p ∈ U, (1 : ℝ) := sum_le_sum hrow
    _ = (U.card : ℝ) := by rw [sum_const,nsmul_eq_mul,mul_one]
    _ ≤ (T.card : ℝ) := Nat.cast_le.mpr (card_le_card hs)

/-- For the whole credit correction, pay once on odd squares and then
only for powers starting at the cube. No upper bound on multiplicity. -/
theorem oddSquareRows_copies (hr : 2 ≤ R) (hrz : R ≤ z)
    (hq : q.Prime) (hzq : z < q) (hn : ∀ p ∈ primeRows x, p + 2 ≤ M)
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    (∑ p ∈ primeRows x, oddSurvivor z y p * extraCopies q (p + 2)) ≤
      (M : ℝ) * (squareSieveLoss R z + 1 / z) / (q : ℝ)^2 := by
  classical
  let A := oddSquareRows x z q
  have hs : A ⊆ primeRows x := fun _ hp =>
    (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have hcard : (∑ p ∈ primeRows x, if p ∈ A then (1 : ℝ) else 0) = (A.card : ℝ) := by
    rw [← sum_filter, show (primeRows x).filter (· ∈ A) = A by
      ext p
      rw [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hs h,h⟩⟩,
      sum_const,nsmul_eq_mul,mul_one]
  have hrow (p : ℕ) (hp : p ∈ primeRows x) :
      oddSurvivor z y p * extraCopies q (p + 2) ≤ (if p ∈ A then (1 : ℝ) else 0) +
        (extraCopies q (p + 2) - if q*q ∣ p + 2 then (1 : ℝ) else 0) := by
    have hc : 0 ≤ extraCopies q (p + 2) := Nat.cast_nonneg _
    by_cases hk : hits z p = 0 ∧ (p + 2).primeFactorsList.length % 2 = 1
    · have he : p ∈ A ↔ q*q ∣ p + 2 := by
        exact ⟨fun h => (mem_filter.mp (mem_filter.mp h).1).2, fun h =>
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hp,hk.1⟩,h⟩,hk.2⟩⟩
      rw [oddSurvivor, if_pos hk, if_congr he rfl rfl,
        add_comm (if q*q ∣ p + 2 then (1 : ℝ) else 0), sub_add_cancel]
      exact mul_le_of_le_one_left hc (hy p hp).2
    · rw [oddSurvivor, if_neg hk, zero_mul]
      refine add_nonneg (by split <;> norm_num) ?_
      apply sub_nonneg.mpr
      split
      · rename_i hd
        rw [← pow_two] at hd
        have h2 := (hq.pow_dvd_iff_le_factorization (by omega : p + 2 ≠ 0)).mp hd
        unfold extraCopies
        exact_mod_cast (show 1 ≤ (p + 2).factorization q - 1 by omega)
      · exact hc
  refine (sum_le_sum hrow).trans ?_
  rw [sum_add_distrib,hcard]
  have hz0 : 0 < (z : ℝ) := Nat.cast_pos.mpr (by omega)
  have hzq' : (z : ℝ) ≤ (q : ℝ)-1 := by
    have : (z : ℝ)+1 ≤ q := by exact_mod_cast (show z+1 ≤ q by omega)
    linarith
  refine (add_le_add (oddSquareRows_cap hr hrz hq hzq hn)
    ((extraCopies_tail_bound hq hn).trans
      (div_le_div_of_nonneg_left (by positivity) hz0 hzq'))).trans_eq ?_
  ring

/-- Two-form sieve for the full signed difference, including negative rows.
Unlike the bound for positive excess, this needs no three-factor floor. -/
theorem oddSurvivor_loss_all_scales (hr : 2 ≤ R) (hrz : R ≤ z) (hu : z ≤ u)
    (hL : 0 < L) (hn : ∀ p ∈ primeRows x, p + 2 ≤ M)
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    credit x (liouvilleVote z u L y) ≤ credit x (oddSurvivor z (logReading u L y)) ∧
    credit x (oddSurvivor z (logReading u L y)) - credit x (liouvilleVote z u L y) ≤
      Real.log 4 / Real.log z * (2 * ((M : ℝ) * (squareSieveLoss R z + 1 / z)) / z) *
        (Real.log u - Real.log z) / L := by
  let v := z * 2^u
  let f := fun q => ∑ p ∈ primeRows x, oddSurvivor z y p * extraCopies q (p + 2)
  have hf (q : ℕ) : 0 ≤ f q := by
    apply sum_nonneg
    intro p hp
    refine mul_nonneg ?_ (Nat.cast_nonneg _)
    unfold oddSurvivor
    split
    · exact (hy p hp).1
    · exact le_rfl
  have huv : u ≤ v := (Nat.lt_two_pow_self (n := u)).le.trans
    (Nat.le_mul_of_pos_left _ (by omega))
  have hs : band z u ⊆ band z v := by
    intro q hq
    obtain ⟨hi,hp⟩ := mem_filter.mp hq
    obtain ⟨hl,hh⟩ := mem_Ioc.mp hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hh.trans huv⟩,hp⟩
  have hb := band_reciprocal_bound (hr.trans hrz) (D := u) (v := v) rfl f
    (A := (M : ℝ) * (squareSieveLoss R z + 1 / z)) (B := 0)
    (by unfold squareSieveLoss; positivity) (le_refl 0)
    (fun q hq => by
      obtain ⟨hi,hqp⟩ := mem_filter.mp hq
      rw [add_zero]
      exact oddSquareRows_copies hr hrz hqp (mem_Ioc.mp hi).1 hn hy)
  rw [zero_mul,add_zero] at hb
  have hl := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < z)) (Nat.cast_le.mpr hu)
  have hq0 (q : ℕ) (hq : q ∈ band z u) : 0 ≤ Real.log u - Real.log q := by
    obtain ⟨hi,hp⟩ := mem_filter.mp hq
    exact sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr hp.pos)
      (Nat.cast_le.mpr (mem_Ioc.mp hi).2))
  constructor
  · rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_right hL, oddSurvivor_correction hL]
    exact sum_nonneg fun q hq => mul_nonneg (hf q) (hq0 q hq)
  · rw [le_div_iff₀ hL,oddSurvivor_correction hL]
    have hsum := (sum_le_sum_of_subset_of_nonneg hs (fun q _ _ => hf q)).trans hb
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hl))
    rw [Finset.sum_mul]
    apply sum_le_sum
    intro q hq
    have hzq := (mem_Ioc.mp (mem_filter.mp hq).1).1
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.log_le_log
      (Nat.cast_pos.mpr (by omega : 0 < z)) (Nat.cast_le.mpr hzq.le)) _) (hf q)

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.oddSquareRows_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms oddSquareRows_size

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.oddSquareRows_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms oddSquareRows_cap

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.oddSurvivor_cost_odd_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms oddSurvivor_cost_odd_support

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.oddSurvivor_cost_below_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms oddSurvivor_cost_below_cube

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.oddSurvivor_cost_all_scales' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms oddSurvivor_cost_all_scales

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.oddSquareRows_copies' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms oddSquareRows_copies

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.oddSurvivor_loss_all_scales' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms oddSurvivor_loss_all_scales

/-- The cofactor sieve has no additive term on odd rows. We may thus
extend the summation endpoint until every charged prime lies on the rising
side of the tent. The charge cutoff u in the vote stays fixed. -/
theorem oddSurvivor_cost_tent (hr : 2 ≤ R) (hrw : R ≤ w)
    (hu : 0 < u) (hL : 0 < L) (hw : L ≤ Real.log u - Real.log w)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ M ∧ L ≤ 3 * Real.log u - Real.log (p + 2 : ℕ))
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    L * cost x (oddSurvivor z (logReading u L y)) ≤
      Real.log 2 * Real.log 4 / Real.log w *
        (4 * ((M : ℝ) * squareSieveLoss R w) / w) := by
  classical
  let v := w * 2^(u*u)
  let S := oddSquareRows x w
  let F := fun q : ℕ => min (Real.log q - Real.log w) (Real.log v - Real.log q)
  have huv : u*u ≤ v := (Nat.lt_two_pow_self (n := u*u)).le.trans
    (Nat.le_mul_of_pos_left _ (by omega))
  have hw0 : 0 < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have hF (q : ℕ) (hq : q ∈ band w v) : 0 ≤ F q := by
    obtain ⟨hi,hp⟩ := mem_filter.mp hq
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hi
    exact le_min (sub_nonneg.mpr (Real.log_le_log hw0 (Nat.cast_le.mpr ha.le)))
      (sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr hb)))
  have hb := band_tent_bound (hr.trans hrw) (D := u*u) (u := v) rfl
    (fun q => ((S q).card : ℝ)) (A := (M : ℝ) * squareSieveLoss R w) (B := 0)
    (by unfold squareSieveLoss; positivity) (le_refl 0)
    (fun q hq => by
      obtain ⟨hi,hqp⟩ := mem_filter.mp hq
      rw [add_zero]
      exact oddSquareRows_cap hr hrw hqp (mem_Ioc.mp hi).1 (fun p hp => (hn p hp).1))
  rw [mul_zero,zero_mul,add_zero] at hb
  have sub (q : ℕ) : S q ⊆ primeRows x := fun _ hp =>
    (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have hid (q : ℕ) : ((S q).card : ℝ) * F q =
      ∑ p ∈ primeRows x, if p ∈ S q then F q else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub q),sum_const,nsmul_eq_mul]
  rw [oddSurvivor_cost_odd_support hu hL (Or.inr hw) (fun p hp => (hn p hp).2) hy,
    Finset.mul_sum]
  refine le_trans ?_ hb
  change _ ≤ ∑ q ∈ band w v, ((S q).card : ℝ) * F q
  simp_rw [hid]
  rw [sum_comm (s := band w v)]
  have hs : (band w u).biUnion S ⊆ primeRows x := by
    intro p hp
    obtain ⟨q,_,h⟩ := mem_biUnion.mp hp
    exact sub q h
  have hnn (p q : ℕ) (hq : q ∈ band w v) :
      0 ≤ if p ∈ S q then F q else 0 := by
    split
    · exact hF q hq
    · exact le_rfl
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (fun p _ _ => sum_nonneg (hnn p)))
  apply sum_le_sum
  intro p hp
  obtain ⟨q,hq,hpq⟩ := mem_biUnion.mp hp
  obtain ⟨hi,hqp⟩ := mem_filter.mp hq
  obtain ⟨hwq,hqu⟩ := mem_Ioc.mp hi
  have hqv : q ∈ band w v := mem_filter.mpr ⟨mem_Ioc.mpr
    ⟨hwq,hqu.trans ((Nat.le_mul_of_pos_left u hu).trans huv)⟩,hqp⟩
  have hsingle := single_le_sum (f := fun b => if p ∈ S b then F b else 0) (hnn p) hqv
  rw [if_pos hpq] at hsingle
  refine le_trans ?_ hsingle
  have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr hqp.pos
  have hlog := Real.log_le_log (mul_pos hq0 hq0)
    (show (q : ℝ) * q ≤ v by exact_mod_cast (Nat.mul_le_mul hqu hqu).trans huv)
  rw [Real.log_mul hq0.ne' hq0.ne'] at hlog
  have hleft : Real.log q - Real.log w ≤ F q := by
    apply le_min le_rfl
    linarith only [hlog, Real.log_nonneg (show (1 : ℝ) ≤ w by exact_mod_cast
      (show 1 ≤ w by omega))]
  have hd := (dvd_mul_right q q).trans (mem_filter.mp (mem_filter.mp hpq).1).2
  have hc : Real.log u - Real.log q ≤ factorCharge u (p + 2) := by
    unfold factorCharge
    apply single_le_sum (f := fun b : ℕ => Real.log u - Real.log b)
    · intro b h
      obtain ⟨hi',hb'⟩ := mem_filter.mp (mem_filter.mp h).1
      exact sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr hb'.pos)
        (Nat.cast_le.mpr (mem_Ioc.mp hi').2))
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hqp.one_lt,hqu⟩,hqp⟩,hd⟩
  have hpy := hy p (sub q hpq)
  have h0 : 0 ≤ primeBit (p + 2) := by unfold primeBit; split <;> norm_num
  rw [excess]
  by_cases hsign : 0 ≤ oddSurvivor z (logReading u L y) p - primeBit (p + 2)
  case neg =>
    rw [max_eq_right (lt_of_not_ge hsign).le,mul_zero]
    exact hF q hqv
  rw [max_eq_left hsign]
  refine (mul_le_mul_of_nonneg_left (sub_le_self _ h0) hL.le).trans ?_
  unfold oddSurvivor
  split
  · have hid' : L * logReading u L y p = y p * (L - factorCharge u (p + 2)) := by
      unfold logReading
      field_simp
    rw [hid']
    exact (mul_le_mul_of_nonneg_left (show L - factorCharge u (p + 2) ≤ F q by
      linarith only [hc,hw,hleft]) hpy.1).trans (mul_le_of_le_one_left (hF q hqv) hpy.2)
  · rw [mul_zero]
    exact hF q hqv

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.oddSurvivor_cost_tent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms oddSurvivor_cost_tent

end RiemannResearch.Analysis.OneOrdinate.MobiusScreen
