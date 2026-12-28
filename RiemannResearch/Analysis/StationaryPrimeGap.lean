/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinSieveGram
import RiemannResearch.Analysis.StationaryTwinAnchors
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Order.Floor.Semiring
import RiemannResearch.Analysis.TwinPairSieve
import RiemannResearch.Analysis.TwinSieveMass
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

/-!
# Harmonic prime-pair sums for stationary anchor recovery

Adapted from TwinSieveGram and TwinPairSieve. The two local forbidden
residues are counted with multiplicity even when the shift vanishes
modulo the prime. This preserves exact centering for all shifts.
Harmonic averaging controls the resulting diagonal variance factors.
-/

noncomputable section
open Finset Filter
namespace RiemannResearch.Analysis.StationaryPrimeGap
open OneOrdinate.MobiusScreen StationaryTwinAnchors TwinPowerTransfer

private lemma translate_sum (P h : ℕ) (f : ℕ → ℝ) (hf : ∀ i, f (P + i) = f i) :
    ∑ i ∈ range P, f (h + i) = ∑ i ∈ range P, f i := by
  have he := sum_range_add f h P
  rw [Nat.add_comm h P, sum_range_add] at he
  simp_rw [hf] at he
  linarith

private lemma factor_sum (P : ℕ) (S : Finset ℕ) (f : ∀ p : ℕ, ZMod p → ℝ) (v : ℕ → ℝ)
    (hs : ∀ p ∈ S, p.Prime ∧ p ∣ P)
    (hv : ∀ p ∈ S, ∀ [Fact p.Prime], ∑ z : ZMod p, f p z = (p : ℝ) * v p) :
    ∑ i ∈ range P, (∏ p ∈ S, f p (↑(i + 1))) = (P : ℝ) * ∏ p ∈ S, v p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hps := hs p (mem_insert_self _ _)
    let inst : Fact p.Prime := ⟨hps.1⟩
    have ht (r) (hr : r ∈ S) := hs r (mem_insert_of_mem hr)
    have hi := ih ht (fun r hr => hv r (mem_insert_of_mem hr))
    let m := ∏ r ∈ S, r
    have hm : (m : ZMod p) ≠ 0 := by
      intro he
      have hm0 : m ≠ 0 := prod_ne_zero_iff.mpr fun r hr => (ht r hr).1.ne_zero
      have hmem := hps.1.mem_primeFactors ((ZMod.natCast_eq_zero_iff m p).mp he) hm0
      have heq : m.primeFactors = S := Nat.primeFactors_prod fun r hr => (ht r hr).1
      exact hp (heq ▸ hmem)
    let F := fun i : ℕ => ∏ r ∈ insert p S, f r (↑(i + 1))
    have hper (i : ℕ) : F (P + i) = F i := by
      apply prod_congr rfl
      intro r hr
      rw [add_assoc, Nat.cast_add, (ZMod.natCast_eq_zero_iff P r).mpr (hs r hr).2, zero_add]
    have hrow (i : ℕ) : ∑ z : ZMod p, F (z.val * m + i) =
        ((p : ℝ) * v p) * ∏ r ∈ S, f r (↑(i + 1)) := by
      let T : ZMod p → ZMod p := fun z => z * (m : ZMod p) + ↑(i + 1)
      have hinj : Function.Injective T := fun a b h => mul_right_cancel₀ hm (add_right_cancel h)
      let e : ZMod p ≃ ZMod p := Equiv.ofBijective T (Finite.injective_iff_bijective.mp hinj)
      rw [← hv p (mem_insert_self _ _), ← Equiv.sum_comp e (f p), sum_mul]
      apply sum_congr rfl
      intro z _
      unfold F
      rw [prod_insert hp]
      congr 1
      · change f p _ = f p (T z)
        rw [add_assoc, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
      · apply prod_congr rfl
        intro r hr
        have hd : r ∣ m := dvd_prod_of_mem (fun n : ℕ => n) hr
        rw [add_assoc, Nat.cast_add, Nat.cast_mul, (ZMod.natCast_eq_zero_iff m r).mpr hd,
          mul_zero, zero_add]
    have htot := sum_congr (show range P = range P from rfl) (fun i _ => hrow i)
    rw [sum_comm, ← mul_sum, hi] at htot
    simp_rw [translate_sum P _ F hper] at htot
    rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at htot
    rw [prod_insert hp]
    apply mul_left_cancel₀ (show (p : ℝ) ≠ 0 by exact_mod_cast hps.1.ne_zero)
    exact htot.trans (by ring)

private def atom (q p : ℕ) (z : ZMod p) : ℝ :=
  2 / (p : ℝ) - ((if z = 0 then 1 else 0) + (if z = -(q : ZMod p) then 1 else 0))

private def localVar (q p : ℕ) : ℝ :=
  (1 - 2 / (p : ℝ)) + (if p ∣ q then 1 else 0)

private lemma atom_sum (q p : ℕ) [Fact p.Prime] :
    ∑ z : ZMod p, atom q p z = 0 := by
  unfold atom
  rw [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp
  field_simp
  ring

private lemma atom_sq_sum (q p : ℕ) [Fact p.Prime] :
    ∑ z : ZMod p, atom q p z * atom q p z = (p : ℝ) * (2 / p * localVar q p) := by
  have he (z : ZMod p) : atom q p z * atom q p z =
      (2 / (p : ℝ) - localVar q p) * atom q p z + 2 / p * localVar q p := by
    unfold atom localVar
    by_cases h : p ∣ q
    · rw [if_pos h, (ZMod.natCast_eq_zero_iff q p).mpr h, neg_zero]
      split <;> ring
    · have ht : -(q : ZMod p) ≠ 0 := neg_ne_zero.mpr (mt (ZMod.natCast_eq_zero_iff q p).mp h)
      rw [if_neg h]
      by_cases hz : z = -(q : ZMod p)
      · rw [if_pos hz, if_neg (show z ≠ 0 by rw [hz]; exact ht)]
        ring
      · rw [if_neg hz]
        split <;> ring
  simp_rw [he]
  rw [sum_add_distrib, ← mul_sum, atom_sum, mul_zero, zero_add, sum_const,
    card_univ, ZMod.card, nsmul_eq_mul]

private def wt (q d i : ℕ) : ℝ :=
  if (¬ 2 ∣ d) ∧ Squarefree d then
    ∏ p ∈ d.primeFactors, atom q p (↑(i + 1))
  else 0

private lemma ratio_bounds {p : ℕ} (hp : p.Prime) : 0 ≤ 2 / (p : ℝ) ∧ 2 / (p : ℝ) ≤ 1 := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  exact ⟨by positivity, (div_le_iff₀ (by linarith : (0 : ℝ) < p)).mpr (by linarith)⟩

private lemma wt_abs (q d i : ℕ) : |wt q d i| ≤ d := by
  unfold wt
  split
  next hd =>
    rw [Finset.abs_prod]
    have he : (∏ p ∈ d.primeFactors, (p : ℝ)) = d := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd.2]
    refine le_trans ?_ he.le
    apply prod_le_prod (fun p _ => abs_nonneg _)
    intro p hp
    obtain ⟨ha, hb⟩ := ratio_bounds (Nat.prime_of_mem_primeFactors hp)
    have hc : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    unfold atom
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  · simp

private def coord (q : ℕ) (A : Finset ℕ) (p : ℕ) (z : ZMod p) : ℝ :=
  if p ∈ A then atom q p z else 1

private lemma extend_prod (q i : ℕ) {A S : Finset ℕ} (h : A ⊆ S) :
    (∏ p ∈ A, atom q p (↑(i + 1))) = ∏ p ∈ S, coord q A p (↑(i + 1)) := by
  have one : ∀ p ∈ S, p ∉ A → coord q A p (↑(i + 1)) = 1 := fun p _ hp => by simp [coord, hp]
  rw [← prod_subset h one]
  exact prod_congr rfl fun p hp => by simp [coord, hp]

private def moment (q : ℕ) (A B : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ A then (if p ∈ B then 2 / p * localVar q p else 0)
  else (if p ∈ B then 0 else 1)

private lemma gram_entry {q d e : ℕ}
    (hd : (¬ 2 ∣ d) ∧ Squarefree d) (he : (¬ 2 ∣ e) ∧ Squarefree e) :
    (∑ i ∈ range (d * e), wt q d i * wt q e i) /
      ↑(d * e) = ∏ p ∈ d.primeFactors ∪ e.primeFactors, moment q d.primeFactors e.primeFactors p := by
  let A := d.primeFactors
  let B := e.primeFactors
  let S := A ∪ B
  let f := fun (p : ℕ) (z : ZMod p) => coord q A p z * coord q B p z
  have hs (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p ∣ d * e := by
    rcases mem_union.mp hp with h | h
    · exact ⟨Nat.prime_of_mem_primeFactors h, dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors h) _⟩
    · exact ⟨Nat.prime_of_mem_primeFactors h,
        dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors h) _⟩
  have hv (p) (hp : p ∈ S) [Fact p.Prime] :
      ∑ z : ZMod p, f p z = (p : ℝ) * moment q A B p := by
    by_cases ha : p ∈ A <;> by_cases hb : p ∈ B <;>
      simp [f, coord, moment, ha, hb, atom_sum, atom_sq_sum, ZMod.card]
  have h := factor_sum (d * e) S f (moment q A B)
    hs hv
  have hd0 := hd.2.ne_zero
  have he0 := he.2.ne_zero
  apply (div_eq_iff (show (↑(d * e) : ℝ) ≠ 0 by positivity)).mpr
  rw [mul_comm _ (↑(d * e) : ℝ)]
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro i _
  rw [wt, wt, if_pos hd, if_pos he,
    extend_prod q i (show A ⊆ S from subset_union_left),
    extend_prod q i (show B ⊆ S from subset_union_right), ← prod_mul_distrib]

private def gram (q R : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R,
    (∑ i ∈ range (d * e), wt q d i * wt q e i) / ↑(d * e)

private def varProd (S : Finset ℕ) (q : ℕ) : ℝ := ∏ p ∈ S, localVar q p

private def gain (R : ℕ) : ℝ := ∑ d ∈ Icc 1 R, sieveWeight d ∅

private theorem gram_diag (q R : ℕ) :
    gram q R = ∑ d ∈ Icc 1 R, sieveWeight d ∅ * varProd d.primeFactors q := by
  unfold gram
  apply sum_congr rfl
  intro d hd
  by_cases h : (¬ 2 ∣ d) ∧ Squarefree d
  · rw [sum_eq_single_of_mem d hd]
    · rw [gram_entry h h, union_idempotent, sieveWeight, if_pos h, varProd, ← prod_mul_distrib]
      exact prod_congr rfl fun p hp => by simp [moment, hp]
    · intro e he hne
      by_cases h' : (¬ 2 ∣ e) ∧ Squarefree e
      · rw [gram_entry h h']
        have hdiff : d.primeFactors ≠ e.primeFactors := by
          intro heq
          apply hne
          calc
            e = ∏ p ∈ e.primeFactors, p := (Nat.prod_primeFactors_of_squarefree h'.2).symm
            _ = ∏ p ∈ d.primeFactors, p := by rw [heq]
            _ = d := Nat.prod_primeFactors_of_squarefree h.2
        obtain ⟨p, hp⟩ : ∃ p, ¬ (p ∈ d.primeFactors ↔ p ∈ e.primeFactors) :=
          not_forall.mp (fun hall => hdiff (Finset.ext hall))
        by_cases ha : p ∈ d.primeFactors
        · have hb : p ∉ e.primeFactors := fun hh => hp (iff_of_true ha hh)
          exact prod_eq_zero (mem_union.mpr (Or.inl ha)) (by simp [moment, ha, hb])
        · have hb : p ∈ e.primeFactors := by by_contra hh; exact hp (iff_of_false ha hh)
          exact prod_eq_zero (mem_union.mpr (Or.inr hb)) (by simp [moment, ha, hb])
      · simp only [wt, if_neg h', mul_zero, sum_const_zero, zero_div]
  · simp only [wt, sieveWeight, if_neg h, zero_mul, sum_const_zero, zero_div]

private theorem period_upper (f : ℕ → ℝ) {P : ℕ} (hp : 0 < P)
    (hper : ∀ i, f (i + P) = f i) {A : ℝ} (ha : 0 ≤ A)
    (hf : ∀ i, |f i| ≤ A) (J : ℕ) :
    ∑ i ∈ range J, f i ≤ J * ((∑ i ∈ range P, f i) / (P : ℝ)) + 2 * P * A := by
  have hp' : 0 < (P : ℝ) := by positivity
  induction J using Nat.strong_induction_on with
  | h J ih =>
    by_cases hj : J < P
    · have hlo : -A ≤ (∑ i ∈ range P, f i) / (P : ℝ) := by
        apply (le_div_iff₀ hp').mpr
        have hh := sum_le_sum (s := range P) (fun i _ => (abs_le.mp (hf i)).1)
        simpa only [sum_const, card_range, nsmul_eq_mul, mul_comm (-A)] using hh
      have hu : ∑ i ∈ range J, f i ≤ (J : ℝ) * A := by
        simpa only [sum_const, card_range, nsmul_eq_mul] using
          (sum_le_sum (s := range J) (fun i _ => (abs_le.mp (hf i)).2))
      have hj' : (J : ℝ) ≤ P := by exact_mod_cast hj.le
      linarith [mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α := ℝ) J),
        mul_le_mul_of_nonneg_right hj' ha]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hj)
      have hi := ih k (by omega)
      have he : (P : ℝ) * ((∑ i ∈ range P, f i) / P) = ∑ i ∈ range P, f i := by
        field_simp
      rw [hk, sum_range_add, Nat.cast_add, add_mul, he]
      simp_rw [show ∀ i, f (P + i) = f i from fun i => by rw [add_comm, hper]]
      linarith

private lemma wt_period {d P : ℕ} (hd : d ∣ P) (q i : ℕ) :
    wt q d (i + P) = wt q d i := by
  unfold wt
  split
  · apply prod_congr rfl
    intro p hp
    have hs := dvd_trans (Nat.dvd_of_mem_primeFactors hp) hd
    rw [show i + P + 1 = i + 1 + P by omega, Nat.cast_add, (ZMod.natCast_eq_zero_iff P p).mpr hs,
      add_zero]
  · rfl

private theorem sq_bound (q R J : ℕ) :
    ∑ i ∈ range J, (∑ d ∈ Icc 1 R, wt q d i) ^ 2 ≤
      J * gram q R + 2 * (∑ d ∈ Icc 1 R, (d : ℝ) * d) ^ 2 := by
  let S := Icc 1 R
  let w := wt q
  have expand (v : ℕ → ℝ) :
      (∑ d ∈ S, v d)^2 = ∑ d ∈ S, ∑ e ∈ S, v d * v e := by
    rw [sq, sum_mul]
    simp_rw [mul_sum]
  change ∑ i ∈ range J, (∑ d ∈ S, w d i)^2 ≤
    J * (∑ d ∈ S, ∑ e ∈ S, (∑ i ∈ range (d * e), w d i * w e i) / ↑(d * e)) +
      2 * (∑ d ∈ S, (d : ℝ) * (d : ℝ))^2
  simp_rw [expand, mul_sum, ← sum_add_distrib]
  rw [sum_comm]
  apply sum_le_sum
  intro d hd
  rw [sum_comm]
  apply sum_le_sum
  intro e he
  have hp : 0 < d * e := Nat.mul_pos (mem_Icc.mp hd).1 (mem_Icc.mp he).1
  have hper (i : ℕ) : w d (i + d * e) * w e (i + d * e) = w d i * w e i := by
    unfold w
    rw [wt_period (dvd_mul_right d e), wt_period (dvd_mul_left e d)]
  have ha : 0 ≤ (d : ℝ) * (e : ℝ) := by positivity
  have hf (i : ℕ) : |w d i * w e i| ≤ (d : ℝ) * (e : ℝ) := by
    rw [abs_mul]
    exact mul_le_mul (wt_abs q d i) (wt_abs q e i) (abs_nonneg _) (Nat.cast_nonneg _)
  refine (period_upper (fun i => w d i * w e i) hp hper ha hf J).trans_eq ?_
  simp only [Nat.cast_mul]
  ring

private lemma var_nonneg {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) (q : ℕ) :
    0 ≤ varProd S q := by
  unfold varProd
  apply prod_nonneg
  intro p hp
  unfold localVar
  exact add_nonneg (sub_nonneg.mpr (ratio_bounds (hs p hp)).2) (by split <;> norm_num)

/-- In the divisible branch, q ↦ q/p is injective and preserves every remaining
local factor because the moduli are distinct primes. -/
private lemma var_divisor {p : ℕ} {S : Finset ℕ} (hp : p.Prime) (hps : p ∉ S)
    (hs : ∀ r ∈ S, r.Prime) (M : ℕ) :
    ∑ q ∈ (Icc 1 M).filter (fun q => p ∣ q), varProd S q / q ≤
      (1 / (p : ℝ)) * ∑ q ∈ Icc 1 M, varProd S q / q := by
  let A := (Icc 1 M).filter fun q => p ∣ q
  let f := fun q : ℕ => q / p
  have he (q : ℕ) (hq : q ∈ A) : p * f q = q := Nat.mul_div_cancel' (mem_filter.mp hq).2
  have hi : Set.InjOn f (↑A : Set ℕ) := by
    intro a ha b hb hab
    exact (he a ha).symm.trans ((congrArg (p * ·) hab).trans (he b hb))
  have hi' : A.image f ⊆ Icc 1 M := by
    intro a ha
    obtain ⟨q, hq, rfl⟩ := mem_image.mp ha
    have hq' := mem_Icc.mp (mem_filter.mp hq).1
    have ht := he q hq
    exact mem_Icc.mpr ⟨by by_contra! h; rw [show f q = 0 by omega, mul_zero] at ht; omega,
      le_trans (Nat.div_le_self _ _) hq'.2⟩
  calc
    _ = (1 / (p : ℝ)) * ∑ q ∈ A.image f, varProd S q / q := by
      rw [sum_image hi, mul_sum]
      refine sum_congr rfl fun q hq => ?_
      have hv : varProd S q = varProd S (f q) := by
        unfold varProd
        refine prod_congr rfl fun r hr => ?_
        have hn : ¬ r ∣ p := by
          intro hd
          rcases hp.eq_one_or_self_of_dvd r hd with h | h
          · exact (hs r hr).ne_one h
          · exact hps (h ▸ hr)
        have hf : r ∣ q ↔ r ∣ f q := by
          conv_lhs => rw [← he q hq, (hs r hr).dvd_mul]
          simp [hn]
        simp only [localVar, hf]
      rw [hv]
      conv_lhs => arg 2; rw [← he q hq, Nat.cast_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hi' (fun i _ _ =>
        div_nonneg (var_nonneg hs i) (Nat.cast_nonneg _))) (by positivity)

private def H (M : ℕ) : ℝ := ∑ q ∈ Icc 1 M, 1 / (q : ℝ)

/-- No singular-series hypothesis enters the harmonic average. -/
private lemma var_average {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) (M : ℕ) :
    (∑ q ∈ Icc 1 M, varProd S q / q) ≤ H M := by
  induction S using Finset.induction_on with
  | empty => simp [varProd, H]
  | @insert p S hp ih =>
    have hP := hs p (mem_insert_self _ _)
    have hS : ∀ r ∈ S, r.Prime := fun r hr => hs r (mem_insert_of_mem hr)
    let A := ∑ q ∈ Icc 1 M, varProd S q / q
    have ha : 0 ≤ A := sum_nonneg fun q _ => div_nonneg (var_nonneg hS _) (Nat.cast_nonneg _)
    have he (q : ℕ) : varProd (insert p S) q / q =
        (1 - 2 / (p : ℝ)) * (varProd S q / q) +
        (if p ∣ q then varProd S q / q else 0) := by
      unfold varProd
      rw [prod_insert hp, localVar]
      split_ifs <;> ring
    simp_rw [he]
    rw [sum_add_distrib, ← mul_sum, ← sum_filter]
    refine (add_le_add le_rfl (var_divisor hP hp hS M)).trans ?_
    change (1 - 2 / (p:ℝ)) * A + 1 / (p:ℝ) * A ≤ H M
    refine le_trans ?_ (ih hS)
    change _ ≤ A
    calc
      _ = A - (1 / (p:ℝ)) * A := by ring
      _ ≤ A := sub_le_self _ (mul_nonneg (by positivity) ha)

private theorem gram_average (R M : ℕ) :
    (∑ q ∈ Icc 1 M, gram q R / q) ≤ gain R * H M := by
  simp_rw [gram_diag, sum_div]
  unfold gain
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun d _ => ?_
  simp_rw [mul_div_assoc]
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left (var_average (S := d.primeFactors) (fun p hp =>
    Nat.prime_of_mem_primeFactors hp) M) ?_
  unfold sieveWeight
  split
  · simp only [notMem_empty, if_false, sub_zero]
    exact prod_nonneg fun _ _ => by positivity
  · exact le_rfl

private def sqSum (R J : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 J, (∑ i ∈ range J, (∑ d ∈ Icc 1 R, wt q d i)^2) / q

private theorem sqSum_le (R J : ℕ) :
    sqSum R J ≤ ((J:ℝ) * gain R + 2 * (R:ℝ)^6) * H J := by
  have ha : (∑ d ∈ Icc 1 R, (d:ℝ) * d) ≤ (R:ℝ)^3 := by
    calc
      _ ≤ ∑ _d ∈ Icc 1 R, (R:ℝ) * R := by
        refine sum_le_sum fun d hd => ?_
        have h : (d:ℝ) ≤ R := by exact_mod_cast (mem_Icc.mp hd).2
        gcongr
      _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]; ring
  have ha₀ : 0 ≤ ∑ d ∈ Icc 1 R, (d:ℝ) * d := sum_nonneg fun _ _ => by positivity
  have hb : (∑ d ∈ Icc 1 R, (d:ℝ) * d)^2 ≤ (R:ℝ)^6 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ ha₀ ha 2
  have hc (q : ℕ) : (∑ i ∈ range J, (∑ d ∈ Icc 1 R, wt q d i)^2) / (q:ℝ) ≤
      (J:ℝ) * (gram q R / q) + 2 * (R:ℝ)^6 * (1 / (q:ℝ)) := by
    rw [← mul_div_assoc, ← mul_div_assoc, mul_one, ← add_div]
    exact div_le_div_of_nonneg_right ((sq_bound q R J).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by norm_num)))) (Nat.cast_nonneg _)
  refine (sum_le_sum fun q (_ : q ∈ Icc 1 J) => hc q).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, add_mul, mul_assoc (J:ℝ) (gain R) (H J)]
  exact add_le_add (mul_le_mul_of_nonneg_left (gram_average R J) (Nat.cast_nonneg J)) le_rfl

private theorem cutoff_level {X : ℕ} (hX : 3 ≤ X) (hx : 96 ≤ Real.log X) :
    ∃ R : ℕ, R ≤ X ∧ (R:ℝ)^6 ≤ X ∧ 1 ≤ gain R ∧
      (Real.log X)^2 ≤ 9216 * gain R := by
  let u := Real.exp (Real.log X / 6)
  let R := ⌊u⌋₊
  have hx' : (3:ℝ) ≤ X := by exact_mod_cast hX
  have hu : 0 < u := Real.exp_pos _
  have hr : (R:ℝ) ≤ u := Nat.floor_le hu.le
  have hs : u < (R:ℝ) + 1 := Nat.lt_floor_add_one _
  have hr2 : (2:ℝ) ≤ R := by
    have h : (2:ℝ) ≤ u := by
      dsimp [u]
      linarith [Real.add_one_le_exp (Real.log X / 6)]
    exact_mod_cast (Nat.le_floor (by exact_mod_cast h) : 2 ≤ R)
  have hr6 : (R:ℝ)^6 ≤ (X:ℝ) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hr 6).trans_eq ?_
    dsimp [u]
    rw [← Real.exp_nat_mul, show ((6:ℕ):ℝ) * (Real.log X / 6) = Real.log X by
      norm_num <;> ring, Real.exp_log (by linarith : (0:ℝ)<X)]
  have hrx : R ≤ X := by
    exact_mod_cast (le_trans (le_self_pow₀ (by linarith : (1:ℝ) ≤ R)
      (by norm_num : (6:ℕ) ≠ 0)) hr6)
  have hl := Real.log_le_log hu (show u ≤ (R:ℝ)^2 by nlinarith)
  unfold u at hl
  rw [Real.log_exp, Real.log_pow] at hl
  norm_num at hl
  have hg : (Real.log R)^2 / 64 ≤ gain R :=
    (sieveMass_lower (show 1 ≤ R by exact_mod_cast (show (1:ℝ) ≤ R by linarith))).trans
      (sieveMass_le_weight R)
  have h₁ : (Real.log X)^2 ≤ 9216 * gain R := by
    nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ Real.log X)
      (by linarith : Real.log X ≤ 12 * Real.log R) 2]
  exact ⟨R, hrx, hr6, by nlinarith, h₁⟩

private lemma H_le {X : ℕ} (hX : 3 ≤ X) (hx : 96 ≤ Real.log X) :
    H (3 * X) ≤ 3 * Real.log X := by
  have he (M : ℕ) : H M = (harmonic M:ℝ) := by
    simp [H, harmonic_eq_sum_Icc, one_div]
  rw [he]
  refine (harmonic_le_one_add_log (3 * X)).trans ?_
  have h : (3:ℝ) ≤ X := by exact_mod_cast hX
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by linarith : (X:ℝ) ≠ 0)]
  linarith [Real.log_le_log (by norm_num : (0:ℝ)<3) h]

private lemma wt_rough {q d i R : ℕ} (hd : d ≤ R)
    (h₁ : (i + 1).Prime) (h₂ : (i + 1 + q).Prime) (hr : R < i + 1) :
    wt q d i = sieveWeight d ∅ := by
  unfold wt sieveWeight
  split
  · refine prod_congr rfl fun p hp => ?_
    have hp₁ := (Nat.prime_of_mem_primeFactors hp).two_le
    have hp₂ := Nat.le_of_mem_primeFactors hp
    have hne : (↑(i + 1) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h
      rcases h₁.eq_one_or_self_of_dvd p h with h | h <;> omega
    have hne' : (↑(i + 1) : ZMod p) ≠ -(q : ZMod p) := by
      intro h
      have he : (↑(i + 1 + q) : ZMod p) = 0 := by rw [Nat.cast_add, h, neg_add_cancel]
      rcases h₂.eq_one_or_self_of_dvd p ((ZMod.natCast_eq_zero_iff (i + 1 + q) p).mp he)
        with h | h <;> omega
    simp only [atom, if_neg hne, if_neg hne', add_zero, notMem_empty, if_false]
  · rfl

private def oneWay (a b : ℕ) : ℝ :=
  if a < b then 1 / ((b:ℝ) - a) else 0

private theorem directed_bound {X R : ℕ} (hr : R ≤ X) {s t : Finset ℕ}
    {f g : ℕ → ℕ} (hf : Function.Injective f) (hg : Function.Injective g)
    (hs : ∀ n ∈ s, X < f n ∧ f n ≤ 3 * X ∧ (f n).Prime)
    (ht : ∀ m ∈ t, X < g m ∧ g m ≤ 3 * X ∧ (g m).Prime) :
    (∑ n ∈ s, ∑ m ∈ t, oneWay (f n) (g m)) * gain R ^ 2 ≤ sqSum R (3 * X) := by
  let A := (s ×ˢ t).filter (fun u => f u.1 < g u.2)
  let space := (Icc 1 (3 * X)) ×ˢ (range (3 * X))
  let F : ℕ × ℕ → ℕ × ℕ := fun u => (g u.2 - f u.1, f u.1 - 1)
  let W : ℕ × ℕ → ℝ := fun a => (∑ d ∈ Icc 1 R, wt a.1 d a.2)^2 / a.1
  have hm (u : ℕ × ℕ) (hu : u ∈ A) :
      (X < f u.1 ∧ f u.1 ≤ 3 * X ∧ (f u.1).Prime) ∧
      (X < g u.2 ∧ g u.2 ≤ 3 * X ∧ (g u.2).Prime) ∧ f u.1 < g u.2 := by
    obtain ⟨hu, hlt⟩ := mem_filter.mp hu
    obtain ⟨hn, hk⟩ := mem_product.mp hu
    exact ⟨hs _ hn, ht _ hk, hlt⟩
  have hi : Set.InjOn F (↑A : Set (ℕ × ℕ)) := by
    intro a ha b hb he
    have ha' := hm a ha
    have hb' := hm b hb
    have e₁ := congrArg Prod.fst he
    have e₂ := congrArg Prod.snd he
    dsimp [F] at e₁ e₂
    exact Prod.ext (hf (by omega)) (hg (by omega))
  have hsub : A.image F ⊆ space := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
    have hu' := hm u hu
    simp only [space, mem_product, mem_range, mem_Icc, F]
    omega
  calc
    _ = ∑ u ∈ A, (1 / ((g u.2:ℝ) - f u.1)) * gain R^2 := by
      unfold A oneWay
      rw [← sum_mul, sum_filter, sum_product]
    _ = ∑ a ∈ A.image F, W a := by
      rw [sum_image hi]
      refine sum_congr rfl fun u hu => ?_
      obtain ⟨⟨hl, _, h₁⟩, ⟨_, _, h₂⟩, hlt⟩ := hm u hu
      have he : f u.1 - 1 + 1 = f u.1 := by omega
      have he' : f u.1 - 1 + 1 + (g u.2 - f u.1) = g u.2 := by omega
      have hw : (∑ d ∈ Icc 1 R, wt (g u.2 - f u.1) d (f u.1 - 1)) = gain R := by
        refine sum_congr rfl fun d hd => ?_
        exact wt_rough (mem_Icc.mp hd).2 (by rw [he]; exact h₁)
          (by rw [he']; exact h₂) (by omega)
      dsimp [W, F]
      rw [hw, Nat.cast_sub hlt.le]
      ring
    _ ≤ ∑ a ∈ space, W a :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold W; positivity)
    _ = _ := by
      unfold space W sqSum
      rw [sum_product]
      simp_rw [sum_div]

private lemma gap_majorant (n m a : ℕ) (ha : a ≤ 2) :
    1 / |(n:ℝ) - m| ≤ 3 * oneWay (n + a) m + 3 * oneWay m (n + a) +
      (if n + a=m then (1:ℝ) else 0) := by
  have hn (u v : ℕ) : 0 ≤ oneWay u v := by
    unfold oneWay
    split
    next h => exact div_nonneg (by norm_num) (sub_nonneg.mpr (by exact_mod_cast h.le))
    next => exact le_rfl
  by_cases he : n = m
  · rw [he, sub_self, abs_zero, div_zero]
    exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (hn _ _))
      (mul_nonneg (by norm_num) (hn _ _))) (by split <;> norm_num)
  have hh : 1 ≤ |(n:ℝ) - m| := by
    rcases lt_or_gt_of_ne he with hl | hl
    · have h' : (n:ℝ) + 1 ≤ m := by exact_mod_cast (show n + 1 ≤ m by omega)
      linarith [neg_le_abs ((n:ℝ) - m)]
    · have h' : (m:ℝ) + 1 ≤ n := by exact_mod_cast (show m + 1 ≤ n by omega)
      linarith [le_abs_self ((n:ℝ) - m)]
  have ha' : (a:ℝ) ≤ 2 := by exact_mod_cast ha
  have hp : 0 < |(n:ℝ) - m| := by linarith
  rcases lt_trichotomy (n + a) m with h|h|h
  · have hm : (↑(n + a):ℝ) < m := by exact_mod_cast h
    rw [oneWay, oneWay, if_pos h, if_neg (not_lt.mpr h.le), mul_zero, add_zero,
      if_neg h.ne, add_zero, ← mul_div_assoc, div_le_div_iff₀ hp (sub_pos.mpr hm)]
    push_cast
    linarith [neg_le_abs ((n:ℝ) - m), Nat.cast_nonneg (α:=ℝ) a]
  · rw [if_pos h]
    refine le_trans ?_ (le_add_of_nonneg_left
      (add_nonneg (mul_nonneg (by norm_num) (hn _ _)) (mul_nonneg (by norm_num) (hn _ _))))
    rw [div_le_iff₀ hp, one_mul]
    exact hh
  · have hm : (m:ℝ) < ↑(n + a) := by exact_mod_cast h
    rw [oneWay, oneWay, if_neg (not_lt.mpr h.le), if_pos h, mul_zero, zero_add,
      if_neg h.ne', add_zero, ← mul_div_assoc, div_le_div_iff₀ hp (sub_pos.mpr hm)]
    push_cast
    linarith [le_abs_self ((n:ℝ) - m)]

private theorem directed_log {X : ℕ} (hX : 3 ≤ X) (hx : 96 ≤ Real.log X)
    {s t : Finset ℕ} {f g : ℕ → ℕ} (hf : Function.Injective f) (hg : Function.Injective g)
    (hs : ∀ n ∈ s, X < f n ∧ f n ≤ 3 * X ∧ (f n).Prime)
    (ht : ∀ m ∈ t, X < g m ∧ g m ≤ 3 * X ∧ (g m).Prime) :
    (∑ n ∈ s, ∑ m ∈ t, oneWay (f n) (g m)) ≤ 138240 * X / Real.log X := by
  obtain ⟨R, hrx, hr, hg₁, hg₂⟩ := cutoff_level hX hx
  have hl : 0 < Real.log X := by linarith
  have hg₀ : 0 < gain R := by linarith
  have hJ : ((↑(3 * X):ℝ) * gain R + 2 * (R:ℝ)^6) ≤ 5 * X * gain R := by
    push_cast
    linarith [mul_le_mul_of_nonneg_left hg₁ (Nat.cast_nonneg (α:=ℝ) X)]
  have hh : 0 ≤ H (3 * X) := by unfold H; exact sum_nonneg fun _ _ => by positivity
  calc
    _ ≤ (15 * X * gain R * Real.log X) / gain R ^ 2 := by
      apply (le_div_iff₀ (by positivity : 0 < gain R ^ 2)).mpr
      refine (directed_bound hrx hf hg hs ht).trans ((sqSum_le R (3 * X)).trans ?_)
      exact (mul_le_mul hJ (H_le hX hx) hh (by positivity)).trans_eq (by ring)
    _ = (15 * X * Real.log X) / gain R := by field_simp <;> ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ hg₀ hl]
      linarith only [mul_le_mul_of_nonneg_left hg₂ (Nat.cast_nonneg (α:=ℝ) X)]

open ArithmeticFunction
open scoped ArithmeticFunction

private theorem card_prime {X : ℕ} (hX : 3 ≤ X)
    {s : Finset ℕ} {f : ℕ → ℕ} (hf : Function.Injective f)
    (hs : ∀ n ∈ s, X < f n ∧ f n ≤ 3 * X ∧ (f n).Prime) :
    (s.card:ℝ) ≤ 21 * X / Real.log X := by
  have hx : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hp := Real.log_pos hx
  apply (le_div_iff₀ hp).mpr
  calc
    _ = ∑ _n ∈ s, Real.log X := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ s.image f, Λ j := by
      rw [sum_image hf.injOn]
      refine sum_le_sum fun n hn => ?_
      rw [vonMangoldt_apply_prime (hs n hn).2.2]
      exact Real.log_le_log (by linarith) (by exact_mod_cast (hs n hn).1.le)
    _ ≤ Chebyshev.psi (3 * X : ℕ) := by
      rw [Chebyshev.psi, Nat.floor_natCast]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
      intro j hj
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hj
      exact mem_Ioc.mpr ⟨(Nat.zero_le X).trans_lt (hs n hn).1, (hs n hn).2.1⟩
    _ ≤ _ := by
      have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α := ℝ) (3 * X))
      refine h.trans ?_
      push_cast
      linarith [mul_le_mul_of_nonneg_right
        (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)) (Nat.cast_nonneg (α:=ℝ) X)]

private theorem gap_log {X : ℕ} (hX : 3 ≤ X) (hx : 96 ≤ Real.log X)
    {s : Finset ℕ} {a : ℕ} (ha : a ≤ 2)
    (hs : ∀ n ∈ s, X < n + a ∧ n + a ≤ 3 * X ∧ (n + a).Prime) :
    (∑ n ∈ s, ∑ m ∈ starts X, 1 / |(n:ℝ) - m|) ≤ 829461 * X / Real.log X := by
  have ht : ∀ m ∈ starts X, X < m ∧ m ≤ 3 * X ∧ m.Prime := by
    intro m hm
    obtain ⟨hb, hp⟩ := mem_filter.mp hm
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hb
    exact ⟨hl, by omega, hp⟩
  have hf : Function.Injective (fun n : ℕ => n + a) := fun _ _ he => Nat.add_right_cancel he
  have hg : Function.Injective (fun n : ℕ => n) := fun _ _ he => he
  have hall := directed_log hX hx hf hg hs ht
  have hback := directed_log hX hx hg hf ht hs
  rw [sum_comm] at hback
  have heq : (∑ n ∈ s, ∑ m ∈ starts X, if n + a=m then (1:ℝ) else 0) ≤ (s.card:ℝ) := by
    calc
      _ ≤ ∑ _n ∈ s, (1:ℝ) := by
        refine sum_le_sum fun n _ => ?_
        by_cases h : n + a ∈ starts X <;> simp [h]
      _ = _ := by simp
  refine (sum_le_sum (s := s) fun n _ =>
    sum_le_sum (s := starts X) fun m _ => gap_majorant n m a ha).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hall (by norm_num : (0:ℝ) ≤ 3))
    (mul_le_mul_of_nonneg_left hback (by norm_num : (0:ℝ) ≤ 3)))
    (heq.trans (card_prime hX hf hs))).trans_eq ?_
  ring

/-- Harmonic off-diagonal mass of the prime-only block. -/
theorem prime_gap :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      (∑ n ∈ starts X, ∑ m ∈ starts X, 1 / |(n:ℝ) - m|) ≤ C * X / Real.log X := by
  refine ⟨829461, by norm_num,?_⟩
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (3:ℕ), ht.eventually (eventually_ge_atTop 96)] with X hX hx
  refine gap_log hX hx (a := 0) (by norm_num) ?_
  intro n hn
  obtain ⟨hb, hp⟩ := mem_filter.mp hn
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hb
  exact ⟨hl, by omega, hp⟩

/-- Harmonic off-diagonal mass for the translated prime arm against prime starts.
The case m = n+2 is separately bounded by the number of indices in the arm. -/
theorem shift_gap :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      (∑ n ∈ row X, ∑ m ∈ starts X, 1 / |(n:ℝ) - m|) ≤ C * X / Real.log X := by
  refine ⟨829461, by norm_num,?_⟩
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (3:ℕ), ht.eventually (eventually_ge_atTop 96)] with X hX hx
  refine gap_log hX hx (a := 2) (by norm_num) ?_
  intro n hn
  obtain ⟨hb, hp⟩ := mem_filter.mp hn
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hb
  exact ⟨by omega, by omega, hp⟩

/-- info: 'RiemannResearch.Analysis.StationaryPrimeGap.prime_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prime_gap
/-- info: 'RiemannResearch.Analysis.StationaryPrimeGap.shift_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shift_gap

end RiemannResearch.Analysis.StationaryPrimeGap
