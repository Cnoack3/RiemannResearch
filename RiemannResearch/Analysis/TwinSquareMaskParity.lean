/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinSquareMaskExpansion
import RiemannResearch.Analysis.TwinSquareMask
import RiemannResearch.Analysis.TwinSignedRough
import RiemannResearch.Analysis.TwinMobiusScreen
import RiemannResearch.Analysis.OneSidedTwin
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import RiemannResearch.Analysis.PrimeWordSampling
import Mathlib.Tactic.Positivity

/-!
# Exact cost of the negative Möbius population after square masking

Source: the user's logarithmic square-mask question. The charge bound comes
from `charge_of_negative_composite`. The use of rough negative signs is
motivated by Hughes, arXiv:2612.15815, Corollary 10. No asymptotic estimate
is imported. All results here concern finite windows.
-/

noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace RiemannResearch.Analysis.OneOrdinate.MobiusScreen
open PrimeWordSampling Filter
open scoped Topology

/-- The extra half-statistic loss after charging two units to each surviving
negative-sign composite. The second branch is zero at positive Möbius sign. -/
def parityRemainder (z u : ℕ) (L : ℝ) (y : ℕ → ℝ) (p : ℕ) : ℝ :=
  if μ (p + 2) = -1 then rough z y p * max (factorCharge u (p + 2) / L - 3) 0
  else -logVote z u L (squareMask y) p

private theorem cubic_charge_scale {p t u : ℕ} {L : ℝ} (ht : 2 ≤ t)
    (htL : L ≤ Real.log u - Real.log t) (hn : p + 2 ≤ t * t * t) :
    3 * L ≤ 3 * Real.log u - Real.log (p + 2 : ℕ) := by
  have hm : p + 2 ≤ t ^ 3 := by simpa only [pow_succ, pow_zero, one_mul] using hn
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < p + 2))
    (Nat.cast_le.mpr hm)
  rw [Nat.cast_pow, Real.log_pow, show ((3 : ℕ) : ℝ) = 3 by norm_num] at hlog
  linarith only [hlog, htL]

variable {x : ℝ} {z u t p : ℕ} {L : ℝ} {y : ℕ → ℝ}

theorem parityRemainder_nonneg (ht : 2 ≤ t) (hu : 0 < u) (hL : 0 < L)
    (htL : L ≤ Real.log u - Real.log t) (hn : p + 2 ≤ t * t * t)
    (hy : 0 ≤ y p ∧ y p ≤ 1) :
    0 ≤ parityRemainder z u L y p := by
  unfold parityRemainder
  split
  next hm =>
    apply mul_nonneg _ (le_max_right _ _)
    unfold rough
    split
    · simpa [negWeight, hm] using hy.1
    · exact le_rfl
  next hm =>
    have hc : ¬ (p + 2).Prime := fun h => hm (moebius_apply_prime h)
    have hv := squareMask_vote_le_primeBit (z := z) ht hu hL htL hn
      (by linarith only [hL, cubic_charge_scale ht htL hn]) hy
    exact neg_nonneg.mpr (by simpa [primeBit, hc] using hv)

/-- At a negative-sign composite the normalization forces a charge of at
least three. No positive credit from such a composite can offset the cost. -/
theorem negative_composite_charge_ratio (ht : 2 ≤ t) (hu : 0 < u) (hL : 0 < L)
    (htL : L ≤ Real.log u - Real.log t) (hn : p + 2 ≤ t * t * t)
    (hc : ¬ (p + 2).Prime) (hm : μ (p + 2) = -1) :
    3 ≤ factorCharge u (p + 2) / L := by
  exact (le_div_iff₀ hL).mpr ((cubic_charge_scale ht htL hn).trans
    (charge_of_negative_composite hu (by omega) hc hm))

private theorem sign_row (ht : 2 ≤ t) (hu : 0 < u) (hL : 0 < L)
    (htL : L ≤ Real.log u - Real.log t) (hn : p + 2 ≤ t * t * t)
    (hcut : max z u < p + 2) :
    logVote z u L (squareMask y) p + 2 * rough z y p + parityRemainder z u L y p =
      3 * (if (p + 2).Prime then y p else 0) := by
  by_cases hp : (p + 2).Prime
  · obtain ⟨hz, hpu⟩ := max_lt_iff.mp hcut
    have hzero : 1 - factorCharge u (p + 2) / L = 1 := by
      simpa only [logReading, one_mul] using
        logReading_prime (L := L) (fun _ => 1) hpu hp
    have hmax : max (factorCharge u (p + 2) / L - 3) 0 = 0 :=
      max_eq_right (by linarith only [hzero])
    rw [squareMask_logVote_prime y hz hpu hp]
    simp [parityRemainder, moebius_apply_prime hp, rough, negWeight,
      hits_zero hz hp, hp, hmax]
    ring
  rw [if_neg hp]
  by_cases hm : μ (p + 2) = -1
  · have hns : ¬ ∃ a : ℕ, p + 2 = a * a := by
      intro h
      rw [moebius_square_partner h] at hm
      norm_num at hm
    have h3 := negative_composite_charge_ratio ht hu hL htL hn hp hm
    by_cases hz : hits z p = 0
    · simp only [parityRemainder, rough, negWeight, logVote, logReading, squareMask,
        hz, hm, hns, if_true, if_false, max_eq_left (sub_nonneg.mpr h3)]
      push_cast
      ring
    · simp [parityRemainder, hm, rough, hz, logVote]
  · simp [parityRemainder, hm, rough, negWeight]

/-- Exact balance A + 4G + 2R = 6T. G counts *all* surviving negative
Möbius signs, including genuine twins. R is evaluated with no primality test
on the shifted partner. -/
theorem squareMaskedSigned_parity_balance (ht : 2 ≤ t) (hu : 0 < u) (hL : 0 < L)
    (htL : L ≤ Real.log u - Real.log t)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ t * t * t)
    (hcut : ∀ p ∈ primeRows x, max z u < p + 2) :
    squareMaskedSigned x z u L y + 4 * credit x (rough z y) +
      2 * credit x (parityRemainder z u L y) =
        6 * ∑ p ∈ primeRows x, if (p + 2).Prime then y p else 0 := by
  rw [← squareMaskedSigned_credit]
  unfold credit
  simp only [Finset.mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  linarith only [sign_row (y := y) ht hu hL htL (hn p hp) (hcut p hp)]

/-- A finite obstruction. Any estimates making the mass of surviving
negative signs more than 3/2 of the twin mass force strict negativity. -/
theorem squareMaskedSigned_neg_of_rough (ht : 2 ≤ t) (hu : 0 < u) (hL : 0 < L)
    (htL : L ≤ Real.log u - Real.log t)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ t * t * t)
    (hcut : ∀ p ∈ primeRows x, max z u < p + 2)
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1)
    (hdom : 3 * (∑ p ∈ primeRows x, if (p + 2).Prime then y p else 0) <
      2 * credit x (rough z y)) :
    squareMaskedSigned x z u L y < 0 := by
  have hR : 0 ≤ credit x (parityRemainder z u L y) :=
    sum_nonneg fun p hp => parityRemainder_nonneg ht hu hL htL (hn p hp) (hy p hp)
  linarith only [hR, hdom, squareMaskedSigned_parity_balance (y := y) ht hu hL htL hn hcut]

/-- Conditional transfer from analytic estimates on the actual windows.
The lower bound for negative signs may use a larger roughness cutoff.
Neither of the two limiting inputs is asserted by this theorem. -/
theorem squareMaskedSigned_eventually_neg
    {ι : Type*} {l : Filter ι} {X S : ι → ℝ} {Z W U T : ι → ℕ} {H : ι → ℝ}
    {Y : ι → ℕ → ℝ} {b : ℝ} (hb : 0 < b)
    (hpar : ∀ᶠ i in l, 2 ≤ T i ∧ 0 < U i ∧ 0 < H i ∧
      H i ≤ Real.log (U i) - Real.log (T i) ∧ Z i ≤ W i ∧
      (∀ p ∈ primeRows (X i), p + 2 ≤ T i * T i * T i) ∧
      (∀ p ∈ primeRows (X i), max (Z i) (U i) < p + 2) ∧
      (∀ p ∈ primeRows (X i), 0 ≤ Y i p ∧ Y i p ≤ 1))
    (hS : ∀ᶠ i in l, 0 < S i)
    (htwin : Filter.Tendsto (fun i =>
      (∑ p ∈ primeRows (X i), if (p + 2).Prime then Y i p else 0) / S i) l (𝓝 0))
    (hneg : Filter.Tendsto (fun i => credit (X i) (rough (W i) (Y i)) / S i) l (𝓝 b)) :
    ∀ᶠ i in l, squareMaskedSigned (X i) (Z i) (U i) (H i) (Y i) < 0 := by
  filter_upwards [hpar, hS, htwin.eventually (gt_mem_nhds (show 0 < b / 4 by linarith)),
    hneg.eventually (lt_mem_nhds (show b / 2 < b by linarith))] with i hi hs ha hc
  obtain ⟨ht, hu, hh, hth, hzw, hn, hcut, hy⟩ := hi
  apply squareMaskedSigned_neg_of_rough ht hu hh hth hn hcut hy
  have hmono : credit (X i) (rough (W i) (Y i)) ≤ credit (X i) (rough (Z i) (Y i)) := by
    apply sum_le_sum
    intro p hp
    by_cases hw : hits (W i) p = 0
    · have hle : hits (Z i) p ≤ hits (W i) p := card_le_card (by
        intro q hq
        obtain ⟨hmem, hd⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hmem).1,
          (mem_Icc.mp hmem).2.trans hzw⟩, hd⟩)
      simp [rough, hw, show hits (Z i) p = 0 by omega]
    · rw [rough, if_neg hw]
      unfold rough negWeight
      split_ifs <;> first | exact (hy p hp).1 | exact le_rfl
  have h1 := (div_lt_iff₀ hs).mp ha
  have h2 := (lt_div_iff₀ hs).mp hc
  linarith only [hmono, h1, h2, mul_pos hb hs]

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.squareMaskedSigned_eventually_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms squareMaskedSigned_eventually_neg

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.parityRemainder_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms parityRemainder_nonneg

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.negative_composite_charge_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms negative_composite_charge_ratio

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.squareMaskedSigned_parity_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms squareMaskedSigned_parity_balance

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.squareMaskedSigned_neg_of_rough' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms squareMaskedSigned_neg_of_rough

end RiemannResearch.Analysis.OneOrdinate.MobiusScreen
