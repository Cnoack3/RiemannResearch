/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ParetoTwinArrival
import RiemannResearch.Analysis.TwinPairSieve
import RiemannResearch.Analysis.TwinSieveGram
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# A two-residue upper sieve for Pareto arrival fibers

Source: the two signs in §2 of ParetoTwinArrival.md. Use the internal
complete-period Gram bound, with a multiplier congruent to -p for the
positive shift. The cofactor need not be prime.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.ParetoTwin
open RiemannResearch.Analysis.OneOrdinate.MobiusScreen

/-- Both orientations of the first divisor, with the uniform sieve remainder. -/
theorem fiber_sieve {X p R : ℕ} (hx : 7 ≤ X) (hp : p.Prime) (hr : 2 ≤ R) (hrp : R < p) :
    ((fiber X p).card : ℝ) ≤ 2 * (64 * ↑(3 * X / p) / (Real.log R)^2 +
      2048 * (R : ℝ)^2 * ((R : ℝ) + 1)^2 / (Real.log R)^4) := by
  let J := 3 * X / p
  let Q := (p + 2) * R.factorial - p
  have hF : p + 2 ≤ (p + 2) * R.factorial :=
    Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  have hQ : 2 ≤ Q := by unfold Q; omega
  have hmod (k : ℕ) (hk : 2 ≤ k) (hkR : k ≤ R) : k ∣ p + Q := by
    have he : p + Q = (p + 2) * R.factorial := by unfold Q; omega
    rw [he]
    exact dvd_mul_of_dvd_right (Nat.dvd_factorial (by omega) hkR) _
  have hcop (k : ℕ) (hk : k.Prime) (hkR : k ≤ R) : ¬ k ∣ Q := by
    intro hd
    have hk2 := hk.two_le
    have hkp : k ∣ p := by
      simpa only [Nat.add_sub_cancel] using Nat.dvd_sub (hmod k hk2 hkR) hd
    rcases hp.eq_one_or_self_of_dvd k hkp with h | h <;> omega
  have hs : fiber X p ⊆
      (pairSurvivors Q R J).image (fun i => p * (i + 1)) ∪
      (pairSurvivors p R J).image (fun i => p * (i + 1) - 2) := by
    intro n hn
    obtain ⟨ht,hf⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp ht).1
    have hd := (first_spec (show 7 ≤ n by omega)).2
    rw [hf] at hd
    have avoid {k : ℕ} (hk : 2 ≤ k) (hkR : k ≤ R) : (¬ k ∣ n) ∧ (¬ k ∣ n + 2) := by
      have hlk : k < min n.minFac (n + 2).minFac := by
        change k < first n
        rw [hf]
        omega
      exact ⟨fun h => (not_le_of_gt (lt_min_iff.mp hlk).1) (Nat.minFac_le_of_dvd hk h),
             fun h => (not_le_of_gt (lt_min_iff.mp hlk).2) (Nat.minFac_le_of_dvd hk h)⟩
    have key {m : ℕ} (hm : 0 < m) (hm' : m ≤ 3 * X) (h : p ∣ m) :
        ∃ i ∈ range J, p * (i + 1) = m := by
      obtain ⟨a, he⟩ := h
      have ha : 1 ≤ a := by
        by_contra! h0
        rw [show a = 0 by omega, mul_zero] at he
        omega
      have hj : a ≤ J := (Nat.le_div_iff_mul_le hp.pos).mpr (by
        rw [Nat.mul_comm, ← he]
        exact hm')
      exact ⟨a - 1, mem_range.mpr (by omega), by rw [Nat.sub_add_cancel ha, ← he]⟩
    rcases hd with h | h
    · obtain ⟨i,hi,he⟩ := key (show 0 < n by omega) (by omega) h
      refine mem_union.mpr (Or.inl (mem_image.mpr ⟨i, mem_pairSurvivors.mpr ⟨hi,?_⟩,he⟩))
      intro d hd
      have hdR := (mem_Icc.mp hd).2
      apply eq_empty_iff_forall_notMem.mpr
      intro k hh
      obtain ⟨hi',_,hh'⟩ := mem_filter.mp hh
      obtain ⟨hk,hkd⟩ := mem_Icc.mp hi'
      obtain ⟨ha,hb⟩ := avoid hk (by omega)
      rcases hh' with h' | h'
      · apply ha
        rw [← he]
        exact dvd_mul_of_dvd_right h' _
      · have hq : 2 ≤ Q * (i + 1) := hQ.trans (Nat.le_mul_of_pos_right _ (by omega))
        have hsum : k ∣ (p + Q) * (i + 1) := dvd_mul_of_dvd_left (hmod k hk (by omega)) _
        rw [add_mul, he] at hsum
        have heq : n + Q * (i + 1) - (Q * (i + 1) - 2) = n + 2 := by omega
        exact hb (heq ▸ Nat.dvd_sub hsum h')
    · obtain ⟨i,hi,he⟩ := key (show 0 < n + 2 by omega) (by omega) h
      refine mem_union.mpr (Or.inr (mem_image.mpr ⟨i, mem_pairSurvivors.mpr ⟨hi,?_⟩,
        by rw [he, Nat.add_sub_cancel]⟩))
      intro d hd
      have hdR := (mem_Icc.mp hd).2
      apply eq_empty_iff_forall_notMem.mpr
      intro k hh
      obtain ⟨hi',_,hh'⟩ := mem_filter.mp hh
      obtain ⟨hk,hkd⟩ := mem_Icc.mp hi'
      obtain ⟨ha,hb⟩ := avoid hk (by omega)
      rcases hh' with h' | h'
      · apply hb
        rw [← he]
        exact dvd_mul_of_dvd_right h' _
      · rw [he, Nat.add_sub_cancel] at h'
        exact ha h'
  have hc : (fiber X p).card ≤ (pairSurvivors Q R J).card + (pairSurvivors p R J).card :=
    (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  refine (Nat.cast_le.mpr hc : ((fiber X p).card : ℝ) ≤ ↑(_ + _ : ℕ)).trans ?_
  rw [Nat.cast_add, two_mul]
  exact add_le_add
    (pair_count_log_bound hr (pairGram_le_weight_of_rough hQ hcop)
      (pair_survivor_sieve sieveWeight hQ (fun _ => 1)
        (fun _ _ _ => sieveWeight_bound _ _) le_rfl))
    (pair_count_log_bound hr (pairGram_le_weight hp hrp)
      (pair_survivor_sieve sieveWeight hp.two_le (fun _ => 1)
        (fun _ _ _ => sieveWeight_bound _ _) le_rfl))

/-- At level R with R⁸ ≤ X, the period remainder also fits the main scale
uniformly up to the last possible non-twin label. -/
theorem fiber_log_bound {X p R : ℕ} (hx : 7 ≤ X) (hp : p.Prime)
    (hr : 2 ≤ R) (hrp : R < p) (hR : R ^ 8 ≤ X)
    (hu : p ≤ Nat.sqrt (3 * X)) (hl : 1 ≤ Real.log R) :
    Real.log R ^ 2 * ((fiber X p).card : ℝ) * p ≤ 49536 * (X : ℝ) := by
  have hl0 : 0 < Real.log R := zero_lt_one.trans_le hl
  have hj : ((↑(3 * X / p : ℕ)) : ℝ) * p ≤ 3 * (X : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (3 * X) p
  have hr' : (2 : ℝ) ≤ R := by exact_mod_cast hr
  have hu' : (p : ℝ) ^ 2 ≤ 3 * (X : ℝ) := by exact_mod_cast Nat.le_sqrt'.mp hu
  have hr8 : (R : ℝ) ^ 8 ≤ X := by exact_mod_cast hR
  have hx0 : (0 : ℝ) ≤ X := by positivity
  have hprod : (R : ℝ) ^ 4 * p ≤ 3 * (X : ℝ) := by
    have h := mul_le_mul hr8 hu' (sq_nonneg _) (by positivity)
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [h, sq_nonneg (X : ℝ)]
  have hsq : ((R : ℝ) + 1) ^ 2 ≤ 4 * (R : ℝ) ^ 2 := by
    nlinarith only [hr', sq_nonneg ((R : ℝ) - 1)]
  have hrest : (R : ℝ)^2 * ((R : ℝ)+1)^2 * p / Real.log R ^ 2 ≤ 12 * (X : ℝ) := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq (sq_nonneg (R : ℝ))) (Nat.cast_nonneg (α := ℝ) p)
    have h' := mul_le_mul_of_nonneg_left (show 1 ≤ Real.log R ^ 2 from one_le_pow₀ hl) hx0
    linarith only [h, h', hprod]
  calc
    _ ≤ Real.log R ^ 2 * (2 * (64 * ↑(3 * X / p) / (Real.log R)^2 +
        2048 * (R : ℝ)^2 * ((R : ℝ)+1)^2 / (Real.log R)^4)) * p :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (fiber_sieve hx hp hr hrp) (sq_nonneg _)) (by positivity)
    _ = 128 * (↑(3 * X / p : ℕ) * (p : ℝ)) +
        4096 * ((R : ℝ)^2 * ((R : ℝ)+1)^2 * p / Real.log R ^ 2) := by
      field_simp
      ring
    _ ≤ _ := by linarith only [hj, hrest]

end RiemannResearch.Analysis.ParetoTwin
