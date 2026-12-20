/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinSignedRough
import RiemannResearch.Analysis.OneSidedTwin
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

/-!
# An upper sieve for the mixed partners of the logarithmic vote

The square majorant strategy comes from the Selberg sieve, see Gyujin Oh,
https://web.math.princeton.edu/~gyujino/Selbergsieve.pdf, Theorem 1.1.
We keep the complete-period matrix explicit and allow arbitrary signed
local functions. No distribution or independence estimate is imported.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.OneOrdinate.MobiusScreen

/-- Divisors of d above one meeting either of the two forms at a = i+1. -/
def pairHits (q d i : ℕ) : Finset ℕ :=
  (Icc 2 d).filter fun k => k ∣ d ∧ (k ∣ i+1 ∨ k ∣ q*q*(i+1)-2)

private theorem pairHits_period {q d h : ℕ} (hq : 2 ≤ q) (hd : d ∣ h) (i : ℕ) :
    pairHits q d (i+h) = pairHits q d i := by
  have hb : 2 ≤ q*q*(i+1) := by
    have hq' : 2 ≤ q*q := by nlinarith
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have he : q*q*(i+h+1)-2 = (q*q*(i+1)-2) + q*q*h := by
    rw [show i+h+1 = i+1+h by omega, Nat.mul_add]
    omega
  ext k
  simp only [pairHits, mem_filter]
  by_cases hk : k ∣ d
  · have hh := dvd_trans hk hd
    have hm : k ∣ q*q*h := dvd_mul_of_dvd_right hh _
    have cancel {a b : ℕ} (hkb : k ∣ b) : k ∣ a + b ↔ k ∣ a := by
      constructor
      · intro hab
        simpa only [Nat.add_sub_cancel] using Nat.dvd_sub hab hkb
      · exact fun hka => Nat.dvd_add hka hkb
    rw [he, show i+h+1 = i+1+h by omega, cancel hh, cancel hm]
  · simp [hk]

variable (c : ℕ → Finset ℕ → ℝ)

/-- Sum of all pairwise complete-period means. The product period
also works when the two indices have common factors. -/
def pairGram (q R : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R,
    (∑ i ∈ range (d*e), c d (pairHits q d i) * c e (pairHits q e i)) / ↑(d*e)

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
      simp_rw [show ∀ i, f (P+i) = f i from fun i => by rw [add_comm, hper]]
      linarith

private theorem pair_square_upper {q R : ℕ} (hq : 2 ≤ q) (B : ℕ → ℝ)
    (hb : ∀ d ∈ Icc 1 R, ∀ i, |c d (pairHits q d i)| ≤ B d) (J : ℕ) :
    ∑ i ∈ range J, (∑ d ∈ Icc 1 R, c d (pairHits q d i)) ^ 2 ≤
      J * pairGram c q R + 2 * (∑ d ∈ Icc 1 R, (d : ℝ) * B d) ^ 2 := by
  let S := Icc 1 R
  let w := fun d i => c d (pairHits q d i)
  have expand (v : ℕ → ℝ) :
      (∑ d ∈ S, v d)^2 = ∑ d ∈ S, ∑ e ∈ S, v d * v e := by
    rw [sq, sum_mul]
    simp_rw [mul_sum]
  change ∑ i ∈ range J, (∑ d ∈ S, w d i)^2 ≤
    J * (∑ d ∈ S, ∑ e ∈ S, (∑ i ∈ range (d*e), w d i * w e i) / ↑(d*e)) +
      2 * (∑ d ∈ S, (d : ℝ) * B d)^2
  simp_rw [expand, mul_sum, ← sum_add_distrib]
  rw [sum_comm]
  apply sum_le_sum
  intro d hd
  rw [sum_comm]
  apply sum_le_sum
  intro e he
  have hp : 0 < d*e := Nat.mul_pos (mem_Icc.mp hd).1 (mem_Icc.mp he).1
  have hper (i : ℕ) : w d (i+d*e) * w e (i+d*e) = w d i * w e i := by
    unfold w
    rw [pairHits_period hq (dvd_mul_right d e), pairHits_period hq (dvd_mul_left e d)]
  have ha : 0 ≤ B d * B e := mul_nonneg
    ((abs_nonneg _).trans (hb d hd 0)) ((abs_nonneg _).trans (hb e he 0))
  have hf (i : ℕ) : |w d i * w e i| ≤ B d * B e := by
    rw [abs_mul]
    exact mul_le_mul (hb d hd i) (hb e he i) (abs_nonneg _) ((abs_nonneg _).trans (hb d hd i))
  refine (period_upper (fun i => w d i * w e i) hp hper ha hf J).trans_eq ?_
  simp only [Nat.cast_mul]
  ring

/-- Indices with no forbidden residue on the chosen moduli. -/
def pairSurvivors (q R J : ℕ) : Finset ℕ := by
  exact (range J).filter fun i =>
    ((Icc 1 R).filter fun d => pairHits q d i ≠ ∅) = ∅

theorem mem_pairSurvivors {i q R J : ℕ} :
    i ∈ pairSurvivors q R J ↔ i ∈ range J ∧ ∀ d ∈ Icc 1 R, pairHits q d i = ∅ := by
  simp [pairSurvivors, filter_eq_empty_iff]

/-- Apply the same square majorant to any set injecting into the sifted indices. -/
theorem pair_survivor_sieve {q R J N : ℕ} (hq : 2 ≤ q) (B : ℕ → ℝ)
    (hb : ∀ d ∈ Icc 1 R, ∀ i, |c d (pairHits q d i)| ≤ B d)
    (hN : N ≤ (pairSurvivors q R J).card) :
    (N : ℝ) * (∑ d ∈ Icc 1 R, c d ∅)^2 ≤
      (J : ℝ) * pairGram c q R + 2 * (∑ d ∈ Icc 1 R, (d : ℝ) * B d)^2 := by
  classical
  let S := Icc 1 R
  let T := pairSurvivors q R J
  have ht : (N : ℝ) ≤ T.card := Nat.cast_le.mpr hN
  let G := ∑ d ∈ S, c d ∅
  let W := fun i => ∑ d ∈ S, c d (pairHits q d i)
  calc
    _ ≤ (T.card : ℝ) * G^2 := mul_le_mul_of_nonneg_right ht (sq_nonneg _)
    _ = ∑ i ∈ T, W i ^ 2 := by
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro i hi
      have hw : W i = G := by
        apply sum_congr rfl
        intro d hd
        rw [(mem_pairSurvivors.mp hi).2 d hd]
      rw [hw]
    _ ≤ ∑ i ∈ range J, W i ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => sq_nonneg _)
    _ ≤ _ := pair_square_upper c hq B hb J

/-- A sieve bound on the actual mixed term of logVote_cost_shapes.
Both primes exceed the sieve level, so no exceptional small pairs are charged.
The local cap B may vanish on indices omitted by the sieve. -/
theorem mixedLeaks_sieve {x : ℝ} {q t u R M : ℕ} (hq : 2 ≤ q) (hr : R ≤ t)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ M) (B : ℕ → ℝ)
    (hb : ∀ d ∈ Icc 1 R, ∀ i, |c d (pairHits q d i)| ≤ B d) :
    ((mixedLeaks x t u q).card : ℝ) * (∑ d ∈ Icc 1 R, c d ∅)^2 ≤
      (↑(M / (q*q)) : ℝ) * pairGram c q R + 2 * (∑ d ∈ Icc 1 R, (d : ℝ) * B d)^2 := by
  classical
  let J := M / (q*q)
  let T := pairSurvivors q R J
  have hsub : mixedLeaks x t u q ⊆ T.image (fun i => q*q*(i+1)-2) := by
    intro p hp
    obtain ⟨hp', a, ha, _, hat, _, he⟩ := mem_filter.mp hp
    have hpp : p.Prime := (mem_filter.mp hp').2
    have hj : a ≤ J := by
      apply (Nat.le_div_iff_mul_le (show 0 < q*q by positivity)).mpr
      rw [Nat.mul_comm a, ← he]
      exact hn p hp'
    have ht : t < p := by
      have h4 : 4 ≤ q*q := by nlinarith
      have hh := Nat.mul_le_mul_right a h4
      omega
    have he' : q*q*(a-1+1)-2 = p := by rw [Nat.sub_add_cancel (by omega), ← he]; omega
    refine mem_image.mpr ⟨a-1, mem_pairSurvivors.mpr ⟨mem_range.mpr (by omega), ?_⟩, he'⟩
    intro d hd
    have hd' := (mem_Icc.mp hd).2
    apply eq_empty_iff_forall_notMem.mpr
    intro k hk
    obtain ⟨hkd, _, hk'⟩ := mem_filter.mp hk
    obtain ⟨hk2, hkle⟩ := mem_Icc.mp hkd
    rw [he', Nat.sub_add_cancel (by omega : 1 ≤ a)] at hk'
    rcases hk' with h | h
    · rcases ha.eq_one_or_self_of_dvd k h with h | h <;> omega
    · rcases hpp.eq_one_or_self_of_dvd k h with h | h <;> omega
  exact pair_survivor_sieve c hq B hb ((card_le_card hsub).trans card_image_le)

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.mixedLeaks_sieve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mixedLeaks_sieve

end RiemannResearch.Analysis.OneOrdinate.MobiusScreen
