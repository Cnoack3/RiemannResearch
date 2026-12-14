import Mathlib.Analysis.Complex.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Isolation and cancellation of finite exponential sums
Source: PRIME_RISE_GENERATING_FUNCTIONS.md, sections 2 and 4.
Finite differences eliminate unwanted ratios, including faster terms.
No separation of distinct ratios is needed.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.HalfStepAlias

variable {ι : Type*}

/-- A sequence of small windows of length equal to the number of terms
suffices for isolation. There is no separation condition on the ratios. -/
theorem isolate_windows (s : Finset ι) (q c : ι → ℂ) {z : ℂ} (hz : 1 ≤ ‖z‖)
    {a : ℕ → ℕ}
    (h : ∀ k < s.card, Tendsto (fun n : ℕ => ∑ i ∈ s, c i * q i ^ (a n + k)) atTop (𝓝 0)) :
    ∑ i ∈ s with q i = z, c i = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    by_cases he : ∀ i ∈ s, q i = z
    · rw [Finset.filter_true_of_mem he]
      by_cases hem : s = ∅
      · simp [hem]
      have ht := (h 0 (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hem))).norm
      rw [norm_zero] at ht
      by_contra hn
      obtain ⟨n,hn'⟩ := (ht.eventually_lt_const (norm_pos_iff.mpr hn)).exists
      have hsum : (∑ i ∈ s, c i * q i ^ (a n + 0)) = (∑ i ∈ s, c i) * z ^ (a n + 0) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i hi => by rw [he i hi]
      rw [hsum, norm_mul, norm_pow] at hn'
      exact hn'.not_ge (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hz))
    push Not at he
    obtain ⟨i,hi,hi'⟩ := he
    let c' := fun k => c k * (q k - q i)
    have h' : ∀ l < (s.erase i).card, Tendsto
        (fun n : ℕ => ∑ k ∈ s.erase i, c' k * q k ^ (a n + l)) atTop (𝓝 0) := by
      intro l hl
      have hc := Finset.card_lt_card (Finset.erase_ssubset hi)
      have ht := (h (l+1) (by omega)).sub ((h l (by omega)).const_mul (q i))
      rw [mul_zero, sub_zero] at ht
      apply ht.congr'
      filter_upwards with n
      simp only [← Nat.add_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [← Finset.sum_erase_add _ _ hi,
        show c i * q i ^ (a n + l + 1) - q i * (c i * q i ^ (a n + l)) = 0 by
          rw [pow_succ]; ring, add_zero]
      exact Finset.sum_congr rfl fun k _ => by dsimp [c']; rw [pow_succ]; ring
    have hm := ih (s.erase i) (Finset.erase_ssubset hi) c' h'
    have hfilter : (s.erase i).filter (fun k => q k = z) = s.filter (fun k => q k = z) := by
      ext k
      by_cases hk : k = i <;> simp [hk, hi']
    rw [hfilter] at hm
    apply (mul_eq_zero.mp (show (∑ k ∈ s with q k = z, c k) * (z - q i) = 0 from ?_)).resolve_right
      (sub_ne_zero.mpr hi'.symm)
    rw [Finset.sum_mul, ← hm]
    exact Finset.sum_congr rfl fun k hk => by dsimp [c']; rw [(Finset.mem_filter.mp hk).2]

/-- If the sum tends to zero, each ratio of modulus at least one
has zero total amplitude. -/
theorem isolate (s : Finset ι) (q c : ι → ℂ) {z : ℂ} (hz : 1 ≤ ‖z‖)
    (h : Tendsto (fun n : ℕ => ∑ i ∈ s, c i * q i ^ n) atTop (𝓝 0)) :
    ∑ i ∈ s with q i = z, c i = 0 := by
  apply isolate_windows s q c hz (a := id)
  intro k _
  exact h.comp (tendsto_add_atTop_nat k)

/-- A finite exponential sum small on a sequence of windows decays
globally. Equal ratios are combined before testing for decay. -/
theorem tendsto_of_windows (s : Finset ι) (q c : ι → ℂ) {a : ℕ → ℕ}
    (h : ∀ k < s.card, Tendsto (fun n : ℕ => ∑ i ∈ s, c i * q i ^ (a n + k)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ∑ i ∈ s, c i * q i ^ n) atTop (𝓝 0) := by
  classical
  let C := fun z => ∑ i ∈ s with q i = z, c i
  have ht (z : ℂ) (_ : z ∈ s.image q) :
      Tendsto (fun n : ℕ => C z * z ^ n) atTop (𝓝 0) := by
    rcases lt_or_ge ‖z‖ 1 with hz | hz
    · simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hz).const_mul (C z)
    · have hc : C z = 0 := isolate_windows s q c hz h
      simp only [hc, zero_mul]
      exact tendsto_const_nhds
  have hsum := tendsto_finsetSum (s.image q) ht
  rw [Finset.sum_const_zero] at hsum
  apply hsum.congr'
  filter_upwards with n
  calc
    _ = ∑ z ∈ s.image q, ∑ i ∈ s with q i = z, c i * q i ^ n := by
      apply Finset.sum_congr rfl
      intro z _
      unfold C
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem _ hi) _

/-- A balanced class contains both signs of its half-step. -/
theorem partner (s : Finset ι) (w q : ι → ℂ) (m : ι → ℕ)
    (hw : ∀ k, w k ^ 2 = q k) (hm : ∀ k ∈ s, 0 < m k)
    {i : ι} (hi : i ∈ s) (hi' : w i ≠ 0)
    (he : ∑ k ∈ s with q k = q i, -(m k : ℂ) * w k = 0) :
    ∃ k ∈ s, q k = q i ∧ w k = -w i := by
  classical
  by_contra! hn
  let t := s.filter fun k => q k = q i
  have ht : i ∈ t := Finset.mem_filter.mpr ⟨hi,rfl⟩
  have hw' (k : ι) (hk : k ∈ t) : w k = w i := by
    obtain ⟨h,heq⟩ := Finset.mem_filter.mp hk
    have he' := (hw k).trans (heq.trans (hw i).symm)
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp he').resolve_right (hn k h heq)
  have hp : 0 < ∑ k ∈ t, m k :=
    Finset.sum_pos (fun k hk => hm k (Finset.mem_filter.mp hk).1) ⟨i,ht⟩
  have hne : -((∑ k ∈ t, m k : ℕ) : ℂ) * w i ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne')) hi'
  apply hne
  rw [Nat.cast_sum, ← Finset.sum_neg_distrib, Finset.sum_mul, ← he]
  exact Finset.sum_congr rfl fun k hk => by rw [hw' k hk]

theorem half_period {a b : ℂ} (he : Complex.exp a = Complex.exp b)
    (hn : Complex.exp (a / 2) = -Complex.exp (b / 2)) :
    ∃ m : ℤ, Odd m ∧ a = b + m * (2 * Real.pi * Complex.I) := by
  obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  refine ⟨m,?_,hm⟩
  rw [← Int.not_even_iff_odd]
  rintro ⟨k,hk⟩
  have hp : Complex.exp (a / 2) = Complex.exp (b / 2) := by
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨k,?_⟩
    rw [hm,hk]
    push_cast
    ring
  rw [hp] at hn
  have h2 : (2 : ℂ) * Complex.exp (b/2) = 0 := by
    rw [two_mul, ← eq_neg_iff_add_eq_zero]
    exact hn
  exact (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (Complex.exp_ne_zero _)) h2

#print axioms isolate_windows
#print axioms tendsto_of_windows
#print axioms isolate
#print axioms partner
#print axioms half_period

end RiemannResearch.Analysis.HalfStepAlias
