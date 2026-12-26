import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Basic

/-!
# Two distinguished factors in a squarefree divisor sum

Finite identities for Mixed Research TP-01, paper-2667. Subsets index divisors
of a squarefree integer. Marking one factor on each side retains the original
signed summand. The analytic estimate for the weighted mass is a separate input.
-/

namespace RiemannResearch.Analysis.MarkedSquarefreeTent

theorem marked_tent_product {ι : Type*} (s t : Finset ι) (a : ι → ℝ) :
    min (∑ i ∈ s, a i) (∑ j ∈ t, a j) * max (∑ i ∈ s, a i) (∑ j ∈ t, a j) =
      ∑ i ∈ s, ∑ j ∈ t, a i * a j := by
  rcases le_total (∑ i ∈ s, a i) (∑ j ∈ t, a j) with h | h
  · rw [min_eq_left h, max_eq_right h]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
  · rw [min_eq_right h, max_eq_left h, mul_comm]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]

/-- Removing the inside mark identifies the admissible subsets with all
subsets of the remaining labels. -/
theorem marked_powerset_erase {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {q r : ι} (hq : q ∈ s) (hqr : q ≠ r) (f : Finset ι → ℝ) :
    (∑ t ∈ s.powerset.filter (fun t => q ∈ t ∧ r ∉ t), f t) =
      ∑ d ∈ ((s.erase q).erase r).powerset, f (insert q d) := by
  refine Finset.sum_bij (fun t _ => t.erase q) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨hs, _, hr⟩ := Finset.mem_filter.mp ht
    apply Finset.mem_powerset.mpr
    intro x hx
    obtain ⟨hne, hxt⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_erase.mpr ⟨fun he => hr (he ▸ hxt),
      Finset.mem_erase.mpr ⟨hne, Finset.mem_powerset.mp hs hxt⟩⟩
  · intro t ht u hu he
    have htq := (Finset.mem_filter.mp ht).2.1
    have huq := (Finset.mem_filter.mp hu).2.1
    simpa only [Finset.insert_erase htq, Finset.insert_erase huq] using
      congrArg (fun v : Finset ι => insert q v) he
  · intro d hd
    have hsub := Finset.mem_powerset.mp hd
    have hqd : q ∉ d := fun h =>
      (Finset.mem_erase.mp (Finset.mem_erase.mp (hsub h)).2).1 rfl
    have hrd : r ∉ d := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
    refine ⟨insert q d, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
      Finset.mem_insert_self _ _, ?_⟩, Finset.erase_insert hqd⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with h | h
      · exact h.symm ▸ hq
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hsub h)).2).2
    · intro h
      exact (Finset.mem_insert.mp h).elim (Ne.symm hqr) hrd
  · intro t ht
    rw [Finset.insert_erase (Finset.mem_filter.mp ht).2.1]

theorem marked_powerset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ι → Finset ι → ℝ) :
    (∑ t ∈ s.powerset, ∑ q ∈ t, ∑ r ∈ s \ t, f q r t) =
      ∑ q ∈ s, ∑ r ∈ s.erase q, ∑ d ∈ ((s.erase q).erase r).powerset,
        f q r (insert q d) := by
  calc
    _ = ∑ t ∈ s.powerset, ∑ q ∈ s, ∑ r ∈ s.erase q,
        if q ∈ t ∧ r ∉ t then f q r t else 0 := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have hsub := Finset.mem_powerset.mp ht
      have he : s.filter (fun q => q ∈ t) = t := by
        ext q
        exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
      have hrew (g : ι → ℝ) : (∑ q ∈ t, g q) = ∑ q ∈ s, if q ∈ t then g q else 0 := by
        rw [← Finset.sum_filter, he]
      rw [hrew]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : q ∈ t
      · have hr : (s.erase q).filter (fun r => r ∉ t) = s \ t := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_sdiff]
          exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun e => h.2 (e.symm ▸ hq), h.1⟩, h.2⟩⟩
        simp only [hq, if_true, true_and, ← Finset.sum_filter, hr]
      · simp [hq]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [← Finset.sum_filter]
      exact marked_powerset_erase s hq (Ne.symm (Finset.mem_erase.mp hr).1) (f q r)

/-- Marking expands the original tent with arbitrary signed coefficients.
The two endpoint subsets have zero contribution. -/
theorem marked_tent_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ℝ) (c : Finset ι → ℝ)
    (h : ∀ t ∈ s.powerset, max (∑ i ∈ t, a i) (∑ i ∈ s \ t, a i) ≠ 0) :
    (∑ t ∈ s.powerset, c t * min (∑ i ∈ t, a i) (∑ i ∈ s \ t, a i)) =
      ∑ q ∈ s, ∑ r ∈ s.erase q, ∑ d ∈ ((s.erase q).erase r).powerset,
        c (insert q d) * (a q * a r /
          max (∑ i ∈ insert q d, a i) (∑ i ∈ s \ insert q d, a i)) := by
  rw [← marked_powerset_sum s (fun q r t => c t *
    (a q * a r / max (∑ i ∈ t, a i) (∑ i ∈ s \ t, a i)))]
  refine Finset.sum_congr rfl fun t ht => ?_
  conv_rhs =>
    arg 2
    ext q
    rw [← Finset.mul_sum, ← Finset.sum_div]
  rw [← Finset.mul_sum, ← Finset.sum_div, ← marked_tent_product,
    mul_div_cancel_right₀ _ (h t ht)]

/-- Weighted absolute control gives both signs of the omitted mass together. -/
theorem tent_tail_mass {ι : Type*} (s : Finset ι) (k : ι → ℕ) (w : ι → ℝ)
    (K : ℕ) {R C : ℝ} (hR : 1 ≤ R)
    (h : (∑ i ∈ s, R ^ k i * |w i|) ≤ C) :
    R ^ (K+1) * (∑ i ∈ s.filter (fun i => K < k i), |w i|) ≤ C := by
  rw [Finset.mul_sum]
  refine le_trans ?_ h
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : K < k i
  · rw [if_pos hi]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR hi) (abs_nonneg _)
  · rw [if_neg hi]
    exact mul_nonneg (pow_nonneg (zero_le_one.trans hR) _) (abs_nonneg _)

end RiemannResearch.Analysis.MarkedSquarefreeTent
