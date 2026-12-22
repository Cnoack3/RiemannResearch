/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinFreeMellinSupport
import RiemannResearch.Analysis.MellinMaskDiagonal

/-!
# Separating relocated supports with noisy labeled contour readings

The arithmetic inputs are the labels in P and Q. The contour reading is
a normalized ordinate sum, separate from the prime-only Mellin kernel.
-/

noncomputable section
open Filter Finset Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.TwinFreeMellinSupport
section
open MellinContourMask ActualZeroOrdinate OneOrdinate OneOrdinate.Common FMZPrimeBlocks

theorem shifted_zero {A H x : ℝ} (h : Resolves A H x) {P Q : Finset ℕ}
    (hp : ∀ p ∈ P, p + 2 ∈ window x) (hq : Q ⊆ window x)
    (hs : ∀ p ∈ P, ∃ r : ℕ, r.Prime ∧ move r = p)
    (ht : ∀ q ∈ Q, q.Prime) (w : ℕ → ℝ) : shifted A H P Q w = 0 := by
  rw [h.shifted_eq hp hq]
  apply sum_eq_zero
  intro p hmem
  obtain ⟨hP,hQ⟩ := mem_filter.mp hmem
  obtain ⟨r,hr,rfl⟩ := hs p hP
  exact ((destination hr).2.1 (ht _ hQ)).elim

/-- Increasing the linear height constant allows any fixed error below 1/2.
The hard decision is made separately on each entry. -/
theorem robust_linear_height (rh : RiemannHypothesis) {ε : ℝ}
    (he' : ε < 1 / 2) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ᶠ x : ℝ in atTop, ∀ A : ℝ, 0 < A → cutoff A = ∅ →
      ∀ r ∈ window x, ∀ s ∈ window x, ∀ v : ℝ,
        |v - reading A (L*x) r s| ≤ ε →
          (1/2 < v ↔ r = s) ∧ (0 < clip v ↔ r = s) := by
  obtain ⟨K,hK,h⟩ := uniform_window_entry rh
  let L := K / (1/2-ε) + 1
  have ha : 0 < 1/2-ε := sub_pos.mpr he'
  have hL : 1 ≤ L := le_add_of_nonneg_left (div_nonneg hK.le ha.le)
  have hL0 : 0 < L := by linarith
  have hgap : K < (1/2-ε)*L := by
    unfold L
    rw [mul_add,mul_div_cancel₀ _ ha.ne']
    linarith
  have htop : Tendsto (fun x : ℝ => L*x) atTop atTop :=
    tendsto_id.const_mul_atTop hL0
  refine ⟨L,hL,?_⟩
  filter_upwards [eventually_ge_atTop L, htop.eventually h, htop.eventually eventually_count_pos]
    with x hx hs hn
  have hx0 : 0 < x := hL0.trans_le hx
  have hlog : Real.log (L*x) ≤ 4*x := by
    rw [Real.log_mul hL0.ne' hx0.ne']
    linarith [Real.log_le_sub_one_of_pos hL0, Real.log_le_sub_one_of_pos hx0]
  intro A ha' hb r hr s ht v hv
  rw [reading_eq_entry rh ha' hb] at hv
  obtain ⟨hl,hu⟩ := abs_le.mp hv
  by_cases heq : r = s
  · subst s
    rw [entry_self hn] at hl
    have hv' : 1/2 < v := by linarith
    refine ⟨iff_of_true hv' rfl,iff_of_true ?_ rfl⟩
    exact lt_of_lt_of_le (by nlinarith : 0 < (4*v^2-1)/3) (le_max_right _ _)
  · have hb' : |entry (L*x) r s| < 1/2-ε := by
      refine (hs x (hL.trans hx) hlog r hr s ht heq).trans_lt ?_
      rw [div_lt_iff₀ (by positivity : 0 < L*x), ← mul_assoc]
      exact mul_lt_mul_of_pos_right hgap hx0
    obtain ⟨hl',hu'⟩ := abs_lt.mp hb'
    have h₁ : v < 1/2 := by linarith
    have h₂ : -(1/2) < v := by linarith
    have hclip : clip v = 0 :=
      max_eq_left (by nlinarith [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)])
    exact ⟨iff_of_false (not_lt.mpr h₁.le) heq,
      iff_of_false (by rw [hclip]; exact lt_irrefl _) heq⟩

end

/-- If the off-diagonal row sums of the demodulated triangular sampling
matrix are at most 1/4, entry errors grow by at most 4/3 under inversion.
Here E is the off-diagonal part and v is the coefficient error. -/
theorem band_stability {ι : Type*} [Fintype ι] (E : ι → ι → ℂ) (v : ι → ℂ)
    (hrow : ∀ i, ∑ j, ‖E i j‖ ≤ 1 / 4) {η : ℝ}
    (hnoise : ∀ i, ‖v i + ∑ j, E i j * v j‖ ≤ η) (i : ι) :
    ‖v i‖ ≤ 4 * η / 3 := by
  classical
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖)
    ⟨i,Finset.mem_univ i⟩
  have hb : ‖∑ j, E a j * v j‖ ≤ 1/4 * ‖v a‖ := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hrow a) (norm_nonneg _))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ha j hj) (norm_nonneg _)
  have hc := norm_sub_le (v a + ∑ j, E a j * v j) (∑ j, E a j * v j)
  rw [add_sub_cancel_right] at hc
  exact (ha i (mem_univ _)).trans (by linarith [hnoise a])

theorem band_decision {a v T η : ℝ} (ht : 0 < T)
    (ha : a = 0 ∨ 1 / T ≤ a) (hnoise : |v - a| ≤ 4 * η / 3)
    (he : η < 3 / (8 * T)) :
    1 / (2 * T) < v ↔ 0 < a := by
  have h : 4 * η / 3 < 1 / (2 * T) := by
    calc
      _ < 4*(3 / (8 * T))/3 := by linarith
      _ = _ := by ring
  have h' : 1 / T = 2*(1 / (2 * T)) := by ring
  have hp : 0 < 1 / (2 * T) := by positivity
  obtain ⟨hl,hu⟩ := abs_le.mp hnoise
  rcases ha with ha|ha <;> constructor <;> intro <;> linarith

end RiemannResearch.Analysis.TwinFreeMellinSupport
