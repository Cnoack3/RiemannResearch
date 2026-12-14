import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# A uniform finite Vandermonde estimate

Source: user-provided argument, Prime Windows and Fixed Zeros, §3.
Eliminate one node at a time. The bound is uniform in the phases and
requires separation only between the designated node and its competitors.
-/

noncomputable section
namespace RiemannResearch.Analysis

theorem isolate_power_sum {ι : Type*} (node : ι → ℂ) (i : ι) (s : Finset ι)
    (hi : i ∈ s) (hs : ∀ j ∈ s, j ≠ i → node j ≠ node i) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ι → ℂ, ∃ k < s.card,
      ‖a i‖ ≤ C * ‖∑ j ∈ s, a j * node j ^ k‖ := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hu : ∃ j ∈ s, j ≠ i
    · obtain ⟨j,hj,hji⟩ := hu
      obtain ⟨C,hC,h⟩ := ih (s.erase j) (Finset.erase_ssubset hj)
        (Finset.mem_erase.mpr ⟨hji.symm,hi⟩)
        (fun l hl => hs l (Finset.mem_of_mem_erase hl))
      have hd := norm_pos_iff.mpr (sub_ne_zero.mpr (hs j hj hji).symm)
      refine ⟨C * (1 + ‖node j‖) / ‖node i - node j‖, by positivity, fun a => ?_⟩
      let b := fun l => a l * (node l - node j)
      obtain ⟨k,hk,hb⟩ := h b
      let P := fun n : ℕ => ∑ l ∈ s, a l * node l ^ n
      have he : (∑ l ∈ s.erase j, b l * node l ^ k) = P (k+1) - node j * P k := by
        rw [show (∑ l ∈ s.erase j, b l * node l ^ k) = ∑ l ∈ s, b l * node l ^ k by
          simpa [b] using Finset.sum_erase_add (s := s) (fun l => b l * node l ^ k) hj]
        unfold P
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro l _
        unfold b
        rw [pow_succ]
        ring
      rw [he,show b i = a i * (node i - node j) from rfl,norm_mul] at hb
      have hcard := Finset.card_erase_of_mem hj
      obtain ⟨n,hn,h₁,h₂⟩ : ∃ n < s.card, ‖P (k+1)‖ ≤ ‖P n‖ ∧ ‖P k‖ ≤ ‖P n‖ := by
        rcases le_total ‖P k‖ ‖P (k+1)‖ with h'|h'
        · exact ⟨k+1,by omega,le_rfl,h'⟩
        · exact ⟨k,by omega,h',le_rfl⟩
      refine ⟨n,hn,?_⟩
      rw [div_mul_eq_mul_div,le_div_iff₀ hd]
      refine hb.trans ?_
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hC.le
      rw [add_mul,one_mul]
      apply (norm_sub_le _ _).trans
      rw [norm_mul]
      exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
    · have he : s = {i} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hi,fun j hj => Classical.byContradiction fun h => hu ⟨j,hj,h⟩⟩
      subst s
      exact ⟨1,one_pos,fun a => ⟨0,by simp,by simp⟩⟩

end RiemannResearch.Analysis
