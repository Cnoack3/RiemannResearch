import RiemannResearch.Analysis.DiskPowerBlocks
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# Sparse observations of a disk power sum

Source: The Critical Line, random local prime orders. An interpolation
remainder and a coefficient bound give a deterministic exception count
on an arbitrary finite set of orders. Neither the analytic remainder
estimate nor the prime explicit formula is assumed as a local axiom.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.DiskPowerDetection

/-- Keep the signed residual of the selected linear reconstruction. -/
def sampleResidual (f : ℕ → ℂ) (S : Finset ℕ) (c : ℕ → ℂ) (x : ℕ) : ℂ :=
  f x - ∑ t ∈ S, c t * f t

theorem sample_identity (f : ℕ → ℂ) (S : Finset ℕ) (c : ℕ → ℂ) (x : ℕ) :
    f x = sampleResidual f S c x + ∑ t ∈ S, c t * f t :=
  (sub_add_cancel _ _).symm

theorem sample_bound (f : ℕ → ℂ) (S : Finset ℕ) (c : ℕ → ℂ) (x : ℕ)
    {A B R : ℝ} (hB : 0 ≤ B)
    (hr : ‖sampleResidual f S c x‖ ≤ R)
    (hc : ∀ t ∈ S, ‖c t‖ ≤ A) (hf : ∀ t ∈ S, ‖f t‖ ≤ B) :
    ‖f x‖ ≤ R + (S.card : ℝ) * (A * B) := by
  calc
    _ = ‖sampleResidual f S c x + ∑ t ∈ S, c t * f t‖ :=
      congrArg (fun u : ℂ => ‖u‖) (sample_identity f S c x)
    _ ≤ _ := by
      refine (norm_add_le _ _).trans (add_le_add hr ?_)
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _t ∈ S, A * B := by
          refine Finset.sum_le_sum fun t ht => ?_
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_left (hf t ht) (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_right (hc t ht) hB)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private theorem select_nodes (U : Finset ℕ) (k : ℕ) (h : k ≤ U.card) :
    ∃ S : Finset ℕ, S ⊆ U ∧ S.card = k := by
  induction k generalizing U with
  | zero => exact ⟨∅, Finset.empty_subset _, Finset.card_empty⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (lt_of_lt_of_le (Nat.succ_pos k) h)
    have hh : k ≤ (U.erase a).card := by
      rw [Finset.card_erase_of_mem ha]
      exact Nat.le_sub_one_of_lt h
    obtain ⟨S,hS,hk⟩ := ih (U.erase a) hh
    have hnot : a ∉ S := fun hs => Finset.notMem_erase a U (hS hs)
    exact ⟨insert a S, Finset.insert_subset ha (hS.trans (Finset.erase_subset _ _)),
      by rw [Finset.card_insert_of_notMem hnot, hk]⟩

/-- Fewer than k orders can be small if any k readings recover each
order in a prescribed block within the allowed loss. No separation or
ordering of the selected nodes is required. -/
theorem small_samples_card_lt {ι : Type*} [Fintype ι]
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) (i : ι) (hi : ‖z i‖ = 1)
    {M k : ℕ} (hM : 0 < M) (T : Finset ℕ) {A B R : ℝ} (hB : 0 ≤ B)
    (f : ℕ → ℂ) (he : ∀ t, f t = ∑ a, z a ^ t)
    (hrecover : ∀ S : Finset ℕ, S ⊆ T → S.card = k →
      ∀ j < Fintype.card ι, ∃ c : ℕ → ℂ,
        (∀ t ∈ S, ‖c t‖ ≤ A) ∧ ‖sampleResidual f S c (M+j)‖ ≤ R)
    (hbudget : (1 + 2*((M*(8*Fintype.card ι) : ℕ):ℝ)) ^ Fintype.card ι *
      (R + (k : ℝ) * (A * B)) ≤ 1 / 4) :
    (T.filter fun t => ‖f t‖ ≤ B).card < k := by
  classical
  by_contra! h
  obtain ⟨S,hS,hk⟩ := select_nodes _ k h
  obtain ⟨j,hj,hpeak⟩ := block_power_peak z hz i hi hM
  obtain ⟨c,hc,hr⟩ := hrecover S
    (fun t ht => (Finset.mem_filter.mp (hS ht)).1) hk j hj
  have hu := sample_bound f S c (M+j) hB hr hc
    (fun t ht => (Finset.mem_filter.mp (hS ht)).2)
  rw [hk, he (M+j)] at hu
  exact (not_lt_of_ge hbudget) (hpeak.trans_le
    (mul_le_mul_of_nonneg_left hu (by positivity)))

#print axioms sample_identity
#print axioms sample_bound
#print axioms small_samples_card_lt

end RiemannResearch.Analysis.DiskPowerDetection
