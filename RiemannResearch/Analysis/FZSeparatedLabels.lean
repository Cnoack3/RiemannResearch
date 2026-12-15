import RiemannResearch.Analysis.FZComparisonSpacing
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.ActualSinePalmThreePrimeFirstGap
import Mathlib.Tactic

/-!
# Relabeling a separated subfamily of the actual zero occurrences

Use a chronological representative for each retained occurrence.
Strict separation makes the representative map injective there.
-/
noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate Metric

open ThreePrimeFirstGap

theorem label_exists (T : ℝ) (i : Copies T) :
    ∃ n : ℕ, n < Ncount 0 T ∧ ordinate n = i.1.1.im := by
  have he : i.1.1.im ∈ chronologicalList T := mem_chronologicalList.mpr ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp he
  have hn := j.isLt.trans_eq (chronologicalList_length T)
  exact ⟨j.val, hn, by rw [ordinate_eq_cutoff hn, cutoffOrdinate_eq_get j.isLt]; exact hj⟩

theorem separated_labels {T b : ℝ} (ht : 1 < T) (hb : 0 < b)
    (E : Finset (Copies T))
    (hs : ∀ i : Copies T, i ∉ E → ∀ j : Copies T, j ∉ E → j ≠ i →
      b / Real.log T < |j.1.1.im - i.1.1.im|) :
    ∃ B : Finset ℕ, B.card = E.card ∧
      ∀ i j : ℕ, i < Ncount 0 T → j < Ncount 0 T → i ∉ B → j ∉ B → j ≠ i →
        b / Real.log T < |ordinate j - ordinate i| := by
  classical
  have hl := Real.log_pos ht
  choose f hf he using label_exists T
  let A := Finset.univ \ E
  let U := Finset.range (Ncount 0 T)
  have hh : A.image f ⊆ U := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (hf i)
  have hinj : Set.InjOn f ↑A := by
    intro i hi j hj heq
    by_contra hn
    have hd := hs i (Finset.mem_sdiff.mp hi).2 j (Finset.mem_sdiff.mp hj).2 (Ne.symm hn)
    rw [← he j, ← he i, heq, sub_self, abs_zero] at hd
    exact (not_lt.mpr (by positivity)) hd
  refine ⟨U \ A.image f, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset hh, Finset.card_image_of_injOn hinj]
    unfold A U
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_range, card_copies]
    have h := Finset.card_le_univ E
    rw [card_copies] at h
    omega
  intro i j hi hj hi' hj' hne
  have him : i ∈ A.image f := by
    by_contra h
    exact hi' (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hi, h⟩)
  have hjm : j ∈ A.image f := by
    by_contra h
    exact hj' (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hj, h⟩)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp him
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hjm
  rw [he, he]
  exact hs u (Finset.mem_sdiff.mp hu).2 v (Finset.mem_sdiff.mp hv).2
    (fun h => hne (congrArg f h))

end RiemannResearch.Analysis.FZInterval
