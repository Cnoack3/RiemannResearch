import RiemannResearch.Analysis.PrimeGramFactorialScan

/-! # Window factorial counts integrate to the finite occurrence scan -/
noncomputable section
open Finset Set MeasureTheory
open scoped BigOperators Classical
namespace RiemannResearch.Analysis.PrimeGramCurvature

variable {α : Type*} [DecidableEq α]

def intervalLabels (s : Finset α) (x : α → ℝ) (a h : ℝ) := s.filter (fun i ↦ a < x i ∧ x i ≤ a+h)

private theorem window_subset_iff (s t : Finset α) (x : α → ℝ) (ht : t.Nonempty)
    (hs : t ⊆ s) (a h : ℝ) :
    t ⊆ intervalLabels s x a h ↔ a ∈ Ico (t.sup' ht x-h) (t.inf' ht x) := by
  constructor
  · intro H
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf' ht x
    constructor
    · apply sub_le_iff_le_add.mpr
      apply Finset.sup'_le
      intro j hj
      exact (Finset.mem_filter.mp (H hj)).2.2
    · rw [he]
      exact (Finset.mem_filter.mp (H hi)).2.1
  · intro H j hj
    apply Finset.mem_filter.mpr
    exact ⟨hs hj,H.2.trans_le (Finset.inf'_le _ hj), (Finset.le_sup' _ hj).trans (by linarith [H.1])⟩

/-- Distinct occurrence labels retain all multiplicities. The integration is
over all window starts in the same unfolded coordinate as the cusp payoff. -/
theorem integral_choose_window_count (s : Finset α) (x : α → ℝ) (k : ℕ) (hk : 0 < k) (h : ℝ) :
    (∫ a : ℝ, (Nat.choose (intervalLabels s x a h).card k : ℝ)) = clusterScan s x k h := by
  classical
  let events := s.powersetCard k
  let f := fun (t : Finset α) (a : ℝ) ↦ if t ⊆ intervalLabels s x a h then (1:ℝ) else 0
  have hsum (a : ℝ) : (Nat.choose (intervalLabels s x a h).card k:ℝ) = ∑ t ∈ events,f t a := by
    have he : (intervalLabels s x a h).powersetCard k = events.filter (fun t ↦ t ⊆ intervalLabels s x a h) := by
      ext t
      simp only [events,Finset.mem_filter,Finset.mem_powersetCard]
      constructor
      · rintro ⟨hs,hn⟩; exact ⟨⟨hs.trans (Finset.filter_subset _ _),hn⟩,hs⟩
      · rintro ⟨⟨_,hn⟩,hs⟩; exact ⟨hs,hn⟩
    rw [← Finset.card_powersetCard,he]
    simp [f,Finset.sum_boole]
  have hfun (t : Finset α) (ht : t ∈ events) :
      ∃ hn : t.Nonempty, f t = (Ico (t.sup' hn x-h) (t.inf' hn x)).indicator (fun _ ↦ (1:ℝ)) := by
    obtain ⟨hsub,he⟩ := Finset.mem_powersetCard.mp ht
    have hn := Finset.card_pos.mp (show 0 < t.card by simpa [he] using hk)
    refine ⟨hn,?_⟩
    funext a
    simp only [f,window_subset_iff s t x hn hsub,Set.indicator]
  have hi (t : Finset α) (ht : t ∈ events) : Integrable (f t) := by
    obtain ⟨hn,he⟩ := hfun t ht
    rw [he,integrable_indicator_iff measurableSet_Ico]
    exact integrableOn_const measure_Ico_lt_top.ne
  simp_rw [hsum]
  rw [integral_finsetSum events hi]
  apply Finset.sum_congr rfl
  intro t ht
  obtain ⟨hn,he⟩ := hfun t ht
  rw [he,integral_indicator measurableSet_Ico,setIntegral_const,Real.volume_real_Ico]
  simp [labelSpan,hn]
  congr 1
  ring

end RiemannResearch.Analysis.PrimeGramCurvature
