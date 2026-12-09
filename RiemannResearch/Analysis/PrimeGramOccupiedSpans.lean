import RiemannResearch.Analysis.PrimeGramFactorialScan

/-! # Finitely many occupied spans test a uniform power-law upper bound -/
noncomputable section
open Finset
open scoped BigOperators Classical
namespace RiemannResearch.Analysis.PrimeGramCurvature

def weightedSpanCount {α : Type*} (s : Finset α) (span w : α → ℝ) (q : ℝ) :=
  ∑ a ∈ s, if 0 < span a ∧ span a ≤ q then w a else 0

theorem uniform_upper_iff_occupied {α : Type*} (s : Finset α) (span w : α → ℝ)
    (p : ℕ) {Q C : ℝ} (hC : 0 ≤ C) :
    (∀ q : ℝ, 0 < q → q ≤ Q → weightedSpanCount s span w q ≤ C*q^p) ↔
    (∀ a ∈ s, 0 < span a → span a ≤ Q → weightedSpanCount s span w (span a) ≤ C*(span a)^p) := by
  constructor
  · intro H a _ ha hq; exact H _ ha hq
  · intro H q hq hQ
    let A := (s.image span).filter (fun v ↦ 0<v ∧ v≤q)
    by_cases he : A.Nonempty
    · let m := A.max' he
      have hm : m ∈ A := Finset.max'_mem _ _
      obtain ⟨hmS,hpos,hmax⟩ := Finset.mem_filter.mp hm
      obtain ⟨a,ha,ham⟩ := Finset.mem_image.mp hmS
      have hc : weightedSpanCount s span w q = weightedSpanCount s span w m := by
        apply Finset.sum_congr rfl
        intro b hb
        by_cases hh : 0<span b ∧ span b≤q
        · have ht : span b ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem span hb,hh⟩
          have hbm : span b ≤ m := Finset.le_max' _ _ ht
          rw [if_pos hh,if_pos ⟨hh.1,hbm⟩]
        · have hn : ¬(0<span b ∧ span b≤m) := fun ht ↦ hh ⟨ht.1,ht.2.trans hmax⟩
          simp [hh,hn]
      rw [hc,← ham]
      have h₁ := H a ha (ham.symm ▸ hpos) (ham.symm ▸ hmax.trans hQ)
      exact h₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ham.symm ▸ hpos.le) (ham.symm ▸ hmax) p) hC)
    · have hz : weightedSpanCount s span w q = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        have hh : ¬(0<span a ∧ span a≤q) := fun hx ↦ he ⟨span a,
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem span ha,hx⟩⟩
        simp [hh]
      rw [hz]
      positivity
end RiemannResearch.Analysis.PrimeGramCurvature
