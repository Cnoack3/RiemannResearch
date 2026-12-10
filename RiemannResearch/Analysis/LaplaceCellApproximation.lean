import RiemannResearch.Analysis.SineGridLaplace
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Spatial oscillation error on a finite measurable partition

The estimate is pathwise for every measure with finite mass in each
cell, so it applies to configurations with coinciding occurrence labels.
The set outside the grid carries a zero test. No condition on the measure
of a cell boundary is used.
-/

noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace RiemannResearch.Analysis.SineGridCollision

theorem spatial_cell_error {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (B : ι → Set α) (z : ι → ℝ) {f : α → ℝ} {η : ℝ}
    (hm : ∀ i ∈ s, MeasurableSet (B i)) (hμ : ∀ i ∈ s, μ (B i) ≠ ⊤)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i) (B j))
    (hf : Integrable f μ) (hzero : ∀ x, (∀ i ∈ s, x ∉ B i) → f x = 0)
    (hosc : ∀ i ∈ s, ∀ x ∈ B i, |f x - z i| ≤ η) :
    |(∫ x, f x ∂μ) - ∑ i ∈ s, z i * μ.real (B i)| ≤ η * ∑ i ∈ s, μ.real (B i) := by
  classical
  let I := fun i => (B i).indicator (1 : α → ℝ)
  have hi (i : ι) (hs : i ∈ s) : Integrable (I i) μ :=
    (integrable_indicator_iff (hm i hs)).mpr (integrableOn_const (hμ i hs))
  have eqi (i : ι) (hs : i ∈ s) : (∫ x, I i x ∂μ) = μ.real (B i) := integral_indicator_one (hm i hs)
  have hpoint (x : α) :
      |f x - ∑ i ∈ s, z i * I i x| ≤ η * ∑ i ∈ s, I i x := by
    by_cases h : ∃ i ∈ s, x ∈ B i
    · obtain ⟨i,hiS,hx⟩ := h
      have h0 (j : ι) (hj : j ∈ s) (hne : j ≠ i) : I j x = 0 :=
        Set.indicator_of_notMem (fun hjx => Set.disjoint_left.mp (hd i hiS j hj (Ne.symm hne)) hx hjx) _
      have h1 : I i x = 1 := Set.indicator_of_mem hx 1
      rw [Finset.sum_eq_single_of_mem i hiS (fun j hj hne => by rw [h0 j hj hne,mul_zero]),
        Finset.sum_eq_single_of_mem i hiS h0,h1,mul_one,mul_one]
      exact hosc i hiS x hx
    · push_neg at h
      have h0 (i : ι) (hi : i ∈ s) : I i x = 0 := Set.indicator_of_notMem (h i hi) _
      rw [hzero x h,Finset.sum_eq_zero (fun i hi => by rw [h0 i hi,mul_zero]),
        Finset.sum_eq_zero h0]
      simp
  have ih : Integrable (fun x => ∑ i ∈ s, I i x) μ := integrable_finsetSum _ hi
  have iz (i : ι) (hs : i ∈ s) : Integrable (fun x => z i * I i x) μ := (hi i hs).const_mul _
  have hs : Integrable (fun x => ∑ i ∈ s, z i*I i x) μ := integrable_finsetSum _ iz
  have hz : (∫ x, ∑ i ∈ s, z i * I i x ∂μ) = ∑ i ∈ s, z i * μ.real (B i) := by
    rw [integral_finsetSum _ iz]
    exact Finset.sum_congr rfl fun i hiS => by rw [integral_const_mul,eqi i hiS]
  rw [← hz, ← integral_sub hf hs, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x, η * ∑ i ∈ s, I i x ∂μ := norm_integral_le_of_norm_le (ih.const_mul η)
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hpoint x)
    _ = _ := by
      rw [integral_const_mul,integral_finsetSum _ hi]
      exact congrArg (η*·) (Finset.sum_congr rfl eqi)

/-- Compatibility with the integer counts supplied to the Laplace grid
comparison. Every atomic multiplicity is preserved. -/
theorem spatial_count_step_error {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (B : ι → Set α) (z : ι → ℝ) (N : ι → ℕ) {f : α → ℝ} {η : ℝ}
    (hm : ∀ i ∈ s, MeasurableSet (B i)) (hc : ∀ i ∈ s, μ (B i) = (N i : ℝ≥0∞))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i) (B j))
    (hf : Integrable f μ) (hzero : ∀ x, (∀ i ∈ s, x ∉ B i) → f x = 0)
    (hosc : ∀ i ∈ s, ∀ x ∈ B i, |f x-z i| ≤ η) :
    |(∫ x, f x ∂μ) - stepSum s z N| ≤ η * ∑ i ∈ s, (N i : ℝ) := by
  have hfin (i : ι) (hi : i ∈ s) : μ (B i) ≠ ⊤ := by rw [hc i hi]; finiteness
  have he (i : ι) (hi : i ∈ s) : μ.real (B i) = (N i : ℝ) := by simp [measureReal_def,hc i hi]
  have hs := spatial_cell_error μ s B z hm hfin hd hf hzero hosc
  rw [Finset.sum_congr rfl (fun i hi => congrArg (z i * ·) (he i hi)),Finset.sum_congr rfl he] at hs
  exact hs

end RiemannResearch.Analysis.SineGridCollision
