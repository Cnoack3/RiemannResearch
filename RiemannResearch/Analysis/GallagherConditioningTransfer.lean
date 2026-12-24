import RiemannResearch.Analysis.GallagherCRTMean
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace RiemannResearch.Analysis.Gallagher

variable {ι : Type*} [DecidableEq ι]

noncomputable def conditioningDensity (A B : Finset ι) : ℝ :=
  (B.card : ℝ) / (A.card : ℝ)

noncomputable def conditioningMask (A B : Finset ι) (b : ι) : ℝ :=
  (if b ∈ B then 1 else 0) - conditioningDensity A B

noncomputable def conditionedCorrelation (a : ℝ) (B : Finset ι) (F : ι → ℝ) : ℝ :=
  a * ∑ b ∈ B, F b

noncomputable def maskCovariance (a : ℝ) (A B : Finset ι) (F : ι → ℝ) : ℝ :=
  a * ∑ b ∈ A, conditioningMask A B b * F b

theorem conditionedCorrelation_decompose
    (aFull aSub : ℝ) (A B : Finset ι) (F : ι → ℝ)
    (hBA : B ⊆ A) (_hA : A.Nonempty) (ha : aSub ≠ 0) :
    conditionedCorrelation aFull B F =
      (aFull * conditioningDensity A B / aSub) *
        conditionedCorrelation aSub A F + maskCovariance aFull A B F := by
  have hf : A.filter (fun b => b ∈ B) = B := by
    ext b
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hBA h, h⟩⟩
  have hsum : (∑ b ∈ A, (if b ∈ B then (1 : ℝ) else 0) * F b) =
      ∑ b ∈ B, F b := by
    calc
      _ = ∑ b ∈ A, if b ∈ B then F b else 0 := by
        apply Finset.sum_congr rfl
        intro b _
        by_cases hb : b ∈ B <;> simp [hb]
      _ = _ := by rw [← Finset.sum_filter, hf]
  have hsplit : (∑ b ∈ A, conditioningMask A B b * F b) =
      (∑ b ∈ B, F b) - conditioningDensity A B * (∑ b ∈ A, F b) := by
    simp only [conditioningMask, sub_mul, Finset.sum_sub_distrib, hsum, Finset.mul_sum]
  unfold conditionedCorrelation maskCovariance
  rw [hsplit]
  field_simp [ha]
  ring

/-- The sum of the centered finite mask is zero. -/
theorem conditioningMask_sum_eq_zero
    (A B : Finset ι) (hBA : B ⊆ A) (hA : A.Nonempty) :
    ∑ b ∈ A, conditioningMask A B b = 0 := by
  have hf : A.filter (fun b => b ∈ B) = B := by
    ext b
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hBA h, h⟩⟩
  have hc : (A.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_ne_zero.mpr hA)
  simp only [conditioningMask, Finset.sum_sub_distrib, ← Finset.sum_filter, hf,
    Finset.sum_const, nsmul_eq_mul, mul_one, conditioningDensity]
  field_simp [hc] <;> ring

theorem maskCovariance_centered
    (a center : ℝ) (A B : Finset ι) (F : ι → ℝ)
    (hBA : B ⊆ A) (hA : A.Nonempty) :
    maskCovariance a A B F =
      a * ∑ b ∈ A, conditioningMask A B b * (F b - center) := by
  simp [maskCovariance, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    conditioningMask_sum_eq_zero A B hBA hA]

/-- The squared mask norm equals the finite Bernoulli variance times the cell count. -/
theorem conditioningMask_sq_sum
    (A B : Finset ι) (hBA : B ⊆ A) (hA : A.Nonempty) :
    (∑ b ∈ A, conditioningMask A B b ^ 2) =
      (A.card : ℝ) * conditioningDensity A B * (1 - conditioningDensity A B) := by
  let d := conditioningDensity A B
  let I (b : ι) : ℝ := if b ∈ B then 1 else 0
  have hf : A.filter (fun b => b ∈ B) = B := by
    ext b
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hBA h, h⟩⟩
  have hi : (∑ b ∈ A, I b) = (B.card : ℝ) := by
    simp only [I, ← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hc : (A.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_ne_zero.mpr hA)
  have hd : (A.card : ℝ) * d = (B.card : ℝ) := by
    dsimp [d, conditioningDensity]
    field_simp [hc]
  change (∑ b ∈ A, (I b - d) ^ 2) = (A.card : ℝ) * d * (1 - d)
  calc
    _ = ∑ b ∈ A, (I b - 2 * d * I b + d ^ 2) := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : b ∈ B <;> simp [I, hb] <;> ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hi]
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [← hd]
      ring

theorem maskCovariance_sq_le
    (a center : ℝ) (A B : Finset ι) (F : ι → ℝ)
    (hBA : B ⊆ A) (hA : A.Nonempty) :
    (maskCovariance a A B F) ^ 2 ≤
      a ^ 2 * ((A.card : ℝ) * conditioningDensity A B * (1 - conditioningDensity A B)) *
        (∑ b ∈ A, (F b - center) ^ 2) := by
  rw [maskCovariance_centered a center A B F hBA hA, mul_pow]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq A
    (conditioningMask A B) (fun b => F b - center)
  rw [conditioningMask_sq_sum A B hBA hA] at hcs
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hcs (sq_nonneg a)

noncomputable def conditioningCells (D : Finset ℕ) (H y : ℕ) :
    Finset (Cells (primesThrough y)) :=
  Finset.univ.filter (fun b => D ⊆ allowed b H)

theorem conditioningCells_subset {D E : Finset ℕ} {H y : ℕ} (hDE : D ⊆ E) :
    conditioningCells E H y ⊆ conditioningCells D H y := by
  intro b hb
  simp only [conditioningCells, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  exact hDE.trans hb

theorem headProduct_eq_conditioningCells {D : Finset ℕ} {H : ℕ}
    (hD : D ⊆ Finset.Ioc 0 H) (y : ℕ) :
    headProduct D y = ((conditioningCells D H y).card : ℝ) /
      period (primesThrough y) / ((slots (primesThrough y) : ℝ) /
        period (primesThrough y)) ^ D.card := by
  rw [headProduct_count hD]
  congr 2
  simp [conditioningCells]

theorem conditionedCorrelation_cells_decompose
    (aFull aSub : ℝ) (D E : Finset ℕ) (H y : ℕ)
    (F : Cells (primesThrough y) → ℝ) (hDE : D ⊆ E)
    (hA : (conditioningCells D H y).Nonempty) (ha : aSub ≠ 0) :
    conditionedCorrelation aFull (conditioningCells E H y) F =
      (aFull * conditioningDensity (conditioningCells D H y) (conditioningCells E H y) / aSub) *
        conditionedCorrelation aSub (conditioningCells D H y) F +
          maskCovariance aFull (conditioningCells D H y) (conditioningCells E H y) F :=
  conditionedCorrelation_decompose aFull aSub _ _ F (conditioningCells_subset hDE) hA ha

#print axioms conditionedCorrelation_decompose
#print axioms conditioningMask_sq_sum
#print axioms maskCovariance_sq_le
#print axioms headProduct_eq_conditioningCells
#print axioms conditionedCorrelation_cells_decompose

end RiemannResearch.Analysis.Gallagher
