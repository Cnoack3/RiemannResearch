import RiemannResearch.Analysis.PrimeGramPhaseBound
import RiemannResearch.Analysis.PrimeGramClusters
import Mathlib.GroupTheory.Perm.Fin

/-! # Real determinant error after accounting for phase cancellation -/
noncomputable section
open Matrix Finset
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimeGramCurvature

theorem phaseBound_det {k : ℕ} (Z : Matrix (Fin k) (Fin k) ℂ)
    (M : Matrix (Fin k) (Fin k) ℝ) {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (h : ∀ i j, PhaseBound (Z i j) (M i j) r) (hM : ∀ i j, M i j ≤ C) :
    |Z.det.re - M.det| ≤ k.factorial * (((k:ℝ)*r)^2 * C^k / 2) := by
  classical
  let a := fun (σ : Equiv.Perm (Fin k)) ↦ ∏ i, Z (σ i) i
  let b := fun (σ : Equiv.Perm (Fin k)) ↦ ∏ i, M (σ i) i
  have hp (σ : Equiv.Perm (Fin k)) :
      |(a σ).re-b σ| ≤ ((k:ℝ)*r)^2*C^k/2 := by
    have hb := phaseBound_prod (z:=fun i : Fin k ↦ Z (σ i) i)
      (m:=fun i ↦ M (σ i) i) univ hr (fun i _ ↦ h _ _)
    have hc : b σ ≤ C^k := by
      calc
        _ ≤ ∏ _ : Fin k, C := Finset.prod_le_prod (fun i _ ↦ (norm_nonneg _).trans (h (σ i) i).norm_le)
                (fun i _ ↦ hM _ _)
        _ = _ := by simp
    exact (by simpa [a,b] using hb.re_le : |(a σ).re-b σ| ≤ ((k:ℝ)*r)^2*b σ/2).trans
      (by gcongr)
  have hs (σ : Equiv.Perm (Fin k)) :
      |(Equiv.Perm.sign σ • a σ).re - Equiv.Perm.sign σ • b σ| ≤ ((k:ℝ)*r)^2*C^k/2 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he|he
    · simpa [he] using hp σ
    · simpa [he,neg_sub_neg,neg_add_eq_sub,abs_sub_comm] using hp σ
  rw [Matrix.det_apply,Matrix.det_apply,Complex.re_sum,← Finset.sum_sub_distrib]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Equiv.Perm (Fin k), ((k:ℝ)*r)^2*C^k/2 := Finset.sum_le_sum fun σ _ ↦ hs σ
    _ = _ := by simp [Fintype.card_perm]

end RiemannResearch.Analysis.PrimeGramCurvature
