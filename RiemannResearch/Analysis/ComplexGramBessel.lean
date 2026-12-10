import RiemannResearch.Analysis.FiniteFourierModulation
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Weighted Bessel estimates for finite complex Fourier matrices

An absolute Gram row bound gives a Bessel bound for every marking of the
atoms. The rows can be restricted to any finite frequency set.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.Fourier

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem complex_synthesis_le_of_rows (s : Finset ι) (v : ι → E) {B : ℝ}
    (hrow : ∀ i ∈ s, ∑ j ∈ s, ‖inner ℂ (v i) (v j)‖ ≤ B) (a : ι → ℂ) :
    ‖∑ i ∈ s, a i • v i‖ ^ 2 ≤ B * ∑ i ∈ s, ‖a i‖ ^ 2 := by
  classical
  let y := ∑ i ∈ s, a i • v i
  have he : ‖inner ℂ y y‖ = ‖y‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
  change ‖y‖ ^ 2 ≤ _
  rw [← he]
  calc
    _ = ‖∑ i ∈ s, ∑ j ∈ s, (starRingEnd ℂ) (a i) * (a j * inner ℂ (v i) (v j))‖ := by
      simp only [y, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, ‖inner ℂ (v i) (v j)‖ * (‖a i‖ * ‖a j‖) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => norm_sum_le _ _)).trans_eq ?_)
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [norm_mul, RCLike.norm_conj]
      ring
    _ ≤ _ := finite_gram_row_bound s (fun i j => ‖inner ℂ (v i) (v j)‖)
      (fun i => ‖a i‖) (fun _ _ _ _ => norm_nonneg _)
      (fun i _ j _ => norm_inner_symm (v i) (v j)) hrow

/-- Analysis form of the complex Gram estimate, for a marked vector w. -/
theorem complex_bessel_le_of_rows (s : Finset ι) (v : ι → E) {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ i ∈ s, ∑ j ∈ s, ‖inner ℂ (v i) (v j)‖ ≤ B) (w : E) :
    ∑ i ∈ s, ‖inner ℂ (v i) w‖ ^ 2 ≤ B * ‖w‖ ^ 2 := by
  let a i := inner ℂ (v i) w
  let y := ∑ i ∈ s, a i • v i
  let S := ∑ i ∈ s, ‖a i‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : inner ℂ w y = (S : ℂ) := by
    simp only [y, inner_sum, inner_smul_right, S, Complex.ofReal_sum, a]
    apply Finset.sum_congr rfl
    intro i _
    rw [← inner_conj_symm (𝕜 := ℂ) w (v i), ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have hcs : S ≤ ‖w‖ * ‖y‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) w y
    rwa [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS] at h
  have hy : ‖y‖ ^ 2 ≤ B * S := complex_synthesis_le_of_rows s v hrow a
  change S ≤ B * ‖w‖ ^ 2
  by_cases hz : S = 0
  · rw [hz]
    exact mul_nonneg hB (sq_nonneg _)
  · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne hS (Ne.symm hz))
    nlinarith only [mul_self_le_mul_self hS hcs, mul_le_mul_of_nonneg_left hy (sq_nonneg ‖w‖)]

/-- Unnormalized Fourier transform on a finite set of atoms. The sampling
Gram is evaluated on the same atoms as the marked sum. -/
theorem marked_fourier_bessel {κ : Type*} [Fintype κ] (s : Finset ι)
    (F : ι → κ → ℂ) (m : κ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ i ∈ s, ∑ j ∈ s, ‖∑ c, F i c * star (F j c)‖ ≤ B) :
    ∑ i ∈ s, ‖∑ c, F i c * m c‖ ^ 2 ≤ B * ∑ c, ‖m c‖ ^ 2 := by
  classical
  let v i : EuclideanSpace ℂ κ := WithLp.toLp 2 (fun c => star (F i c))
  let w : EuclideanSpace ℂ κ := WithLp.toLp 2 m
  have hg (i j) : inner ℂ (v i) (v j) = ∑ c, F i c * star (F j c) := by
    simp [v, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  have hv (i) : inner ℂ (v i) w = ∑ c, F i c * m c := by
    simp [v, w, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  have hw : ‖w‖ ^ 2 = ∑ c, ‖m c‖ ^ 2 := by
    simpa [w] using EuclideanSpace.norm_sq_eq w
  simpa only [hv, hw] using complex_bessel_le_of_rows s v hB (by simpa only [hg] using hrow) w

end RiemannResearch.Fourier
