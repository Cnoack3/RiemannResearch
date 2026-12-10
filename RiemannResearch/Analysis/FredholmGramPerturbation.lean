import RiemannResearch.Analysis.GramLogarithmicDerivative
import RiemannResearch.Analysis.VanishingTraceDeterminant
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic

/-! # A uniform perturbation bound for complex positive Gram determinants
The derivative is polynomial and applies to singular sample matrices.
The real Hermite argument in GUEHermitePalmDetRate is the source of the interpolation. -/
noncomputable section
open Set Matrix
open scoped BigOperators MatrixOrder ComplexOrder
namespace RiemannResearch.Analysis.FredholmGramPerturbation

private theorem psd_norm {z : ℂ} (h : 0 ≤ z) : ‖z‖ = z.re := by
  obtain ⟨hr, hi⟩ := RCLike.nonneg_iff.mp h
  have he : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hi)
  exact (congrArg norm he).trans (Complex.norm_of_nonneg hr)

theorem det_bound {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hA : A.PosSemidef) (hd : ∀ i, (A i i).re ≤ M) : ‖A.det‖ ≤ M ^ k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [psd_norm hA.det_nonneg]
    apply (VanishingTraceDeterminant.det_le_mean_trace_pow hA).trans
    simp only [Fintype.card_fin]
    apply pow_le_pow_left₀ (div_nonneg (RCLike.nonneg_iff.mp hA.trace_nonneg).1 (by positivity))
    apply (div_le_iff₀ (by positivity : 0 < ((k + 1 : ℕ) : ℝ))).2
    change (∑ i, A i i).re ≤ _
    rw [Complex.re_sum]
    simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hd i)

private theorem psd_entry {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hA : A.PosSemidef) (hd : ∀ i, (A i i).re ≤ M) (i j : Fin k) :
    ‖A i j‖ ≤ M := by
  obtain ⟨V, hV⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  let v := fun i : Fin k => (WithLp.toLp 2 (fun l => V l i) : EuclideanSpace ℂ (Fin k))
  have he (p q : Fin k) : inner ℂ (v p) (v q) = A p q := by
    rw [hV, Matrix.star_eq_conjTranspose, Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct]
    apply Finset.sum_congr rfl
    intro l _
    change V l q * star (V l p) = star (V l p) * V l q
    ring
  have hn (p : Fin k) : ‖v p‖ ^ 2 ≤ M := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), he]
    exact hd _
  rw [← he]
  apply (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hM (by
    rw [mul_pow, sq M]
    exact mul_le_mul (hn _) (hn _) (sq_nonneg _) hM)

private theorem adj_psd {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ}
    (hA : A.PosSemidef) : A.adjugate.PosSemidef := by
  obtain ⟨V, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [Matrix.star_eq_conjTranspose, Matrix.adjugate_mul_distrib, ← Matrix.adjugate_conjTranspose]
  exact Matrix.posSemidef_self_mul_conjTranspose _

private theorem cofactor_bound {k : ℕ} {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hA : A.PosSemidef) (hd : ∀ i, (A i i).re ≤ M) (i j : Fin (k + 1)) :
    ‖A.adjugate i j‖ ≤ M ^ k := by
  apply psd_entry (pow_nonneg hM _) (adj_psd hA) _ i j
  intro l
  have h := det_bound hM (hA.submatrix l.succAbove) (fun i => hd (l.succAbove i))
  refine ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans ?_
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, norm_mul, norm_pow]
  simpa using h

/-- A complex Gram determinant is Lipschitz in the maximum entry error,
including collisions of the sampled points. -/
theorem det_difference {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℂ} {M e : ℝ}
    (hM : 0 ≤ M) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (ha : ∀ i, (A i i).re ≤ M) (hb : ∀ i, (B i i).re ≤ M)
    (he : ∀ i j, ‖A i j - B i j‖ ≤ e) :
    ‖A.det - B.det‖ ≤ (k : ℝ) ^ 2 * e * M ^ (k - 1) := by
  cases k with
  | zero => simp
  | succ k =>
    let H := fun t : ℂ => (1 - t) • B + t • A
    have deriv (t : ℂ) : HasDerivAt (fun v => (H v).det) (((H t).adjugate * (A - B)).trace) t := by
      apply GramLogarithmicDerivative.det_hasDerivAt
      intro i j
      change HasDerivAt (fun v : ℂ => (1 - v) * B i j + v * A i j) (A i j - B i j) t
      apply ((((hasDerivAt_id t).const_sub 1).mul_const (B i j)).add
        ((hasDerivAt_id t).mul_const (A i j))).congr_deriv
      ring
    have bound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        ‖((H t).adjugate * (A - B)).trace‖ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * e * M ^ k := by
      have hpos : (H t).PosSemidef :=
        (hB.smul (show (0 : ℂ) ≤ 1 - (t : ℂ) by exact_mod_cast sub_nonneg.mpr ht.2)).add
          (hA.smul (show (0 : ℂ) ≤ (t : ℂ) by exact_mod_cast ht.1))
      have hd (i : Fin (k + 1)) : ((H t) i i).re ≤ M := by
        change (((1 - (t : ℂ)) * B i i + t * A i i) : ℂ).re ≤ _
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        calc
          _ ≤ (1 - t) * M + t * M := add_le_add
            (mul_le_mul_of_nonneg_left (hb i) (sub_nonneg.mpr ht.2))
            (mul_le_mul_of_nonneg_left (ha i) ht.1)
          _ = M := by ring
      have ent (i j : Fin (k + 1)) : ‖(H t).adjugate i j * (A - B) j i‖ ≤ M ^ k * e := by
        rw [norm_mul]
        exact mul_le_mul (cofactor_bound hM hpos hd _ _) (he _ _) (norm_nonneg _) (by positivity)
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      calc
        _ ≤ ∑ i : Fin (k + 1), ‖∑ j, (H t).adjugate i j * (A - B) j i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin (k + 1), ∑ _j : Fin (k + 1), M ^ k * e :=
          Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ent i j)
        _ = _ := by simp; ring
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t (_ : t ∈ Icc (0 : ℝ) 1) => ((deriv (t : ℂ)).comp_ofReal).hasDerivWithinAt)
      bound (convex_Icc (0 : ℝ) 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    simpa [H] using h

theorem weighted_exp_sum (L w : ℝ) :
    HasSum (fun k : ℕ => (k : ℝ) ^ 2 * L ^ (k - 1) * w ^ k / (k.factorial : ℝ)) (w * (1 + L * w) * Real.exp (L * w)) := by
  let x := L * w
  have h0 : HasSum (fun k : ℕ => x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
    simpa only [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x
  have h1 : HasSum (fun k : ℕ => (k : ℝ) * x ^ k / (k.factorial : ℝ)) (x * Real.exp x) := by
    apply (hasSum_nat_add_iff' 1).mp
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_div, sub_zero]
    convert! h0.mul_left x using 1
    funext k
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp [show (k.factorial : ℝ) ≠ 0 by positivity, show (k : ℝ) + 1 ≠ 0 by positivity]
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul,
    zero_div, sub_zero]
  convert! (h0.add h1).mul_left w using 1
  · funext k
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, x, mul_pow,
      pow_succ w]
    field_simp [show (k.factorial : ℝ) ≠ 0 by positivity, show (k : ℝ) + 1 ≠ 0 by positivity]
    ring
  · dsimp [x]; ring


end RiemannResearch.Analysis.FredholmGramPerturbation
