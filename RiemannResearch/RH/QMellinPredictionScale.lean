import RiemannResearch.RH.QMellinSampleIncrement
import RiemannResearch.RH.QMellinHeadProduct
import RiemannResearch.RH.QMellinConstrainedGram
import RiemannResearch.RH.QMellinOptimalCost
import RiemannResearch.RH.QDyadicMellinInterpolation
import RiemannResearch.RH.QRealMellinInterpolation
import RiemannResearch.RH.QFullResidueProjection
import RiemannResearch.RH.QCovarianceInverse
import RiemannResearch.RH.QMellinTransfer
import RiemannResearch.RH.ZetaTwoHilbertSpace
import RiemannResearch.RH.ZetaTwoProbability
import RiemannResearch.RH.ParetoMellinCenteredProduct
import RiemannResearch.Analysis.FiniteHilbertGramMatrix
import RiemannResearch.Analysis.FiniteHilbertConstraints
import RiemannResearch.Analysis.FiniteGramCapacity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Why an extremely small prediction error alone does not settle positivity

The real nodes are closely spaced. An exact reflection of a finite product
bounds the next observation of any vector annihilating the old head.
The price of a unit correction in the inverse Gram grows on the reciprocal
scale. Both bounds hold before choosing a cutoff schedule.
-/

noncomputable section
namespace RiemannResearch.RH.QRealMellinInterpolation
open ZetaTwoHilbert ZetaTwoProbability QCovarianceInverse QMellinTransfer
open QFullResidueProjection (conductor conductor_gt_one conductor_injective)
open RiemannResearch.Analysis.FiniteHilbertGram
open RiemannResearch.Analysis.FiniteHilbertConstraints

theorem node_ratio {i m : ℕ} (hi : i < m) :
    ‖((node m : ℂ) - node i) / (node m + (node i : ℂ) - 1)‖ =
      ((m : ℝ) - i) / (3 + 2 * i + 2 * m + (i : ℝ) * m) := by
  have h : (i : ℝ) < m := by exact_mod_cast hi
  have hs : node m < node i := by
    unfold node
    exact add_lt_add_right (one_div_lt_one_div_of_lt (by positivity) (by linarith)) _
  have hd : 0 < node m + node i - 1 := by linarith [one_lt_node m, one_lt_node i]
  rw [norm_div, ← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hs), abs_of_pos hd]
  apply (div_eq_div_iff hd.ne' (by positivity)).mpr
  unfold node
  field_simp
  ring

theorem node_ratio_le {i m : ℕ} (hi : i < m) :
    ‖((node m : ℂ) - node i) / (node m + (node i : ℂ) - 1)‖ ≤
      ((m : ℝ) - i) / ((m + 1 : ℝ) * (i + 2 : ℝ)) := by
  have h : (i : ℝ) < m := by exact_mod_cast hi
  rw [node_ratio hi]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr h.le) (by positivity)
    (by nlinarith [Nat.cast_nonneg (α := ℝ) i])

theorem reflected_numerators (m : ℕ) :
    (∏ i : Fin m, ((m : ℝ) - i.val)) = ∏ i : Fin m, ((i.val : ℝ) + 1) := by
  apply Fintype.prod_equiv Fin.revPerm
  intro i
  change (m : ℝ) - i.val = ((i.rev.val : ℝ) + 1)
  have he : i.rev.val + 1 + i.val = m := by rw [Fin.val_rev]; omega
  have he' : (i.rev.val : ℝ) + 1 + i.val = m := by exact_mod_cast he
  linarith

theorem shifted_denominators (m : ℕ) :
    (∏ i : Fin m, ((i.val : ℝ) + 2)) =
      (∏ i : Fin m, ((i.val : ℝ) + 1)) * (m + 1 : ℝ) := by
  let f := fun i : Fin (m + 1) => (i.val : ℝ) + 1
  have h := (Fin.prod_univ_succ f).symm.trans (Fin.prod_univ_castSucc f)
  simpa [f, add_assoc, one_add_one_eq_two] using h

def predictionScale (m : ℕ) : ℝ := ((m : ℝ) + 1) ^ (m + 1)

theorem predictionScale_pos (m : ℕ) : 0 < predictionScale m := by
  unfold predictionScale
  positivity

theorem next_product_le (m : ℕ) :
    headProduct m (node m) ≤ (1 / predictionScale m) ^ 2 := by
  unfold headProduct Pareto.mellinCenteredProduct
  simp only [headPoints, Complex.conj_ofReal]
  rw [Finset.prod_pow]
  apply pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  refine le_trans (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    (fun i _ => node_ratio_le i.isLt)) ?_
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, reflected_numerators, shifted_denominators]
  have hp : 0 < ∏ i : Fin m, ((i.val : ℝ) + 1) :=
    Finset.prod_pos fun _ _ => by positivity
  unfold predictionScale
  rw [pow_succ]
  apply le_of_eq
  field_simp

theorem next_sample_bound {m : ℕ} {g : QHilbert}
    (h : ∀ i : Fin m, sample i.val g = 0) :
    (predictionScale m * sample m g) ^ 2 ≤ zetaTwo * ‖g‖ ^ 2 := by
  have hf : Matches m (qOne - g) := by
    intro i
    rw [map_sub, h i, sub_zero, sample_qOne]
    rfl
  have hn : ∀ i, headPoints m i ≠ (node m : ℂ) := by
    intro i he
    have he' : node i.val = node m := Complex.ofReal_injective he
    have ha : abscissa i.val = abscissa m := by rw [abscissa, abscissa, he']
    exact i.isLt.ne (abscissa_strictMono.injective ha)
  have he := error_energy_lower hf (node_halfPlane m) hn
  rw [sub_sub_cancel, Complex.ofReal_re, Complex.sq_norm, Complex.normSq_apply,
    qMellin_ofReal_im, zero_mul, add_zero, ← sample_apply, ← pow_two] at he
  have hu := he.trans (mul_le_mul_of_nonneg_left (next_product_le m)
    (mul_nonneg zetaTwo_pos.le (sq_nonneg _)))
  have hl : 1 ≤ 2 * node m - 1 := by linarith [one_lt_node m]
  have hh := (le_mul_of_one_le_left (sq_nonneg _) hl).trans hu
  rw [div_pow, one_pow, ← div_eq_mul_one_div] at hh
  rw [mul_pow, mul_comm]
  exact (le_div_iff₀ (sq_pos_of_pos (predictionScale_pos m))).mp hh

theorem sampleMiss_scaled {m n : ℕ} (hn : 2 ^ m ≤ n + 1) :
    (predictionScale m * sampleMiss n m) ^ 2 ≤
      zetaTwo * (2 + 2 * matrixCost (conductor n) m) := by
  have h : HasDyadics (dictionary (conductor n)) m := stage_hasDyadics hn
  let v := optimum h
  have hv : ∀ i : Fin m, sample i.val (qOne - v) = 0 := by
    intro i
    rw [map_sub, sample_qOne, optimum_matches h i, target, sub_self]
  have he := next_sample_bound hv
  rw [map_sub, sample_qOne] at he
  rw [sampleMiss, minimizingCoeffs_synthesis _ (conductor_gt_one n)
    (conductor_injective n) h, matrixCost_eq _ (conductor_gt_one n) (conductor_injective n) h]
  refine he.trans (mul_le_mul_of_nonneg_left ?_ zetaTwo_pos.le)
  have ht := norm_sub_le qOne v
  rw [qOne_norm] at ht
  change ‖qOne - v‖ ^ 2 ≤ 2 + 2 * ‖v‖ ^ 2
  nlinarith [norm_nonneg (qOne - v), sq_nonneg (1 - ‖v‖)]

/-- A unit correction at the new node must pay at least the reciprocal
squared scale of the preceding estimate, up to the metric constant. -/
theorem inverse_diagonal_lower {m n : ℕ} (hn : 2 ^ (m + 1) ≤ n + 1) :
    predictionScale m ^ 2 ≤ zetaTwo *
      (schur (conductor n) (m + 1))⁻¹ (Fin.last m) (Fin.last m) := by
  let V := dictionary (conductor n)
  have h : HasDyadics V (m + 1) := stage_hasDyadics hn
  have hp := projectedRows_independent h
  let d : Fin (m + 1) → ℝ := fun i => if i = Fin.last m then 1 else 0
  let z := minimumVector hp d
  have hz : z ∈ V := by
    unfold z minimumVector
    rw [Fintype.linearCombination_apply]
    apply V.sum_mem
    exact fun i _ => V.smul_mem _ (V.starProjection_apply_mem _)
  have hz' (i : Fin (m + 1)) : sample i.val z = d i := by
    rw [← projectedRows_inner i hz]
    exact minimumVector_observation hp d i
  have he : ∀ i : Fin m, sample i.val z = 0 := by
    intro i
    simpa [d] using hz' i.castSucc
  have hm : sample m z = 1 := by simpa [d] using hz' (Fin.last m)
  have hnorm : ‖z‖ ^ 2 = dotProduct
      ((gramMatrix (projectedRows V (m + 1)))⁻¹.mulVec d) d := by
    rw [gramMatrix_inverseSource hp, dotProduct]
    exact minimumVector_norm_sq hp d
  have hu := next_sample_bound he
  rw [hm, mul_one, hnorm] at hu
  rw [schur_eq_gram _ (conductor_gt_one n) (conductor_injective n)]
  simpa [dotProduct, Matrix.mulVec, d] using hu

end RiemannResearch.RH.QRealMellinInterpolation
