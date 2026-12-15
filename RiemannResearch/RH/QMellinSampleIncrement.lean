import RiemannResearch.RH.QMellinConstrainedGram
import RiemannResearch.RH.QMellinOptimalCost
import RiemannResearch.RH.QDyadicMellinInterpolation
import RiemannResearch.RH.QRealMellinInterpolation
import RiemannResearch.RH.QFullResidueProjection
import RiemannResearch.RH.QCovarianceInverse
import RiemannResearch.RH.ZetaTwoHilbertSpace
import RiemannResearch.Analysis.FiniteHilbertGramMatrix
import RiemannResearch.Analysis.FiniteHilbertConstraints
import RiemannResearch.Analysis.FiniteGramCapacity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cost of a single new Mellin sample in a finite conductor dictionary

Source: user's determinant sign problem. A symbolic Schur complement
calculation suggests the last inverse diagonal. The proof in Q uses two
minimum-norm comparisons with the entire residual vector before eliminating
the already matched entries.
-/

noncomputable section
namespace RiemannResearch.RH.QRealMellinInterpolation
open ZetaTwoHilbert QCovarianceInverse
open QFullResidueProjection (stage conductor conductor_gt_one conductor_injective)
open RiemannResearch.Analysis.FiniteHilbertGram
open RiemannResearch.Analysis.FiniteHilbertConstraints

def sampleMiss (n m : ℕ) : ℝ :=
  1 / node m - sample m (qSynthesis (conductor n) (minimizingCoeffs (conductor n) m))

def sampleCharge (n m : ℕ) : ℝ :=
  (sampleMiss n m) ^ 2 *
    (schur (conductor n) (m + 1))⁻¹ (Fin.last m) (Fin.last m)

theorem optimum_update {V : Submodule ℝ QHilbert} [V.HasOrthogonalProjection]
    {m : ℕ} (h : HasDyadics V m) (h' : HasDyadics V (m + 1)) :
    ‖optimum h'‖ ^ 2 = ‖optimum h‖ ^ 2 +
      (1 / node m - sample m (optimum h)) ^ 2 *
        (gramMatrix (projectedRows V (m + 1)))⁻¹ (Fin.last m) (Fin.last m) := by
  let d : Fin (m + 1) → ℝ := fun i => target (m + 1) i - sample i.val (optimum h)
  have hd (i : Fin m) : d i.castSucc = 0 := by
    change target m i - sample i.val (optimum h) = 0
    rw [optimum_matches h i, sub_self]
  have hp := projectedRows_independent h'
  let z := minimumVector hp d
  have hz : z ∈ V := by
    unfold z minimumVector
    rw [Fintype.linearCombination_apply]
    apply V.sum_mem
    exact fun i _ => V.smul_mem _ (V.starProjection_apply_mem _)
  have hz' (i : Fin (m + 1)) : sample i.val z = d i := by
    rw [← projectedRows_inner i hz]
    exact minimumVector_observation hp d i
  have ha : Matches (m + 1) (optimum h + z) := by
    intro i
    rw [map_add, hz' i]
    unfold d
    ring
  have hrestrict {f : QHilbert} (hf : Matches (m + 1) f) : Matches m f :=
    fun i => hf i.castSucc
  have e₁ := optimum_completion h (optimum_mem h') (hrestrict (optimum_matches h'))
  have e₂ := optimum_completion h' (V.add_mem (optimum_mem h) hz) ha
  have e₃ := optimum_completion h (V.add_mem (optimum_mem h) hz) (hrestrict ha)
  rw [add_sub_cancel_left] at e₃
  have hmin : ‖z‖ ^ 2 ≤ ‖optimum h' - optimum h‖ ^ 2 := by
    apply minimumVector_minimizes hp d
    intro i
    rw [projectedRows_inner i (V.sub_mem (optimum_mem h') (optimum_mem h)),
      map_sub, optimum_matches h' i]
  have he : ‖optimum h'‖ ^ 2 = ‖optimum h‖ ^ 2 + ‖z‖ ^ 2 := by
    linarith only [e₁,e₂,e₃,hmin,sq_nonneg (‖optimum h + z - optimum h'‖)]
  rw [he]
  congr 1
  have hnorm : ‖z‖ ^ 2 = dotProduct
      ((gramMatrix (projectedRows V (m + 1)))⁻¹.mulVec d) d := by
    rw [gramMatrix_inverseSource hp, dotProduct]
    exact minimumVector_norm_sq hp d
  rw [hnorm]
  unfold Matrix.mulVec dotProduct
  simp only [Fin.sum_univ_castSucc, hd, mul_zero, Finset.sum_const_zero, zero_add]
  unfold d target
  simp only [Fin.val_last]
  ring

theorem matrixCost_update {m n : ℕ} (hn : 2 ^ (m + 1) ≤ n + 1) :
    matrixCost (conductor n) (m + 1) = matrixCost (conductor n) m + sampleCharge n m := by
  have hn' : 2 ^ m ≤ n + 1 :=
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_succ m)).trans hn
  have h : HasDyadics (dictionary (conductor n)) m := stage_hasDyadics hn'
  have h' : HasDyadics (dictionary (conductor n)) (m + 1) := stage_hasDyadics hn
  have hd := conductor_gt_one n
  have hi := conductor_injective n
  rw [matrixCost_eq _ hd hi h', matrixCost_eq _ hd hi h, sampleCharge, sampleMiss,
    minimizingCoeffs_synthesis _ hd hi h, schur_eq_gram _ hd hi]
  exact optimum_update h h'

theorem sampleCharge_nonneg {m n : ℕ} (hn : 2 ^ (m + 1) ≤ n + 1) :
    0 ≤ sampleCharge n m := by
  have h := matrixCost_mono _ (conductor_gt_one n) (conductor_injective n)
    (stage_hasDyadics hn) (Nat.le_succ m)
  rw [matrixCost_update hn] at h
  linarith only [h]

def dyadicUnitData (m : ℕ) : Fin (m + 1) → ℝ :=
  fun i => if i = Fin.last m then 1 else 0

def dyadicUnitCorrection (m : ℕ) : QHilbert :=
  qSynthesis (dyadic (m + 1)) (dyadicCoeffs (dyadicUnitData m))

theorem dyadicUnitCorrection_samples (m : ℕ) (i : Fin (m + 1)) :
    sample i.val (dyadicUnitCorrection m) = dyadicUnitData m i :=
  sample_dyadicCoeffs _ i

theorem dyadicUnitCorrection_mem {n m : ℕ} (hn : 2 ^ (m + 1) ≤ n + 1) :
    dyadicUnitCorrection m ∈ dictionary (conductor n) := by
  unfold dyadicUnitCorrection qSynthesis
  apply Submodule.sum_mem
  intro i _
  exact (dictionary (conductor n)).smul_mem _ (stage_hasDyadics hn i)

theorem dyadicUnitCorrection_completion {n m : ℕ} (hn : 2 ^ (m + 1) ≤ n + 1) :
    ‖dyadicUnitCorrection m‖ ^ 2 =
      (schur (conductor n) (m + 1))⁻¹ (Fin.last m) (Fin.last m) +
      ‖dyadicUnitCorrection m -
        minimumVector (projectedRows_independent (stage_hasDyadics hn)) (dyadicUnitData m)‖ ^ 2 := by
  let h : HasDyadics (dictionary (conductor n)) (m + 1) := stage_hasDyadics hn
  have hp := projectedRows_independent h
  have hx (i : Fin (m + 1)) :
      inner ℝ (projectedRows (dictionary (conductor n)) (m+1) i)
        (dyadicUnitCorrection m) = dyadicUnitData m i := by
    rw [projectedRows_inner i (dyadicUnitCorrection_mem hn)]
    exact dyadicUnitCorrection_samples m i
  have hc := feasible_norm_sq_completion hp (dyadicUnitData m) (dyadicUnitCorrection m) hx
  have he : ‖minimumVector hp (dyadicUnitData m)‖ ^ 2 =
      (schur (conductor n) (m + 1))⁻¹ (Fin.last m) (Fin.last m) := by
    have hv : ‖minimumVector hp (dyadicUnitData m)‖ ^ 2 =
        dotProduct ((gramMatrix (projectedRows (dictionary (conductor n)) (m+1)))⁻¹.mulVec
          (dyadicUnitData m)) (dyadicUnitData m) := by
      rw [gramMatrix_inverseSource hp, dotProduct]
      exact minimumVector_norm_sq hp (dyadicUnitData m)
    rw [hv, ← schur_eq_gram _ (conductor_gt_one n) (conductor_injective n)]
    simp [Matrix.mulVec, dotProduct, dyadicUnitData]
  rw [he] at hc
  exact hc

theorem inverse_diagonal_le_dyadic {n m : ℕ} (hn : 2 ^ (m + 1) ≤ n + 1) :
    (schur (conductor n) (m + 1))⁻¹ (Fin.last m) (Fin.last m) ≤
      ‖dyadicUnitCorrection m‖ ^ 2 := by
  rw [dyadicUnitCorrection_completion hn]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem sampleCharge_le_dyadic {n m : ℕ} (hn : 2 ^ (m + 1) ≤ n + 1) :
    sampleCharge n m ≤ (sampleMiss n m)^2 * ‖dyadicUnitCorrection m‖^2 :=
  mul_le_mul_of_nonneg_left (inverse_diagonal_le_dyadic hn) (sq_nonneg _)

end RiemannResearch.RH.QRealMellinInterpolation
