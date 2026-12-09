import RiemannResearch.Analysis.PrimeGramHilbert
import RiemannResearch.Analysis.PrimeGramMoments
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix

/-!
# Newton interpolation for actual prime columns

The finite frequency rows are evaluated in the Newton basis at the actual nodes.
Solving this triangular system gives the prefix divided-difference columns. The
frequency moment determinants at complete coalescence converge at every fixed rank.
-/
noncomputable section
open Filter Matrix Finset
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimeGramCurvature
open MontgomeryPrimeTrace

def newtonEval {k : ℕ} (u : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j ↦ ∏ l ∈ Iio i, ((u j - u l : ℝ) : ℂ)

theorem newtonEval_det {k : ℕ} (u : Fin k → ℝ) :
    (newtonEval u).det = (vandermondeFactor u : ℂ) := by
  classical
  have h : (newtonEval u).IsUpperTriangular := by
    intro i j hij
    apply Finset.prod_eq_zero (Finset.mem_Iio.mpr hij)
    simp
  rw [Matrix.det_of_isUpperTriangular h]
  have ht (i : Fin k) : newtonEval u i i =
      ∏ l : Fin k, if l < i then ((u i - u l : ℝ) : ℂ) else 1 := by
    rw [← Finset.prod_filter]
    change (∏ l ∈ Finset.Iio i, ((u i-u l:ℝ):ℂ)) = _
    apply Finset.prod_congr _ (fun _ _ ↦ rfl)
    ext; simp
  simp_rw [ht]
  rw [Finset.prod_comm]
  unfold vandermondeFactor
  push_cast
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_filter]
  apply Finset.prod_congr _ (fun _ _ ↦ by push_cast <;> rfl)
  ext; simp

def phaseRows {k : ℕ} (T : ℝ) (u : Fin k → ℝ) :
    Matrix (Fin (⌊T⌋₊+1)) (Fin k) ℂ := Matrix.of fun n j ↦ centeredLogPhase T (u j) n

def rowWeights (T : ℝ) : Matrix (Fin (⌊T⌋₊+1)) (Fin (⌊T⌋₊+1)) ℂ :=
  Matrix.diagonal fun n ↦ (weight T n : ℂ)

theorem primeGram_matrix {k : ℕ} (T : ℝ) (u : Fin k → ℝ) :
    primeGram T u = (phaseRows T u).conjTranspose * rowWeights T * phaseRows T u := by
  classical
  ext i j
  change (∑ n ∈ rows T, (weight T n : ℂ) * centeredLogPhase T (u j-u i) n) =
    ∑ n : Fin (⌊T⌋₊+1), ((phaseRows T u).conjTranspose * rowWeights T) i n * phaseRows T u n j
  simp only [rowWeights, Matrix.mul_diagonal, Matrix.conjTranspose_apply, phaseRows, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ star (centeredLogPhase T (u i) n) * (weight T n : ℂ) * centeredLogPhase T (u j) n) (⌊T⌋₊+1)]
  apply Finset.sum_congr rfl
  intro n hn
  rw [show star (centeredLogPhase T (u i) n) * (weight T n : ℂ) * centeredLogPhase T (u j) n =
    (weight T n : ℂ) * (star (centeredLogPhase T (u i) n) * centeredLogPhase T (u j) n) by ring]
  congr 1
  simp only [centeredLogPhase, Complex.star_def, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  congr 1
  push_cast
  ring

def dividedPhaseRows {k : ℕ} (T : ℝ) (u : Fin k → ℝ) :=
  phaseRows T u * (newtonEval u)⁻¹

theorem primeGram_newton_det {k : ℕ} (T : ℝ) (u : Fin k → ℝ)
    (hu : Function.Injective u) :
    (primeGram T u).det = (vandermondeFactor u : ℂ)^2 *
      ((dividedPhaseRows T u).conjTranspose * rowWeights T * dividedPhaseRows T u).det := by
  classical
  have hn : vandermondeFactor u ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (hu.ne (Finset.mem_Ioi.mp hj).ne')
  have hdet : IsUnit (newtonEval u).det := by
    rw [newtonEval_det, isUnit_iff_ne_zero]
    exact_mod_cast hn
  have he : dividedPhaseRows T u * newtonEval u = phaseRows T u :=
    Matrix.nonsing_inv_mul_cancel_right _ _ hdet
  rw [primeGram_matrix, ← he, Matrix.conjTranspose_mul]
  have hgroup : ((newtonEval u).conjTranspose * (dividedPhaseRows T u).conjTranspose *
      rowWeights T * (dividedPhaseRows T u * newtonEval u)) =
      (newtonEval u).conjTranspose *
      ((dividedPhaseRows T u).conjTranspose * rowWeights T * dividedPhaseRows T u) *
      newtonEval u := by simp only [Matrix.mul_assoc]
  rw [hgroup, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, newtonEval_det]
  simp only [Complex.star_def, Complex.conj_ofReal]
  ring

theorem primeGram_tied {k : ℕ} (T : ℝ) (u : Fin k → ℝ) {i j : Fin k}
    (hij : i ≠ j) (hu : u i = u j) : (primeGram T u).det = 0 := by
  apply Matrix.det_zero_of_column_eq hij
  intro l
  simp [primeGram,hu]

theorem moment_tendsto (j : ℕ) :
    Tendsto (fun T : ℝ ↦ moment T j) atTop (𝓝 (1/((j:ℝ)+1))) := by
  obtain ⟨B,_,hb⟩ := all_moment_rates
  apply tendsto_sub_nhds_zero_iff.mp
  apply squeeze_zero_norm' _ (Real.tendsto_log_atTop.const_div_atTop (2*B))
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
  exact hb ht j

def confluentMoments (T : ℝ) (m k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ moment T (m+i.val+j.val)

theorem confluent_moments_tendsto (m k : ℕ) :
    Tendsto (fun T : ℝ ↦ (confluentMoments T m k).det) atTop
      (𝓝 (hilbertMoment ((m:ℝ)+1) k).det) := by
  have hh : Tendsto (fun T ↦ confluentMoments T m k) atTop (𝓝 (hilbertMoment ((m:ℝ)+1) k)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    convert moment_tendsto (m+i.val+j.val) using 1 <;>
      simp [confluentMoments,hilbertMoment] <;> ring
  exact (continuous_id.matrix_det.continuousAt).tendsto.comp hh

theorem eventually_confluent_det_pos (m k : ℕ) :
    ∀ᶠ T : ℝ in atTop, 0 < (confluentMoments T m k).det :=
  (confluent_moments_tendsto m k).eventually_const_lt (hilbert_det_pos k (by positivity))

end RiemannResearch.Analysis.PrimeGramCurvature
