import RiemannResearch.RH.CenteredMeanDigammaNegativeMass
import RiemannResearch.RH.CanonicalMobiusTriangular
import RiemannResearch.RH.ParetoPeriodicRegrouping
import RiemannResearch.RH.QFullTriangularHeadMatrix
import RiemannResearch.RH.ParetoResidueMean
import RiemannResearch.Analysis.FiniteGramScreenedCapacity
import RiemannResearch.Analysis.FiniteHilbertGramMatrix

/-!
# Physical cardinal coordinates of the complete Pareto mean section

Source: user-provided physical-head Schur question, 2026-11-28.
Coordinates are indexed by physical site minus one. The square solve with
`N` columns uses conductors 2 through `N+1`. All inner products are Pareto.
-/

noncomputable section
open scoped BigOperators Matrix

namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
namespace PhysicalCardinal

open CoefficientStabilization RamanujanCanonicalOptimizer PacketGramBoundary
open RiemannResearch.Analysis.FiniteHilbertGram

def evaluation (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i => siteVector N (i.val + 1)

def packetSum (N : ℕ) (a : Fin N → ℝ) : ThresholdHilbert :=
  Fintype.linearCombination ℝ (fun j : Fin N => ramanujanPacketHilbert (j.val + 2)) a

theorem packetSum_mem (N : ℕ) (a : Fin N → ℝ) : packetSum N a ∈ finiteSpace N := by
  rw [show finiteSpace N = _ from (finitePacket_span_eq N).symm]
  exact synthesis_mem _ _

theorem packetSum_head (N : ℕ) (a : Fin N → ℝ) (i : Fin N) :
    hilbertSequence (packetSum N a) (i.val + 1) = (evaluation N).mulVec a i := by
  rw [← anchoredEvaluationCLM_apply]
  simp only [packetSum, Fintype.linearCombination_apply, map_sum, map_smul,
    smul_eq_mul, anchoredEvaluationCLM_apply, hilbertSequence_ramanujanPacketHilbert]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-- The triangular Möbius uniqueness theorem applies in the common packet/residue span. -/
theorem evaluation_isUnit (N : ℕ) : IsUnit (evaluation N) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro a b hab
  have he : packetSum N a - packetSum N b = 0 := by
    apply finiteSpace_eq_zero_of_head_zero N _ ((finiteSpace N).sub_mem
      (packetSum_mem N a) (packetSum_mem N b))
    intro k hk hkN
    let i : Fin N := ⟨k - 1, by omega⟩
    have hi : i.val + 1 = k := by dsimp [i]; omega
    rw [← hi, ← anchoredEvaluationCLM_apply, map_sub, anchoredEvaluationCLM_apply,
      anchoredEvaluationCLM_apply, packetSum_head, packetSum_head, hab, sub_self]
  exact (finitePacket_independent N).fintypeLinearCombination_injective (sub_eq_zero.mp he)

def cardinal (N : ℕ) (i : Fin N) : ThresholdHilbert :=
  packetSum N (fun j => (evaluation N)⁻¹ j i)

theorem cardinal_head (N : ℕ) (i j : Fin N) :
    hilbertSequence (cardinal N i) (j.val + 1) = if j = i then 1 else 0 := by
  rw [cardinal, packetSum_head]
  change (evaluation N * (evaluation N)⁻¹) j i = _
  rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (evaluation_isUnit N)),
    Matrix.one_apply]

theorem cardinal_independent (N : ℕ) : LinearIndependent ℝ (cardinal N) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha j
  have h := congrArg (anchoredEvaluationCLM (j.val + 1)) ha
  simp only [map_sum, map_smul, smul_eq_mul, anchoredEvaluationCLM_apply,
    cardinal_head, map_zero] at h
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] using h

/-- All physical coordinates, including the infinite tail, are reconstructed. -/
theorem interpolate (N : ℕ) (x : ThresholdHilbert) (hx : x ∈ finiteSpace N) :
    (∑ i : Fin N, hilbertSequence x (i.val + 1) • cardinal N i) = x := by
  apply sub_eq_zero.mp
  apply finiteSpace_eq_zero_of_head_zero N _ ((finiteSpace N).sub_mem
    ((finiteSpace N).sum_mem (fun i _ => (finiteSpace N).smul_mem _ (packetSum_mem N _))) hx)
  intro k hk hkN
  let j : Fin N := ⟨k - 1, by omega⟩
  have hj : j.val + 1 = k := by dsimp [j]; omega
  rw [← hj, ← anchoredEvaluationCLM_apply, map_sub, map_sum]
  simp only [map_smul, smul_eq_mul, anchoredEvaluationCLM_apply]
  change (∑ i : Fin N, hilbertSequence x (i.val + 1) *
    hilbertSequence (cardinal N i) (j.val + 1)) - _ = 0
  simp only [cardinal_head, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, sub_self]

def gram (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := gramMatrix (cardinal N)

def source (N : ℕ) (i : Fin N) : ℝ := inner ℝ (cardinal N i) hilbertOne

theorem gram_det_pos (N : ℕ) : 0 < (gram N).det :=
  gramMatrix_det_pos (cardinal_independent N)

theorem gram_digamma (N : ℕ) (i j : Fin N) :
    gram N i j = ∑ p : Fin N, ∑ q : Fin N,
      (evaluation N)⁻¹ p i * (evaluation N)⁻¹ q j * jumpGram N p q := by
  change inner ℝ (packetSum N _) (packetSum N _) = _
  simp only [packetSum, Fintype.linearCombination_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  rw [jumpGram_eq]
  change _ = _ * inner ℝ _ _
  ring

theorem source_vonMangoldt (N : ℕ) (i : Fin N) :
    source N i = ∑ p : Fin N, (evaluation N)⁻¹ p i * meanVector N p := by
  simp only [source, cardinal, packetSum, Fintype.linearCombination_apply, sum_inner,
    real_inner_smul_left, packet_inner_one, meanVector]

private theorem mean_normal (N : ℕ) (i : Fin N) :
    inner ℝ (cardinal N i) (packetCandidate N) = source N i := by
  rw [source_vonMangoldt]
  simp only [cardinal, packetSum, Fintype.linearCombination_apply, sum_inner,
    real_inner_smul_left, packet_normal, meanVector]

theorem section_cardinal_expansion (n : ℕ) :
    (∑ i : Fin (n + 1), sectionCoordinate (n + 1) (i.val + 1) • cardinal (n + 1) i) =
      packetUnitMean n := by
  simp only [sectionCoordinate_eq]
  exact interpolate _ _ (packetUnitMean_legal n)

open RiemannResearch.RH.QFullTriangularMobiusRepair RiemannResearch.RH.ZetaTwoHilbert

/-- The normalized residue interpolation matrix from the triangular Möbius
repair synthesizes the very same physical vector in the Pareto space. -/
theorem residue_interpolant (N : ℕ) (i : Fin N) :
    (∑ d : Fin N, (physicalHeadMatrix N)⁻¹ d i • residueAtom d.val) = cardinal N i := by
  let x := ∑ d : Fin N, (physicalHeadMatrix N)⁻¹ d i • residueAtom d.val
  have hx : x ∈ finiteSpace N := (finiteSpace N).sum_mem (fun d _ =>
    (finiteSpace N).smul_mem _ (Submodule.subset_span ⟨d, rfl⟩))
  have hh (j : Fin N) : hilbertSequence x (j.val + 1) = if j = i then 1 else 0 := by
    rw [← anchoredEvaluationCLM_apply]
    simp only [x, map_sum, map_smul, smul_eq_mul, anchoredEvaluationCLM_apply,
      residueAtom, normalizedResidueHilbert_sequence]
    have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M j i)
      (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (physicalHeadMatrix_isUnit N)))
    simpa only [Matrix.mul_apply, physicalHeadMatrix, qSequence_qResidue, Matrix.one_apply,
      mul_comm] using h
  have he := interpolate N x hx
  change x = _
  rw [← he]
  simp only [hh, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Divisor summation of von Mangoldt gives the exact logarithmic residue source. -/
theorem source_log (N : ℕ) (i : Fin N) : source N i =
    ∑ d : Fin N, (physicalHeadMatrix N)⁻¹ d i * (Real.log (d.val + 2) / (d.val + 2)) := by
  have hm (d : Fin N) : inner ℝ (residueAtom d.val) hilbertOne =
      Real.log (d.val + 2) / (d.val + 2) := by
    have hh : inner ℝ (rawResidueAtom d.val) hilbertOne = Real.log (d.val + 2) := by
      rw [hilbert_inner_one, show hilbertSequence (rawResidueAtom d.val) = residue (d.val + 2)
        from funext (rawResidueAtom_sequence d.val), paretoMean_residue _ (by omega)]
      push_cast
      rfl
    rw [rawResidueAtom, real_inner_smul_left] at hh
    push_cast at hh
    exact (eq_div_iff (by positivity)).mpr (by simpa only [mul_comm] using hh)
  rw [source, ← residue_interpolant, sum_inner]
  simp only [real_inner_smul_left, hm]

abbrev Other {N : ℕ} (i : Fin N) := {j : Fin N // j ≠ i}

def other {N : ℕ} (i : Fin N) (j : Other i) := cardinal N j.val

theorem other_independent {N : ℕ} (i : Fin N) : LinearIndependent ℝ (other i) :=
  (cardinal_independent N).comp Subtype.val Subtype.val_injective

/-- Coefficients of the projection of column i onto the other columns. -/
def elimination {N : ℕ} (i : Fin N) : Other i → ℝ :=
  inverseCoeff (other_independent i) (cardinal N i)

theorem elimination_eq {N : ℕ} (i : Fin N) :
    elimination i = ((gram N).submatrix Subtype.val Subtype.val)⁻¹.mulVec
      (fun j : Other i => gram N j.val i) := by
  change inverseCoeff _ _ = (gramMatrix (other i))⁻¹.mulVec (cross (other i) (cardinal N i))
  rw [gramMatrix_inverseSource]
  rfl

def residual {N : ℕ} (i : Fin N) : ThresholdHilbert :=
  cardinal N i - Fintype.linearCombination ℝ (other i) (elimination i)

private theorem orthogonal_other {N : ℕ} (i : Fin N) (j : Other i) :
    inner ℝ (other i j) (residual i) = 0 := by
  rw [residual, inner_sub_right]
  exact sub_eq_zero.mpr (inverseCoeff_normal (other_independent i) (cardinal N i) j).symm

private theorem residual_head {N : ℕ} (i : Fin N) :
    hilbertSequence (residual i) (i.val + 1) = 1 := by
  rw [← anchoredEvaluationCLM_apply]
  simp only [residual, Fintype.linearCombination_apply, map_sub, map_sum, map_smul,
    smul_eq_mul, anchoredEvaluationCLM_apply, other, cardinal_head]
  simp [fun j : Other i => Ne.symm j.property]

theorem schur_pos {N : ℕ} (i : Fin N) : 0 < ‖residual i‖ ^ 2 := by
  apply sq_pos_of_pos (norm_pos_iff.mpr ?_)
  intro h
  have he := residual_head i
  rw [h, ← anchoredEvaluationCLM_apply, map_zero] at he
  norm_num at he

private theorem diagonal_pair {N : ℕ} (i : Fin N) :
    inner ℝ (cardinal N i) (residual i) = ‖residual i‖ ^ 2 := by
  conv_rhs => rw [← real_inner_self_eq_norm_sq (residual i)]
  nth_rw 2 [residual]
  simp only [inner_sub_left, Fintype.linearCombination_apply, sum_inner, real_inner_smul_left,
    orthogonal_other, mul_zero, Finset.sum_const_zero, sub_zero]

theorem schur_diagonal {N : ℕ} (i : Fin N) :
    ‖residual i‖ ^ 2 = gram N i i - ∑ j : Other i, elimination i j * gram N i j.val := by
  rw [← diagonal_pair, residual, inner_sub_right]
  simp only [Fintype.linearCombination_apply, inner_sum, real_inner_smul_right]
  rfl

/-- Regroup the actual signed source with the complete Pareto mass in every
residue class of any common period. -/
theorem source_crt (N L : ℕ) (hL : 0 < L)
    (hdiv : ∀ p : Fin N, p.val + 2 ∣ L) (i : Fin N) :
    source N i = ∑ p : Fin N, (evaluation N)⁻¹ p i *
      ∑ a : Fin L, progressionWeight L (a.val + 1) * siteVector N (a.val + 1) p := by
  rw [source_vonMangoldt]
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  change ArithmeticFunction.vonMangoldt (p.val + 2) = _
  rw [← packet_inner_one, hilbert_inner_one, hilbertSequence_ramanujanPacketHilbert]
  exact periodic_paretoMean L hL _ (ramanujanPacket_abs_le _)
    (ramanujanPacket_period_of_dvd _ L (hdiv p))

/-- Direct inverse-Gram solve for the physical section. -/
theorem section_inverseGram (n : ℕ) (i : Fin (n + 1)) :
    sectionCoordinate (n + 1) (i.val + 1) =
      (gram (n + 1))⁻¹.mulVec (source (n + 1)) i / packetMass (n + 1) := by
  let N := n + 1
  let c := fun j : Fin N => hilbertSequence (packetCandidate N) (j.val + 1)
  have he := interpolate N (packetCandidate N) (packetSum_mem N (packetCoefficients N))
  have hn : (gram N).mulVec c = source N := by
    funext j
    rw [← mean_normal]
    conv_rhs => rw [← he, inner_sum]
    simp only [real_inner_smul_right]
    change (∑ k : Fin N, gram N j k * c k) = ∑ k : Fin N, c k * gram N j k
    exact Finset.sum_congr rfl (fun k _ => mul_comm (gram N j k) (c k))
  have hsolve : (gram N)⁻¹.mulVec (source N) = c := by
    rw [← hn, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
      (gram_det_pos N).ne'), Matrix.one_mulVec]
  rw [sectionCoordinate_eq, packetUnitMean, ← anchoredEvaluationCLM_apply, map_smul]
  simp only [smul_eq_mul, anchoredEvaluationCLM_apply]
  change (packetMass N)⁻¹ * c i = (gram N)⁻¹.mulVec (source N) i / packetMass N
  rw [hsolve, div_eq_inv_mul]

/-- The signed mean of the residual gives the numerator of the scalar Schur solve. -/
theorem schur_identity (n : ℕ) (i : Fin (n + 1)) :
    (packetMass (n + 1) * ‖residual i‖ ^ 2) * sectionCoordinate (n + 1) (i.val + 1) =
      source (n + 1) i - ∑ j : Other i, elimination i j * source (n + 1) j.val := by
  let N := n + 1
  have hm : inner ℝ (residual i) (packetCandidate N) =
      source N i - ∑ j : Other i, elimination i j * source N j.val := by
    dsimp only [N]
    simp only [residual, inner_sub_left, Fintype.linearCombination_apply, sum_inner,
      real_inner_smul_left, other, mean_normal]
  have hu : inner ℝ (packetUnitMean n) (residual i) =
      sectionCoordinate N (i.val + 1) * ‖residual i‖ ^ 2 := by
    rw [← section_cardinal_expansion n, sum_inner]
    simp only [real_inner_smul_left]
    rw [Finset.sum_eq_single i, diagonal_pair]
    · intro j _ hji
      exact mul_eq_zero_of_right _ (orthogonal_other i ⟨j, hji⟩)
    · simp
  rw [packetUnitMean, real_inner_smul_left, real_inner_comm, hm] at hu
  have hp := (packetMass_pos N (Nat.succ_pos n)).ne'
  change (packetMass N)⁻¹ * _ = _ at hu
  field_simp [hp] at hu
  dsimp only [N] at *
  linear_combination -hu

theorem section_nonneg_iff (n : ℕ) (i : Fin (n + 1)) :
    0 ≤ sectionCoordinate (n + 1) (i.val + 1) ↔
      0 ≤ source (n + 1) i - ∑ j : Other i, elimination i j * source (n + 1) j.val := by
  rw [← schur_identity]
  exact (mul_nonneg_iff_of_pos_left
    (mul_pos (packetMass_pos _ (Nat.succ_pos n)) (schur_pos i))).symm

/-- The repository's RH premise tests all but the final interpolating site.
The deleted block for each tested site still uses every other column. -/
theorem diagonalHeadNonnegative_iff_schur (n : ℕ) : diagonalHeadNonnegative n ↔
    ∀ i : Fin (n + 1), i.val < n →
      0 ≤ source (n + 1) i - ∑ j : Other i, elimination i j * source (n + 1) j.val := by
  constructor
  · intro h i hi
    exact (section_nonneg_iff n i).mp (h (i.val + 1) (Nat.succ_pos _) (by omega))
  · intro h k hk hkn
    let i : Fin (n + 1) := ⟨k - 1, by omega⟩
    have he : i.val + 1 = k := by dsimp [i]; omega
    rw [← he]
    exact (section_nonneg_iff n i).mpr (h i (by dsimp [i]; omega))

end PhysicalCardinal
end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
