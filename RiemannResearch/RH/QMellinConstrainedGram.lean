import RiemannResearch.RH.QMellinOptimalCost
import RiemannResearch.RH.QDyadicMellinInterpolation
import RiemannResearch.RH.QRealMellinInterpolation
import RiemannResearch.RH.QFullResidueProjection
import RiemannResearch.RH.QCovarianceInvertibility
import RiemannResearch.RH.QCovarianceInverse
import RiemannResearch.RH.ZetaTwoHilbertSpace
import RiemannResearch.Analysis.FiniteHilbertGramMatrix
import RiemannResearch.Analysis.FiniteHilbertGramProjection
import RiemannResearch.Analysis.FiniteHilbertConstraints
import RiemannResearch.Analysis.FiniteGramCapacity
import RiemannResearch.Analysis.ExhaustiveProjectionWalk
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# The finite conductor formula for real Mellin interpolation

Source: user-directed constrained inverse-Gram problem. The matrix of the
residues is the complete Q Gram. Constraints are exact real samples. All
inverse identities below use proven independence or positive definiteness.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.RH.QRealMellinInterpolation
open ZetaTwoHilbert QCovarianceInverse QCovarianceInvertibility
open RiemannResearch.Analysis.FiniteHilbertGram
open RiemannResearch.Analysis.FiniteHilbertConstraints

section Dictionary
variable {ι : Type*}

abbrev dictionary (d : ι → ℕ) : Submodule ℝ QHilbert :=
  synthesisSpan (fun i => qResidue (d i))

theorem dictionary_hasDyadics (d : ι → ℕ) {m : ℕ}
    (h : ∀ i : Fin m, dyadic m i ∈ Set.range d) : HasDyadics (dictionary d) m := by
  intro i
  obtain ⟨j,hj⟩ := h i
  exact Submodule.subset_span ⟨j, congrArg qResidue hj⟩

theorem sampleMatrix_observation (d : ι → ℕ) (m : ℕ) :
    observationMatrix (fun j => qResidue (d j)) (fun i : Fin m => sampleVector i.val) =
      sampleMatrix d m := by
  ext i j
  exact (real_inner_comm _ _).trans (sampleVector_inner i.val (qResidue (d j)))

variable [Fintype ι] [DecidableEq ι]

def schur (d : ι → ℕ) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  sampleMatrix d m * (residueGramMatrix d)⁻¹ * (sampleMatrix d m).transpose

theorem schur_eq_gram (d : ι → ℕ) (hd : ∀ i, 1 < d i)
    (hi : Function.Injective d) (m : ℕ) :
    schur d m = gramMatrix (projectedRows (dictionary d) m) := by
  have he := projection_kernel_matrix (qResidue_linearIndependent d hd hi)
    (fun i : Fin m => sampleVector i.val)
  rw [sampleMatrix_observation] at he
  exact he.symm

theorem schur_posDef (d : ι → ℕ) (hd : ∀ i, 1 < d i)
    (hi : Function.Injective d) {m : ℕ} (h : HasDyadics (dictionary d) m) :
    (schur d m).PosDef := by
  rw [schur_eq_gram d hd hi]
  exact gramMatrix_posDef (projectedRows_independent h)

/-- The literal coefficient solution G⁻¹ Aᵀ (A G⁻¹ Aᵀ)⁻¹ b. -/
def minimizingCoeffs (d : ι → ℕ) (m : ℕ) : ι → ℝ :=
  (residueGramMatrix d)⁻¹.mulVec ((sampleMatrix d m).transpose.mulVec
    ((schur d m)⁻¹.mulVec (target m)))

def matrixCost (d : ι → ℕ) (m : ℕ) : ℝ :=
  dotProduct (target m) ((schur d m)⁻¹.mulVec (target m))

theorem lift_projectedRows (d : ι → ℕ) (hd : ∀ i, 1 < d i)
    (hi : Function.Injective d) {m : ℕ} (u : Fin m → ℝ) :
    qSynthesis d ((residueGramMatrix d)⁻¹.mulVec ((sampleMatrix d m).transpose.mulVec u)) =
      Fintype.linearCombination ℝ (projectedRows (dictionary d) m) u := by
  let v := fun i => qResidue (d i)
  let w := fun i : Fin m => sampleVector i.val
  let x := Fintype.linearCombination ℝ w u
  have he : (sampleMatrix d m).transpose.mulVec u = cross v x := by
    funext j
    change _ = inner ℝ (qResidue (d j)) (Fintype.linearCombination ℝ w u)
    rw [real_inner_comm, inner_synthesis_left]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sampleMatrix, w,
      sampleVector_inner, mul_comm]
  rw [he]
  change Fintype.linearCombination ℝ v ((gramMatrix v)⁻¹.mulVec (cross v x)) = _
  have hv : LinearIndependent ℝ v := qResidue_linearIndependent d hd hi
  rw [← inverseCoeff_eq_inv_mulVec hv, synthesis_inverseCoeff_eq_projection hv]
  simp only [x, Fintype.linearCombination_apply, map_sum, map_smul, projectedRows,
    dictionary, w, v]

theorem minimizingCoeffs_synthesis (d : ι → ℕ) (hd : ∀ i, 1 < d i)
    (hi : Function.Injective d) {m : ℕ} (h : HasDyadics (dictionary d) m) :
    qSynthesis d (minimizingCoeffs d m) = optimum h := by
  rw [minimizingCoeffs, lift_projectedRows d hd hi, schur_eq_gram d hd hi,
    gramMatrix_inverseSource (projectedRows_independent h)]
  rfl

theorem minimizingCoeffs_exact (d : ι → ℕ) (hd : ∀ i, 1 < d i)
    (hi : Function.Injective d) {m : ℕ} (h : HasDyadics (dictionary d) m) :
    (sampleMatrix d m).mulVec (minimizingCoeffs d m) = target m := by
  funext i
  rw [sampleMatrix_mulVec, minimizingCoeffs_synthesis d hd hi h]
  exact optimum_matches h i

theorem matrixCost_eq (d : ι → ℕ) (hd : ∀ i, 1 < d i)
    (hi : Function.Injective d) {m : ℕ} (h : HasDyadics (dictionary d) m) :
    matrixCost d m = ‖optimum h‖ ^ 2 := by
  rw [matrixCost, schur_eq_gram d hd hi, optimum_value h]

theorem matrixCost_eq_cost (d : ι → ℕ) (hd : ∀ i, 1 < d i)
    (hi : Function.Injective d) {m : ℕ} (h : HasDyadics (dictionary d) m) :
    matrixCost d m = cost (dictionary d) m := by
  rw [matrixCost_eq d hd hi h]
  refine le_antisymm (le_csInf (energies_nonempty h) ?_)
    (cost_le (optimum_mem h) (optimum_matches h))
  rintro _ ⟨f,hf,hm,rfl⟩
  rw [optimum_completion h hf hm]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Exact squared-error remainder for every feasible coefficient vector. -/
theorem constrained_completion (d : ι → ℕ) (hd : ∀ i, 1 < d i)
    (hi : Function.Injective d) {m : ℕ} (h : HasDyadics (dictionary d) m)
    (c : ι → ℝ) (hc : (sampleMatrix d m).mulVec c = target m) :
    dotProduct c ((residueGramMatrix d).mulVec c) =
      matrixCost d m + ‖qSynthesis d c - qSynthesis d (minimizingCoeffs d m)‖ ^ 2 := by
  have hm : Matches m (qSynthesis d c) := fun i =>
    (sampleMatrix_mulVec d m c i).symm.trans (congrFun hc i)
  have hmem : qSynthesis d c ∈ dictionary d := synthesis_mem (fun i => qResidue (d i)) c
  have he : dotProduct c ((residueGramMatrix d).mulVec c) = ‖qSynthesis d c‖ ^ 2 :=
    (gramMatrix_quadratic (fun i => qResidue (d i)) c).symm
  rw [he, minimizingCoeffs_synthesis d hd hi h, matrixCost_eq d hd hi h]
  exact optimum_completion h hmem hm

theorem constrained_unique (d : ι → ℕ) (hd : ∀ i, 1 < d i)
    (hi : Function.Injective d) {m : ℕ} (h : HasDyadics (dictionary d) m)
    (c : ι → ℝ) (hc : (sampleMatrix d m).mulVec c = target m) :
    dotProduct c ((residueGramMatrix d).mulVec c) = matrixCost d m ↔
      c = minimizingCoeffs d m := by
  rw [constrained_completion d hd hi h c hc]
  constructor
  · intro he
    have hz : ‖qSynthesis d c - qSynthesis d (minimizingCoeffs d m)‖ ^ 2 = 0 := by
      linarith
    apply (qResidue_linearIndependent d hd hi).fintypeLinearCombination_injective
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
  · rintro rfl
    simp

theorem matrixCost_mono (d : ι → ℕ) (hd : ∀ i, 1 < d i)
    (hi : Function.Injective d) {m n : ℕ} (h : HasDyadics (dictionary d) n) (hmn : m ≤ n) :
    matrixCost d m ≤ matrixCost d n := by
  have hm : HasDyadics (dictionary d) m := fun i => h ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
  rw [matrixCost_eq_cost d hd hi hm, matrixCost_eq_cost d hd hi h]
  exact cost_mono_head h hmn

end Dictionary

theorem dyadic_matrixCost (m : ℕ) :
    matrixCost (dyadic m) m = ‖dyadicTrial m‖ ^ 2 := by
  have h := dictionary_hasDyadics (dyadic m) (m := m) fun i => ⟨i,rfl⟩
  have he := minimizingCoeffs_exact _ (dyadic_gt_one m) (dyadic_injective m) h
  have hu := dyadicCoeffs_unique (target m) (minimizingCoeffs (dyadic m) m)
    fun i => (sampleMatrix_mulVec _ _ _ i).symm.trans (congrFun he i)
  rw [matrixCost_eq _ (dyadic_gt_one m) (dyadic_injective m) h,
    ← minimizingCoeffs_synthesis _ (dyadic_gt_one m) (dyadic_injective m) h, hu]
  rfl

open RiemannResearch.Analysis.ExhaustiveWalk
open QFullResidueProjection (stage conductor conductor_gt_one conductor_injective legalSpan)

theorem stage_hasDyadics {n m : ℕ} (hn : 2 ^ m ≤ n + 1) : HasDyadics (stage n) m := by
  apply dictionary_hasDyadics (conductor n)
  intro i
  have hi : dyadic m i ≤ n + 1 :=
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) i.isLt).trans hn
  have hlo := dyadic_gt_one m i
  refine ⟨⟨dyadic m i - 2, by omega⟩, ?_⟩
  change dyadic m i - 2 + 2 = dyadic m i
  omega

theorem stage_matrixCost {n m : ℕ} (hn : 2 ^ m ≤ n + 1) :
    matrixCost (conductor n) m = cost (stage n) m :=
  matrixCost_eq_cost (conductor n) (conductor_gt_one n) (conductor_injective n)
    (stage_hasDyadics hn)

theorem legalCost_le_stage {n m : ℕ} (hn : 2 ^ m ≤ n + 1) :
    legalCost m ≤ matrixCost (conductor n) m := by
  rw [stage_matrixCost hn]
  exact cost_anti_space (stage_hasDyadics hn)
    (walkSpan_le (fun i => qResidue (i + 2)) id n)

theorem stage_matrixCost_anti {m n r : ℕ} (hn : 2 ^ m ≤ n + 1) (hnr : n ≤ r) :
    matrixCost (conductor r) m ≤ matrixCost (conductor n) m := by
  rw [stage_matrixCost hn, stage_matrixCost (show 2 ^ m ≤ r + 1 by omega)]
  exact cost_anti_space (stage_hasDyadics hn)
    (walkSpan_mono (fun i => qResidue (i + 2)) id hnr)

/-- First fix the number of observations, then exhaust the conductors.
No rate of exhaustion uniform in the number of observations is used. -/
theorem stage_matrixCost_tendsto (m : ℕ) :
    Tendsto (fun n => matrixCost (conductor n) m) atTop (𝓝 (legalCost m)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact eventually_atTop.2 ⟨2 ^ m, fun n hn =>
      hb.trans_le (legalCost_le_stage (by omega))⟩
  · intro b hb
    obtain ⟨_,⟨f,hf,hm,rfl⟩,hlt⟩ :=
      exists_lt_of_csInf_lt (energies_nonempty (legal_hasDyadics m)) hb
    have he : (⨆ n, stage n) = legalSpan :=
      iSup_walkSpan (fun i => qResidue (i + 2)) id Function.surjective_id
    have hmono : Monotone stage := walkSpan_mono (fun i => qResidue (i + 2)) id
    rw [← he] at hf
    obtain ⟨r,hr⟩ := (Submodule.mem_iSup_of_directed stage hmono.directed_le).mp hf
    refine eventually_atTop.2 ⟨max (2 ^ m) r, fun n hn => ?_⟩
    have hn' : 2 ^ m ≤ n + 1 := by omega
    rw [stage_matrixCost hn']
    exact (cost_le (hmono (show r ≤ n by omega) hr) hm).trans_lt hlt

theorem uniformExactBound_iff_matrixBudget :
    UniformExactBound ↔ ∃ C : ℝ, ∀ m : ℕ, ∃ n : ℕ, 2 ^ m ≤ n + 1 ∧
      matrixCost (conductor n) m ≤ C := by
  constructor
  · intro h
    refine ⟨2, fun m => ?_⟩
    have hb : legalCost m < 2 :=
      lt_of_le_of_lt (cost_le_one (uniformExactBound_iff_mem_closure.mp h) m)
        (by norm_num)
    obtain ⟨n,hn,ht⟩ :=
      ((eventually_ge_atTop (2 ^ m)).and ((stage_matrixCost_tendsto m).eventually
        (gt_mem_nhds hb))).exists
    exact ⟨n, by omega, le_of_lt ht⟩
  · rintro ⟨C,hC⟩
    apply legalCost_bdd_iff.mp
    refine ⟨C, ?_⟩
    rintro _ ⟨m,rfl⟩
    obtain ⟨n,hn,hb⟩ := hC m
    exact (legalCost_le_stage hn).trans hb

end RiemannResearch.RH.QRealMellinInterpolation
