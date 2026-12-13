import RiemannResearch.RH.QMellinConstrainedGram
import RiemannResearch.RH.QMellinOptimalCost
import RiemannResearch.RH.QDyadicMellinInterpolation
import RiemannResearch.RH.QRealMellinInterpolation
import RiemannResearch.RH.QFullResidueProjection
import RiemannResearch.RH.QHilbertConvergence
import RiemannResearch.RH.ZetaTwoHilbertSpace
import RiemannResearch.RH.ZetaTwoProbability
import RiemannResearch.RH.ArithmeticCumulativeBasic
import RiemannResearch.Analysis.FiniteHilbertGram
import RiemannResearch.Analysis.FiniteHilbertConstraints
import RiemannResearch.RH.QCovarianceInvertibility
import RiemannResearch.Analysis.FiniteHilbertGramMatrix
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Strict unit budget for the Mellin criterion

On powers of two, multiplying by the conductor makes each fixed sample
bounded but makes the Q pairing with the constant unbounded. Thus the
constant cannot itself be a finite projected-row minimizer. In the bounded
branch this makes the unit budget strict at every finite head.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.RH.QRealMellinInterpolation
open ZetaTwoHilbert ZetaTwoProbability ArithmeticCumulative
open RiemannResearch.Analysis.FiniteHilbertGram
open RiemannResearch.Analysis.FiniteHilbertConstraints
open QFullResidueProjection (conductor legalSpan)

/-- The initial physical sites alone give a divergent lower bound. -/
theorem qMean_harmonic_lower (n d : ℕ) (hd : n < d) :
    (∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1)) ≤
      zetaTwo * ((d : ℝ) * inner ℝ qOne (qResidue d)) := by
  have hz := zetaTwo_pos
  have hp : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  let g := fun k => positiveQWeight k * qSequence (qResidue d) k
  have hg : ∀ k, 0 ≤ g k := by
    intro k
    unfold g
    rw [qSequence_qResidue]
    exact mul_nonneg (positiveQWeight_nonneg k) (by unfold residueFraction; positivity)
  have he : (∑ i ∈ Finset.range n, g (i + 1)) ≤ inner ℝ qOne (qResidue d) := by
    rw [qOne_inner_weighted, (qFirstMoment_summable _).tsum_eq_zero_add]
    rw [qSequence_zero, mul_zero, zero_add]
    exact ((summable_nat_add_iff 1).mpr (qFirstMoment_summable (qResidue d))).sum_le_tsum
      _ (fun i _ => hg (i + 1))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hp.le) hz.le)
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  unfold g positiveQWeight
  rw [qSequence_qResidue, residueFraction, Nat.mod_eq_of_lt (show i + 1 < d by omega)]
  push_cast
  field_simp
  exact le_rfl

theorem scaled_dyadic_mean_unbounded (C : ℝ) :
    ∃ l : ℕ, C < (2 : ℝ) ^ (l + 1) * inner ℝ qOne (qResidue (2 ^ (l + 1))) := by
  obtain ⟨l,hl⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_gt_atTop (zetaTwo * C))).exists
  have hpow : l < 2 ^ (l + 1) := lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
  have ht := hl.trans_le (qMean_harmonic_lower l _ hpow)
  push_cast at ht
  exact ⟨l, lt_of_mul_lt_mul_left ht zetaTwo_pos.le⟩

theorem scaled_sample_bound (k l : ℕ) :
    |(2 : ℝ) ^ l * sample k (qResidue (2 ^ l))| ≤ |rowFactor k| := by
  rw [sample_dyadic]
  have hp : abscissa k ^ l ≤ 1 := pow_le_one₀ (abscissa_pos k).le (abscissa_lt_one k).le
  have he : (2 : ℝ) ^ l * (rowFactor k * ((1 - abscissa k ^ l) / 2 ^ l)) =
      rowFactor k * (1 - abscissa k ^ l) := by field_simp
  rw [he, abs_mul, abs_of_nonneg (sub_nonneg.mpr hp)]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (sub_le_self _ (pow_nonneg (abscissa_pos k).le _))

theorem qOne_not_projectedRows (m : ℕ) (a : Fin m → ℝ) :
    qOne ≠ Fintype.linearCombination ℝ
      (projectedRows legalSpan.topologicalClosure m) a := by
  intro he
  obtain ⟨l,hl⟩ := scaled_dyadic_mean_unbounded
    (∑ i : Fin m, |a i| * |rowFactor i.val|)
  have hf : qResidue (2 ^ (l + 1)) ∈ legalSpan.topologicalClosure :=
    legalSpan.le_topologicalClosure
      (qResidue_legal (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by omega)))
  apply (not_le_of_gt hl)
  rw [he, inner_synthesis_left, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [projectedRows_inner i hf, mul_left_comm]
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (scaled_sample_bound _ _) (abs_nonneg _))

theorem legalCost_lt_one (h : UniformExactBound) (m : ℕ) : legalCost m < 1 := by
  have hmem := uniformExactBound_iff_mem_closure.mp h
  have he := cost_completion (legal_hasDyadics m) (f := qOne) hmem
    ((matches_iff m _).mpr fun _ _ => rfl)
  rw [qOne_norm_sq] at he
  have hn : qOne ≠ optimum (legal_hasDyadics m).closure :=
    qOne_not_projectedRows m _
  have hp := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
  unfold legalCost
  linarith

theorem uniformExactBound_iff_strict_finite :
    UniformExactBound ↔ ∀ m, ∃ f, Feasible m f ∧ ‖f‖ ^ 2 < 1 := by
  constructor
  · intro h m
    obtain ⟨_,⟨f,hf,hm,rfl⟩,hlt⟩ :=
      exists_lt_of_csInf_lt (energies_nonempty (legal_hasDyadics m)) (legalCost_lt_one h m)
    exact ⟨f,(feasible_iff m f).mpr ⟨hf,hm⟩,hlt⟩
  · intro h
    refine ⟨1, fun m => ?_⟩
    obtain ⟨f,hf,hlt⟩ := h m
    exact ⟨f,hf,hlt.le⟩

/-- A finite, strict matrix test at each head, with the cutoff chosen after m. -/
def StrictMatrixBudget : Prop :=
  ∀ m : ℕ, ∃ n : ℕ, 2 ^ m ≤ n + 1 ∧ matrixCost (conductor n) m < 1

theorem uniformExactBound_iff_strictMatrixBudget :
    UniformExactBound ↔ StrictMatrixBudget := by
  constructor
  · intro h m
    obtain ⟨n,hn,ht⟩ :=
      ((eventually_ge_atTop (2 ^ m)).and ((stage_matrixCost_tendsto m).eventually
        (gt_mem_nhds (legalCost_lt_one h m)))).exists
    exact ⟨n, by omega, ht⟩
  · intro h
    apply uniformExactBound_iff_matrixBudget.mpr
    refine ⟨1, fun m => ?_⟩
    obtain ⟨n,hn,ht⟩ := h m
    exact ⟨n,hn,ht.le⟩

theorem riemannHypothesis_of_strictMatrixBudget (h : StrictMatrixBudget) :
    RiemannHypothesis :=
  riemannHypothesis_of_uniformExactBound (uniformExactBound_iff_strictMatrixBudget.mpr h)

open QCovarianceInvertibility
open QFullResidueProjection (conductor_gt_one conductor_injective)

/-- A finite sign test with no matrix inverses in its definition. -/
def budgetDet (n m : ℕ) : ℝ :=
  (Matrix.fromBlocks (residueGramMatrix (conductor n))
    (sampleMatrix (conductor n) m).transpose (-(sampleMatrix (conductor n) m))
    (-(Matrix.vecMulVec (target m) (target m)))).det

theorem budgetDet_factorization {n m : ℕ} (hn : 2 ^ m ≤ n + 1) :
    budgetDet n m =
      (residueGramMatrix (conductor n)).det * (schur (conductor n) m).det *
        (1 - matrixCost (conductor n) m) := by
  have hG := (qGram_posDef _ (conductor_gt_one n) (conductor_injective n)).det_pos
  have hS := (schur_posDef _ (conductor_gt_one n) (conductor_injective n)
    (stage_hasDyadics hn)).det_pos
  letI := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hG.ne')
  have ht := Matrix.det_add_outer (schur (conductor n) m)
    (isUnit_iff_ne_zero.mpr hS.ne') (target m) (-(target m))
  have hneg : Matrix.vecMulVec (target m) (-(target m)) =
      -(Matrix.vecMulVec (target m) (target m)) := by
    ext i j
    simp [Matrix.vecMulVec]
  rw [hneg, neg_dotProduct, ← sub_eq_add_neg, ← sub_eq_add_neg] at ht
  rw [budgetDet, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv,
    Matrix.neg_mul, Matrix.neg_mul, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
  change _ * (schur (conductor n) m - Matrix.vecMulVec (target m) (target m)).det = _
  rw [ht, ← mul_assoc]
  rfl

theorem budgetDet_pos_iff {n m : ℕ} (hn : 2 ^ m ≤ n + 1) :
    0 < budgetDet n m ↔ matrixCost (conductor n) m < 1 := by
  have hG := (qGram_posDef _ (conductor_gt_one n) (conductor_injective n)).det_pos
  have hS := (schur_posDef _ (conductor_gt_one n) (conductor_injective n)
    (stage_hasDyadics hn)).det_pos
  rw [budgetDet_factorization hn, mul_pos_iff_of_pos_left (mul_pos hG hS), sub_pos]

theorem uniformExactBound_iff_budgetDet :
    UniformExactBound ↔ ∀ m : ℕ, ∃ n : ℕ, 2 ^ m ≤ n + 1 ∧ 0 < budgetDet n m := by
  rw [uniformExactBound_iff_strictMatrixBudget]
  constructor
  · intro h m
    obtain ⟨n,hn,ht⟩ := h m
    exact ⟨n,hn,(budgetDet_pos_iff hn).mpr ht⟩
  · intro h m
    obtain ⟨n,hn,ht⟩ := h m
    exact ⟨n,hn,(budgetDet_pos_iff hn).mp ht⟩

/-- In the bounded branch each fixed head eventually passes the strict sign test. -/
theorem budgetDet_eventually_pos (h : UniformExactBound) (m : ℕ) :
    ∀ᶠ n in atTop, 0 < budgetDet n m := by
  filter_upwards [eventually_ge_atTop (2 ^ m), (stage_matrixCost_tendsto m).eventually
    (gt_mem_nhds (legalCost_lt_one h m))] with n hn ht
  exact (budgetDet_pos_iff (by omega)).mpr ht

/-- In the divergent branch every admissible cutoff eventually fails strictly. -/
theorem budgetDet_eventually_neg (h : ¬UniformExactBound) :
    ∀ᶠ m in atTop, ∀ n : ℕ, 2 ^ m ≤ n + 1 → budgetDet n m < 0 := by
  filter_upwards [(legalCost_tendsto_top_iff.mpr h).eventually
    (eventually_gt_atTop 1)] with m hm
  intro n hn
  have hG := (qGram_posDef _ (conductor_gt_one n) (conductor_injective n)).det_pos
  have hS := (schur_posDef _ (conductor_gt_one n) (conductor_injective n)
    (stage_hasDyadics hn)).det_pos
  rw [budgetDet_factorization hn]
  exact mul_neg_of_pos_of_neg (mul_pos hG hS)
    (sub_neg.mpr (lt_of_lt_of_le hm (legalCost_le_stage hn)))

end RiemannResearch.RH.QRealMellinInterpolation
