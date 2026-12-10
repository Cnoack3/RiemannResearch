import RiemannResearch.Analysis.WeightedProjectionCertificates
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum

/-!
# A concrete positive summable weighting

The weight at index n is 2^(-n-1), written as a positive geometric term.
The weights sum to one, so the constructed operator is a positive
self-adjoint contraction with the entire prescribed closed span as support.
-/

noncomputable section

open scoped BigOperators

namespace RiemannResearch.Analysis.WeightedProjectionSupport

def dyadicWeight (n : ℕ) : ℝ := (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n

theorem dyadicWeight_eq_pow (n : ℕ) : dyadicWeight n = (1 / 2 : ℝ) ^ (n + 1) := by
  rw [dyadicWeight, pow_succ]
  ring

theorem dyadicWeight_pos (n : ℕ) : 0 < dyadicWeight n :=
  mul_pos (by norm_num) (pow_pos (by norm_num) n)

theorem dyadicWeight_hasSum : HasSum dyadicWeight 1 := by
  unfold dyadicWeight
  have hbase : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) ((1 - (1 / 2 : ℝ))⁻¹) :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have h : HasSum (fun n : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n)
      ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))⁻¹) := hbase.mul_left (1 / 2 : ℝ)
  convert h using 1
  norm_num

theorem dyadicWeight_summable : Summable dyadicWeight := dyadicWeight_hasSum.summable

theorem dyadicWeight_tsum : (∑' n, dyadicWeight n) = 1 := dyadicWeight_hasSum.tsum_eq

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [CompleteSpace H]

abbrev dyadicOperator (e : ℕ → H) : H →L[ℝ] H := weightedOperator e dyadicWeight

abbrev dyadicZeroProjection (e : ℕ → H) : H →L[ℝ] H := zeroProjection e dyadicWeight

theorem dyadicOperator_selfAdjoint (e : ℕ → H) (he : Orthonormal ℝ e) :
    IsSelfAdjoint (dyadicOperator e) :=
  weightedOperator_selfAdjoint e dyadicWeight he dyadicWeight_summable
    (fun n => (dyadicWeight_pos n).le)

theorem dyadicOperator_quadratic_nonneg (e : ℕ → H) (he : Orthonormal ℝ e) (x : H) :
    0 ≤ inner ℝ x (dyadicOperator e x) :=
  weightedOperator_quadratic_nonneg e dyadicWeight he dyadicWeight_summable
    (fun n => (dyadicWeight_pos n).le) x

theorem dyadicOperator_contraction (e : ℕ → H) (he : Orthonormal ℝ e) :
    ‖dyadicOperator e‖ ≤ 1 :=
  weightedOperator_contraction_of_tsum_le_one e dyadicWeight he dyadicWeight_summable
    (fun n => (dyadicWeight_pos n).le) dyadicWeight_tsum.le

theorem dyadicOperator_ker (e : ℕ → H) (he : Orthonormal ℝ e) :
    (dyadicOperator e).ker = (closedSpan e)ᗮ :=
  weightedOperator_ker e dyadicWeight he dyadicWeight_summable dyadicWeight_pos

theorem dyadicOperator_range_closure (e : ℕ → H) (he : Orthonormal ℝ e) :
    (dyadicOperator e).range.topologicalClosure = closedSpan e :=
  weightedOperator_range_closure e dyadicWeight he dyadicWeight_summable dyadicWeight_pos

theorem dyadicZeroProjection_eq_complement (e : ℕ → H) (he : Orthonormal ℝ e) :
    dyadicZeroProjection e = ContinuousLinearMap.id ℝ H - (closedSpan e).starProjection :=
  zeroProjection_eq_complement e dyadicWeight he dyadicWeight_summable dyadicWeight_pos

theorem dyadicZeroProjection_apply_eq_zero_iff (e : ℕ → H) (he : Orthonormal ℝ e) (x : H) :
    dyadicZeroProjection e x = 0 ↔ x ∈ closedSpan e :=
  zeroProjection_apply_eq_zero_iff e dyadicWeight he dyadicWeight_summable dyadicWeight_pos x

end RiemannResearch.Analysis.WeightedProjectionSupport
