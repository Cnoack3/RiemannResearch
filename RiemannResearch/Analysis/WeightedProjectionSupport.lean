import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Tactic.Ring

/-!
# A weighted operator on the full ambient Hilbert space

For a countable orthonormal family and positive summable real weights, the
weighted rank-one series converges in operator norm.  Its kernel is exactly
the orthogonal complement of the closed span of the family.  Consequently
the orthogonal projection onto its kernel is the complementary projection
in the original ambient space.

The definition below constructs the operator itself; coordinate and support
identities are conclusions, not assumptions.  The orthogonal projection onto
the kernel is defined directly.  Identification with a Borel functional
calculus expression is not needed for these results.

These statements establish an analytic reduction.  They do not assert that
a distinguished arithmetic target lies in the closed span.
-/

noncomputable section

open scoped BigOperators Topology

namespace RiemannResearch.Analysis.WeightedProjectionSupport

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [CompleteSpace H]

/-- The legal span is closed in the original ambient Hilbert space. -/
def closedSpan (e : ℕ → H) : Submodule ℝ H :=
  (Submodule.span ℝ (Set.range e)).topologicalClosure

instance closedSpan_completeSpace (e : ℕ → H) : CompleteSpace (closedSpan e) := by
  unfold closedSpan
  infer_instance

/-- The actual bounded weighted operator, defined as an operator series. -/
def weightedOperator (e : ℕ → H) (w : ℕ → ℝ) : H →L[ℝ] H :=
  ∑' i, w i • InnerProductSpace.rankOne ℝ (e i) (e i)

omit [CompleteSpace H] in
theorem weightedOperator_summable_norm (e : ℕ → H) (w : ℕ → ℝ)
    (he : Orthonormal ℝ e) (hw : Summable w) (hw0 : ∀ i, 0 ≤ w i) :
    Summable (fun i => ‖w i • InnerProductSpace.rankOne ℝ (e i) (e i)‖) := by
  convert hw using 1
  funext i
  simp only [norm_smul, InnerProductSpace.norm_rankOne, he.norm_eq_one,
    mul_one, Real.norm_eq_abs, abs_of_nonneg (hw0 i)]

theorem weightedOperator_summable (e : ℕ → H) (w : ℕ → ℝ)
    (he : Orthonormal ℝ e) (hw : Summable w) (hw0 : ∀ i, 0 ≤ w i) :
    Summable (fun i => w i • InnerProductSpace.rankOne ℝ (e i) (e i)) :=
  (weightedOperator_summable_norm e w he hw hw0).of_norm

/-- Convergence of the vector series follows from operator-norm convergence. -/
theorem weightedOperator_hasSum (e : ℕ → H) (w : ℕ → ℝ)
    (he : Orthonormal ℝ e) (hw : Summable w) (hw0 : ∀ i, 0 ≤ w i) (x : H) :
    HasSum (fun i => (w i * inner ℝ (e i) x) • e i) (weightedOperator e w x) := by
  have h := (ContinuousLinearMap.apply ℝ H x).hasSum
    (weightedOperator_summable e w he hw hw0).hasSum
  simpa only [ContinuousLinearMap.apply_apply, smul_apply,
    InnerProductSpace.rankOne_apply, smul_smul, weightedOperator] using h

/-- Exact matrix coefficients of the infinite operator. -/
theorem weightedOperator_inner (e : ℕ → H) (w : ℕ → ℝ)
    (he : Orthonormal ℝ e) (hw : Summable w) (hw0 : ∀ i, 0 ≤ w i) (x y : H) :
    inner ℝ x (weightedOperator e w y) =
      ∑' i, w i * inner ℝ (e i) x * inner ℝ (e i) y := by
  have h := (innerSL ℝ x).hasSum (weightedOperator_hasSum e w he hw hw0 y)
  change HasSum (fun i => inner ℝ x ((w i * inner ℝ (e i) y) • e i))
    (inner ℝ x (weightedOperator e w y)) at h
  have hi : (fun i => inner ℝ x ((w i * inner ℝ (e i) y) • e i)) =
      (fun i => w i * inner ℝ (e i) x * inner ℝ (e i) y) := by
    funext i
    rw [real_inner_smul_right, real_inner_comm x (e i)]
    ring
  rw [hi] at h
  exact h.tsum_eq.symm

theorem weightedOperator_selfAdjoint (e : ℕ → H) (w : ℕ → ℝ)
    (he : Orthonormal ℝ e) (hw : Summable w) (hw0 : ∀ i, 0 ≤ w i) :
    IsSelfAdjoint (weightedOperator e w) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change inner ℝ (weightedOperator e w x) y = inner ℝ x (weightedOperator e w y)
  rw [real_inner_comm y (weightedOperator e w x),
    weightedOperator_inner e w he hw hw0,
    weightedOperator_inner e w he hw hw0]
  apply tsum_congr
  intro i
  ring

theorem weightedOperator_quadratic_nonneg (e : ℕ → H) (w : ℕ → ℝ)
    (he : Orthonormal ℝ e) (hw : Summable w) (hw0 : ∀ i, 0 ≤ w i) (x : H) :
    0 ≤ inner ℝ x (weightedOperator e w x) := by
  rw [weightedOperator_inner e w he hw hw0]
  apply tsum_nonneg
  intro i
  simpa only [pow_two, mul_assoc] using
    mul_nonneg (hw0 i) (sq_nonneg (inner ℝ (e i) x))

theorem weightedOperator_coordinate (e : ℕ → H) (w : ℕ → ℝ)
    (he : Orthonormal ℝ e) (hw : Summable w) (hw0 : ∀ i, 0 ≤ w i)
    (x : H) (i : ℕ) :
    inner ℝ (e i) (weightedOperator e w x) = w i * inner ℝ (e i) x := by
  classical
  rw [weightedOperator_inner e w he hw hw0]
  rw [tsum_eq_single i]
  · simp [he.norm_eq_one]
  · intro j hji
    simp only [he.inner_eq_zero hji, mul_zero, zero_mul]

theorem weightedOperator_apply_mode (e : ℕ → H) (w : ℕ → ℝ)
    (he : Orthonormal ℝ e) (hw : Summable w) (hw0 : ∀ i, 0 ≤ w i) (i : ℕ) :
    weightedOperator e w (e i) = w i • e i := by
  classical
  rw [← (weightedOperator_hasSum e w he hw hw0 (e i)).tsum_eq]
  rw [tsum_eq_single i]
  · simp [he.norm_eq_one]
  · intro j hji
    simp only [he.inner_eq_zero hji, mul_zero, zero_smul]

/-- Strictly positive weights preserve every direction of the closed span. -/
theorem weightedOperator_ker (e : ℕ → H) (w : ℕ → ℝ)
    (he : Orthonormal ℝ e) (hw : Summable w) (hwpos : ∀ i, 0 < w i) :
    (weightedOperator e w).ker = (closedSpan e)ᗮ := by
  ext x
  change weightedOperator e w x = 0 ↔ x ∈ (closedSpan e)ᗮ
  rw [closedSpan, Submodule.orthogonal_closure]
  constructor
  · intro hx
    have hcoeff : ∀ i, inner ℝ (e i) x = 0 := by
      intro i
      have h := weightedOperator_coordinate e w he hw (fun j => (hwpos j).le) x i
      have hprod : w i * inner ℝ (e i) x = 0 := by simpa [hx] using h.symm
      exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt (hwpos i))
    have hs : Submodule.span ℝ (Set.range e) ≤ (innerSL ℝ x).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change inner ℝ x (e i) = 0
      rw [real_inner_comm, hcoeff]
    exact (Submodule.mem_orthogonal' _ x).mpr (fun y hy => hs hy)
  · intro hx
    have hcoeff : ∀ i, inner ℝ (e i) x = 0 := fun i =>
      (Submodule.mem_orthogonal _ x).mp hx (e i) (Submodule.subset_span ⟨i, rfl⟩)
    have h := weightedOperator_hasSum e w he hw (fun j => (hwpos j).le) x
    simp only [hcoeff, mul_zero, zero_smul] at h
    exact h.unique hasSum_zero

theorem weightedOperator_range_closure (e : ℕ → H) (w : ℕ → ℝ)
    (he : Orthonormal ℝ e) (hw : Summable w) (hwpos : ∀ i, 0 < w i) :
    (weightedOperator e w).range.topologicalClosure = closedSpan e := by
  have horth : (weightedOperator e w).rangeᗮ = (closedSpan e)ᗮ := by
    rw [ContinuousLinearMap.orthogonal_range,
      (weightedOperator_selfAdjoint e w he hw (fun i => (hwpos i).le)).adjoint_eq,
      weightedOperator_ker e w he hw hwpos]
  calc
    (weightedOperator e w).range.topologicalClosure =
        (weightedOperator e w).rangeᗮᗮ :=
      (Submodule.orthogonal_orthogonal_eq_closure _).symm
    _ = (closedSpan e)ᗮᗮ := congrArg Submodule.orthogonal horth
    _ = closedSpan e := Submodule.orthogonal_orthogonal _

/-- The projection onto the actual nullspace, in the full ambient space. -/
def zeroProjection (e : ℕ → H) (w : ℕ → ℝ) : H →L[ℝ] H :=
  (weightedOperator e w).ker.starProjection

theorem zeroProjection_eq_complement (e : ℕ → H) (w : ℕ → ℝ)
    (he : Orthonormal ℝ e) (hw : Summable w) (hwpos : ∀ i, 0 < w i) :
    zeroProjection e w = ContinuousLinearMap.id ℝ H - (closedSpan e).starProjection := by
  have hp : (weightedOperator e w).ker.starProjection = (closedSpan e)ᗮ.starProjection :=
    Submodule.starProjection.congr_simp _ _ (weightedOperator_ker e w he hw hwpos)
  exact hp.trans (Submodule.starProjection_orthogonal (closedSpan e))

theorem zeroProjection_apply_eq_zero_iff (e : ℕ → H) (w : ℕ → ℝ)
    (he : Orthonormal ℝ e) (hw : Summable w) (hwpos : ∀ i, 0 < w i) (x : H) :
    zeroProjection e w x = 0 ↔ x ∈ closedSpan e := by
  rw [zeroProjection_eq_complement e w he hw hwpos]
  change x - (closedSpan e).starProjection x = 0 ↔ x ∈ closedSpan e
  rw [sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff]

theorem zeroProjection_norm_sq_eq_zero_iff (e : ℕ → H) (w : ℕ → ℝ)
    (he : Orthonormal ℝ e) (hw : Summable w) (hwpos : ∀ i, 0 < w i) (x : H) :
    ‖zeroProjection e w x‖ ^ 2 = 0 ↔ x ∈ closedSpan e := by
  rw [sq_eq_zero_iff, norm_eq_zero,
    zeroProjection_apply_eq_zero_iff e w he hw hwpos]

/-- A nonzero ambient obstruction remains visible to the zero projection. -/
theorem zeroProjection_fixes_complement (e : ℕ → H) (w : ℕ → ℝ)
    (he : Orthonormal ℝ e) (hw : Summable w) (hwpos : ∀ i, 0 < w i)
    (x : H) (hx : x ∈ (closedSpan e)ᗮ) : zeroProjection e w x = x := by
  apply Submodule.starProjection_eq_self_iff.mpr
  rwa [weightedOperator_ker e w he hw hwpos]

/-- An external arithmetic equivalence is retained explicitly as a hypothesis. -/
theorem criterion_iff_zeroProjection (e : ℕ → H) (w : ℕ → ℝ)
    (he : Orthonormal ℝ e) (hw : Summable w) (hwpos : ∀ i, 0 < w i)
    (x : H) (ArithmeticCriterion : Prop) (hcriterion : ArithmeticCriterion ↔ x ∈ closedSpan e) :
    ArithmeticCriterion ↔ zeroProjection e w x = 0 :=
  hcriterion.trans (zeroProjection_apply_eq_zero_iff e w he hw hwpos x).symm

end RiemannResearch.Analysis.WeightedProjectionSupport
