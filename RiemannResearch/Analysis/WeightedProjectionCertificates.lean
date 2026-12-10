import RiemannResearch.Analysis.WeightedProjectionSupport
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Finite regularization certificates retain the ambient residual

The finite certificate is the norm squared of the whole target minus the
regularized energy captured by the selected modes.  Its exact decomposition
is recorded before its lower bound.  A sequence of valid upper bounds tending
to zero forces membership in the closed legal span.  The needed arithmetic
upper bounds remain explicit hypotheses.

No identification of this finite scalar expression with an infinite Borel
functional calculus or a resolvent limit is asserted here.
-/

noncomputable section

open Filter
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.WeightedProjectionSupport

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [CompleteSpace H]

theorem weightedOperator_norm_le_tsum (e : ℕ → H) (w : ℕ → ℝ)
    (he : Orthonormal ℝ e) (hw : Summable w) (hw0 : ∀ i, 0 ≤ w i) :
    ‖weightedOperator e w‖ ≤ ∑' i, w i := by
  have h := norm_tsum_le_tsum_norm (weightedOperator_summable_norm e w he hw hw0)
  have hn (i : ℕ) : ‖w i • InnerProductSpace.rankOne ℝ (e i) (e i)‖ = w i := by
    simp only [norm_smul, InnerProductSpace.norm_rankOne,
      he.norm_eq_one, mul_one, Real.norm_eq_abs, abs_of_nonneg (hw0 i)]
  simpa only [weightedOperator, hn] using h

/-- A sufficient normalization, satisfied for example when the weights sum to one. -/
theorem weightedOperator_contraction_of_tsum_le_one (e : ℕ → H) (w : ℕ → ℝ)
    (he : Orthonormal ℝ e) (hw : Summable w) (hw0 : ∀ i, 0 ≤ w i)
    (hbudget : (∑' i, w i) ≤ 1) : ‖weightedOperator e w‖ ≤ 1 :=
  (weightedOperator_norm_le_tsum e w he hw hw0).trans hbudget

/-- Uncaptured energy before regularizing the finitely many selected modes. -/
def finiteDefect (e : ℕ → H) (x : H) (s : Finset ℕ) : ℝ :=
  ‖x‖ ^ 2 - ∑ i ∈ s, (inner ℝ (e i) x) ^ 2

/-- The full target norm is retained in the certificate. -/
def finiteCertificate (e : ℕ → H) (w : ℕ → ℝ) (x : H)
    (s : Finset ℕ) (eta : ℝ) : ℝ :=
  ‖x‖ ^ 2 - ∑ i ∈ s, w i / (w i + eta) * (inner ℝ (e i) x) ^ 2

/-- Exact decomposition into the finite projection defect and regularization cost. -/
theorem finiteCertificate_eq_defect_add (e : ℕ → H) (w : ℕ → ℝ) (x : H)
    (s : Finset ℕ) (eta : ℝ) (hw0 : ∀ i, 0 ≤ w i) (heta : 0 < eta) :
    finiteCertificate e w x s eta = finiteDefect e x s +
      ∑ i ∈ s, eta / (w i + eta) * (inner ℝ (e i) x) ^ 2 := by
  have hsplit : (∑ i ∈ s, w i / (w i + eta) * (inner ℝ (e i) x) ^ 2) +
      (∑ i ∈ s, eta / (w i + eta) * (inner ℝ (e i) x) ^ 2) =
      ∑ i ∈ s, (inner ℝ (e i) x) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hd : w i + eta ≠ 0 := ne_of_gt (by linarith [hw0 i])
    field_simp [hd]
  unfold finiteCertificate finiteDefect
  linarith

theorem finiteDefect_le_finiteCertificate (e : ℕ → H) (w : ℕ → ℝ) (x : H)
    (s : Finset ℕ) (eta : ℝ) (hw0 : ∀ i, 0 ≤ w i) (heta : 0 < eta) :
    finiteDefect e x s ≤ finiteCertificate e w x s eta := by
  rw [finiteCertificate_eq_defect_add e w x s eta hw0 heta]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro i hi
  exact mul_nonneg (div_nonneg heta.le (by linarith [hw0 i])) (sq_nonneg _)

theorem mode_inner_projection (e : ℕ → H) (x : H) (i : ℕ) :
    inner ℝ (e i) ((closedSpan e).starProjection x) = inner ℝ (e i) x := by
  have hmem : e i ∈ closedSpan e :=
    (Submodule.span ℝ (Set.range e)).le_topologicalClosure
      (Submodule.subset_span ⟨i, rfl⟩)
  rw [← (closedSpan e).inner_starProjection_left_eq_right (e i) x,
    (closedSpan e).starProjection_eq_self_iff.mpr hmem]

/-- Every finite defect dominates the residual in the full ambient space. -/
theorem complement_norm_sq_le_finiteDefect (e : ℕ → H)
    (he : Orthonormal ℝ e) (x : H) (s : Finset ℕ) :
    ‖(closedSpan e)ᗮ.starProjection x‖ ^ 2 ≤ finiteDefect e x s := by
  have hb := Orthonormal.sum_inner_products_le
    (s := s) ((closedSpan e).starProjection x) he
  simp only [mode_inner_projection, Real.norm_eq_abs, sq_abs] at hb
  have hp := Submodule.norm_sq_eq_add_norm_sq_starProjection x (closedSpan e)
  unfold finiteDefect
  linarith

theorem complement_norm_sq_le_finiteCertificate (e : ℕ → H) (w : ℕ → ℝ)
    (he : Orthonormal ℝ e) (x : H) (s : Finset ℕ) (eta : ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (heta : 0 < eta) :
    ‖(closedSpan e)ᗮ.starProjection x‖ ^ 2 ≤ finiteCertificate e w x s eta :=
  (complement_norm_sq_le_finiteDefect e he x s).trans
    (finiteDefect_le_finiteCertificate e w x s eta hw0 heta)

theorem finiteCertificate_nonneg (e : ℕ → H) (w : ℕ → ℝ)
    (he : Orthonormal ℝ e) (x : H) (s : Finset ℕ) (eta : ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (heta : 0 < eta) :
    0 ≤ finiteCertificate e w x s eta :=
  (sq_nonneg _).trans
    (complement_norm_sq_le_finiteCertificate e w he x s eta hw0 heta)

/-- The exact remaining estimate can be supplied on any sequence of finite sets
and positive regularization parameters.  Its proof is not assumed implicitly. -/
theorem membership_of_finiteCertificate_upperBounds (e : ℕ → H) (w : ℕ → ℝ)
    (he : Orthonormal ℝ e) (hw0 : ∀ i, 0 ≤ w i) (x : H)
    (s : ℕ → Finset ℕ) (eta bound : ℕ → ℝ) (heta : ∀ n, 0 < eta n)
    (hupper : ∀ n, finiteCertificate e w x (s n) (eta n) ≤ bound n)
    (hvanish : Tendsto bound atTop (𝓝 0)) : x ∈ closedSpan e := by
  have hle : ‖(closedSpan e)ᗮ.starProjection x‖ ^ 2 ≤ 0 :=
    ge_of_tendsto' hvanish (fun n =>
      (complement_norm_sq_le_finiteCertificate e w he x (s n) (eta n)
        hw0 (heta n)).trans (hupper n))
  have hz : (closedSpan e)ᗮ.starProjection x = 0 := by
    have hs : ‖(closedSpan e)ᗮ.starProjection x‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
    simpa only [sq_eq_zero_iff, norm_eq_zero] using hs
  have hm := (closedSpan e)ᗮ.starProjection_apply_eq_zero_iff.mp hz
  simpa only [Submodule.orthogonal_orthogonal] using hm

theorem zeroProjection_eq_zero_of_finiteCertificate_upperBounds
    (e : ℕ → H) (w : ℕ → ℝ) (he : Orthonormal ℝ e)
    (hw : Summable w) (hwpos : ∀ i, 0 < w i) (x : H)
    (s : ℕ → Finset ℕ) (eta bound : ℕ → ℝ) (heta : ∀ n, 0 < eta n)
    (hupper : ∀ n, finiteCertificate e w x (s n) (eta n) ≤ bound n)
    (hvanish : Tendsto bound atTop (𝓝 0)) : zeroProjection e w x = 0 :=
  (zeroProjection_apply_eq_zero_iff e w he hw hwpos x).mpr
    (membership_of_finiteCertificate_upperBounds e w he (fun i => (hwpos i).le)
      x s eta bound heta hupper hvanish)

end RiemannResearch.Analysis.WeightedProjectionSupport
