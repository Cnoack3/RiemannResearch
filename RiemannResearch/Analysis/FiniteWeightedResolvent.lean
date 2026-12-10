import RiemannResearch.Analysis.WeightedProjectionCertificates
import Mathlib.Tactic.Abel

/-!
# Actual finite regularized resolvents on the ambient Hilbert space

The finite scalar certificate is the quadratic form of a bounded ambient
operator.  For nonnegative weights and a positive regularization parameter,
the operator is exactly eta times a two-sided inverse of the shifted finite
weighted operator.  The complement of the selected finite modes is retained:
the regularized resolvent acts there as the identity.

These are finite operator identities.  No infinite strong resolvent limit is
asserted in this file.
-/

noncomputable section

open scoped BigOperators

namespace RiemannResearch.Analysis.WeightedProjectionSupport

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A finite diagonal multiplier, acting on the original ambient space. -/
def finiteMultiplier (e : ℕ → H) (s : Finset ℕ) (a : ℕ → ℝ) : H →L[ℝ] H :=
  ∑ i ∈ s, a i • InnerProductSpace.rankOne ℝ (e i) (e i)

theorem finiteMultiplier_apply (e : ℕ → H) (s : Finset ℕ) (a : ℕ → ℝ) (x : H) :
    finiteMultiplier e s a x = ∑ i ∈ s, (a i * inner ℝ (e i) x) • e i := by
  simp only [finiteMultiplier, ContinuousLinearMap.sum_apply, smul_apply,
    InnerProductSpace.rankOne_apply, smul_smul]

theorem finiteMultiplier_inner (e : ℕ → H) (s : Finset ℕ) (a : ℕ → ℝ) (x y : H) :
    inner ℝ x (finiteMultiplier e s a y) =
      ∑ i ∈ s, a i * inner ℝ (e i) x * inner ℝ (e i) y := by
  rw [finiteMultiplier_apply, inner_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [real_inner_smul_right,
    show inner ℝ x (e i) = inner ℝ (e i) x from real_inner_comm _ _]
  ring

theorem finiteMultiplier_apply_mode (e : ℕ → H) (s : Finset ℕ) (a : ℕ → ℝ)
    (he : Orthonormal ℝ e) (j : ℕ) (hj : j ∈ s) :
    finiteMultiplier e s a (e j) = a j • e j := by
  classical
  rw [finiteMultiplier_apply, Finset.sum_eq_single j]
  · simp [he.norm_eq_one]
  · intro i hi hij
    simp only [he.inner_eq_zero hij, mul_zero, zero_smul]
  · intro hnot
    exact (hnot hj).elim

/-- Exact multiplication of two finite multipliers over the same selected modes. -/
theorem finiteMultiplier_comp (e : ℕ → H) (s : Finset ℕ) (a b : ℕ → ℝ)
    (he : Orthonormal ℝ e) :
    (finiteMultiplier e s a).comp (finiteMultiplier e s b) =
      finiteMultiplier e s (fun i => a i * b i) := by
  ext x
  change finiteMultiplier e s a (finiteMultiplier e s b x) =
    finiteMultiplier e s (fun i => a i * b i) x
  rw [finiteMultiplier_apply e s b x, map_sum]
  rw [finiteMultiplier_apply e s (fun i => a i * b i) x]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul, finiteMultiplier_apply_mode e s a he i hi, smul_smul]
  congr 1
  ring

theorem finiteMultiplier_comp_comm (e : ℕ → H) (s : Finset ℕ) (a b : ℕ → ℝ)
    (he : Orthonormal ℝ e) :
    (finiteMultiplier e s a).comp (finiteMultiplier e s b) =
      (finiteMultiplier e s b).comp (finiteMultiplier e s a) := by
  rw [finiteMultiplier_comp e s a b he, finiteMultiplier_comp e s b a he]
  congr 1
  funext i
  exact mul_comm _ _

abbrev finiteWeightedOperator (e : ℕ → H) (w : ℕ → ℝ) (s : Finset ℕ) : H →L[ℝ] H :=
  finiteMultiplier e s w

/-- The finite regularized resolvent, including the identity on all omitted modes. -/
def finiteRegularizedResolvent (e : ℕ → H) (w : ℕ → ℝ)
    (s : Finset ℕ) (eta : ℝ) : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H - finiteMultiplier e s (fun i => w i / (w i + eta))

/-- Exact identification of the finite certificate with an actual operator quadratic form. -/
theorem finiteRegularizedResolvent_quadratic (e : ℕ → H) (w : ℕ → ℝ)
    (x : H) (s : Finset ℕ) (eta : ℝ) :
    inner ℝ x (finiteRegularizedResolvent e w s eta x) =
      finiteCertificate e w x s eta := by
  change inner ℝ x (x - finiteMultiplier e s (fun i => w i / (w i + eta)) x) = _
  rw [inner_sub_right, real_inner_self_eq_norm_sq, finiteMultiplier_inner]
  simp only [finiteCertificate, pow_two, mul_assoc]

private theorem finiteMultiplier_regularization_identity (e : ℕ → H)
    (w : ℕ → ℝ) (s : Finset ℕ) (eta : ℝ) (he : Orthonormal ℝ e)
    (hw0 : ∀ i, 0 ≤ w i) (heta : 0 < eta) :
    (finiteWeightedOperator e w s).comp
        (finiteMultiplier e s (fun i => w i / (w i + eta))) +
      eta • finiteMultiplier e s (fun i => w i / (w i + eta)) =
        finiteWeightedOperator e w s := by
  change (finiteMultiplier e s w).comp
      (finiteMultiplier e s (fun i => w i / (w i + eta))) +
    eta • finiteMultiplier e s (fun i => w i / (w i + eta)) = finiteMultiplier e s w
  rw [finiteMultiplier_comp e s w _ he]
  unfold finiteMultiplier
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [smul_smul, ← add_smul]
  congr 1
  have hd : w i + eta ≠ 0 := ne_of_gt (by linarith [hw0 i])
  field_simp [hd] <;> ring

/-- The shifted finite operator followed by the regularized resolvent is eta times identity. -/
theorem finiteRegularizedResolvent_left (e : ℕ → H) (w : ℕ → ℝ)
    (s : Finset ℕ) (eta : ℝ) (he : Orthonormal ℝ e)
    (hw0 : ∀ i, 0 ≤ w i) (heta : 0 < eta) :
    (finiteWeightedOperator e w s + eta • ContinuousLinearMap.id ℝ H).comp
      (finiteRegularizedResolvent e w s eta) = eta • ContinuousLinearMap.id ℝ H := by
  ext x
  have hi := congrArg (fun T : H →L[ℝ] H => T x)
    (finiteMultiplier_regularization_identity e w s eta he hw0 heta)
  change finiteWeightedOperator e w s
      (finiteMultiplier e s (fun i => w i / (w i + eta)) x) +
    eta • finiteMultiplier e s (fun i => w i / (w i + eta)) x =
      finiteWeightedOperator e w s x at hi
  change finiteWeightedOperator e w s
      (x - finiteMultiplier e s (fun i => w i / (w i + eta)) x) +
    eta • (x - finiteMultiplier e s (fun i => w i / (w i + eta)) x) = eta • x
  rw [map_sub, smul_sub]
  calc
    _ = eta • x + (finiteWeightedOperator e w s x -
        (finiteWeightedOperator e w s
            (finiteMultiplier e s (fun i => w i / (w i + eta)) x) +
          eta • finiteMultiplier e s (fun i => w i / (w i + eta)) x)) := by abel
    _ = eta • x := by rw [hi]; simp

/-- The reverse product gives the same identity, so no one-sided inverse is being substituted. -/
theorem finiteRegularizedResolvent_right (e : ℕ → H) (w : ℕ → ℝ)
    (s : Finset ℕ) (eta : ℝ) (he : Orthonormal ℝ e)
    (hw0 : ∀ i, 0 ≤ w i) (heta : 0 < eta) :
    (finiteRegularizedResolvent e w s eta).comp
      (finiteWeightedOperator e w s + eta • ContinuousLinearMap.id ℝ H) =
        eta • ContinuousLinearMap.id ℝ H := by
  have hi := finiteMultiplier_regularization_identity e w s eta he hw0 heta
  rw [finiteWeightedOperator,
    finiteMultiplier_comp_comm e s w (fun i => w i / (w i + eta)) he] at hi
  ext x
  have hix := congrArg (fun T : H →L[ℝ] H => T x) hi
  change finiteMultiplier e s (fun i => w i / (w i + eta))
      (finiteWeightedOperator e w s x) +
    eta • finiteMultiplier e s (fun i => w i / (w i + eta)) x =
      finiteWeightedOperator e w s x at hix
  change finiteWeightedOperator e w s x + eta • x -
    finiteMultiplier e s (fun i => w i / (w i + eta))
      (finiteWeightedOperator e w s x + eta • x) = eta • x
  rw [map_add, map_smul, hix]
  abel

/-- The displayed bounded map is a genuine inverse of the shifted finite operator. -/
def finiteShiftedInverse (e : ℕ → H) (w : ℕ → ℝ)
    (s : Finset ℕ) (eta : ℝ) : H →L[ℝ] H :=
  eta⁻¹ • finiteRegularizedResolvent e w s eta

theorem finiteShiftedInverse_left (e : ℕ → H) (w : ℕ → ℝ)
    (s : Finset ℕ) (eta : ℝ) (he : Orthonormal ℝ e)
    (hw0 : ∀ i, 0 ≤ w i) (heta : 0 < eta) :
    (finiteWeightedOperator e w s + eta • ContinuousLinearMap.id ℝ H).comp
      (finiteShiftedInverse e w s eta) = ContinuousLinearMap.id ℝ H := by
  ext x
  have hi := congrArg (fun T : H →L[ℝ] H => T x)
    (finiteRegularizedResolvent_left e w s eta he hw0 heta)
  change (finiteWeightedOperator e w s + eta • ContinuousLinearMap.id ℝ H)
    (finiteRegularizedResolvent e w s eta x) = eta • x at hi
  change (finiteWeightedOperator e w s + eta • ContinuousLinearMap.id ℝ H)
    (eta⁻¹ • finiteRegularizedResolvent e w s eta x) = x
  rw [map_smul, hi, smul_smul, inv_mul_cancel₀ (ne_of_gt heta), one_smul]

theorem finiteShiftedInverse_right (e : ℕ → H) (w : ℕ → ℝ)
    (s : Finset ℕ) (eta : ℝ) (he : Orthonormal ℝ e)
    (hw0 : ∀ i, 0 ≤ w i) (heta : 0 < eta) :
    (finiteShiftedInverse e w s eta).comp
      (finiteWeightedOperator e w s + eta • ContinuousLinearMap.id ℝ H) =
        ContinuousLinearMap.id ℝ H := by
  ext x
  have hi := congrArg (fun T : H →L[ℝ] H => T x)
    (finiteRegularizedResolvent_right e w s eta he hw0 heta)
  change finiteRegularizedResolvent e w s eta
    ((finiteWeightedOperator e w s + eta • ContinuousLinearMap.id ℝ H) x) = eta • x at hi
  change eta⁻¹ • finiteRegularizedResolvent e w s eta
    ((finiteWeightedOperator e w s + eta • ContinuousLinearMap.id ℝ H) x) = x
  rw [hi, smul_smul, inv_mul_cancel₀ (ne_of_gt heta), one_smul]

end RiemannResearch.Analysis.WeightedProjectionSupport
