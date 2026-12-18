import RiemannResearch.Analysis.DirichletMeanSquare
import RiemannResearch.Analysis.FiniteOscillatoryKernel
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.OrdinateCollisionCertificate
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering the unnormalised multiplicity square by a continuous mean

Source: RH edition, Zeta ordinates and prime tuple laws, p. i.
The integration interval may drift arbitrarily. Its length alone controls
the normalized error, with an explicit constant at each fixed cutoff.
No separation, RH or simplicity premise is needed for the mean itself.
-/
noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ActualZeroCollisionCertificate
open ActualZeroOrdinate OrdinateCollisionCertificate ZeroOrdinate DirichletMeanSquare

/-- At a tie the right summand is zero by total division. -/
def gapCost (T : ℝ) : ℝ :=
  ∑ i : Copies T, ∑ j : Copies T, 2 / |copyOrdinate T j - copyOrdinate T i|

theorem mean_square_error (T A B : ℝ) :
    |(∫ u in A..B, ‖ordinateSum T u‖ ^ 2) - (B - A) * actualCollision T| ≤ gapCost T := by
  classical
  have hpoly : ordinateSum T = polynomial (fun _ => 1) (copyOrdinate T) := by
    funext u
    rw [ordinateSum, sum_eq_copies, polynomial]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [one_mul, copyOrdinate, phase, mul_comm u]
  rw [hpoly, ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub,
    integral_norm_sq_eq_gram, Complex.ofReal_mul, Complex.ofReal_natCast]
  simp only [star_one, one_mul, actualCollision, occurrenceCollision,
    Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (_root_.norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  refine (_root_.norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  by_cases he : copyOrdinate T i = copyOrdinate T j
  · simp [he, finitePhaseKernel_zero]
  · simpa [he] using norm_finitePhaseKernel_le (sub_ne_zero.mpr (Ne.symm he)) A B

/-- The signed endpoints may move with R, including asymmetric tests. -/
theorem drifting_mean (T : ℝ) (A : ℝ → ℝ) :
    Tendsto (fun R : ℝ => (∫ u in A R..A R + R, ‖ordinateSum T u‖ ^ 2) / R)
      atTop (𝓝 (actualCollision T : ℝ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
    ((tendsto_const_nhds (x := gapCost T)).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have he := mean_square_error T (A R) (A R + R)
  rw [add_sub_cancel_left] at he
  have eq (z b : ℝ) : z / R - b = (z - R * b) / R := by field_simp
  rw [Real.norm_eq_abs, eq, abs_div, abs_of_pos hR]
  exact div_le_div_of_nonneg_right he hR.le

theorem tie_limit (T : ℝ) :
    Tendsto (fun R : ℝ => (∫ u in -R..R, ‖ordinateSum T u‖ ^ 2) / (2 * R) - Ncount 0 T)
      atTop (𝓝 (∑ x ∈ actualOrdinateSupport T,
        ((actualOrdinateMultiplicity T x * (actualOrdinateMultiplicity T x - 1) : ℕ) : ℝ))) := by
  have hu : Tendsto (fun R : ℝ => 2 * R) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  have hv := ((drifting_mean T (fun x => -x / 2)).comp hu).sub
    (tendsto_const_nhds (x := (Ncount 0 T : ℝ)))
  rw [actualCollision_eq_count_add_excess, Nat.cast_add, add_sub_cancel_left,
    Nat.cast_sum] at hv
  apply hv.congr'
  exact Eventually.of_forall (fun R => by
    simp only [Function.comp_apply, show -(2 * R) / 2 = -R by ring,
      show -R + 2 * R = R by ring])

/-- info: 'RiemannResearch.Analysis.ActualZeroCollisionCertificate.mean_square_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mean_square_error

/-- info: 'RiemannResearch.Analysis.ActualZeroCollisionCertificate.drifting_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms drifting_mean

/-- info: 'RiemannResearch.Analysis.ActualZeroCollisionCertificate.tie_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tie_limit

end RiemannResearch.Analysis.ActualZeroCollisionCertificate
