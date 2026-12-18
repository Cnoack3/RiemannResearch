import RiemannResearch.Probability.DeterminantalProcess
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Occupation noise, leakage and the single-hole marginal

Sources: the finite-mode variance, occupation laws and mixed Parseval
tower papers, RH editions, p. i. These statements only use finite
moments and masses. Trace-class approximations, a determinantal law
and its compression identity require separate evidence.
-/
noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.ParetoOccupation
variable {ι : Type*}

def noise (I : Finset ι) (θ m : ι → ℝ) : ℝ := ∑ j ∈ I, θ j * (1 - θ j) * m j

/-- The two traces determine the decomposition exactly. -/
theorem variance_split (I : Finset ι) (θ m : ι → ℝ) (square : ℝ) :
    (∑ j ∈ I, θ j * m j) - square =
      noise I θ m + ((∑ j ∈ I, θ j ^ 2 * m j) - square) := by
  unfold noise
  rw [← add_sub_assoc, ← Finset.sum_add_distrib]
  exact congrArg (· - square) (Finset.sum_congr rfl fun _ _ => by ring)

/-- A sharp lower bound for *any* collection of non-saturated modes. -/
theorem noise_floor {I J : Finset ι} (hs : J ⊆ I) {θ m : ι → ℝ}
    (ht : ∀ j ∈ I, θ j ∈ Set.Icc (0 : ℝ) 1) (hm : ∀ j ∈ I, 0 ≤ m j)
    {ε : ℝ} (he : ∀ j ∈ J, θ j ≤ 1 - ε) :
    ε * (∑ j ∈ J, θ j * m j) ≤ noise I θ m := by
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs
    (f := fun j => θ j * (1 - θ j) * m j)
    (fun j hj _ => mul_nonneg (mul_nonneg (ht j hj).1 (sub_nonneg.mpr (ht j hj).2)) (hm j hj)))
  refine Finset.sum_le_sum fun j hj => ?_
  rw [← mul_assoc, mul_comm ε]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by linarith [he j hj]) (ht j (hs hj)).1) (hm j (hs hj))

/-- With positive local masses the converse to binary cancellation holds. -/
theorem noise_zero {I : Finset ι} {θ m : ι → ℝ}
    (ht : ∀ j ∈ I, θ j ∈ Set.Icc (0 : ℝ) 1) (hm : ∀ j ∈ I, 0 < m j) :
    noise I θ m = 0 ↔ ∀ j ∈ I, θ j = 0 ∨ θ j = 1 := by
  rw [noise, Finset.sum_eq_zero_iff_of_nonneg (fun j hj =>
    mul_nonneg (mul_nonneg (ht j hj).1 (sub_nonneg.mpr (ht j hj).2)) (hm j hj).le)]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  simp only [mul_eq_zero, (hm j hj).ne', or_false, sub_eq_zero, eq_comm (a := (1:ℝ))]

/-- The rank-one complement has zero two-site minors. -/
theorem one_hole_minor (u v : ℝ) :
    (u * u) * (v * v) - (u * v) * (v * u) = 0 := by ring

/-- Positions are numbered from one. -/
theorem hole_tail (n : ℕ) :
    1 - (∑ j ∈ Finset.range n, 1 / (((j : ℝ) + 1) * (j + 2))) = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih, Nat.cast_succ]
    field_simp
    ring


open RiemannResearch.Probability.DPP

/-- The probability for an actual single-hole DPP. This uses the full
inclusion determinant with all sites in the prefix. -/
theorem occupied_prefix (p : PMF ℕ)
    (hp : ∀ j : ℕ, (p j).toReal = 1 / (((j : ℝ) + 1) * (j + 2))) (n : ℕ) :
    p.toMeasure.real {k | ∀ j : Fin n, j.val ∈ ({k} : Set ℕ)ᶜ} = 1 / ((n : ℝ) + 1) := by
  let e : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hi := (singleHole_isDPP p).correlation n e
  rw [singleHoleKernel_det] at hi
  simp_rw [hp] at hi
  have he := hole_tail n
  rw [← Fin.sum_univ_eq_sum_range] at he
  exact hi.trans he

/-- info: 'RiemannResearch.Analysis.ParetoOccupation.variance_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms variance_split

/-- info: 'RiemannResearch.Analysis.ParetoOccupation.noise_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms noise_floor

/-- info: 'RiemannResearch.Analysis.ParetoOccupation.noise_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms noise_zero

/-- info: 'RiemannResearch.Analysis.ParetoOccupation.occupied_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms occupied_prefix

end RiemannResearch.Analysis.ParetoOccupation
