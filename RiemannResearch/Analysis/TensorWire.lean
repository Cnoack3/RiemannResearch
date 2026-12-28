import RiemannResearch.Analysis.TensorRank
import RiemannResearch.Analysis.TwinWireInteraction
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.SquareCubeMass
import RiemannResearch.Analysis.CalibratedTwins
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-!
# Shared input as a diagonal restriction of the tensor product

Source: Shared bits and the shift-two interaction, sections 1 and 2.
The two-point coefficient matrix has one basis row for each input label.
Two independent labels give a Kronecker product. Feeding the same label
to both wires restricts its rows to the diagonal. The resulting weighted
log-rank loss is exactly the common prime mass times log 2.
-/

noncomputable section
open Filter Finset
open scoped Kronecker
namespace RiemannResearch.Analysis.StationaryTensor
open TwinWireInteraction TwinPowerTransfer SquareCubeMass CalibratedTwins

section Product
variable {ι κ ι' κ' : Type*} [DecidableEq κ] [DecidableEq κ']

/-- Tensoring independent copies represents the Cartesian product of their maps. -/
theorem copy_kronecker (f : ι → κ) (g : ι' → κ') :
    copyMatrix f ⊗ₖ copyMatrix g = copyMatrix (Prod.map f g) := by
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨a,b⟩
  rw [Matrix.kronecker_apply]
  by_cases hi : f i = a <;> by_cases hj : g j = b <;>
    simp [Prod.map, hi, hj]

/-- Multiplicativity for arbitrary independent finite copy tensors. -/
theorem copy_kronecker_rank [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
    (f : ι → κ) (g : ι' → κ') :
    (copyMatrix f ⊗ₖ copyMatrix g).rank = (copyMatrix f).rank * (copyMatrix g).rank := by
  have he := Finset.prodMap_image_product f g univ univ
  rw [Finset.univ_product_univ] at he
  rw [copy_kronecker, copy_rank, copy_rank, copy_rank, he, Finset.card_product]

/-- Sharing an input restricts the rows of the tensor to the diagonal. -/
theorem copy_diagonal (f : ι → κ) (g : ι → κ') :
    (copyMatrix f ⊗ₖ copyMatrix g).submatrix (fun i : ι => (i, i)) id =
      copyMatrix (fun i => (f i,g i)) := by
  rw [copy_kronecker] <;> rfl

end Product

def wireMatrix (q p : ℕ) : Matrix Bool Bool (ZMod 2) := copyMatrix (wire q p)

def independentMatrix (q r p : ℕ) : Matrix (Bool × Bool) (Bool × Bool) (ZMod 2) :=
  wireMatrix q p ⊗ₖ wireMatrix r p

def jointMatrix (q r p : ℕ) : Matrix Bool (Bool × Bool) (ZMod 2) :=
  (independentMatrix q r p).submatrix (fun x => (x, x)) id

private theorem univ_bits : (univ : Finset Bool) = bits := by
  ext x
  cases x <;> simp [bits]

theorem single_rank (q p : ℕ) : (wireMatrix q p).rank = singleSize q p := by
  rw [wireMatrix, copy_rank, univ_bits, singleSize]

theorem joint_wire_rank (q r p : ℕ) : (jointMatrix q r p).rank = jointSize q r p := by
  unfold jointMatrix independentMatrix wireMatrix
  rw [copy_diagonal, copy_rank, univ_bits, jointSize]

theorem independent_rank (q r p : ℕ) :
    (independentMatrix q r p).rank = (wireMatrix q p).rank * (wireMatrix r p).rank :=
  copy_kronecker_rank (wire q p) (wire r p)

private theorem single_rank_ne (q p : ℕ) : ((wireMatrix q p).rank : ℝ) ≠ 0 := by
  rw [single_rank, (sizes q q p).1]
  split <;> norm_num

theorem independent_log_add (q r p : ℕ) :
    Real.log (independentMatrix q r p).rank =
      Real.log (wireMatrix q p).rank + Real.log (wireMatrix r p).rank := by
  rw [independent_rank, Nat.cast_mul, Real.log_mul (single_rank_ne q p) (single_rank_ne r p)]

/-- Exactly the common active coordinates lose one bit under diagonal restriction. -/
theorem pointwise_log_loss (q r p : ℕ) :
    Real.log (independentMatrix q r p).rank - Real.log (jointMatrix q r p).rank =
      if active (q * r) p then Real.log 2 else 0 := by
  rw [independent_log_add, single_rank, single_rank, joint_wire_rank,
    (sizes q r p).1, (sizes r q p).1, (sizes q r p).2]
  by_cases hq : active q p <;> by_cases hr : active r p <;>
    simp [active_mul, hq, hr]

def rankJ (X q : ℕ) : ℝ :=
  ∑ p ∈ block X, Real.log (wireMatrix q p).rank * Real.log p

def rankJoint (X q r : ℕ) : ℝ :=
  ∑ p ∈ block X, Real.log (jointMatrix q r p).rank * Real.log p

def rankIndependent (X q r : ℕ) : ℝ :=
  ∑ p ∈ block X, Real.log (independentMatrix q r p).rank * Real.log p

theorem rankJ_eq (X q : ℕ) : rankJ X q = J X q := by
  simp only [rankJ, single_rank, J]

theorem rankJoint_eq (X q r : ℕ) : rankJoint X q r = joint X q r := by
  simp only [rankJoint, joint_wire_rank, joint]

theorem independent_add (X q r : ℕ) :
    rankIndependent X q r = rankJ X q + rankJ X r := by
  simp only [rankIndependent, rankJ, independent_log_add, add_mul, Finset.sum_add_distrib]

theorem independent_zero (X q r : ℕ) :
    rankJ X q + rankJ X r - rankIndependent X q r = 0 := by
  rw [independent_add, sub_self]

/-- Rank interaction for arbitrary moduli, including noncoprime moduli. -/
theorem rank_interaction (X q r : ℕ) :
    rankJ X q + rankJ X r - rankJoint X q r = Real.log 2 * primeMass X (q * r) := by
  rw [rankJ_eq, rankJ_eq, rankJoint_eq, interaction]

/-- Two distinct omissions recover the entire weighted twin mass. -/
theorem rank_full_interaction {X a b : ℕ} (hx : 3 ≤ X) (hab : a ≠ b) :
    rankJ X (withoutTest X a) + rankJ X (withoutTest X b) -
      rankJoint X (withoutTest X a) (withoutTest X b) = Real.log 2 * mass X (full X) := by
  rw [rankJ_eq, rankJ_eq, rankJoint_eq, full_interaction hx hab]

/-- Equivalently compare a product tensor with its diagonal restriction. -/
theorem full_tensor_loss {X a b : ℕ} (hx : 3 ≤ X) (hab : a ≠ b) :
    rankIndependent X (withoutTest X a) (withoutTest X b) -
      rankJoint X (withoutTest X a) (withoutTest X b) = Real.log 2 * mass X (full X) := by
  rw [independent_add, rank_full_interaction hx hab]

/-- The remaining cofinal strictness assertion is exactly the twin-prime question. -/
theorem tensor_cofinal {a b : ℕ} (hab : a ≠ b) :
    (∃ᶠ X : ℕ in atTop, rankJoint X (withoutTest X a) (withoutTest X b) <
      rankIndependent X (withoutTest X a) (withoutTest X b)) ↔ Twins := by
  simpa only [independent_add, rankJ_eq, rankJoint_eq, TwinWireInteraction.strict] using
    TwinWireInteraction.cofinal hab

end RiemannResearch.Analysis.StationaryTensor
