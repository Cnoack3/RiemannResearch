import RiemannResearch.RH.ParetoWeights
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.LinearCombination

/-!
# Optimal transport of reflected Pareto rows onto the critical line

Source: the Pareto law comparison in the project's GUE and Zeta Ordinates site.
Couplings are arbitrary nonnegative matrices with unit row and column sums.
This is the counting-mass form of the empirical transport linear program.
Dividing by the number of labels gives probability mass. Repeated feature
vectors are allowed; lifting a coupling of atoms uniformly over each pair
of fibers gives an equivalent coupling of labels.

The squared cost is the entire Pareto series. Extended nonnegative sums avoid
silently assigning zero to a divergent series. The diagonal optimization
and the angular remainder are valid without a tail hypothesis.
-/

noncomputable section
open scoped BigOperators ENNReal
namespace RiemannResearch.RH.Pareto.ReflectedTransport
open RiemannResearch.Analysis

/-- The exact angular remainder in a coordinate of a radially weighted phase. -/
theorem phase_cost_identity (a : ℝ) {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖(a : ℂ) * z - w‖ ^ 2 = (a - 1)^2 + a * ‖z - w‖ ^ 2 := by
  have hz' := Complex.sq_norm z
  have hw' := Complex.sq_norm w
  rw [hz, Complex.normSq_apply] at hz'
  rw [hw, Complex.normSq_apply] at hw'
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  linear_combination -(a^2-a)*hz' - (1-a)*hw'

/-- Cumulative full-coordinate cost of moving one amplitude radially to one. -/
def radialCost (a : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' n, ENNReal.ofReal (paretoWeight n * (a n - 1)^2)

/-- Squared complex Pareto cost for arbitrary destination phases. -/
def transportCost (a : ℕ → ℝ) (z w : ℕ → ℂ) : ℝ≥0∞ :=
  ∑' n, ENNReal.ofReal (paretoWeight n * ‖(a n : ℂ) * z n - w n‖^2)

theorem transportCost_eq_radial_add (a : ℕ → ℝ) (z w : ℕ → ℂ)
    (ha : ∀ n, 0 ≤ a n) (hz : ∀ n, ‖z n‖ = 1) (hw : ∀ n, ‖w n‖ = 1) :
    transportCost a z w = radialCost a +
      ∑' n, ENNReal.ofReal (paretoWeight n * (a n * ‖z n - w n‖^2)) := by
  unfold transportCost radialCost
  simp_rw [phase_cost_identity (a _) (hz _) (hw _), mul_add,
    ENNReal.ofReal_add (mul_nonneg (paretoWeight_pos _).le (sq_nonneg _))
      (mul_nonneg (paretoWeight_pos _).le (mul_nonneg (ha _) (sq_nonneg _)))]
  exact ENNReal.tsum_add

/-- Full Pareto coordinate-wise radial = angularly aligned transport. -/
theorem transportCost_self (a : ℕ → ℝ) (z : ℕ → ℂ)
    (ha : ∀ n, 0 ≤ a n) (hz : ∀ n, ‖z n‖ = 1) :
    transportCost a z z = radialCost a := by
  simp [transportCost_eq_radial_add a z z ha hz hz]

/-- Label couplings at counting mass. Divide entries by cardinality to get
    the ordinary uniform empirical probability marginals. -/
structure Coupling (ι : Type*) [Fintype ι] where
  mass : ι → ι → ℝ≥0∞
  row : ∀ i, ∑ j, mass i j = 1
  column : ∀ j, ∑ i, mass i j = 1

variable {ι : Type*} [Fintype ι]

/-- The coupling carried by the same occurrence label. -/
def diagonal (ι : Type*) [Fintype ι] [DecidableEq ι] : Coupling ι where
  mass i j := if i = j then 1 else 0
  row i := by simp
  column j := by simp

def couplingCost (a : ι → ℕ → ℝ) (z : ι → ℕ → ℂ) (π : Coupling ι) : ℝ≥0∞ :=
  ∑ i, ∑ j, π.mass i j * transportCost (a i) (z i) (z j)

theorem radialSum_le_couplingCost (a : ι → ℕ → ℝ) (z : ι → ℕ → ℂ)
    (ha : ∀ i n, 0 ≤ a i n) (hz : ∀ i n, ‖z i n‖ = 1) (π : Coupling ι) :
    ∑ i, radialCost (a i) ≤ couplingCost a z π := by
  unfold couplingCost
  apply Finset.sum_le_sum
  intro i _
  calc
    radialCost (a i) = ∑ j, π.mass i j * radialCost (a i) := by rw [← Finset.sum_mul, π.row, one_mul]
    _ ≤ ∑ j, π.mass i j * transportCost (a i) (z i) (z j) := by
      apply Finset.sum_le_sum
      intro j _
      gcongr
      rw [transportCost_eq_radial_add _ _ _ (ha i) (hz i) (hz j)]
      exact le_self_add

theorem diagonal_couplingCost [DecidableEq ι] (a : ι → ℕ → ℝ) (z : ι → ℕ → ℂ)
    (ha : ∀ i n, 0 ≤ a i n) (hz : ∀ i n, ‖z i n‖ = 1) :
    couplingCost a z (diagonal ι) = ∑ i, radialCost (a i) := by
  unfold couplingCost
  apply Finset.sum_congr rfl
  intro i _
  simp [diagonal, ite_mul, transportCost_self _ _ (ha i) (hz i)]

/-- Infimum over all empirical couplings, attained by the diagonal. -/
theorem iInf_couplingCost_eq (a : ι → ℕ → ℝ) (z : ι → ℕ → ℂ)
    (ha : ∀ i n, 0 ≤ a i n) (hz : ∀ i n, ‖z i n‖ = 1) :
    (⨅ π : Coupling ι, couplingCost a z π) = ∑ i, radialCost (a i) := by
  classical
  apply le_antisymm
  · exact (iInf_le _ (diagonal ι)).trans_eq (diagonal_couplingCost a z ha hz)
  · exact le_iInf (radialSum_le_couplingCost a z ha hz)

/-- Integer n represents physical site n+1. The even amplitude is precisely the
    reflection multiplier in ActualZeroOrdinate.landauSum_eq_cosh. -/
def rootAmplitude (ρ : ℂ) (n : ℕ) : ℝ :=
  Real.cosh (Real.log ((n : ℝ)+1) * (ρ.re - 1/2))

def rootPhase (ρ : ℂ) (n : ℕ) : ℂ :=
  ZeroOrdinate.phase (Real.log ((n : ℝ)+1)) ρ.im

def actualCumulativeCost (T : ℝ) : ℝ≥0∞ :=
  ∑ i : ActualZeroOrdinate.Copies T, radialCost (rootAmplitude i.1.1)

theorem actual_iInf_couplingCost_eq (T : ℝ) :
    (⨅ π : Coupling (ActualZeroOrdinate.Copies T),
      couplingCost (fun i => rootAmplitude i.1.1) (fun i => rootPhase i.1.1) π)
      = actualCumulativeCost T :=
  iInf_couplingCost_eq _ _ (fun _ _ => (Real.cosh_pos _).le)
    (fun _ _ => ZeroOrdinate.phase_norm _ _)

end RiemannResearch.RH.Pareto.ReflectedTransport
