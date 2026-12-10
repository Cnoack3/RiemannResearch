import RiemannResearch.Analysis.AtomSpanReweighting
import RiemannResearch.RH.ResidueOrthonormalCoordinates
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive occupations preserve the actual arithmetic mode space

Source: user-provided sparse Pareto Mellin DPP discussion, 9 December 2026.
This module formalizes positive reweighting of the actual conductor-ordered
Gram--Schmidt modes, exact occupation-loss identities, and a prefix-retaining
regularization of the Parseval criterion. The final RH implication invokes
the existing mode-Parseval theorem. No continuum DPP existence or Brownian
limit is asserted here.
-/

noncomputable section
open Filter
open scoped BigOperators Topology

namespace RiemannResearch.RH.Pareto.PositiveOccupations

open CoefficientStabilization
open RiemannResearch.Analysis.ExhaustiveWalk

/-- The square root is the feature weight; the occupation itself is `θ j`. -/
def weightedMode (θ : ℕ → ℝ) (j : ℕ) : ThresholdHilbert :=
  Real.sqrt (θ j) • residueMode j

theorem weightedMode_recovery (θ : ℕ → ℝ) (hθ : ∀ j, 0 < θ j) (j : ℕ) :
    (Real.sqrt (θ j))⁻¹ • weightedMode θ j = residueMode j := by
  rw [weightedMode, smul_smul, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hθ j))),
    one_smul]

theorem weightedMode_span (θ : ℕ → ℝ) (hθ : ∀ j, 0 < θ j) :
    Submodule.span ℝ (Set.range (weightedMode θ)) =
      Submodule.span ℝ (Set.range residueMode) := by
  exact RiemannResearch.Analysis.AtomSpanReweighting.span_range_smul_eq
    residueMode (fun j => Real.sqrt (θ j))
    (fun j => ne_of_gt (Real.sqrt_pos.mpr (hθ j)))

theorem weightedMode_closedSpace (θ : ℕ → ℝ) (hθ : ∀ j, 0 < θ j) :
    dictionaryClosure (weightedMode θ) = closedSpace := by
  rw [dictionaryClosure, weightedMode_span θ hθ]
  exact residueMode_closedSpace

/-- No labeled finite arithmetic combination is lost by positive occupation. -/
theorem finite_weightedMode_recovery (θ a : ℕ → ℝ) (hθ : ∀ j, 0 < θ j)
    (s : Finset ℕ) :
    (∑ j ∈ s, (a j / Real.sqrt (θ j)) • weightedMode θ j) =
      ∑ j ∈ s, a j • residueMode j := by
  apply Finset.sum_congr rfl
  intro j hj
  rw [weightedMode, smul_smul, div_mul_cancel₀ _
    (ne_of_gt (Real.sqrt_pos.mpr (hθ j)))]

/-- All modes have positive weight. The first `N` modes have occupation one. -/
def prefixGeometricOccupation (N j : ℕ) : ℝ := (1 / 2 : ℝ) ^ (j - N)

theorem prefixGeometricOccupation_pos (N j : ℕ) :
    0 < prefixGeometricOccupation N j := by
  unfold prefixGeometricOccupation
  positivity

theorem prefixGeometricOccupation_le_one (N j : ℕ) :
    prefixGeometricOccupation N j ≤ 1 := by
  exact pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)

theorem prefixGeometricOccupation_head (N j : ℕ) (hj : j < N) :
    prefixGeometricOccupation N j = 1 := by
  simp [prefixGeometricOccupation, Nat.sub_eq_zero_of_le (Nat.le_of_lt hj)]

theorem prefixGeometricOccupation_summable (N : ℕ) :
    Summable (prefixGeometricOccupation N) := by
  apply (summable_nat_add_iff N).mp
  simpa [prefixGeometricOccupation] using summable_geometric_two

theorem prefixGeometricOccupation_hasSum (N : ℕ) :
    HasSum (prefixGeometricOccupation N) ((N : ℝ) + 2) := by
  have hh : (∑ j ∈ Finset.range N, prefixGeometricOccupation N j) = (N : ℝ) := by
    calc
      _ = ∑ _j ∈ Finset.range N, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact prefixGeometricOccupation_head N j (Finset.mem_range.mp hj)
      _ = _ := by simp
  apply (hasSum_nat_add_iff' (f := prefixGeometricOccupation N)
    (g := (N : ℝ) + 2) N).mp
  rw [hh]
  simpa [prefixGeometricOccupation] using hasSum_geometric_two

/-- The coefficient energy seen by an occupation sequence. -/
def detectedEnergy (θ : ℕ → ℝ) (f : ThresholdHilbert) : ℝ :=
  ∑' j, θ j * (inner ℝ (residueMode j) f) ^ 2

theorem coefficient_sq_summable (f : ThresholdHilbert) :
    Summable (fun j => (inner ℝ (residueMode j) f) ^ 2) := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    Orthonormal.inner_products_summable f residueMode_orthonormal

theorem detectedEnergy_summable (θ : ℕ → ℝ)
    (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) (f : ThresholdHilbert) :
    Summable (fun j => θ j * (inner ℝ (residueMode j) f) ^ 2) := by
  apply Summable.of_nonneg_of_le
    (fun j => mul_nonneg (hθ0 j) (sq_nonneg _))
    (fun j => ?_) (coefficient_sq_summable f)
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (hθ1 j) (sq_nonneg (inner ℝ (residueMode j) f))

/-- Strictly positive occupations preserve every mode-detection nullspace. -/
theorem detectedEnergy_eq_zero_iff (θ : ℕ → ℝ)
    (hθ0 : ∀ j, 0 < θ j) (hθ1 : ∀ j, θ j ≤ 1) (f : ThresholdHilbert) :
    detectedEnergy θ f = 0 ↔ ∀ j, inner ℝ (residueMode j) f = 0 := by
  constructor
  · intro hz j
    have hs := detectedEnergy_summable θ (fun j => (hθ0 j).le) hθ1 f
    have hj := hs.le_tsum j (fun k _ => mul_nonneg (hθ0 k).le (sq_nonneg _))
    change θ j * (inner ℝ (residueMode j) f) ^ 2 ≤ detectedEnergy θ f at hj
    rw [hz] at hj
    have he : θ j * (inner ℝ (residueMode j) f) ^ 2 = 0 :=
      le_antisymm hj (mul_nonneg (hθ0 j).le (sq_nonneg _))
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left (ne_of_gt (hθ0 j)))
  · intro hz
    simp only [detectedEnergy, hz, zero_pow (by decide : 2 ≠ 0), mul_zero, tsum_zero]

def constantEnergy (θ : ℕ → ℝ) : ℝ := ∑' j, θ j * (modeAlpha j) ^ 2

theorem constantEnergy_summable (θ : ℕ → ℝ)
    (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) :
    Summable (fun j => θ j * (modeAlpha j) ^ 2) := by
  exact detectedEnergy_summable θ hθ0 hθ1 hilbertOne

theorem constantEnergy_le (θ : ℕ → ℝ)
    (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) :
    constantEnergy θ ≤ 1 - limitEnergy := by
  rw [← modeAlpha_sq_tsum]
  apply Summable.tsum_le_tsum _ (constantEnergy_summable θ hθ0 hθ1)
    modeAlpha_sq_hasSum.summable
  intro j
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (hθ1 j) (sq_nonneg (modeAlpha j))

/-- The defect consists of the original residual energy plus the exact
occupation loss. It is not identified with the original residual alone. -/
theorem constantEnergy_defect (θ : ℕ → ℝ)
    (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) :
    1 - constantEnergy θ = limitEnergy + ∑' j, (1 - θ j) * (modeAlpha j) ^ 2 := by
  have hs := constantEnergy_summable θ hθ0 hθ1
  have he : (∑' j, (1 - θ j) * (modeAlpha j) ^ 2) =
      (∑' j, (modeAlpha j) ^ 2) - constantEnergy θ := by
    calc
      _ = ∑' j, ((modeAlpha j) ^ 2 - θ j * (modeAlpha j) ^ 2) := by
        apply tsum_congr
        intro j
        ring
      _ = _ := modeAlpha_sq_hasSum.summable.tsum_sub hs
  rw [he, modeAlpha_sq_tsum]
  ring

/-- Any occupations in `[0,1]` retaining progressively longer full prefixes
recover the exact original Parseval energy. -/
theorem constantEnergy_tendsto_of_prefix (θ : ℕ → ℕ → ℝ)
    (hθ0 : ∀ N j, 0 ≤ θ N j) (hθ1 : ∀ N j, θ N j ≤ 1)
    (hhead : ∀ N j, j < N → θ N j = 1) :
    Tendsto (fun N => constantEnergy (θ N)) atTop (𝓝 (1 - limitEnergy)) := by
  have hlower (N : ℕ) :
      (∑ j ∈ Finset.range N, (modeAlpha j) ^ 2) ≤ constantEnergy (θ N) := by
    have h := Summable.sum_le_tsum (Finset.range N)
      (fun j _ => mul_nonneg (hθ0 N j) (sq_nonneg _))
      (constantEnergy_summable (θ N) (hθ0 N) (hθ1 N))
    calc
      _ = ∑ j ∈ Finset.range N, θ N j * (modeAlpha j) ^ 2 := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hhead N j (Finset.mem_range.mp hj), one_mul]
      _ ≤ _ := h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    modeAlpha_sq_hasSum.tendsto_sum_nat tendsto_const_nhds hlower
    (fun N => constantEnergy_le (θ N) (hθ0 N) (hθ1 N))

theorem prefixGeometricEnergy_tendsto :
    Tendsto (fun N => constantEnergy (prefixGeometricOccupation N))
      atTop (𝓝 (1 - limitEnergy)) :=
  constantEnergy_tendsto_of_prefix prefixGeometricOccupation
    (fun N j => (prefixGeometricOccupation_pos N j).le)
    prefixGeometricOccupation_le_one prefixGeometricOccupation_head

theorem prefixGeometric_parseval_iff :
    Tendsto (fun N => constantEnergy (prefixGeometricOccupation N)) atTop (𝓝 1) ↔
      (∑' j, (modeAlpha j) ^ 2) = 1 := by
  constructor
  · intro h
    rw [modeAlpha_sq_tsum]
    exact tendsto_nhds_unique prefixGeometricEnergy_tendsto h
  · intro h
    rw [modeAlpha_sq_tsum] at h
    simpa only [h] using prefixGeometricEnergy_tendsto

/-- Conditional research reduction: the remaining hypothesis is saturation
of the regularized energies, not the existence of the occupation sequence. -/
theorem riemannHypothesis_of_prefixGeometric_energy
    (h : Tendsto (fun N => constantEnergy (prefixGeometricOccupation N))
      atTop (𝓝 1)) : RiemannHypothesis :=
  riemannHypothesis_of_mode_parseval (prefixGeometric_parseval_iff.mp h)

end RiemannResearch.RH.Pareto.PositiveOccupations
