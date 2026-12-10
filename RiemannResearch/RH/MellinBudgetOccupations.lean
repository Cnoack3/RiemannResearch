import RiemannResearch.RH.MellinPositiveOccupations
import RiemannResearch.RH.MellinSpectralLocalMass
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp

/-!
# Explicit all-positive Mellin occupations with a uniform local budget

Source: user-provided Pareto/Brownian/Airy integration discussion,
9 December 2026. The established arithmetic prefix estimate is used to
normalize a geometric occupation of every actual mode. The resulting
weighted diagonal is at most two in angular-frequency reference measure.
This gives a summable local mass and an explicit omitted-mass bound.
These are analytic inputs for a DPP construction, not an assertion that
the continuum configuration law has already been formalized.
-/

noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology

namespace RiemannResearch.RH.Pareto.PositiveOccupations

open CoefficientStabilization MellinFrequency MellinSpectralMass

def modeEnvelopeBound (j : ℕ) : ℝ := 4 * Real.log ((j : ℝ) + 2) + 256

theorem modeEnvelopeBound_ge (j : ℕ) : 256 ≤ modeEnvelopeBound j := by
  have hlog : 0 ≤ Real.log ((j : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])
  unfold modeEnvelopeBound
  linarith

theorem modeEnvelopeBound_pos (j : ℕ) : 0 < modeEnvelopeBound j := by
  linarith [modeEnvelopeBound_ge j]

theorem modeFeature_norm_sq_le_envelope (j : ℕ) (t : ℝ) :
    ‖modeFeature j t‖ ^ 2 ≤ modeEnvelopeBound j := by
  have hsingle : ‖modeFeature j t‖ ^ 2 ≤ (kernel (j + 1) t t).re := by
    rw [diagonal_eq_sum_norm_sq]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (‖modeFeature i.val t‖))
      (Finset.mem_univ (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)))
  apply hsingle.trans
  have h := legal_diagonal_log_upper_four (j + 1) t
  norm_num [Nat.cast_add, add_assoc] at h
  exact h

/-- Every occupation is positive; no arithmetic coordinate is discarded. -/
def budgetOccupation (j : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ j / modeEnvelopeBound j

theorem budgetOccupation_pos (j : ℕ) : 0 < budgetOccupation j :=
  div_pos (by positivity) (modeEnvelopeBound_pos j)

theorem budgetOccupation_le_geometric (j : ℕ) :
    budgetOccupation j ≤ (1 / 2 : ℝ) ^ j := by
  unfold budgetOccupation
  apply (div_le_iff₀ (modeEnvelopeBound_pos j)).mpr
  have hB : 1 ≤ modeEnvelopeBound j := by linarith [modeEnvelopeBound_ge j]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hB
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j)

theorem budgetOccupation_le_one (j : ℕ) : budgetOccupation j ≤ 1 :=
  (budgetOccupation_le_geometric j).trans
    (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1))

theorem budgetOccupation_summable : Summable budgetOccupation :=
  Summable.of_nonneg_of_le (fun j => (budgetOccupation_pos j).le)
    budgetOccupation_le_geometric summable_geometric_two

theorem budget_weighted_mode_bound (j : ℕ) (t : ℝ) :
    budgetOccupation j * ‖modeFeature j t‖ ^ 2 ≤ (1 / 2 : ℝ) ^ j := by
  unfold budgetOccupation
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (modeEnvelopeBound_pos j)).mpr
  exact mul_le_mul_of_nonneg_left (modeFeature_norm_sq_le_envelope j t)
    (by positivity)

theorem budget_diagonal_summable (t : ℝ) :
    Summable (fun j => budgetOccupation j * ‖modeFeature j t‖ ^ 2) :=
  Summable.of_nonneg_of_le
    (fun j => mul_nonneg (budgetOccupation_pos j).le (sq_nonneg _))
    (fun j => budget_weighted_mode_bound j t) summable_geometric_two

def budgetDiagonal (t : ℝ) : ℝ :=
  ∑' j, budgetOccupation j * ‖modeFeature j t‖ ^ 2

theorem budgetDiagonal_nonneg (t : ℝ) : 0 ≤ budgetDiagonal t :=
  tsum_nonneg (fun j => mul_nonneg (budgetOccupation_pos j).le (sq_nonneg _))

theorem budgetDiagonal_le_two (t : ℝ) : budgetDiagonal t ≤ 2 := by
  calc
    budgetDiagonal t ≤ ∑' j, (1 / 2 : ℝ) ^ j :=
      Summable.tsum_le_tsum (fun j => budget_weighted_mode_bound j t)
        (budget_diagonal_summable t) summable_geometric_two
    _ = 2 := hasSum_geometric_two.tsum_eq

theorem localMellinModeMass_le_envelope (I : Set ℝ)
    [IsFiniteMeasure (frequencyMeasure.restrict I)] (j : ℕ) :
    localMellinModeMass I j ≤ frequencyMeasure.real I * modeEnvelopeBound j := by
  have hi : Integrable (fun t => ‖modeFeature j t‖ ^ 2) frequencyMeasure :=
    (memLp_two_iff_integrable_sq_norm
      (modeFeature_continuous j).measurable.aestronglyMeasurable).1 (modeFeature_memLp j)
  calc
    localMellinModeMass I j ≤ ∫ _ in I, modeEnvelopeBound j ∂frequencyMeasure :=
      integral_mono hi.integrableOn (integrable_const _) (modeFeature_norm_sq_le_envelope j)
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

theorem budget_local_term_le (I : Set ℝ)
    [IsFiniteMeasure (frequencyMeasure.restrict I)] (j : ℕ) :
    budgetOccupation j * localMellinModeMass I j ≤
      frequencyMeasure.real I * (1 / 2 : ℝ) ^ j := by
  calc
    _ ≤ budgetOccupation j * (frequencyMeasure.real I * modeEnvelopeBound j) :=
      mul_le_mul_of_nonneg_left (localMellinModeMass_le_envelope I j)
        (budgetOccupation_pos j).le
    _ = _ := by
      unfold budgetOccupation
      field_simp [ne_of_gt (modeEnvelopeBound_pos j)]

theorem budget_local_mass_summable (I : Set ℝ)
    [IsFiniteMeasure (frequencyMeasure.restrict I)] :
    Summable (fun j => budgetOccupation j * localMellinModeMass I j) :=
  Summable.of_nonneg_of_le
    (fun j => mul_nonneg (budgetOccupation_pos j).le
      (integral_nonneg (fun _ => sq_nonneg _)))
    (budget_local_term_le I) (summable_geometric_two.mul_left (frequencyMeasure.real I))

def budgetLocalMass (I : Set ℝ) : ℝ :=
  ∑' j, budgetOccupation j * localMellinModeMass I j

theorem budgetLocalMass_le (I : Set ℝ)
    [IsFiniteMeasure (frequencyMeasure.restrict I)] :
    budgetLocalMass I ≤ 2 * frequencyMeasure.real I := by
  calc
    _ ≤ ∑' j, frequencyMeasure.real I * (1 / 2 : ℝ) ^ j :=
      Summable.tsum_le_tsum (budget_local_term_le I) (budget_local_mass_summable I)
        (summable_geometric_two.mul_left (frequencyMeasure.real I))
    _ = frequencyMeasure.real I * 2 :=
      (hasSum_geometric_two.mul_left (frequencyMeasure.real I)).tsum_eq
    _ = _ := mul_comm _ _

theorem budgetLocalMass_tail_le (I : Set ℝ)
    [IsFiniteMeasure (frequencyMeasure.restrict I)] (N : ℕ) :
    (∑' j, budgetOccupation (j + N) * localMellinModeMass I (j + N)) ≤
      2 * frequencyMeasure.real I * (1 / 2 : ℝ) ^ N := by
  have hs := (summable_nat_add_iff N).mpr (budget_local_mass_summable I)
  have hgeo : HasSum (fun j => frequencyMeasure.real I * (1 / 2 : ℝ) ^ (j + N))
      (frequencyMeasure.real I * (2 * (1 / 2 : ℝ) ^ N)) := by
    simpa only [pow_add] using
      (hasSum_geometric_two.mul_right ((1 / 2 : ℝ) ^ N)).mul_left
        (frequencyMeasure.real I)
  calc
    _ ≤ ∑' j, frequencyMeasure.real I * (1 / 2 : ℝ) ^ (j + N) :=
      Summable.tsum_le_tsum (fun j => budget_local_term_le I (j + N)) hs hgeo.summable
    _ = frequencyMeasure.real I * (2 * (1 / 2 : ℝ) ^ N) := hgeo.tsum_eq
    _ = _ := by ring

theorem budget_weightedMode_closedSpace :
    RiemannResearch.Analysis.ExhaustiveWalk.dictionaryClosure
      (weightedMode budgetOccupation) = closedSpace :=
  weightedMode_closedSpace budgetOccupation budgetOccupation_pos

/-- Native windows whose angular-frequency measure tends to zero have
vanishing mass for this fixed regularization, uniformly in their centers. -/
theorem budgetLocalMass_tendsto_zero (I : ℕ → Set ℝ)
    (hfinite : ∀ n, IsFiniteMeasure (frequencyMeasure.restrict (I n)))
    (hsize : Tendsto (fun n => frequencyMeasure.real (I n)) atTop (𝓝 0)) :
    Tendsto (fun n => budgetLocalMass (I n)) atTop (𝓝 0) := by
  have hupper : Tendsto (fun n => 2 * frequencyMeasure.real (I n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hsize.const_mul 2
  apply squeeze_zero
    (fun n => tsum_nonneg (fun j => mul_nonneg (budgetOccupation_pos j).le
      (integral_nonneg (fun _ => sq_nonneg _))))
    (fun n => ?_) hupper
  let _ := hfinite n
  exact budgetLocalMass_le (I n)

end RiemannResearch.RH.Pareto.PositiveOccupations
