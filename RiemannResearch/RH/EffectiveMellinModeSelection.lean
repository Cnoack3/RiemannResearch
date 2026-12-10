import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import RiemannResearch.Analysis.EffectiveLogarithmicSelection
import RiemannResearch.RH.MellinSpectralLocalMass

/-!
# Explicit finite selection for the actual arithmetic Mellin modes

Source: spectral-projection formalization agenda, target (E1), applied to the
existing exact diagonal identity and the proved logarithmic diagonal bound.
The result gives a finite index cap without numerical sampling.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace RiemannResearch.RH.Pareto.MellinSpectralMass

open RiemannResearch.RH.Pareto.MellinFrequency
open RiemannResearch.Analysis.EffectiveLogarithmicSelection

/-- Exact finite local mass: all selected summands are retained. -/
theorem localMellinModeMass_prefix_eq_integral (I : Set ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, localMellinModeMass I j) =
      ∫ t in I, (kernel n t t).re ∂frequencyMeasure := by
  have hi (j : ℕ) : Integrable (fun t => ‖modeFeature j t‖ ^ 2) frequencyMeasure :=
    (memLp_two_iff_integrable_sq_norm
      (modeFeature_continuous j).measurable.aestronglyMeasurable).mp (modeFeature_memLp j)
  induction n with
  | zero => simp [diagonal_eq_sum_norm_sq]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp_rw [diagonal_succ_add_mode]
    exact (integral_add (diagonal_integrable n).integrableOn (hi n).integrableOn).symm

theorem localMellinModeMass_prefix_log_upper (I : Set ℝ)
    [IsFiniteMeasure (frequencyMeasure.restrict I)] (n : ℕ) :
    (∑ j ∈ Finset.range n, localMellinModeMass I j) ≤
      frequencyMeasure.real I * (4 * Real.log ((n : ℝ) + 1) + 256) := by
  rw [localMellinModeMass_prefix_eq_integral I n]
  calc
    _ ≤ ∫ _ in I, 4 * Real.log ((n : ℝ) + 1) + 256 ∂frequencyMeasure :=
      integral_mono (diagonal_integrable n).integrableOn (integrable_const _)
        (legal_diagonal_log_upper_four n)
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

/-- A finite bound for finding the next actual Mellin mode of local mass at
most eps; the observation window enters through its exact measure. -/
theorem localMellinModeMass_small_before (I : Set ℝ)
    [IsFiniteMeasure (frequencyMeasure.restrict I)]
    (eps : ℝ) (heps : 0 < eps) (L n : ℕ)
    (hn : 1 ≤ n) (hLn : 2 * L ≤ n)
    (hquad : (16 * frequencyMeasure.real I / eps) ^ 2 ≤ (n : ℝ))
    (hlinear : 1024 * frequencyMeasure.real I / eps ≤ (n : ℝ)) :
    ∃ j : ℕ, L ≤ j ∧ j < n ∧ localMellinModeMass I j ≤ eps := by
  exact small_mode_in_explicit_interval (localMellinModeMass I)
    (fun j => integral_nonneg (fun _ => sq_nonneg _))
    (frequencyMeasure.real I) eps ENNReal.toReal_nonneg heps
    L n hn hLn hquad hlinear (localMellinModeMass_prefix_log_upper I n)

/-- A convenient version using any certified upper bound for the window mass. -/
theorem localMellinModeMass_small_before_of_measure_le (I : Set ℝ)
    [IsFiniteMeasure (frequencyMeasure.restrict I)]
    (k eps : ℝ) (hk : 0 ≤ k) (heps : 0 < eps)
    (hI : frequencyMeasure.real I ≤ k) (L n : ℕ)
    (hn : 1 ≤ n) (hLn : 2 * L ≤ n)
    (hquad : (16 * k / eps) ^ 2 ≤ (n : ℝ))
    (hlinear : 1024 * k / eps ≤ (n : ℝ)) :
    ∃ j : ℕ, L ≤ j ∧ j < n ∧ localMellinModeMass I j ≤ eps := by
  apply small_mode_in_explicit_interval (localMellinModeMass I)
    (fun j => integral_nonneg (fun _ => sq_nonneg _))
    k eps hk heps L n hn hLn hquad hlinear
  have hlog : 0 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact (localMellinModeMass_prefix_log_upper I n).trans
    (mul_le_mul_of_nonneg_right hI (by positivity))

private theorem angular_box_real (k : ℕ) :
    frequencyMeasure.real (Set.Icc (-(k : ℝ)) (k : ℝ)) = (k : ℝ) / Real.pi := by
  rw [Measure.real, frequencyMeasure, Measure.smul_apply, smul_eq_mul, Real.volume_Icc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (2 * Real.pi)),
    ENNReal.toReal_ofReal (show 0 ≤ (k : ℝ) - -(k : ℝ) by
      rw [sub_neg_eq_add]
      positivity)]
  field_simp [Real.pi_ne_zero]; ring

/-- The explicit search interval for the actual Mellin mode masses on [-k,k]. -/
theorem localMellinModeMass_small_in_box (k L n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hn : 0 < n) (hL : 2 * L ≤ n)
    (hquad : (16 * (k : ℝ) / ε) ^ 2 ≤ (n : ℝ))
    (hlinear : 1024 * (k : ℝ) / ε ≤ (n : ℝ)) :
    ∃ j, L ≤ j ∧ j < n ∧
      localMellinModeMass (Set.Icc (-(k : ℝ)) (k : ℝ)) j ≤ ε := by
  let I := Set.Icc (-(k : ℝ)) (k : ℝ)
  let : IsFiniteMeasure (frequencyMeasure.restrict I) := by
    apply isFiniteMeasure_restrict.2
    simp only [I, frequencyMeasure, Measure.smul_apply, smul_eq_mul, Real.volume_Icc]
    finiteness
  have hmeasure : frequencyMeasure.real I ≤ (k : ℝ) := by
    rw [show frequencyMeasure.real I = (k : ℝ) / Real.pi from angular_box_real k]
    exact div_le_self (Nat.cast_nonneg _) (by linarith [Real.two_le_pi])
  exact localMellinModeMass_small_before_of_measure_le I (k : ℝ) ε (Nat.cast_nonneg k)
    hε hmeasure L n hn hL hquad hlinear

/-- An explicit integer endpoint satisfying all four real and integer thresholds. -/
noncomputable def localMellinModeSearchEnd (k L : ℕ) (ε : ℝ) : ℕ :=
  max 1 (max (2 * L)
    (max ⌈(16 * (k : ℝ) / ε) ^ 2⌉₊ ⌈1024 * (k : ℝ) / ε⌉₊))

/-- The interval stays finite with a strict margin below the requested tolerance. -/
theorem localMellinModeMass_strictly_small (k L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j, L ≤ j ∧ j < localMellinModeSearchEnd k L (ε / 2) ∧
      localMellinModeMass (Set.Icc (-(k : ℝ)) (k : ℝ)) j < ε := by
  let n := localMellinModeSearchEnd k L (ε / 2)
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < (1 : ℕ)) (le_max_left _ _)
  have hL : 2 * L ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hquad : ⌈(16 * (k : ℝ) / (ε / 2)) ^ 2⌉₊ ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hlinear : ⌈1024 * (k : ℝ) / (ε / 2)⌉₊ ≤ n :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨j, hj, hjn, hm⟩ := localMellinModeMass_small_in_box k L n
    (show 0 < ε / 2 by positivity) hn hL
    ((Nat.le_ceil _).trans (by exact_mod_cast hquad))
    ((Nat.le_ceil _).trans (by exact_mod_cast hlinear))
  exact ⟨j, hj, hjn, hm.trans_lt (by linarith)⟩

end RiemannResearch.RH.Pareto.MellinSpectralMass
