import RiemannResearch.RH.MellinBudgetOccupations
import RiemannResearch.RH.MellinHarmonicOccupations
import Mathlib.Tactic.FieldSimp

/-!
# Complete unit prefixes with a uniformly controlled positive tail

Source: the user's request to integrate full Pareto coordinates with native
prime Brownian/Airy rows while retaining the RH capacity target. Every mode
below the chosen cutoff has occupation one. Every later mode has a positive
geometric occupation normalized by the proved arithmetic envelope bound.
The local diagonal is at most `4 * log (N+1) + 258`, and the regularized
constant energies recover precisely the original Parseval energy.
-/

noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology

namespace RiemannResearch.RH.Pareto.PositiveOccupations
open CoefficientStabilization MellinFrequency MellinSpectralMass
open RiemannResearch.Analysis

def prefixBudgetOccupation (N j : ℕ) : ℝ :=
  if j < N then 1 else (1 / 2 : ℝ) ^ (j - N) / modeEnvelopeBound j

theorem prefixBudgetOccupation_pos (N j : ℕ) : 0 < prefixBudgetOccupation N j := by
  unfold prefixBudgetOccupation
  split_ifs
  · norm_num
  · exact div_pos (by positivity) (modeEnvelopeBound_pos j)

theorem prefixBudgetOccupation_le_one (N j : ℕ) : prefixBudgetOccupation N j ≤ 1 := by
  unfold prefixBudgetOccupation
  split_ifs
  · exact le_rfl
  · apply (div_le_one (modeEnvelopeBound_pos j)).mpr
    exact (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans (by linarith [modeEnvelopeBound_ge j])

theorem prefixBudgetOccupation_head (N j : ℕ) (hj : j < N) :
    prefixBudgetOccupation N j = 1 := by simp [prefixBudgetOccupation, hj]

theorem prefixBudgetOccupation_tail (N j : ℕ) :
    prefixBudgetOccupation N (j + N) = (1 / 2 : ℝ) ^ j / modeEnvelopeBound (j + N) := by
  simp [prefixBudgetOccupation, Nat.not_lt.mpr (Nat.le_add_left N j)]

theorem prefixBudget_tail_term_le (N : ℕ) (a : ℕ → ℝ) (C : ℝ)
    (hbound : ∀ j, a j ≤ C * modeEnvelopeBound j) (j : ℕ) :
    prefixBudgetOccupation N (j + N) * a (j + N) ≤ C * (1 / 2 : ℝ) ^ j := by
  calc
    _ ≤ prefixBudgetOccupation N (j + N) * (C * modeEnvelopeBound (j + N)) :=
      mul_le_mul_of_nonneg_left (hbound (j + N)) (prefixBudgetOccupation_pos N (j + N)).le
    _ = _ := by
      rw [prefixBudgetOccupation_tail]
      field_simp [(modeEnvelopeBound_pos (j + N)).ne']

theorem prefixBudget_tail (N : ℕ) (a : ℕ → ℝ) (C : ℝ)
    (ha : ∀ j, 0 ≤ a j) (hbound : ∀ j, a j ≤ C * modeEnvelopeBound j) :
    Summable (fun j => prefixBudgetOccupation N (j + N) * a (j + N)) ∧
      (∑' j, prefixBudgetOccupation N (j + N) * a (j + N)) ≤ 2 * C := by
  have hs := Summable.of_nonneg_of_le
    (fun j => mul_nonneg (prefixBudgetOccupation_pos N (j + N)).le (ha (j + N)))
    (prefixBudget_tail_term_le N a C hbound) (summable_geometric_two.mul_left C)
  refine ⟨hs, ?_⟩
  calc
    _ ≤ ∑' j, C * (1 / 2 : ℝ) ^ j :=
      hs.tsum_le_tsum (prefixBudget_tail_term_le N a C hbound)
        (summable_geometric_two.mul_left C)
    _ = C * 2 := (hasSum_geometric_two.mul_left C).tsum_eq
    _ = _ := mul_comm _ _

theorem prefixBudget_weighted_summable (N : ℕ) (a : ℕ → ℝ) (C : ℝ)
    (ha : ∀ j, 0 ≤ a j) (hbound : ∀ j, a j ≤ C * modeEnvelopeBound j) :
    Summable (fun j => prefixBudgetOccupation N j * a j) :=
  (summable_nat_add_iff N).mp (prefixBudget_tail N a C ha hbound).1

theorem prefixBudgetOccupation_summable (N : ℕ) : Summable (prefixBudgetOccupation N) := by
  simpa only [mul_one] using prefixBudget_weighted_summable N (fun _ => 1) 1
    (fun _ => zero_le_one) (fun j => by simp only [one_mul]; linarith [modeEnvelopeBound_ge j])

theorem prefixBudget_weighted_sum_le (N : ℕ) (a : ℕ → ℝ) (C : ℝ)
    (ha : ∀ j, 0 ≤ a j) (hbound : ∀ j, a j ≤ C * modeEnvelopeBound j)
    (hprefix : prefixSum a N ≤ C * (4 * Real.log ((N : ℝ) + 1) + 256)) :
    (∑' j, prefixBudgetOccupation N j * a j) ≤
      C * (4 * Real.log ((N : ℝ) + 1) + 258) := by
  have hs := prefixBudget_weighted_summable N a C ha hbound
  have he := hs.sum_add_tsum_nat_add N
  have hh : (∑ j ∈ Finset.range N, prefixBudgetOccupation N j * a j) = prefixSum a N := by
    unfold prefixSum
    apply Finset.sum_congr rfl
    intro j hj
    rw [prefixBudgetOccupation_head N j (Finset.mem_range.mp hj), one_mul]
  rw [hh] at he
  rw [← he]
  have ht := (prefixBudget_tail N a C ha hbound).2
  nlinarith

def prefixBudgetDiagonal (N : ℕ) (t : ℝ) : ℝ :=
  ∑' j, prefixBudgetOccupation N j * ‖modeFeature j t‖ ^ 2

theorem prefixBudget_diagonal_summable (N : ℕ) (t : ℝ) :
    Summable (fun j => prefixBudgetOccupation N j * ‖modeFeature j t‖ ^ 2) :=
  prefixBudget_weighted_summable N (fun j => ‖modeFeature j t‖ ^ 2) 1
    (fun _ => sq_nonneg _) (fun j => by simpa only [one_mul] using modeFeature_norm_sq_le_envelope j t)

theorem prefixBudgetDiagonal_le (N : ℕ) (t : ℝ) :
    prefixBudgetDiagonal N t ≤ 4 * Real.log ((N : ℝ) + 1) + 258 := by
  apply (prefixBudget_weighted_sum_le N (fun j => ‖modeFeature j t‖ ^ 2) 1
    (fun _ => sq_nonneg _) (fun j => by simpa only [one_mul] using modeFeature_norm_sq_le_envelope j t)
    (by rw [one_mul, mode_prefix_eq_diagonal]; exact legal_diagonal_log_upper_four N t)).trans_eq
  exact one_mul _

def prefixBudgetLocalMass (N : ℕ) (I : Set ℝ) : ℝ :=
  ∑' j, prefixBudgetOccupation N j * localMellinModeMass I j

theorem prefixBudget_local_mass_summable (N : ℕ) (I : Set ℝ)
    [IsFiniteMeasure (frequencyMeasure.restrict I)] :
    Summable (fun j => prefixBudgetOccupation N j * localMellinModeMass I j) :=
  prefixBudget_weighted_summable N (localMellinModeMass I) (frequencyMeasure.real I)
    (localMellinModeMass_nonneg I) (localMellinModeMass_le_envelope I)

theorem prefixBudgetLocalMass_le (N : ℕ) (I : Set ℝ)
    [IsFiniteMeasure (frequencyMeasure.restrict I)] :
    prefixBudgetLocalMass N I ≤ frequencyMeasure.real I *
      (4 * Real.log ((N : ℝ) + 1) + 258) := by
  apply prefixBudget_weighted_sum_le N (localMellinModeMass I) (frequencyMeasure.real I)
    (localMellinModeMass_nonneg I) (localMellinModeMass_le_envelope I)
  convert local_mode_prefix_log_bound I N using 1 <;> ring

/-- The prefix cutoff can grow, provided the actual local budget still vanishes. -/
theorem prefixBudgetLocalMass_tendsto_zero (N : ℕ → ℕ) (I : ℕ → Set ℝ)
    (hfinite : ∀ n, IsFiniteMeasure (frequencyMeasure.restrict (I n)))
    (hbudget : Tendsto (fun n => frequencyMeasure.real (I n) *
      (4 * Real.log ((N n : ℝ) + 1) + 258)) atTop (𝓝 0)) :
    Tendsto (fun n => prefixBudgetLocalMass (N n) (I n)) atTop (𝓝 0) := by
  apply squeeze_zero
    (fun n => tsum_nonneg (fun j => mul_nonneg (prefixBudgetOccupation_pos (N n) j).le
      (localMellinModeMass_nonneg (I n) j))) (fun n => ?_) hbudget
  let _ := hfinite n
  exact prefixBudgetLocalMass_le (N n) (I n)

theorem prefixBudgetEnergy_tendsto :
    Tendsto (fun N => constantEnergy (prefixBudgetOccupation N))
      atTop (𝓝 (1 - limitEnergy)) :=
  constantEnergy_tendsto_of_prefix prefixBudgetOccupation
    (fun N j => (prefixBudgetOccupation_pos N j).le)
    prefixBudgetOccupation_le_one prefixBudgetOccupation_head

theorem riemannHypothesis_of_prefixBudget_energy
    (h : Tendsto (fun N => constantEnergy (prefixBudgetOccupation N)) atTop (𝓝 1)) :
    RiemannHypothesis := by
  apply riemannHypothesis_of_mode_parseval
  rw [modeAlpha_sq_tsum]
  exact tendsto_nhds_unique prefixBudgetEnergy_tendsto h

end RiemannResearch.RH.Pareto.PositiveOccupations
