import RiemannResearch.RH.FiniteResidueTrialTail

/-!
# A finite dual lower bound for reflected residue tests

Complete a square at each off-target site. A signed functional with prescribed
residue moments cancels the linear target term. The remaining constant is a
lower bound for the excess of energy over the reflected threshold.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.RH.Pareto

theorem finite_reflected_dual_identity (I : Finset ℕ) (k : ℕ) (z f : ℕ → ℝ)
    (hk : k ∉ I) (hpos : ∀ j ∈ I, 0 < j)
    (hz : ∑ j ∈ I, z j * f j = -(2 * positiveWeight k) * f k) :
    (∑ j ∈ insert k I, positiveWeight j * (1 - f j) ^ 2) =
      positiveWeight k * (1 + f k) ^ 2 +
        (∑ j ∈ I, (2 * z j - ((j : ℝ) * (j + 1)) * (z j) ^ 2)) +
        ∑ j ∈ I, positiveWeight j * (1 - f j - ((j : ℝ) * (j + 1)) * z j) ^ 2 := by
  let gain (j : ℕ) := 2 * z j - ((j : ℝ) * (j + 1)) * (z j) ^ 2
  let rem (j : ℕ) := positiveWeight j * (1 - f j - ((j : ℝ) * (j + 1)) * z j) ^ 2
  have term (j : ℕ) (hj : j ∈ I) :
      positiveWeight j * (1 - f j) ^ 2 = gain j - 2 * (z j * f j) + rem j := by
    have hj' : 0 < (j : ℝ) := by exact_mod_cast hpos j hj
    have hj₁ : (j : ℝ) + 1 ≠ 0 := by positivity
    dsimp [gain, rem, positiveWeight]
    field_simp [hj'.ne', hj₁]
    <;> ring
  have he := Finset.sum_congr rfl term
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hz] at he
  rw [Finset.sum_insert hk, he]
  change _ = positiveWeight k * (1 + f k) ^ 2 + (∑ j ∈ I, gain j) + ∑ j ∈ I, rem j
  ring

theorem finite_reflected_dual_bound (I : Finset ℕ) (k : ℕ) (z f : ℕ → ℝ)
    (hk : k ∉ I) (hpos : ∀ j ∈ I, 0 < j)
    (hz : ∑ j ∈ I, z j * f j = -(2 * positiveWeight k) * f k) :
    positiveWeight k * (1 + f k) ^ 2 +
      ∑ j ∈ I, (2 * z j - ((j : ℝ) * (j + 1)) * (z j) ^ 2) ≤
      ∑ j ∈ insert k I, positiveWeight j * (1 - f j) ^ 2 := by
  rw [finite_reflected_dual_identity I k z f hk hpos hz]
  exact le_add_of_nonneg_right (Finset.sum_nonneg
    (fun j _ => mul_nonneg (positiveWeight_nonneg j) (sq_nonneg _)))

theorem residue_moments_apply_to_trial (I s : Finset ℕ) (k : ℕ) (z α : ℕ → ℝ)
    (h : ∀ d ∈ s, ∑ j ∈ I, z j * residue d j = -(2 * positiveWeight k) * residue d k) :
    ∑ j ∈ I, z j * finiteResidueTrialValue s α j =
      -(2 * positiveWeight k) * finiteResidueTrialValue s α k := by
  calc
    _ = ∑ d ∈ s, α d * ∑ j ∈ I, z j * residue d j := by
      simp only [finiteResidueTrialValue, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = _ := by
      rw [finiteResidueTrialValue, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      rw [h d hd]
      ring

open ResidueCeiling

theorem list_trial_head_le_energy (I : Finset ℕ) (D : ℕ) (a : List ℤ)
    (hpos : ∀ j ∈ I, 0 < j) :
    ∑ j ∈ I, positiveWeight j * (1 - (rawValue 0 a j : ℝ) / D) ^ 2 ≤
      ‖hilbertOne - trial D a‖ ^ 2 := by
  let x := hilbertOne - trial D a
  have hv (j : ℕ) (hj : 0 < j) :
      hilbertSequence x j = 1 - (rawValue 0 a j : ℝ) / D := by
    dsimp only [x]
    rw [← anchoredEvaluationCLM_apply, map_sub]
    simp only [trial, map_smul, smul_eq_mul, anchoredEvaluationCLM_apply,
      rawVector_apply, hilbertOne_sequence, zeroAnchor, hj.ne', if_false]
    ring
  calc
    _ = ∑ j ∈ I, positiveWeight j * (hilbertSequence x j) ^ 2 :=
      Finset.sum_congr rfl (fun j hj => by rw [hv j (hpos j hj)])
    _ ≤ ‖x‖ ^ 2 := by
      rw [hilbert_norm_weighted_sq]
      exact (hilbertSequence_square_summable x).sum_le_tsum I
        (fun j _ => mul_nonneg (positiveWeight_nonneg j) (sq_nonneg _))

end RiemannResearch.RH.Pareto
