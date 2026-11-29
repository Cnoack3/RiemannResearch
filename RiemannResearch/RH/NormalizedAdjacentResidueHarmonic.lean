import RiemannResearch.RH.AdjacentResidueHarmonic
import RiemannResearch.RH.CommonDilationCoercivity
import RiemannResearch.RH.ParetoNormalizedResidueHilbert
import RiemannResearch.RH.ThresholdHilbertAdjoint

/-! # Harmonic energy of adjacent normalized Pareto residues

Source: user-provided adjacent residue estimate. The exact normalization
retains the two diagonal energies and the raw first-period remainder.
-/
noncomputable section
open scoped BigOperators
namespace RiemannResearch.RH.Pareto

private theorem normalizedResidue_eq_scaled_raw (d : ℕ) (hd : 0 < d) :
    normalizedResidueHilbert d hd = (1 / (d : ℝ)) • hilbertResidue d hd := by
  apply hilbertSequence_injective
  funext n
  simp [normalizedResidueHilbert_sequence, hilbertSequence_smul, hilbertResidue_sequence,
    ArithmeticCumulative.residueFraction, residue, div_eq_mul_inv, mul_comm]

/-- Exact normalization identity with its signed diagonal correction. -/
theorem normalizedResidue_adjacent_energy_exact (d : ℕ) (hd : 0 < d) :
    (d : ℝ) * (d + 1) * ‖normalizedResidueHilbert d hd -
      normalizedResidueHilbert (d+1) (by omega)‖^2 =
    (harmonic d : ℝ) - (d : ℝ)/(d+1) + adjacentResidueRemainder d +
      ‖hilbertResidue d hd‖^2 / d - ‖hilbertResidue (d+1) (by omega)‖^2 / ((d : ℝ)+1) := by
  let x := hilbertResidue d hd
  let y := hilbertResidue (d+1) (by omega)
  have hraw : ‖x-y‖^2 = (harmonic d : ℝ) - (d : ℝ)/(d+1) + adjacentResidueRemainder d := by
    rw [hilbert_norm_weighted_sq]
    convert adjacentResidueDifference_energy_exact d hd using 1
    apply tsum_congr
    intro n
    simp [x, y, hilbertSequence_sub, hilbertResidue_sequence, adjacentResidueDifference]
  rw [← hraw, normalizedResidue_eq_scaled_raw, normalizedResidue_eq_scaled_raw]
  change (d : ℝ) * (d + 1) * ‖(1/(d : ℝ)) • x - (1/((d+1 : ℕ) : ℝ)) • y‖^2 =
    ‖x-y‖^2 + ‖x‖^2 / d - ‖y‖^2 / ((d : ℝ)+1)
  push_cast
  simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1/(d : ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ 1/((d : ℝ)+1)), real_inner_smul_left, real_inner_smul_right]
  field_simp [show (d : ℝ) ≠ 0 by positivity, show (d : ℝ)+1 ≠ 0 by positivity] <;> ring

/-- The scaled normalized distance lies between H_d-3 and H_d+2. -/
theorem normalizedResidue_adjacent_energy_bounds (d : ℕ) (hd : 0 < d) :
    let E := (d : ℝ) * (d+1) * ‖normalizedResidueHilbert d hd -
      normalizedResidueHilbert (d+1) (by omega)‖^2
    (harmonic d : ℝ) - 3 ≤ E ∧ E ≤ (harmonic d : ℝ) + 2 := by
  dsimp only
  rw [normalizedResidue_adjacent_energy_exact d hd]
  have h₁ : ‖hilbertResidue d hd‖^2 / (d : ℝ) ≤ 2 :=
    (div_le_iff₀ (by positivity)).mpr (hilbertResidue_norm_sq_le_twice d hd)
  have h₂ : ‖hilbertResidue (d+1) (by omega)‖^2 / ((d : ℝ)+1) ≤ 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    simpa using hilbertResidue_norm_sq_le_twice (d+1) (by omega)
  have h₃ : (d : ℝ)/(d+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h₄ : 0 ≤ ‖hilbertResidue d hd‖^2 / (d : ℝ) := by positivity
  have h₅ : 0 ≤ ‖hilbertResidue (d+1) (by omega)‖^2 / ((d : ℝ)+1) := by positivity
  constructor <;> linarith [adjacentResidueRemainder_nonneg d, adjacentResidueRemainder_le d hd]

/--
info: 'RiemannResearch.RH.Pareto.normalizedResidue_adjacent_energy_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms normalizedResidue_adjacent_energy_bounds

end RiemannResearch.RH.Pareto
