import Lean.Util.CollectAxioms
import RiemannResearch.RH.MeanOneRepair
import RiemannResearch.RH.ParetoAtomPhysicalNorm
import RiemannResearch.RH.ParetoNormalizedResidueHilbert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import RiemannResearch.RH.NormalizedAdjacentResidueHarmonic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Lean.Elab.Tactic.Omega

/-!
# Actual Pareto atom norm and the two-step harmonic bound

The two-step bound combines the two adjacent energy bounds in
NormalizedAdjacentResidueHarmonic. The individual bound is from
ParetoAtomPhysicalNorm applied to the physical Hilbert embedding.
-/
namespace RiemannResearch.RH.Pareto

/-- The covariance-corrected estimate on the actual normalized Hilbert vector. -/
theorem normalizedResidueHilbert_norm_sq_lt_four_thirds (d : ℕ) (hd : 0 < d) :
    ‖normalizedResidueHilbert d hd‖ ^ 2 < 4 / (3 * (d : ℝ)) := by
  rw [MeanOneRepair.normalizedResidueHilbert_norm_sq_eq]
  exact normalizedAtom_norm_lt_four_thirds d hd

theorem normalizedResidueHilbert_norm_sq_le_two_div (d : ℕ) (hd : 0 < d) :
    ‖normalizedResidueHilbert d hd‖ ^ 2 ≤ 2 / (d : ℝ) := by
  refine (normalizedResidueHilbert_norm_sq_lt_four_thirds d hd).le.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [show 0 ≤ (d : ℝ) by positivity]

/-- Two consecutive harmonic bounds control the squared distance at shift two. -/
theorem normalizedResidue_shift_two_log_bound (d : ℕ) (hd : 0 < d) :
    (d : ℝ) * (d + 1) * ‖normalizedResidueHilbert d hd -
        normalizedResidueHilbert (d + 2) (by omega)‖ ^ 2 ≤
      4 * (Real.log ((d : ℝ) + 1) + 3) := by
  let x := normalizedResidueHilbert d hd
  let y := normalizedResidueHilbert (d + 1) (by omega)
  let z := normalizedResidueHilbert (d + 2) (by omega)
  have htri : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (x - y) (y - z)
  have he : ‖x - z‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * ‖y - z‖ ^ 2 := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) htri 2,
      sq_nonneg (‖x - y‖ - ‖y - z‖)]
  have e₁ : (d : ℝ) * (d + 1) * ‖x - y‖ ^ 2 ≤ (harmonic d : ℝ) + 2 :=
    (normalizedResidue_adjacent_energy_bounds d hd).2
  have e₂ : (d : ℝ) * (d + 1) * ‖y - z‖ ^ 2 ≤ (harmonic (d + 1) : ℝ) + 2 := by
    calc
      _ ≤ ((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) + 1) * ‖y - z‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        rw [Nat.cast_add, Nat.cast_one]
        linarith [show 0 ≤ (d : ℝ) by positivity]
      _ ≤ _ := (normalizedResidue_adjacent_energy_bounds (d + 1) (by omega)).2
  have h₁ := harmonic_le_one_add_log d
  have h₂ := harmonic_le_one_add_log (d + 1)
  rw [Nat.cast_add, Nat.cast_one] at h₂
  have hlog : Real.log (d : ℝ) ≤ Real.log ((d : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  change (d : ℝ) * (d + 1) * ‖x - z‖ ^ 2 ≤ _
  linarith only [e₁, e₂, h₁, h₂, hlog,
    mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (d : ℝ) * (d + 1))]

end RiemannResearch.RH.Pareto

run_cmd do
  for decl in [``RiemannResearch.RH.Pareto.normalizedResidueHilbert_norm_sq_lt_four_thirds,
      ``RiemannResearch.RH.Pareto.normalizedResidueHilbert_norm_sq_le_two_div,
      ``RiemannResearch.RH.Pareto.normalizedResidue_shift_two_log_bound] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
