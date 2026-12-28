import RiemannResearch.Analysis.TwinDivisorLiminf
import RiemannResearch.Analysis.SignedFourLimits
import RiemannResearch.Analysis.TwinDivisorLimits
import RiemannResearch.Analysis.TwinDivisorProgressions
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.LogarithmicPrimePairSieve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Equality is compatible with the aggregate signed identities

Source: equation (6) and the four leading limits on pp. 23–24 of the restored
paper. Keep the original total, lower bound, large mass, signed error and both
power losses. Assign the prime-pair mass to the other two totals. These are
comparison sequences only. They do not obey the defining divisor restrictions.
-/

noncomputable section
open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.TwinDivisorProgressions
open TwinPowerTransfer LogarithmicPrimePairs
open RiemannResearch.NumberTheory.GRHProgressions

def boundaryProper (X : ℕ) := large X (cutoff X) - leakage X
def boundaryComposite (X : ℕ) := large X (cutoff X) - startLoss X

theorem boundary_signed (X : ℕ) :
    total X - mainTerm X (cutoff X) - boundaryProper X -
      signedError X (cutoff X) - leakage X = 0 ∧
    large X (cutoff X) - boundaryComposite X = startLoss X ∧
    boundaryComposite X - boundaryProper X = endLoss X ∧
    boundaryProper X ≤ boundaryComposite X ∧ boundaryComposite X ≤ large X (cutoff X) := by
  unfold boundaryProper boundaryComposite
  obtain ⟨he,ha,hb⟩ := losses X
  rw [large_signed]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [he,ha,hb]

theorem boundary_difference {X : ℕ} (hd : cutoff X ≤ X + 1) :
    boundaryProper X - properMass X = primeOnlyBlock X (2 * X) 2 ∧
    boundaryComposite X - compMass X = primeOnlyBlock X (2 * X) 2 := by
  unfold boundaryProper boundaryComposite properMass compMass
  constructor <;> linarith only [large_exact hd, (split_gaps hd).1]

theorem boundary_four_limits (grh : Goldbach.GRH) {C : ℝ} (hc : 0 ≤ C) :
    Tendsto (fun X => lower C X (cutoff X) / size X) atTop (𝓝 (1/2:ℝ)) ∧
    Tendsto (fun X => large X (cutoff X) / size X) atTop (𝓝 (1/2:ℝ)) ∧
    Tendsto (fun X => boundaryComposite X / size X) atTop (𝓝 (1/2:ℝ)) ∧
    Tendsto (fun X => boundaryProper X / size X) atTop (𝓝 (1/2:ℝ)) := by
  have hl : Tendsto (fun X => leakage X / size X) atTop (𝓝 0) := by
    refine (leakage_zero.div_atTop log_top).congr fun X => ?_
    simp only [size, div_eq_mul_inv, mul_inv_rev]
    ring
  have hr : Tendsto (fun X => boundaryProper X / size X) atTop (𝓝 (1/2:ℝ)) := by
    simpa only [boundaryProper, sub_div, sub_zero] using (large_limit grh).sub hl
  refine ⟨lower_limit hc, large_limit grh, ?_, hr⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hr (large_limit grh)
  · filter_upwards [eventually_gt_atTop (1:ℕ)] with X hx
    have hn := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hx)
    exact div_le_div_of_nonneg_right (boundary_signed X).2.2.2.1 (by unfold size; positivity)
  · filter_upwards [eventually_gt_atTop (1:ℕ)] with X hx
    have hn := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hx)
    exact div_le_div_of_nonneg_right (boundary_signed X).2.2.2.2 (by unfold size; positivity)

theorem boundary_equality (grh : Goldbach.GRH) {C : ℝ} (hc : 0 ≤ C) :
    Tendsto (comparison C boundaryProper) atTop (𝓝 (2 * Real.log 2 - 1)) ∧
    liminf (comparison C boundaryProper) atTop = 2 * Real.log 2 - 1 := by
  suffices h : Tendsto (comparison C boundaryProper) atTop (𝓝 (2 * Real.log 2 - 1)) from
    ⟨h, h.liminf_eq⟩
  have ht := (large_saturates grh hc).sub leakage_zero
  rw [sub_zero] at ht
  refine ht.congr fun X => ?_
  simp only [comparison, boundaryProper, sub_div]
  ring

run_cmd do
  for decl in [``boundary_signed, ``boundary_difference, ``boundary_four_limits,
      ``boundary_equality] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.TwinDivisorProgressions
