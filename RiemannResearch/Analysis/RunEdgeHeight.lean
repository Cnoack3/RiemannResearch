import RiemannResearch.Analysis.RunResidualWindow
import RiemannResearch.Analysis.XiEdgeCount
import RiemannResearch.Analysis.XiEdgeResidual
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.FirstOrdinateHeightBudget
import RiemannResearch.Analysis.InterlacedXiKernels
import RiemannResearch.Analysis.PrimeXiResolventReadings
import RiemannResearch.Analysis.RealXiPrimeCountBudget
import RiemannResearch.Analysis.RunExceptionalSlopes
import RiemannResearch.Analysis.RunFiniteDifference
import RiemannResearch.Analysis.RunIncrementBudget
import RiemannResearch.Analysis.RunVerifiedHeight
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunTransfer
import RiemannResearch.Analysis.SplitXiPrimeHeightBudget
import RiemannResearch.Analysis.XiEvenGridCertificate
import RiemannResearch.Analysis.XiEvenGridLayers
import RiemannResearch.Analysis.XiEvenGridZeroWindow
import RiemannResearch.Analysis.XiFirstOrdinateCertificate
import RiemannResearch.Analysis.XiShiftedProduct
import RiemannResearch.Analysis.XiPrimeDividedCount
import RiemannResearch.Analysis.XiPrimeDividedDifferences
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A checked height for the next full-stream scale

If a new non-simple or off-line zero occurred in the shell, the signed
residual would force a first ordinate below 14.128. The separate counting
grid then allows at most two occurrences in the positive half-window.
-/
noncomputable section
open Zeta23 Zeta23.XiPrime Filter
namespace RiemannResearch.Analysis.PrimeRuns
open RealXiPrimeCountBudget
open ActualZeroOrdinate ActualZeroHorizontalEnergy InterlacedXiKernels
open XiFirstOrdinateCertificate XiPrimeDividedDifferences XiSixPrimeBudget
open XiEvenGridCertificate FirstOrdinateHeightBudget SplitXiPrimeHeightBudget

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 32768 in
/-- Endpoint comparison on the 56-node grid in the next shell. -/
theorem signed_shell_252 (d γ : ℝ) (hd : |d| < 1/2)
    (hl : (22423 / 1000 : ℝ)^2 ≤ γ^2) (ht : γ^2 ≤ (22467 / 1000 : ℝ)^2) :
    (302988 / 1000) / denominatorProduct (evenGrid 38) 56 0 (22467 / 1000) ≤
      (resolventProduct (evenGrid 38) 55 d γ).re -
      (1372240649 / 62500) * (resolventProduct (evenGrid 38) 56 d γ).re := by
  rw [show (1372240649 / 62500 : ℝ) =
    (evenGrid 38 55)^2 + (14128 / 1000)^2 by norm_num [evenGrid]]
  apply phase_residual_endpoint (n := 55) (S := 8936 / 1000000) (K := 979249 / 1000000)
    (evenGrid_separated (s := 38) (by decide) 56) hd hl ht
  all_goals norm_num [phaseLoss, Finset.sum_range_succ, evenGrid]

set_option maxHeartbeats 40000000 in
theorem phase_twentyeight_floor_252 (d γ : ℝ) (hd : |d| < 1 / 2)
    (ht : γ^2 ≤ (22467 / 1000 : ℝ)^2) :
    (901817 / 1000000) / denominatorProduct (evenGrid 14) 28 0 (22467 / 1000) ≤
      (resolventProduct (evenGrid 14) 28 d γ).re := by
  refine phase_floor_all_heights (q := evenGrid 14) (n := 28) (K := 901817 / 1000000)
    ?_ hd ht (by norm_num) ?_
  · intro i _
    unfold evenGrid
    linarith only [Nat.cast_nonneg (α := ℝ) i]
  norm_num [phaseLoss, Finset.sum_range_succ, evenGrid]

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 32768 in
theorem simple_critical_through_22467_div_1000 (ρ : ActualZero)
    (ht : |(ρ : ℂ).im| ≤ 22467 / 1000) :
    zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2 := by
  refine window_step_of_exclusion (s := 14) (n := 27) (G := 14128 / 1000)
    (T := 22467 / 1000) (by decide) edge_count_twenty_eight
    simple_critical_through_22423_div_1000 (by norm_num) (by norm_num) ?_
    phase_twentyeight_floor_252 (by norm_num) ?_ ?_ ρ ht
  · norm_num [denominatorProduct, Finset.prod_range_succ, evenGrid]
  · norm_num [denominatorProduct, Finset.prod_range_succ, evenGrid]
  intro w h hu hp hbad hall
  have hsmall : evenDifference 38 54 - (1372240649 / 62500) * evenDifference 38 55 <
      4 * ((302988 / 1000) / denominatorProduct (evenGrid 38) 56 0 (22467 / 1000)) := by
    apply edge_residual_fifty_six.trans_le
    norm_num [denominatorProduct, Finset.prod_range_succ, evenGrid]
  apply hsmall.not_ge
  refine fourfold_residual_of_floor (r := 38) (m := 54) (by decide) hu hp hbad ?_
    (residual_quarter (r := 38) (m := 54) (X := 21756) (G := 14128/1000)
      (C := 1372240649 / 62500) (by decide)
      (by norm_num [evenGrid]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hall) ?_
  · norm_num [denominatorProduct, Finset.prod_range_succ, evenGrid]
  intro z hz
  have hlo := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 22423/1000) (h.trans_eq hz.symm).le 2
  have hup := pow_le_pow_left₀ (abs_nonneg _) (hz.trans_le hu) 2
  rw [sq_abs] at hlo hup
  have hd : |(z : ℂ).re - 1/2| < 1/2 :=
    abs_lt.mpr ⟨by linarith [z.property.2.1], by linarith [z.property.2.2]⟩
  have hz' := mul_le_mul_of_nonneg_left (signed_shell_252 _ _ hd hlo hup)
    (Nat.cast_nonneg (α := ℝ) (zeroMult (z : ℂ)))
  rw [mul_sub, mul_left_comm _ (1372240649 / 62500 : ℝ)] at hz'
  exact hz'

theorem checkedBelow_edge_grid : CheckedBelow (22467 / 1000) := by
  intro z hz hi hu
  exact (simple_critical_through_22467_div_1000 ⟨z,hz⟩
    (show |z.im| ≤ _ by rw [abs_of_pos hi]; exact hu.le)).2

theorem prime_band_through_252 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ 252 → |sampled runReading n - 1 / 2| < δ :=
  band_of_checked (by norm_num) checkedBelow_edge_grid (J := 252) (by norm_num) hδ

#print axioms simple_critical_through_22467_div_1000
#print axioms prime_band_through_252

end RiemannResearch.Analysis.PrimeRuns
