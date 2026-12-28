import RiemannResearch.Analysis.GuinandSignedWheel
import RiemannResearch.Analysis.TwinDivisorLinearJump
import RiemannResearch.Analysis.TwinDivisorContourJumps
import RiemannResearch.Analysis.TwinDivisorTerminalBound
import RiemannResearch.Analysis.TwinDivisorSurvivors
import RiemannResearch.Analysis.SignedFourLimits
import RiemannResearch.Analysis.TwinDivisorProgressions
import RiemannResearch.Analysis.TwinDivisorCutoff
import RiemannResearch.Analysis.TwinDivisorSurplus
import RiemannResearch.Analysis.PrimorialParity
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.TwinCRTConstant
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.ParetoCharacterTrace
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# Two signed readings of equation (6)

The RH ordinate formula and the GRH contour formula are proved separately.
We identify their common value with the corrected proper-divisor mass.
Source: user-provided page 31 supplement and signed wheel question.
-/
noncomputable section
open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.TwinDivisorProgressions
open RiemannResearch.NumberTheory.GRHProgressions.Goldbach
open PrimorialProjection ParetoCharacterTrace TwinPowerTransfer TwinCRT

/-- The wheel and conductor can depend on X. The contour index is
subsequently taken to infinity on that fixed block. -/
theorem wheel_contour (rh : RiemannHypothesis) (g : GRH) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ s : Finset OddPrime, 4 * wheel s ≤ X →
      ∀ (q : ℕ) [NeZero q], q ≤ X → ∀ χ : Char q,
        let Y := (X:ℝ) * signedWheel X s (guinandRow X)
        Y = restore C X - (properMass X - lower C X (cutoff X)) -
          signedError X (cutoff X) - leakage X ∧
        Tendsto (linearJump g χ X) atTop (𝓝 Y) ∧
        ∀ᶠ j : ℕ in atTop,
          Y = ∑ n ∈ windowRows g χ X j, Real.log n * Real.log (n+2 : ℕ) := by
  filter_upwards [guinand_surplus rh, cutoff_le, cutoff_cube,
    eventually_ge_atTop (2:ℕ)] with X hw hd hc hx
  intro s hs q inst hq χ
  dsimp only
  have e : (X:ℝ) * signedWheel X s (guinandRow X) =
      restore C X - (properMass X - lower C X (cutoff X)) -
        signedError X (cutoff X) - leakage X := by
    rw [hw s hs]
    change correctedSurplus X = deficit C properMass X - _ - _
    rw [proper_deficit,correctedSurplus]
    ring
  refine ⟨e,?_,?_⟩
  · rw [hw s hs]
    exact linearJump_limit g χ hx hq hd.1 hc
  · rw [e]
    exact signed_jump_mass g χ hx hq hd.1 C

/-- The count uses only the zeta side and the short proper-divisor screen.
The bound does not require the positivity of a companion jump as a premise. -/
theorem wheel_of_candidate_excess (rh : RiemannHypothesis) (g : GRH) :
    ∀ᶠ X : ℕ in atTop, ∀ s : Finset OddPrime, 4 * wheel s ≤ X →
      ∀ᶠ j : ℕ in atTop,
        terminalConstant * X * Real.log (Real.log X) / Real.log X ^ 3 <
          ((jumpCandidates g X j).card : ℝ) → onePair X ≤ signedWheel X s (guinandRow X) := by
  filter_upwards [guinand_wheel rh, cutoff_le, terminal_bound, eventually_ge_atTop (2:ℕ)]
    with X hw hd hb hx
  intro s hs
  filter_upwards [contour_partition g (1 : Char 1) hx (by omega) hd.1] with j hj
  intro h
  rw [hw s hs,threshold_iff (by omega)]
  rw [hj.1,survivor_split hd.1] at h
  have hlt := Nat.cast_lt.mp (hb.trans_lt h)
  omega

run_cmd do
  for decl in [``wheel_contour,
      ``wheel_of_candidate_excess] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.TwinDivisorProgressions
end
