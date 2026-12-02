import RiemannResearch.RH.PhysicalCardinalResidueTrialForty

/-!
# Data and block decomposition for the rank-fifty residue certificate

The exact 90,000-site computation is split into nine independent 10,000-site
blocks. This keeps every arithmetic equality kernel checked while allowing the
repository build to verify the blocks in parallel.
-/

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
namespace PhysicalCardinal

open CoefficientStabilization RamanujanCanonicalOptimizer PacketGramBoundary ResidueCeiling

def fiftyCoefficients : List ℤ :=
  [4700, 3129, 243, 1624, -1105, 1072, -11, 21, -544, 550, -39, 412, -347,
    -373, -67, 346, -63, 268, -53, -149, -146, 193, 9, -1, -99, 4, -28, 79,
    158, 85, 7, -79, -100, -67, 27, 76, -86, -63, 6, 67, 49, 38, -3, 1,
    -54, 24, 13, 1, 0, -40]

/-- A consecutive block of ceiling terms immediately after site `H`. -/
def ceilingBlock (W : ℕ) (E : ℕ → ℤ) (H : ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => ceilingBlock W E H L + ceilingTerm W E (H + L + 1)

theorem ceilingSum_add_block (W : ℕ) (E : ℕ → ℤ) (H L : ℕ) :
    ceilingSum W E (H + L) = ceilingSum W E H + ceilingBlock W E H L := by
  induction L with
  | zero => simp [ceilingBlock]
  | succ L ih =>
      rw [Nat.add_succ, ceilingSum, ceilingBlock, ih]
      omega

end PhysicalCardinal
end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
