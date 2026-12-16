import RiemannResearch.Analysis.RunOrbitSmall
import RiemannResearch.Analysis.RunOrbitCluster
import RiemannResearch.Analysis.RunRiseOrbit
import RiemannResearch.Analysis.RunCubeSpectrum
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunResonance
import RiemannResearch.Analysis.RunWave
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunSpectrum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.Ring

/-!
# Exact noncancellation test for all tied leaders at one valuation

The group sums contain the half-step phases and the actual
multiplicities for both signs. A complete cancellation on one residue precludes the
small-wave estimate there. It does not give an upper bound on jumps
from lower modes.
-/

noncomputable section
open Zeta23
open scoped ComplexConjugate
namespace RiemannResearch.Analysis.PrimeRuns
open Orbit

def leaderStep (j v : ℕ) (i : ℂ × Bool) : ℂ :=
  let z := phaseStep v (freq j i.1)
  if i.2 then z else conj z

def leaderCoeff (j v : ℕ) (i : ℂ × Bool) : ℂ :=
  let c := (zeroMult i.1 : ℂ) * phaseStep v (freq j i.1 / 2)
  if i.2 then c else conj c

theorem signed_waveOn (j v n : ℕ) :
    powerReading (signedLeaders j) (leaderStep j v) (leaderCoeff j v) n =
      (waveOn j v (slopeRate j) n : ℂ) := by
  rw [powerReading,signedLeaders,Finset.sum_product,waveOn,leadingWave,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [Fintype.sum_bool]
  simp only [leaderStep,leaderCoeff,if_true,Bool.false_eq_true,if_false]
  rw [← map_pow,← map_mul,Complex.add_conj,mul_assoc,phaseStep_half_shift]
  congr 1
  simp [wave,Complex.exp_re,Complex.mul_re,Complex.mul_im,mul_assoc]

theorem all_leaders_criterion (j v : ℕ) {m : ℕ} (hm : 0 < m)
    (hres : Resolves (signedLeaders j) (leaderStep j v) m) :
    Rare (fun t r n => |waveOn j v (slopeRate j) (r + n)| < t) ↔
      Survives (signedLeaders j) (leaderStep j v) (leaderCoeff j v) m := by
  have hq (i : ℂ × Bool) (_ : i ∈ signedLeaders j) : ‖leaderStep j v i‖ = 1 := by
    unfold leaderStep
    split_ifs <;> simp [phaseStep,Complex.norm_exp,Complex.mul_re]
  simpa only [signed_waveOn,Complex.norm_real,Real.norm_eq_abs] using
    rare_iff_survives _ _ (leaderCoeff j v) hm hq hres

theorem edgeBlocks_of_survives {j v m : ℕ} (hv : 0 < v)
    (hs : 4 + (v + 1).factorization 2 = j) (hm : 0 < m)
    (hres : Resolves (signedLeaders j) (leaderStep j v) m)
    (hn : Survives (signedLeaders j) (leaderStep j v) (leaderCoeff j v) m)
    {b : ℝ} (hb : 0 ≤ b) (hp : b < slopeRate j) (C : ℝ) : EdgeBlocks v C b :=
  edgeBlocks_of_wave hv hs (fun _ hu => rate_le_slopeRate hu)
    ((all_leaders_criterion j v hm hres).mpr hn) hb hp C

#print axioms signed_waveOn
#print axioms all_leaders_criterion
#print axioms edgeBlocks_of_survives
end RiemannResearch.Analysis.PrimeRuns
