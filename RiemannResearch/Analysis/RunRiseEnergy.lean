import RiemannResearch.Analysis.FiniteSquareTaylor
import RiemannResearch.Analysis.RunRiseRadius
import RiemannResearch.Analysis.RunIncrementSpectrum

/-!
# One real interval for the arithmetic prime readings
Source: PRIME_RISE_GENERATING_FUNCTIONS.md, Section 8.
The continuation assertions quantify over analytic functions with the
specified Taylor germ. They impose no conditions away from the interval.
-/
noncomputable section
open Filter Set
open scoped ENNReal

namespace RiemannResearch.Analysis.PrimeRuns
open PositiveTaylor

def riseEnergy (V : Finset ℕ) (b : ℝ) : ℕ → ℝ :=
  squareCoeff V (fun v => riseCoeff v b)

theorem riseEnergy_eq (V : Finset ℕ) (b : ℝ) (r : ℕ) :
    riseEnergy V b r = ∑ v ∈ V, Real.exp (-(2 * runCenter (runIndex v r) * b)) *
      riseAt v r ^ 2 := by
  unfold riseEnergy squareCoeff
  apply Finset.sum_congr rfl
  intro v _
  change ‖riseCoeff v b r‖ ^ 2 = _
  rw [riseCoeff, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, sq,
    ← Real.exp_add]
  congr 2
  ring

def testList (j m : ℕ) := (Finset.range m).image (testValuation j)

theorem riseEnergy_closed (j : ℕ) (b : ℝ) :
    RegularOn (riseEnergy (testList j (j+1)) b) (Icc 0 1) ↔ WideRises j b := by
  unfold riseEnergy testList WideRises riseRadius
  rw [closed_interval_iff]
  simp only [Finset.forall_mem_image, Finset.mem_range, Nat.lt_succ_iff]

theorem riseEnergy_open (j : ℕ) (b : ℝ) :
    RegularOn (riseEnergy (testList j (j+1)) b) (Ico 0 1) ↔
      ∀ k : ℕ, k ≤ j → 1 ≤ riseRadius (testValuation j k) b := by
  unfold riseEnergy testList riseRadius
  rw [open_interval_iff]
  simp only [Finset.forall_mem_image, Finset.mem_range, Nat.lt_succ_iff]

theorem riseEnergy_closed_through_204 {j : ℕ} (hj : 4 ≤ j) (hu : j ≤ 204) :
    RegularOn (riseEnergy (testList j (j+1)) (1 / (j : ℝ))) (Icc 0 1) :=
  (riseEnergy_closed _ _).mpr (wide_rises_through_204 hj hu)

theorem riseEnergy_closed_iff_RH :
    (∃ᶠ j : ℕ in atTop, RegularOn (riseEnergy (testList j (j+1))
      (1 / (j : ℝ))) (Icc 0 1)) ↔ RiemannHypothesis := by
  simp_rw [riseEnergy_closed]
  exact wide_rises_iff_RH

theorem riseEnergy_open_iff_RH :
    (∃ᶠ j : ℕ in atTop, RegularOn (riseEnergy (testList j (j+1))
      (1 / (j : ℝ))) (Ico 0 1)) ↔ RiemannHypothesis := by
  simp_rw [riseEnergy_open]
  exact unit_disk_iff_RH

#print axioms riseEnergy_eq
#print axioms riseEnergy_closed_through_204
#print axioms riseEnergy_closed_iff_RH
#print axioms riseEnergy_open_iff_RH

end RiemannResearch.Analysis.PrimeRuns
