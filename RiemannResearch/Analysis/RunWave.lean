import RiemannResearch.Analysis.RunPhaseSigns
import RiemannResearch.Analysis.RunResonance
import RiemannResearch.Analysis.RunSpectrum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Both signs for the leading Gaussian wave

The odd progression contributes a fixed half-step to every phase.
Absorb it into the nonzero multiplicity coefficient. Nonresonance
then allows a single progression and a single length for both signs,
uniformly in the starting index.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators

namespace RiemannResearch.Analysis.PrimeRuns
open ActualZeroOrdinate

def waveCoefficient (j v : ℕ) (z : ℂ) : ℂ :=
  ((2 * (zeroMult z : ℝ) : ℝ) : ℂ) * phaseStep v (freq j z / 2)

private theorem phaseStep_half_shift (v r : ℕ) (x : ℝ) :
    phaseStep v (x / 2) * phaseStep v x ^ r =
      Complex.exp (((runCenter (runIndex v r) * x : ℝ) : ℂ) * Complex.I) := by
  rw [phaseStep, phaseStep, ← Complex.exp_nat_mul, ← Complex.exp_add, runCenter_on]
  congr 1
  push_cast
  ring

private theorem weighted_exp_re (a x : ℝ) :
    ((a : ℂ) * Complex.exp ((x : ℂ) * Complex.I)).re = a * Real.cos x := by
  simp [Complex.exp_re, Complex.mul_re, Complex.mul_im]

/-- On one valuation class the moving-center wave is the real part
of the discrete complex power sum, with multiplicities retained. -/
theorem leadingWave_phaseSum (j : ℕ) (d : ℝ) (v r : ℕ) :
    leadingWave j d (runCenter (runIndex v r)) =
      (phaseSum (fun i : ↥(leaders j d) => phaseStep v (freq j i.1))
        (fun i => waveCoefficient j v i.1) r).re := by
  rw [phaseSum, Complex.re_sum, leadingWave]
  calc
    _ = ∑ i : ↥(leaders j d), wave j (runCenter (runIndex v r)) i.1 :=
      (Finset.sum_attach (leaders j d) (wave j (runCenter (runIndex v r)))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [waveCoefficient, mul_assoc, phaseStep_half_shift, weighted_exp_re, wave]

/-- Every sufficiently long block of the selected progression sees a
strict negative and a strict positive leading wave of fixed size. -/
theorem waves_both {j : ℕ} (hj : 4 ≤ j) {d : ℝ} (hne : (leaders j d).Nonempty) :
    ∃ v : ℕ, 4 + (v + 1).factorization 2 = j ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ L : ℕ, ∀ a : ℕ,
      (∃ r, a ≤ r ∧ r < a + L ∧ leadingWave j d (runCenter (runIndex v r)) < -ε) ∧
      (∃ r, a ≤ r ∧ r < a + L ∧ ε < leadingWave j d (runCenter (runIndex v r))) := by
  obtain ⟨x,hx⟩ := hne
  have : Nonempty ↥(leaders j d) := ⟨⟨x,hx⟩⟩
  let ω := fun i : ↥(leaders j d) => freq j i.1
  have hp (i : ↥(leaders j d)) : 0 < ω i := freq_pos hj (Finset.mem_filter.mp i.2).1
  obtain ⟨v,hv,⟨h₁,hinj⟩,hpair⟩ := ((frequent_slope j hj).and_eventually
    ((eventually_nonresonant ω (leading_injective j hj d) (fun i => (hp i).ne')).and
      (eventually_no_inverse ω hp))).exists
  let z := fun i : ↥(leaders j d) => phaseStep v (ω i)
  let c := fun i : ↥(leaders j d) => waveCoefficient j v i.1
  have hz (i : ↥(leaders j d)) : ‖z i‖ = 1 := by
    dsimp only [z,phaseStep]
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have hc (i : ↥(leaders j d)) : c i ≠ 0 := by
    have hm : 0 < (zeroMult i.1 : ℝ) :=
      Nat.cast_pos.mpr (multiplicity_pos (Finset.mem_filter.mp i.2).1)
    have ha : 2 * (zeroMult i.1 : ℝ) ≠ 0 := by positivity
    unfold c waveCoefficient phaseStep
    exact mul_ne_zero (by exact_mod_cast ha) (Complex.exp_ne_zero _)
  obtain ⟨ε,hε,L,hL⟩ := phaseRealSigns z c hz h₁ hinj hc hpair
  refine ⟨v,hv,ε,hε,L,?_⟩
  intro a
  obtain ⟨⟨r,hr,hR,hlo⟩,⟨s,hs,hS,hhi⟩⟩ := hL a
  refine ⟨⟨r,hr,hR,?_⟩,⟨s,hs,hS,?_⟩⟩
  · rw [leadingWave_phaseSum]
    exact hlo
  · rw [leadingWave_phaseSum]
    exact hhi

#print axioms leadingWave_phaseSum
#print axioms waves_both

end RiemannResearch.Analysis.PrimeRuns
