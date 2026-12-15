import RiemannResearch.Analysis.RunSampleMean
import RiemannResearch.Analysis.RunJumpSampling
import RiemannResearch.Analysis.RunGapMass
import RiemannResearch.Analysis.RunPairMass
import RiemannResearch.Analysis.RunPairLog
import RiemannResearch.Analysis.RunSingleMass
import RiemannResearch.Analysis.RunWindowDivisor
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunIncrementSpectrum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Upward prime jumps sampled along quadratics

A common divisor of two odd parts at a fixed parameter lag divides an
explicit constant. The parameter lag stays fixed while the distance
between the actual observations tends to infinity. By the residue-class
argument in RunSampleMean, only positive multiples of b+1 are needed
for the selected averages.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns

def quadIndex (a b c r : ℕ) : ℕ := a * r ^ 2 + b * r + c

theorem quadIndex_tendsto {a : ℕ} (ha : 0 < a) (b c : ℕ) :
    Tendsto (quadIndex a b c) atTop atTop := by
  apply tendsto_atTop.2
  intro N
  filter_upwards [eventually_ge_atTop (N+1)] with r hr
  have h : r ^ 2 ≤ a * r ^ 2 := le_mul_of_one_le_left (Nat.zero_le _) ha
  have hh : r ≤ r ^ 2 := by
    simpa [sq] using (le_mul_of_one_le_left (Nat.zero_le r) (show 1 ≤ r by omega))
  unfold quadIndex
  omega

/-- Eliminate the linear difference of the two quadratic values. -/
theorem quad_odd_dvd {a b c h r d : ℕ}
    (h₁ : d ∣ 2 * quadIndex a b c r + 1)
    (h₂ : d ∣ 2 * quadIndex a b c (r + h) + 1) :
    d ∣ 2*h*((a*h)^2 + 2*a*(2*c+1)) - 2*h*b^2 := by
  let x := 2*a*r + b + a*h
  have hl : d ∣ 2*h*x := by
    have he : 2 * quadIndex a b c (r + h) + 1 =
        2 * quadIndex a b c r + 1 + 2*h*x := by unfold quadIndex x; ring
    rw [he] at h₂
    have ht := Nat.dvd_sub h₂ h₁
    rw [Nat.add_sub_cancel_left] at ht
    exact ht
  have ht : d ∣ 2*h*(2*a*(2 * quadIndex a b c r + 1)) + 2*a*h*(2*h*x) :=
    dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h₁ _) _)
      (dvd_mul_of_dvd_right hl _)
  have he : 2*h*(2*a*(2 * quadIndex a b c r + 1)) + 2*a*h*(2*h*x) + 2*h*b^2 =
      2*h*x*x + 2*h*((a*h)^2 + 2*a*(2*c+1)) := by unfold quadIndex x; ring
  have hs := Nat.dvd_sub ht (dvd_mul_of_dvd_left hl x)
  convert hs using 1
  omega

private theorem quad_window {a b c : ℕ} (ha : 0 < a) (h : ℕ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ r : ℕ in atTop, inJumpWindow t (quadIndex a b c r) (quadIndex a b c (r+h)) := by
  have hq := quadIndex_tendsto ha b c
  filter_upwards [eventually_ge_atTop h, hq.eventually (eventually_ge_atTop 2),
    hq.eventually (odd_index_le_exp (half_pos ht))] with r hr h₂ he
  have hle : quadIndex a b c r ≤ quadIndex a b c (r+h) := by
    unfold quadIndex
    gcongr <;> omega
  have hub : quadIndex a b c (r+h) ≤ 4 * quadIndex a b c r := by
    calc
      _ ≤ quadIndex a b c (2*r) := by unfold quadIndex; gcongr <;> omega
      _ ≤ _ := by unfold quadIndex; nlinarith
  refine ⟨hle, ?_⟩
  let N := quadIndex a b c r
  have hl : (2 : ℝ) ≤ N := by exact_mod_cast h₂
  have hu : (quadIndex a b c (r+h) : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hub
  change 2 * (quadIndex a b c (r+h) : ℝ) + 1 ≤ Real.exp (t * (N : ℝ))
  rw [show t * (N : ℝ) = t/2*N + t/2*N by ring, Real.exp_add]
  refine le_trans ?_ (mul_le_mul he he (by positivity) (Real.exp_pos _).le)
  change _ ≤ (2 * (N : ℝ) + 1) * (2 * (N : ℝ) + 1)
  nlinarith only [hu, hl]

theorem quad_pair_limit {j : ℕ} (hj : 4 ≤ j) (hn : ¬ leaderException j)
    (k : ℕ) {a b c h : ℕ} (ha : 0 < a) (hh : 0 < h)
    (hd : b ^ 2 < (a * h) ^ 2 + 2 * a * (2 * c + 1)) :
    Tendsto (fun r => max (jumpLog (runIndex (testValuation j k) (quadIndex a b c r)))
      (jumpLog (runIndex (testValuation j k) (quadIndex a b c (r+h)))))
      atTop (𝓝 (slopeRate j)) := by
  let B := 2*h*((a*h)^2 + 2*a*(2*c+1)) - 2*h*b^2
  have hb : 0 < B := Nat.sub_pos_of_lt (Nat.mul_lt_mul_of_pos_left hd (by positivity))
  refine sample_pair_limit hj hn k (quadIndex_tendsto ha b c) (B := B)
    (fun _ ht => quad_window ha h ht) ?_
  exact fun _ _ h₁ h₂ => Nat.le_of_dvd hb (quad_odd_dvd h₁ h₂)

/-- The stride b+1 works simultaneously for every positive multiplier.
No condition on the size of the linear coefficient is needed. -/
theorem quad_stride_lag {a : ℕ} (ha : 0 < a) (b c : ℕ) {h : ℕ} (hh : 0 < h) :
    b^2 < (a*((b+1)*h))^2 + 2*a*(2*c+1) := by
  have hu : b+1 ≤ a*((b+1)*h) :=
    (le_mul_of_one_le_right (Nat.zero_le _) hh).trans (le_mul_of_one_le_left (Nat.zero_le _) ha)
  exact lt_of_lt_of_le (show b^2 < (b+1)^2 by nlinarith)
    ((Nat.pow_le_pow_left hu 2).trans (Nat.le_add_right _ _))

/-- Uniform in the start and in observations retained after seeing the data. -/
theorem quad_selected_error {j : ℕ} (hj : 4 ≤ j) (hn : ¬ leaderException j)
    (k : ℕ) {a b c : ℕ} (ha : 0 < a)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ m : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.range L →
      L * δ ≤ (S.card : ℝ) →
      ∑ r ∈ S, logJumpError j k (quadIndex a b c (m+r)) < S.card * ε := by
  exact logJumpError_selected_stride hj k (quadIndex_tendsto ha b c)
    (Nat.succ_pos b) (fun h hh => quad_pair_limit hj hn k ha
      (Nat.mul_pos (Nat.succ_pos b) hh) (quad_stride_lag ha b c hh)) hδ hε

/-- One arbitrary natural quadratic with positive leading coefficient and
one progression per slope. The retained sets can depend on the data. -/
def quadMeanPass (j : ℕ) : Prop :=
  4 ≤ j ∧ ∃ k a b c : ℕ, 0 < a ∧ sampleMeanWitness j k (quadIndex a b c)

theorem quadMeanPass_rate {j : ℕ} (hn : ¬ leaderException j) (h : quadMeanPass j) :
    slopeRate j ≤ 1 / (j : ℝ) := by
  obtain ⟨hj,k,a,b,c,ha,hw⟩ := h
  exact sampleMeanWitness_rate hw (quad_selected_error hj hn k (b := b) (c := c) ha)

theorem quadMeanMass_iff_RH :
    (∀ C : ℝ, ∃ J, C < slopeMass quadMeanPass (1 / 2) J) ↔
      RiemannHypothesis := by
  apply sampleMeanMass_iff_RH (fun hn h => quadMeanPass_rate hn h)
  intro h j hj
  exact ⟨hj,0,1,0,0,one_pos,sampleMeanWitness_of_RH h hj 0 (quadIndex_tendsto one_pos 0 0)⟩

#print axioms quad_pair_limit
#print axioms quad_selected_error
#print axioms quadMeanPass_rate
#print axioms quadMeanMass_iff_RH
end RiemannResearch.Analysis.PrimeRuns
