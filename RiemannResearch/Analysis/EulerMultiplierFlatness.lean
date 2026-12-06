import RiemannResearch.Analysis.ImprimitiveEulerDilation
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Flatness from the total weight of the exceptional Euler primes

A common level change with small sum of reciprocal square roots has a global
odds constant close to one. The bound is uniform over the inducing character
and uses all frequencies.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.ImprimitiveEuler
open WeightedMellin

def primeWeightSum (S : List ℕ) : ℝ := (S.map (fun p => weight (p : ℝ))).sum

/-- Nonasymptotic estimates for both Euler product envelopes. -/
theorem euler_envelopes_of_weight_sum (S : List ℕ) (hS : ∀ p ∈ S, p.Prime) :
    0 ≤ primeWeightSum S ∧
      (1 - primeWeightSum S ≤ lower S ∧ lower S ≤ 1) ∧
      (1 ≤ upper S ∧ upper S ≤ Real.exp (primeWeightSum S)) := by
  induction S with
  | nil => simp [primeWeightSum, lower, upper]
  | cons p S ih =>
    have hp := hS p (by simp)
    have hs : ∀ q ∈ S, q.Prime := fun q hq => hS q (by simp [hq])
    obtain ⟨hn, ⟨hl, hl'⟩, ⟨hu, hu'⟩⟩ := ih hs
    have hx : 0 ≤ weight (p : ℝ) := (Real.exp_pos _).le
    have hc := (sub_pos.mpr (prime_weight_lt hp)).le
    change 0 ≤ weight (p : ℝ) + primeWeightSum S ∧
      (1 - (weight (p : ℝ) + primeWeightSum S) ≤ (1 - weight (p : ℝ)) * lower S ∧
        (1 - weight (p : ℝ)) * lower S ≤ 1) ∧
      (1 ≤ (1 + weight (p : ℝ)) * upper S ∧
        (1 + weight (p : ℝ)) * upper S ≤ Real.exp (weight (p : ℝ) + primeWeightSum S))
    refine ⟨add_nonneg hx hn, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · nlinarith only [mul_nonneg hx hn, mul_le_mul_of_nonneg_left hl hc]
    · exact (mul_le_mul_of_nonneg_left hl' hc).trans (by linarith)
    · have hh := mul_le_mul (show (1 : ℝ) ≤ 1 + weight (p : ℝ) by linarith) hu
          zero_le_one (by linarith : 0 ≤ 1 + weight (p : ℝ))
      simpa only [one_mul] using hh
    · rw [Real.exp_add]
      exact mul_le_mul (by simpa only [add_comm] using Real.add_one_le_exp (weight (p : ℝ))) hu'
        (upper_pos S).le (Real.exp_pos _).le

/-- A concrete arithmetic sufficient condition for the multiplier-flatness criterion. -/
theorem euler_odds_tendsto_one_of_weight_sum (S : ℕ → List ℕ)
    (hs : ∀ m p, p ∈ S m → p.Prime)
    (h : Tendsto (fun m => primeWeightSum (S m)) atTop (𝓝 0)) :
    Tendsto (fun m => (upper (S m) / lower (S m)) ^ 2) atTop (𝓝 1) := by
  have he m := euler_envelopes_of_weight_sum (S m) (hs m)
  have l : Tendsto (fun m => lower (S m)) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub h)
      tendsto_const_nhds (fun m => (he m).2.1.1) (fun m => (he m).2.1.2)
  have u : Tendsto (fun m => upper (S m)) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp h)
      (fun m => (he m).2.2.1) (fun m => (he m).2.2.2)
  simpa using (u.div l one_ne_zero).pow 2

end RiemannResearch.ImprimitiveEuler
