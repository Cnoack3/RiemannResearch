import RiemannResearch.Analysis.FMZRealUniformCriterion
import RiemannResearch.Analysis.FMZAdaptiveSignedWeights

/-!
# Arithmetic consequences for small integer-base logarithms

The positive-height signed row detects exponentially small nonzero
multiplicative relations. The critical norm rate gives an inverse-mass
estimate for these near relations, with all exact relations excluded.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FMZQuantitativeEndpoint
open GeneralFrequencyFMZ ActualZeroOrdinate FMZCriticalSobolev

/-- Critical inverse mass vanishes on every fixed positive integer-base vector. -/
theorem integer_base_scaled_small_mass_tendsto_zero {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, 0 < p i) :
    Tendsto (fun X : ℝ => X ^ 2 * smallFrequencyInverseMass (primeHom p) X) atTop (𝓝 0) := by
  apply (uniform_critical_tests_iff_vanishing_small_inverse_mass
    (fun i => Real.log (p i : ℝ) / (2 * Real.pi))).1
  obtain ⟨C, hC, he⟩ := eventually_prime_critical_signed_rate p hp
  intro ε hε
  have ht : Tendsto (fun T => C * criticalSignedRate T) atTop (𝓝 0) := by
    simpa only [mul_zero] using criticalSignedRate_tendsto_zero.const_mul C
  filter_upwards [he, ht.eventually_lt_const hε, eventually_gt_atTop (1 : ℝ)] with T hT hsmall hpos a ha hu
  have hr : 0 ≤ criticalSignedRate T := by
    unfold criticalSignedRate
    exact div_nonneg (by positivity) (Real.rpow_nonneg (Real.log_pos hpos).le _)
  refine (hT a ha).trans_lt (lt_of_le_of_lt ?_ hsmall)
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hu hC.le).trans_eq (mul_one _)) hr

/-- For distinct prime coordinates the quantitative inverse-mass estimate
uses the same dimension-dependent exponent as the squared signed norm. -/
theorem eventually_distinct_prime_scaled_small_mass {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      X ^ 2 * smallFrequencyInverseMass (primeHom p) X ≤
        C * (1 + Real.log X) ^ 2 * (X / (1 + Real.log X)) ^ (-(2 * cubeExponent d)) := by
  obtain ⟨c, hc, hl⟩ := eventually_small_mass_le_signed_row
  obtain ⟨P, _, hP, _, he⟩ := eventually_prime_adaptive_dual_budgets hd p hp hinj
  refine ⟨P / c, div_pos hP hc, ?_⟩
  filter_upwards [hl, Real.tendsto_exp_atTop.eventually he] with X hlow hhigh
  have hh := (hlow (primeHom p)).trans hhigh.1
  simp only [effectiveHeight, horizontalLoss, Real.log_exp] at hh
  have h : X ^ 2 * smallFrequencyInverseMass (primeHom p) X ≤
      (P * (1 + Real.log X) ^ 2 * (X / (1 + Real.log X)) ^ (-(2 * cubeExponent d))) / c :=
    (le_div_iff₀ hc).2 (by simpa only [mul_comm c] using hh)
  refine h.trans_eq ?_
  ring

end RiemannResearch.Analysis.FMZQuantitativeEndpoint
