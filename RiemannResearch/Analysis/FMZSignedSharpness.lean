import RiemannResearch.Analysis.FMZAdaptiveSignedWeights
import RiemannResearch.Analysis.FMZPrimeRHComparison
import RiemannResearch.Analysis.FMZRealExtremizer

/-!
# Sharp signed lower bounds and the Riemann hypothesis

An actual cofinal lower bound on the critical Sobolev unit ball, at
the distinct-prime signed exponent, would contradict RH. The maximizing
test may vary with height. The required lower bound remains a hypothesis.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FMZQuantitativeEndpoint
open GeneralFrequencyFMZ ActualZeroOrdinate FMZCriticalSobolev

/-- Empirical lower bounds can use arbitrary critical unit-ball tests, with
no need to identify the extremizing row first. -/
theorem not_RH_of_frequently_large_critical_test {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {ε : ℝ} (hε : 0 < ε)
    (hlower : ∃ᶠ T : ℝ in atTop, ∃ a : Mode d → ℂ, Summable (energy a) ∧ energyNorm a ≤ 1 ∧
      ε ≤ (Real.log T) ^ cubeExponent d * ‖signedError T (primeHom p) a‖) : ¬ RiemannHypothesis := by
  have hdR : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hexp : 2 * cubeExponent d < (d : ℝ) + 2 * ↑(0 : ℕ) := by
    dsimp only [cubeExponent]
    push_cast
    rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ)<d + 4)]
    nlinarith only [hdR, sq_nonneg (d : ℝ)]
  apply not_RH_of_frequently_large_signed_norm p hp hinj 0 hexp hε
  apply (hlower.and_eventually (eventually_gt_atTop (1 : ℝ))).mono
  rintro T ⟨⟨a, ha, hN, hlo⟩, hT⟩
  have hw (k : Mode d) : powerWeight (0 : ℝ) k = weight k := by simp [powerWeight]
  have hb := (isGreatest_signedError (zero_lt_one.trans hT) (primeHom p) weight weight_pos
    (inverse_summable d)).2
  have hE : (∑' k, energy a k) ≤ 1 := by
    have h0 : 0 ≤ ∑' k, energy a k := tsum_nonneg fun k => mul_nonneg (sq_nonneg _) (weight_pos k).le
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hN 2
    simpa only [energyNorm, Real.sq_sqrt h0, one_pow] using hh
  have he : ‖signedError T (primeHom p) a‖ ≤ Real.sqrt (rowMass T (primeHom p) weight) :=
    hb ⟨a, ha, hE, rfl⟩
  refine hlo.trans (mul_le_mul_of_nonneg_left (he.trans_eq ?_) (Real.rpow_nonneg (Real.log_pos hT).le _))
  simp only [Nat.cast_zero, show (powerWeight (0 : ℝ) : Mode d → ℝ) = weight from funext hw]

/-- info: 'RiemannResearch.Analysis.FMZQuantitativeEndpoint.not_RH_of_frequently_large_critical_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_RH_of_frequently_large_critical_test

end RiemannResearch.Analysis.FMZQuantitativeEndpoint
