import RiemannResearch.Analysis.FMZPrimeAdaptiveRate
import RiemannResearch.Analysis.FMZPrimeDerivativeRate
import RiemannResearch.Analysis.FMZWeightedRow

/-!
# Unconditional signed FMZ estimate at one additional derivative

The effective frequency cutoff is log T divided by 1 + log log T. The
loss in the final norm is the square of this latter factor.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FMZQuantitativeEndpoint
open GeneralFrequencyFMZ ActualZeroOrdinate FMZCriticalSobolev

theorem eventually_prime_derivative_dual_unconditional {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      rowMass T (primeHom p) derivativeWeight ≤ C * horizontalLoss T ^ 4 / (Real.log T) ^ 2 := by
  have hc := prime_reflected_cube_mass_of_scale p hp hinj effectiveHeight horizontalLoss
    effectiveHeight_tendsto_atTop eventually_effectiveHeight_scale (eventually_prime_mode_adaptive p (fun i => (hp i).pos)) eventually_adaptive_exp_mass
  obtain ⟨C, hC, he⟩ := prime_derivative_dual_of_scale hd p effectiveHeight horizontalLoss
    effectiveHeight_tendsto_atTop eventually_effectiveHeight_scale hc
  refine ⟨C, hC, ?_⟩
  filter_upwards [he, eventually_effectiveHeight_scale, eventually_gt_atTop (1 : ℝ)] with T he hs hT
  have hg := (zero_lt_one.trans_le hs.1).ne'
  exact he.trans_eq (by dsimp only [effectiveHeight]; field_simp [hg, (Real.log_pos hT).ne'] <;> ring)

theorem eventually_prime_one_derivative_signed_rate_unconditional {d : ℕ} (hd : 1 ≤ d)
    (p : Fin d → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ a : Mode d → ℂ,
      (Summable fun k => ‖a k‖ ^ 2 * derivativeWeight k) →
      ‖signedError T (primeHom p) a‖ ≤
        C * weightedNorm derivativeWeight a * horizontalLoss T ^ 2 / Real.log T := by
  obtain ⟨C, hC, he⟩ := eventually_prime_derivative_dual_unconditional hd p hp hinj
  refine ⟨Real.sqrt C, Real.sqrt_pos.2 hC, ?_⟩
  filter_upwards [he, eventually_gt_atTop (1 : ℝ)] with T he hT a ha
  have hw (k : Mode d) : weight k ≤ derivativeWeight k := by
    rw [derivativeWeight_eq]
    exact le_mul_of_one_le_right (weight_pos k).le
      (one_le_pow₀ (by linarith [norm_nonneg k] : 1 ≤ 1 + ‖k‖))
  have hb := signedError_le_weightedNorm (zero_lt_one.trans hT) (primeHom p) _ hw a ha
  have hs := Real.sqrt_le_sqrt he
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul hC.le, Real.sqrt_sq (Real.log_pos hT).le,
    show horizontalLoss T ^ 4 = (horizontalLoss T ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)] at hs
  exact hb.trans ((mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)).trans_eq (by dsimp only [weightedNorm]; ring))

/-- info: 'RiemannResearch.Analysis.FMZQuantitativeEndpoint.eventually_prime_one_derivative_signed_rate_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_prime_one_derivative_signed_rate_unconditional

end RiemannResearch.Analysis.FMZQuantitativeEndpoint
