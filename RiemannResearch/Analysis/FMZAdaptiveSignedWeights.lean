import RiemannResearch.Analysis.FMZPrimeAdaptiveDerivative
import RiemannResearch.Analysis.FMZPrimeLogWeightRate

/-!
# Unconditional signed bounds for weighted FMZ tests

Write U = log T/(1+log log T) and g = 1+log log T. The uniform bound is
g times the clean rate evaluated at U, for both powers and logarithms.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FMZQuantitativeEndpoint
open GeneralFrequencyFMZ ActualZeroOrdinate FMZCriticalSobolev

theorem eventually_prime_adaptive_dual_budgets {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    ∃ P Q : ℝ, 0 < P ∧ 0 < Q ∧ ∀ᶠ T : ℝ in atTop,
      let g := horizontalLoss T
      let U := effectiveHeight T
      rowMass T (primeHom p) weight ≤ (P * g ^ 2) * U ^ (-(2 * cubeExponent d)) ∧
      rowMass T (primeHom p) derivativeWeight ≤ (Q * g ^ 2) / U ^ 2 := by
  obtain ⟨C, hC, hbare⟩ := eventually_distinct_prime_adaptive_signed_rate p hp hinj
  obtain ⟨Q, hQ, hder⟩ := eventually_prime_derivative_dual_unconditional hd p hp hinj
  refine ⟨C ^ 2, Q, pow_pos hC _, hQ, ?_⟩
  filter_upwards [hbare, hder, eventually_effectiveHeight_scale, eventually_gt_atTop (1 : ℝ),
    effectiveHeight_tendsto_atTop.eventually_ge_atTop 1] with T hb he hs hT hU
  let g := horizontalLoss T
  let U := effectiveHeight T
  have hg : 0 < g := zero_lt_one.trans_le hs.1
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  have hT0 := zero_lt_one.trans hT
  constructor
  · obtain ⟨a, ha, hu, hval⟩ := (isGreatest_signedError hT0 (primeHom p)
      weight weight_pos (inverse_summable d)).1
    change (∑' k, energy a k) ≤ 1 at hu
    have haN : energyNorm a ≤ 1 := by simpa only [energyNorm, Real.sqrt_one] using Real.sqrt_le_sqrt hu
    change ‖signedError T (primeHom p) a‖ = Real.sqrt (rowMass T (primeHom p) weight) at hval
    have hrow : Real.sqrt (rowMass T (primeHom p) weight) ≤ C * (g / U ^ cubeExponent d) := by
      rw [← hval]
      exact (hb a ha).trans (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left haN hC.le).trans_eq (mul_one C))
        (div_nonneg hg.le (Real.rpow_nonneg hU0.le (cubeExponent d))))
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrow 2
    rw [Real.sq_sqrt (show 0 ≤ rowMass T (primeHom p) weight from
      tsum_nonneg (fun k => div_nonneg (sq_nonneg _) (weight_pos k).le))] at h2
    refine h2.trans_eq ?_
    change _ = (C ^ 2 * g ^ 2) * U ^ (-(2 * cubeExponent d))
    rw [Real.rpow_neg hU0.le, mul_pow, div_pow, ← Real.rpow_natCast (U ^ cubeExponent d) 2,
      ← Real.rpow_mul hU0.le]
    rw [show cubeExponent d * (2 : ℕ) = 2 * cubeExponent d by push_cast; ring]
    ring
  · refine he.trans_eq ?_
    change Q * g ^ 4 / (Real.log T) ^ 2 = Q * g ^ 2 / U ^ 2
    rw [← hs.2]
    change Q * g ^ 4 / (g * U) ^ 2 = _
    field_simp <;> ring

/-- At fractional extra regularity the optimized slow factor has exponent
1+e, where e=d/(d+4)+(1-d/(d+4))*s. -/
theorem eventually_prime_fractional_signed_rate_unconditional {d : ℕ} (hd : 1 ≤ d)
    (p : Fin d → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ a : Mode d → ℂ,
      (Summable fun k => ‖a k‖ ^ 2 * powerWeight s k) →
      ‖signedError T (primeHom p) a‖ ≤ C * weightedNorm (powerWeight s) a *
        adaptiveRate (cubeExponent d + (1 - cubeExponent d) * s) T := by
  obtain ⟨P, Q, hP, hQ, he⟩ := eventually_prime_adaptive_dual_budgets hd p hp hinj
  refine ⟨Real.sqrt (P + Q), Real.sqrt_pos.2 (add_pos hP hQ), ?_⟩
  filter_upwards [he, eventually_effectiveHeight_scale, effectiveHeight_tendsto_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (1 : ℝ)] with T he hg hU hT a ha
  let g := horizontalLoss T
  have hg0 : 0 < g := zero_lt_one.trans_le hg.1
  have h := signed_power_of_budgets (zero_lt_one.trans hT) (zero_lt_one.trans_le hU)
    (mul_nonneg hP.le (sq_nonneg g)) (mul_nonneg hQ.le (sq_nonneg g)) hs hs' (primeHom p)
    he.1 he.2 a ha
  refine h.trans_eq ?_
  rw [← add_mul, Real.sqrt_mul (add_nonneg hP.le hQ.le), Real.sqrt_sq hg0.le]
  dsimp only [adaptiveRate, g]; ring

/-- The logarithmic weight gain is retained in full on the effective scale U. -/
theorem eventually_prime_log_weight_signed_rate_unconditional {d : ℕ} (hd : 1 ≤ d)
    (p : Fin d → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {q : ℝ} (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ a : Mode d → ℂ,
      (Summable fun k => ‖a k‖ ^ 2 * logWeight q k) →
      ‖signedError T (primeHom p) a‖ ≤ C * weightedNorm (logWeight q) a *
        adaptiveRate (cubeExponent d) T / (1 + Real.log (effectiveHeight T)) ^ q := by
  let δ := cubeExponent d
  let θ := (1 - δ) / 2
  have hθ : 0 < θ := by dsimp only [θ, δ]; linarith [cubeExponent_lt_one d]
  obtain ⟨P, Q, hP, hQ, he⟩ := eventually_prime_adaptive_dual_budgets hd p hp hinj
  let K := P / θ ^ (2 * q) + Q
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨Real.sqrt K, Real.sqrt_pos.2 hK, ?_⟩
  have hlog := effectiveHeight_tendsto_atTop.eventually (eventually_log_power_le_rpow
    (by positivity : 0 ≤ 2 * q) (sub_pos.2 (cubeExponent_lt_one d)))
  filter_upwards [he, eventually_effectiveHeight_scale, effectiveHeight_tendsto_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (1 : ℝ), hlog] with T he hg hU hT hlog a ha
  let g := horizontalLoss T
  have hg0 : 0 < g := zero_lt_one.trans_le hg.1
  have h := signed_log_of_budgets (zero_lt_one.trans hT) hU
    (mul_pos hP (pow_pos hg0 2)) (mul_pos hQ (pow_pos hg0 2)) (cubeExponent_nonneg d)
    (cubeExponent_lt_one d) hq hlog (primeHom p) he.1 he.2 a ha
  refine h.trans_eq ?_
  have hconst : P * g ^ 2 / θ ^ (2 * q) + Q * g ^ 2 = K * g ^ 2 := by dsimp only [K]; ring
  rw [hconst, Real.sqrt_mul hK.le, Real.sqrt_sq hg0.le]
  dsimp only [adaptiveRate, g]; ring

/-- An arbitrary real number of extra derivatives at least one preserves
the unconditional squared-log-log over log bound. -/
theorem eventually_prime_smooth_signed_rate_unconditional {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    {s : ℝ} (hs : 1 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ a : Mode d → ℂ,
      (Summable fun k => ‖a k‖ ^ 2 * powerWeight s k) →
      ‖signedError T (primeHom p) a‖ ≤ C * weightedNorm (powerWeight s) a * horizontalLoss T ^ 2 / Real.log T := by
  obtain ⟨C, hC, he⟩ := eventually_prime_one_derivative_signed_rate_unconditional hd p hp hinj
  refine ⟨C, hC, ?_⟩
  filter_upwards [he, eventually_gt_atTop (1 : ℝ)] with T he hT a ha
  have hw (k : Mode d) : derivativeWeight k ≤ powerWeight s k := by
    rw [derivativeWeight_eq, powerWeight, ← Real.rpow_two]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by linarith [norm_nonneg k] : 1 ≤ 1 + ‖k‖) (by linarith)) (weight_pos k).le
  have hbound (k : Mode d) := mul_le_mul_of_nonneg_left (hw k) (sq_nonneg ‖a k‖)
  have hdE : Summable (fun k => ‖a k‖ ^ 2 * derivativeWeight k) := by
    apply ha.of_norm_bounded
    intro k
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (derivativeWeight_pos k).le)]
    exact hbound k
  refine (he a hdE).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hdE.tsum_le_tsum hbound ha)) hC.le)
    (sq_nonneg _)) (Real.log_pos hT).le

end RiemannResearch.Analysis.FMZQuantitativeEndpoint
