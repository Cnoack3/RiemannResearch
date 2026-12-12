import RiemannResearch.Analysis.FMZWeightedRowTransfer

/-!
# Signed FMZ rates under fractional and logarithmic extra weights

Interpolation between the bare and one-derivative signed estimates gives
the full fractional range. The logarithmic gain uses a smaller splitting
radius so that the low frequencies absorb any fixed logarithmic power.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FMZQuantitativeEndpoint
open GeneralFrequencyFMZ ActualZeroOrdinate

theorem cubeExponent_nonneg (d : ℕ) : 0 ≤ cubeExponent d := by
  dsimp [cubeExponent]; positivity

theorem cubeExponent_lt_one (d : ℕ) : cubeExponent d < 1 := by
  dsimp [cubeExponent]
  exact (div_lt_one (by positivity)).2 (by linarith)

/-- Finite-height interpolation of two signed dual budgets. Both the scale
and the two budget constants may depend on the sampling height. -/
theorem signed_power_of_budgets {d : ℕ} {T L P Q δ s : ℝ} (hT : 0 < T)
    (hL : 0 < L) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hs : 0 ≤ s) (hs' : s ≤ 1) (v : Mode d → ℝ)
    (hb : rowMass T v weight ≤ P * L ^ (-(2 * δ))) (he : rowMass T v derivativeWeight ≤ Q / L ^ 2)
    (a : Mode d → ℂ) (ha : Summable fun k => ‖a k‖ ^ 2 * powerWeight s k) :
    ‖signedError T v a‖ ≤ Real.sqrt (P + Q) * weightedNorm (powerWeight s) a / L ^ (δ + (1 - δ) * s) := by
  let e := δ + (1 - δ) * s
  let H := L ^ (1 - δ)
  have hH : 0 < H := Real.rpow_pos_of_pos hL _
  have h := power_row_split hT hH hs hs' v
  have hcoef₀ : (H ^ (2 * s))⁻¹ * (P * L ^ (-(2 * δ))) = P * (L ^ e)⁻¹ ^ 2 := by
    dsimp only [H]
    rw [← Real.rpow_mul hL.le, ← Real.rpow_neg hL.le]
    rw [show P * (L ^ e)⁻¹ ^ 2 = P * L ^ (-2 * e) by
      rw [inv_pow, ← Real.rpow_natCast (L ^ e) 2, ← Real.rpow_mul hL.le, ← Real.rpow_neg hL.le]
      congr 2 <;> push_cast <;> ring]
    rw [mul_left_comm, ← Real.rpow_add hL]
    congr 2; dsimp only [e]; ring
  have hcoef₁ : H ^ (2 * (1 - s)) * (Q / L ^ 2) = Q * (L ^ e)⁻¹ ^ 2 := by
    dsimp only [H]
    rw [← Real.rpow_mul hL.le, div_eq_mul_inv, ← Real.rpow_two L, ← Real.rpow_neg hL.le,
      mul_left_comm, ← Real.rpow_add hL]
    rw [inv_pow, ← Real.rpow_natCast (L ^ e) 2, ← Real.rpow_mul hL.le, ← Real.rpow_neg hL.le]
    congr 2 <;> dsimp only [e] <;> push_cast <;> ring
  have hrow : rowMass T v (powerWeight s) ≤ (P + Q) * (L ^ e)⁻¹ ^ 2 := by
    refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left hb (by positivity))
      (mul_le_mul_of_nonneg_left he (by positivity))).trans_eq ?_)
    rw [hcoef₀, hcoef₁, add_mul]
  have hnorm := signedError_le_weightedNorm hT v
    (powerWeight s) (power_dominates hs) a ha
  have hroot := Real.sqrt_le_sqrt hrow
  rw [Real.sqrt_mul (add_nonneg hP hQ), Real.sqrt_sq (by positivity)] at hroot
  exact hnorm.trans ((mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _)).trans_eq (by
    dsimp only [e, weightedNorm]; ring))

/-- A continuum of signed estimates interpolates the two endpoint exponents.
The squared energy multiplier is (1+‖k‖)^(2s). -/
theorem eventually_prime_fractional_signed_rate {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {slope : ℝ} (hslope : 0 < slope) (hD : UniformSelbergDensity slope)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ a : Mode d → ℂ,
      (Summable fun k => ‖a k‖ ^ 2 * powerWeight s k) →
      ‖signedError T (primeHom p) a‖ ≤ C * weightedNorm (powerWeight s) a /
        (Real.log T) ^ (cubeExponent d + (1 - cubeExponent d) * s) := by
  obtain ⟨P, hP, hbare⟩ := eventually_distinct_prime_bare_dual p hp hinj hslope hD
  obtain ⟨Q, hQ, hder⟩ := eventually_prime_derivative_dual hd p hp hinj hslope hD
  refine ⟨Real.sqrt (P + Q), Real.sqrt_pos.2 (add_pos hP hQ), ?_⟩
  filter_upwards [hbare, hder, eventually_gt_atTop (1 : ℝ)] with T hb he hT a ha
  exact signed_power_of_budgets (zero_lt_one.trans hT) (Real.log_pos hT) hP.le hQ.le
    hs hs' (primeHom p) hb he a ha

/-- Extra regularity beyond one derivative preserves the inverse-logarithmic
bound uniformly on the corresponding unit ball. -/
theorem eventually_prime_smooth_signed_rate {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {slope : ℝ} (hslope : 0 < slope) (hD : UniformSelbergDensity slope)
    {s : ℝ} (hs : 1 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ a : Mode d → ℂ,
      (Summable fun k => ‖a k‖ ^ 2 * powerWeight s k) →
      ‖signedError T (primeHom p) a‖ ≤ C * weightedNorm (powerWeight s) a / Real.log T := by
  obtain ⟨C, hC, he⟩ := eventually_prime_one_derivative_signed_rate hd p hp hinj hslope hD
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
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (hdE.tsum_le_tsum hbound ha)) hC.le) (Real.log_pos hT).le

end RiemannResearch.Analysis.FMZQuantitativeEndpoint
