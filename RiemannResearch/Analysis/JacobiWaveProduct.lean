import RiemannResearch.Analysis.JacobiMinorEnergy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Normalized major-arc product error

Source: the product expansion in JacobiFixedCapture.md. The signed integrand may
be placed on any measure space, including a circle with restricted Haar measure.
The estimates for the two prime waves and their squared errors are explicit inputs.
-/
noncomputable section
open MeasureTheory Filter
open scoped ComplexConjugate Topology
namespace RiemannResearch.Analysis.JacobiGap

private theorem weighted_cross {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    a * b ≤ δ * a ^ 2 + δ⁻¹ * b ^ 2 := by
  apply (mul_le_mul_iff_right₀ hδ).mp
  rw [mul_add, ← mul_assoc δ δ⁻¹, mul_inv_cancel₀ hδ.ne']
  nlinarith only [sq_nonneg (δ*a-b), sq_nonneg (δ*a), sq_nonneg b]

/-- The weight may encode the signed lag-two phase. -/
theorem wave_product_error {δ : ℝ} (hδ : 0 < δ)
    (w A B M N : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖w * (A * conj B - M * conj N)‖ ≤
      δ * (‖A‖ ^ 2 + ‖B‖ ^ 2) + (1 + δ⁻¹) * (‖A - M‖ ^ 2 + ‖B - N‖ ^ 2) := by
  have he : A * conj B - M * conj N =
      A * conj (B - N) + (A - M) * conj B - (A - M) * conj (B - N) := by
    rw [map_sub]
    ring
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hw).trans ?_
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_mul, Complex.norm_conj]
  nlinarith only [weighted_cross hδ ‖A‖ ‖B - N‖, weighted_cross hδ ‖B‖ ‖A - M‖,
    sq_nonneg (‖A - M‖ - ‖B - N‖), sq_nonneg ‖A - M‖, sq_nonneg ‖B - N‖]

theorem integrated_wave_product_error {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {δ : ℝ} (hδ : 0 < δ) (w A B M N : α → ℂ) (hw : ∀ᵐ x ∂μ, ‖w x‖ ≤ 1)
    (hp : Integrable (fun x => ‖A x‖ ^ 2 + ‖B x‖ ^ 2) μ)
    (he : Integrable (fun x => ‖A x - M x‖ ^ 2 + ‖B x - N x‖ ^ 2) μ) :
    ‖∫ x, w x * (A x * conj (B x) - M x * conj (N x)) ∂μ‖ ≤
      δ * (∫ x, ‖A x‖ ^ 2 + ‖B x‖ ^ 2 ∂μ) +
      (1 + δ⁻¹) * (∫ x, ‖A x - M x‖ ^ 2 + ‖B x - N x‖ ^ 2 ∂μ) := by
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hp.const_mul δ) (he.const_mul (1 + δ⁻¹))]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    ((hp.const_mul δ).add (he.const_mul (1 + δ⁻¹))) ?_
  filter_upwards [hw] with x hx
  exact wave_product_error hδ _ _ _ _ _ hx

private theorem eighth_rate_bound {x P E K : ℝ} (hx : 1 ≤ x) (hK : 0 ≤ K)
    (hp : P ≤ 4*x) (he : E ≤ K * x ^ (3 / 4 : ℝ) * Real.log x ^ 2) :
    (Real.log x ^ 2 / x) *
        ((x ^ (1 / 8 : ℝ))⁻¹ * P + (1 + x ^ (1 / 8 : ℝ)) * E) ≤
      4 * (Real.log x ^ 2 / x ^ (1 / 8 : ℝ)) +
      2 * K * (Real.log x ^ 4 / x ^ (1 / 8 : ℝ)) := by
  let u := x ^ (1 / 8 : ℝ)
  have hu : 1 ≤ u := Real.one_le_rpow hx (by norm_num)
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hu8 : u ^ 8 = x := by
    unfold u
    rw [← Real.rpow_mul_natCast hx0.le]
    norm_num
  have hu6 : u ^ 6 = x ^ (3 / 4 : ℝ) := by
    unfold u
    rw [← Real.rpow_mul_natCast hx0.le]
    norm_num
  have hM : 0 ≤ K * x ^ (3 / 4 : ℝ) * Real.log x ^ 2 := by positivity
  have hb := add_le_add (mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hu0.le))
    ((mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 1+u)).trans
      (mul_le_mul_of_nonneg_right (by linarith : 1+u ≤ 2*u) hM))
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ Real.log x ^ 2 / x)).trans_eq ?_
  change Real.log x ^ 2 / x * (u⁻¹ * (4*x) + 2*u*(K*x ^ (3 / 4 : ℝ)*Real.log x ^ 2)) =
    4 * (Real.log x ^ 2 / u) + 2*K*(Real.log x ^ 4 / u)
  rw [← hu6, ← hu8]
  field_simp

private theorem log_power_eighth (n : ℕ) :
    Tendsto (fun X : ℕ => Real.log X ^ n / (X : ℝ) ^ (1 / 8 : ℝ)) atTop (𝓝 0) := by
  have ht := (isLittleO_log_rpow_rpow_atTop (n : ℝ) (by norm_num : (0:ℝ) < 1 / 8)
    ).tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, Real.rpow_natCast] using ht

/-- The two wave energies total at most 4X. A combined error budget of
order X^(3 / 4) log²(X) suffices for the signed normalized remainder. -/
theorem normalized_wave_product_tendsto {R : ℕ → ℂ} {P E : ℕ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hp : ∀ᶠ X in atTop, P X ≤ 4 * (X : ℝ))
    (he : ∀ᶠ X in atTop, E X ≤ K * (X : ℝ) ^ (3 / 4 : ℝ) * Real.log X ^ 2)
    (hr : ∀ᶠ X in atTop, ∀ δ : ℝ, 0 < δ → ‖R X‖ ≤ δ * P X + (1 + δ⁻¹) * E X) :
    Tendsto (fun X => (massScale X : ℂ) * R X) atTop (𝓝 0) := by
  have h0 := ((log_power_eighth 2).const_mul 4).add
    ((log_power_eighth 4).const_mul (2 * K))
  rw [mul_zero, mul_zero, add_zero] at h0
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [hp, he, hr, eventually_ge_atTop 1] with X hpX heX hrX hx
  have hx' : (1 : ℝ) ≤ X := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < X := lt_of_lt_of_le zero_lt_one hx'
  have h := hrX ((X : ℝ) ^ (1 / 8 : ℝ))⁻¹ (by positivity)
  rw [inv_inv] at h
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (massScale_nonneg X)]
  exact (mul_le_mul_of_nonneg_left h (massScale_nonneg X)).trans
    (eighth_rate_bound hx' hK hpX heX)

/-- Integral version, allowing the restricted measure and all five functions
to vary with the block. -/
theorem signed_wave_integral_tendsto {α : Type*} [MeasurableSpace α]
    (μ : ℕ → Measure α) (w A B M N : ℕ → α → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hw : ∀ᶠ X in atTop, ∀ᵐ x ∂μ X, ‖w X x‖ ≤ 1)
    (ip : ∀ᶠ X in atTop, Integrable (fun x => ‖A X x‖ ^ 2 + ‖B X x‖ ^ 2) (μ X))
    (ie : ∀ᶠ X in atTop, Integrable
      (fun x => ‖A X x - M X x‖ ^ 2 + ‖B X x - N X x‖ ^ 2) (μ X))
    (hp : ∀ᶠ X in atTop, (∫ x, ‖A X x‖ ^ 2 + ‖B X x‖ ^ 2 ∂μ X) ≤ 4 * (X : ℝ))
    (he : ∀ᶠ X in atTop, (∫ x, ‖A X x - M X x‖ ^ 2 + ‖B X x - N X x‖ ^ 2 ∂μ X) ≤
      K * (X : ℝ) ^ (3 / 4 : ℝ) * Real.log X ^ 2) :
    Tendsto (fun X => (massScale X : ℂ) *
      ∫ x, w X x * (A X x * conj (B X x) - M X x * conj (N X x)) ∂μ X)
      atTop (𝓝 0) := by
  refine normalized_wave_product_tendsto
    (P := fun X => ∫ x, ‖A X x‖ ^ 2 + ‖B X x‖ ^ 2 ∂μ X)
    (E := fun X => ∫ x, ‖A X x - M X x‖ ^ 2 + ‖B X x - N X x‖ ^ 2 ∂μ X)
    (R := fun X => ∫ x, w X x * (A X x * conj (B X x) - M X x * conj (N X x)) ∂μ X)
    hK hp he ?_
  filter_upwards [hw, ip, ie] with X hwX ipX ieX δ hδ
  exact integrated_wave_product_error (μ X) hδ _ _ _ _ _ hwX ipX ieX

run_cmd do
  for decl in [``wave_product_error, ``integrated_wave_product_error,
      ``normalized_wave_product_tendsto, ``signed_wave_integral_tendsto] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.JacobiGap
end
