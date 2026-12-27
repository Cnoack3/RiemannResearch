import RiemannResearch.RH.MertensFourierTests
import RiemannResearch.RH.MertensCubicEnergy
import RiemannResearch.NumberTheory.PrimeNumberTheorem.MobiusLogBootstrapFinite
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Logarithmic rescaling of the actual Mertens signal -/

noncomputable section
open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ComplexConjugate
namespace RiemannResearch.RH.MertensWeightedEnergy.Fourier
open RiemannResearch.NumberTheory.PrimeNumberTheorem

theorem M_meas : Measurable M := by
  have he : M = fun x => M (⌊x⌋₊ : ℝ) := by ext x; simp [M]
  rw [he]
  exact (measurable_of_countable (fun k : ℕ => M (k : ℝ))).comp Nat.measurable_floor

def raw (t : ℝ) : ℂ := (M (Real.exp t) : ℂ) * Real.exp (-(1/2 * t))

def signal (n : ℕ) (Y : ℝ) : H := pack (fun x => raw (Y*x) / (Y : ℂ)^n)

theorem signal_ae (n : ℕ) {Y : ℝ} (hy : 1 ≤ Y) :
    ∀ᵐ x ∂μ, signal n Y x = raw (Y*x) / (Y : ℂ)^n := by
  apply pack_ae
  refine MemLp.of_bound ?_ (Real.exp Y) ?_
  · apply Measurable.aestronglyMeasurable
    have := M_meas
    unfold raw
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hy0 : 0 ≤ Y := by linarith
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy0]
    refine (div_le_self (norm_nonneg _) (one_le_pow₀ hy)).trans ?_
    unfold raw
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (by have := hx.1; positivity)))).trans
      ((M_abs_le_self (Real.exp_pos _).le).trans
        (Real.exp_le_exp.mpr (mul_le_of_le_one_right hy0 hx.2)))

theorem scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) {Y : ℝ} (hy : 0 < Y) :
    (∫ t in Ioc (0 : ℝ) Y, g t) = ∫ x in Icc (0 : ℝ) 1, Y • g (Y*x) := by
  have he : (fun x : ℝ => Y*x) '' Ioc 0 1 = Ioc 0 Y := by
    ext x
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mul_pos hy hx.1, mul_le_of_le_one_right hy.le hx.2⟩
    · intro hx
      exact ⟨x/Y, ⟨div_pos hx.1 hy, (div_le_one hy).mpr hx.2⟩, mul_div_cancel₀ _ hy.ne'⟩
  have hd (x : ℝ) : HasDerivAt (fun x => Y*x) Y x := by
    simpa using (hasDerivAt_id' x).const_mul Y
  rw [← he, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
    (fun t _ => (hd t).hasDerivWithinAt)
    (fun _ _ _ _ h => mul_left_cancel₀ hy.ne' h),
    integral_Icc_eq_integral_Ioc, abs_of_pos hy]

theorem energy_rescale {Y : ℝ} (hy : 0 < Y) :
    paretoEnergy (Real.exp Y) = Y * ∫ x in Icc (0 : ℝ) 1, ‖raw (Y*x)‖^2 := by
  have hi : Real.exp '' Ioc 0 Y = Ioc 1 (Real.exp Y) := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨Real.one_lt_exp_iff.mpr ht.1, Real.exp_le_exp.mpr ht.2⟩
    · intro hx
      have hp := lt_trans zero_lt_one hx.1
      exact ⟨Real.log x, ⟨Real.log_pos hx.1, (Real.log_le_iff_le_exp hp).mpr hx.2⟩,
        Real.exp_log hp⟩
  rw [paretoEnergy, intervalIntegral.integral_of_le (Real.one_le_exp_iff.mpr hy.le),
    ← hi, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
    (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn,
    scale _ hy, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  simp only [raw, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), mul_pow, sq_abs]
  have h : Real.exp (-(1/2 * (Y*x))) ^ 2 = (Real.exp (Y*x))⁻¹ := by
    rw [sq, ← Real.exp_add, ← Real.exp_neg]
    congr 1
    ring
  rw [h]
  field_simp

theorem signal_energy (n : ℕ) {Y : ℝ} (hy : 1 ≤ Y) :
    paretoEnergy (Real.exp Y) / Y^(2*n+1) = ‖signal n Y‖^2 := by
  have hy' : 0 < Y := by linarith
  have h : ‖signal n Y‖ ^ 2 = ∫ x in Icc (0 : ℝ) 1, ‖raw (Y*x) / (Y : ℂ)^n‖ ^ 2 := by
    have ht : inner ℂ (signal n Y) (signal n Y) = ((‖signal n Y‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      exact (Complex.ofReal_pow _ _).symm
    apply Complex.ofReal_injective
    rw [← ht, L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [signal_ae n hy] with x hx
    rw [inner_self_eq_norm_sq_to_K, hx]
    exact (Complex.ofReal_pow _ _).symm
  simp only [h, energy_rescale hy', norm_div, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hy', div_pow, integral_div]
  rw [pow_succ, mul_comm 2 n, pow_mul]
  field_simp

end RiemannResearch.RH.MertensWeightedEnergy.Fourier
