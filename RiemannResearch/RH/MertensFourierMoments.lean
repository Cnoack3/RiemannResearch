import RiemannResearch.RH.WeilExplicitFormula.FromPNTPlus.ZetaBounds
import RiemannResearch.RH.MertensFourierKernel
import RiemannResearch.RH.ParetoAtomMellinSignature
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The surviving moment of the parity kernel at a zeta zero

Source: the user's finite Fourier test and the Pareto atom formula
`corrected_fract_integral_eq_zeta`. The parameter here is s itself.
On the critical line, the kernel includes the frequency twist.
-/
noncomputable section
open MeasureTheory Set Filter Topology
namespace RiemannResearch.RH.MertensFourierKernel
open ParetoAtomMellinSignature

def parity (t : ℝ) : ℂ := (↑(⌊Real.exp t⌋₊ % 2 : ℕ) : ℂ)

theorem parity_measurable : Measurable parity :=
  (measurable_of_countable (fun n : ℕ => ((n % 2 : ℕ) : ℂ))).comp
    (Nat.measurable_floor.comp Real.measurable_exp)

theorem parity_le (t : ℝ) : ‖parity t‖ ≤ 1 := by
  unfold parity
  rw [Complex.norm_natCast]
  exact_mod_cast (show ⌊Real.exp t⌋₊ % 2 ≤ 1 by omega)

def twisted (s : ℂ) (t : ℝ) := parity t * Complex.exp (-s * t)

theorem twisted_measurable (s : ℂ) : Measurable (twisted s) :=
  parity_measurable.mul (by fun_prop)

theorem twisted_bound (s : ℂ) (t : ℝ) : ‖twisted s t‖ ≤ Real.exp (-(s.re * t)) := by
  unfold twisted
  rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, neg_mul]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (parity_le _)

def factor (s : ℂ) : ℂ := (1 - 2 * (2 : ℂ) ^ (-s)) / s

theorem laplace_parity {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    (∫ t in Ioi (0 : ℝ), twisted s t) = riemannZeta s * factor s := by
  have h := corrected_fract_integral_eq_zeta 2 (by decide) s hs hs1
  have hi : Real.exp '' Ioi (0 : ℝ) = Ioi 1 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact Real.one_lt_exp_iff.mpr ht
    · intro hx
      exact ⟨Real.log x, Real.log_pos hx, Real.exp_log (lt_trans zero_lt_one hx)⟩
  rw [← hi, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn] at h
  refine Eq.trans ?_ ((congrArg (fun a : ℂ => 2 * a) h).trans ?_)
  · rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    try dsimp only
    rw [← normalizedAtom_floor_eq_corrected_fract 2 _ (Real.exp_pos _).le,
      abs_of_pos (Real.exp_pos t), Complex.real_smul, Complex.cpow_def_of_ne_zero
        (Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'),
      ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp]
    have he : (Real.exp t : ℂ) * Complex.exp ((t : ℂ) * (-s - 1)) =
        Complex.exp (-s * t) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      ring
    unfold twisted parity
    rw [← he]
    change _ = 2 * ((Real.exp t : ℂ) * (↑((⌊Real.exp t⌋₊ % 2 : ℕ) / (↑(2 : ℕ) : ℝ)) *
      Complex.exp ((t : ℂ) * (-s - 1))))
    push_cast
    ring
  · dsimp only [factor]
    push_cast
    ring

private def integrand (r : ℕ) (s : ℂ) (t : ℝ) : ℂ :=
  twisted s t * (-(t : ℂ))^r

private def transform (r : ℕ) (s : ℂ) := ∫ t in Ioi (0 : ℝ), integrand r s t

private theorem meas (r : ℕ) (s : ℂ) : Measurable (integrand r s) :=
  (twisted_measurable s).mul (by fun_prop)

private theorem majorant (r : ℕ) {s : ℂ} (hs : 1 / 4 < s.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖integrand r s t‖ ≤ t^r * Real.exp (-(1/4 * t)) := by
  unfold integrand
  rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht,
    mul_comm]
  exact mul_le_mul_of_nonneg_left ((twisted_bound _ _).trans
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hs.le ht)))) (by positivity)

private theorem int_majorant (r : ℕ) :
    IntegrableOn (fun t : ℝ => t^r * Real.exp (-(1/4 * t))) (Ioi 0) := by
  simpa only [Real.rpow_one, Real.rpow_natCast, neg_mul] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow
      (show (-1 : ℝ) < r by linarith [Nat.cast_nonneg (α := ℝ) r])
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1/4))

private theorem transform_deriv (r : ℕ) {s : ℂ} (hs : 1 / 4 < s.re) :
    HasDerivAt (transform r) (transform (r+1) s) s := by
  have hu : {z : ℂ | 1 / 4 < z.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  have hi : IntegrableOn (integrand r s) (Ioi (0 : ℝ)) := by
    refine (int_majorant r).mono' (meas r s).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact majorant r hs (mem_Ioi.mp ht).le
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := integrand r) (F' := integrand (r+1)) hu
    (.of_forall fun z => (meas r z).aestronglyMeasurable) hi
    (meas (r+1) s).aestronglyMeasurable ?_ (int_majorant (r+1)) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact fun z hz => majorant _ hz (mem_Ioi.mp ht).le
  · filter_upwards with t
    intro z _
    have hd := (((hasDerivAt_id' z).neg.mul_const (t : ℂ)).cexp.const_mul
      (parity t)).mul_const ((-(t : ℂ))^r)
    unfold integrand twisted
    have he : parity t * Complex.exp (-z * t) * (-(t : ℂ)) ^ (r+1) =
        parity t * (Complex.exp (-z * t) * (-1 * t)) * (-(t : ℂ))^r := by
      rw [pow_succ]
      ring
    rw [he]
    exact hd

private theorem iter_transform (r : ℕ) {s : ℂ} (hs : 1 / 4 < s.re) :
    iteratedDeriv r (transform 0) s = transform r s := by
  induction r generalizing s with
  | zero => simp
  | succ r ih =>
    have he : iteratedDeriv r (transform 0) =ᶠ[𝓝 s] transform r := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs]
        with z hz
      exact ih hz
    rw [iteratedDeriv_succ, he.deriv_eq, (transform_deriv r hs).deriv]

theorem parity_moment {ρ : ℂ} (hr : ρ.re = 1 / 2) (r : ℕ) :
    moment (twisted ρ) r = (-1 : ℂ)^r * iteratedDeriv r (riemannZeta * factor) ρ := by
  have h1 : ρ ≠ 1 := by intro e; norm_num [e] at hr
  have he : transform 0 =ᶠ[𝓝 ρ] riemannZeta * factor := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show 0 < ρ.re by linarith), eventually_ne_nhds h1] with z hz h1z
    simpa [transform, integrand] using laplace_parity hz h1z
  rw [← (he.iteratedDeriv r).self_of_nhds, iter_transform r (by linarith)]
  unfold moment transform integrand
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  try dsimp only
  rw [neg_eq_neg_one_mul (t : ℂ), mul_pow, mul_left_comm, ← mul_assoc ((-1 : ℂ)^r),
    ← mul_pow]
  norm_num

theorem zero_moments {ρ : ℂ} (hr : ρ.re = 1 / 2) {m : ℕ}
    (ho : analyticOrderAt riemannZeta ρ = (m : ℕ∞)) :
    (∀ j < m, moment (twisted ρ) j = 0) ∧
      moment (twisted ρ) m =
        (-1 : ℂ)^m * (factor ρ * iteratedDeriv m riemannZeta ρ) := by
  have h1 : ρ ≠ 1 := by intro e; norm_num [e] at hr
  have h0 : ρ ≠ 0 := by intro e; norm_num [e] at hr
  have hz := analyticAt_riemannZeta h1
  have hf : AnalyticAt ℂ factor ρ := by
    unfold factor
    simp only [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
    fun_prop (disch := assumption)
  have hv := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hz).mp ho
  have hmul (j : ℕ) (hj : j ≤ m) : moment (twisted ρ) j =
      (-1 : ℂ)^j * (factor ρ * iteratedDeriv j riemannZeta ρ) := by
    rw [parity_moment hr, iteratedDeriv_mul (hz.contDiffAt) (hf.contDiffAt),
      Finset.sum_range_succ, Finset.sum_eq_zero (fun k hk => by
        rw [hv.1 k ((Finset.mem_range.mp hk).trans_le hj), mul_zero, zero_mul])]
    simp [mul_comm]
  refine ⟨fun j hj => ?_, hmul m le_rfl⟩
  rw [hmul j hj.le, hv.1 j hj, mul_zero, mul_zero]


theorem multiplier_ne_zero {ρ : ℂ} (hr : ρ.re = 1 / 2) :
    1 - 2 * (2 : ℂ) ^ (-ρ) ≠ 0 := by
  have he : 2 * (2 : ℂ) ^ (-ρ) = (2 : ℂ) ^ (1 - ρ) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one]
  rw [he]
  have hh : 1 < ‖(2 : ℂ) ^ (1 - ρ)‖ := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.one_lt_rpow (by norm_num) (by rw [Complex.sub_re, Complex.one_re, hr]; norm_num)
  intro h
  rw [← sub_eq_zero.mp h, norm_one] at hh
  exact lt_irrefl _ hh

/-- For the actual parity kernel all moment hypotheses are discharged by the order of ζ. -/
theorem parity_kernel_L2 {ρ : ℂ} (hr : ρ.re = 1 / 2) {n : ℕ}
    (ho : analyticOrderAt riemannZeta ρ = ((n+1 : ℕ) : ℕ∞)) :
    Tendsto (fun Y : ℝ => ∫ x in Set.Icc (0 : ℝ) 1,
      ‖kernelError n (twisted ρ) (factor ρ * iteratedDeriv (n+1) riemannZeta ρ) Y x‖^2)
      atTop (𝓝 0) := by
  obtain ⟨hv, he⟩ := zero_moments hr ho
  exact error_L2 n _ (twisted_measurable ρ)
    (fun t _ => by simpa only [hr] using twisted_bound ρ t) hv he

end RiemannResearch.RH.MertensFourierKernel
