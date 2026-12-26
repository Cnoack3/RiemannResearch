import RiemannResearch.Analysis.MidpointDetector
import RiemannResearch.RH.ChebyshevMellin
import RiemannResearch.RH.ChebyshevMidpoint
import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# The floor correction in the midpoint detector

The logarithm of the convolution exponential is sampled at integers.
Adding n Λ(n) to its coefficients produces an exact summatory identity.
Abel summation then identifies the correction as the Mellin transform of
the centered fractional part times ψ. This proves regularity on Re s > 0,
which suffices on every detector ray near its endpoint.
-/
noncomputable section
open Filter MeasureTheory Set Asymptotics
open scoped Topology ArithmeticFunction
open RiemannResearch.RH.ChebyshevMidpoint RiemannResearch.RH.ChebyshevMellin
namespace RiemannResearch.Analysis.MidpointDetector

def augmented (n : ℕ) : ℝ := psiMid n + n * Λ n

theorem augmented_sum (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, augmented k) = (n + 1/2 : ℝ) * psiNat n := by
  induction n with
  | zero => simp [psiNat_zero]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih,
      augmented, psiMid, psiNat_succ, jump]
    push_cast
    ring

private theorem aug_nonneg (n : ℕ) : 0 ≤ augmented n := by
  cases n with
  | zero => simp [augmented, psiMid]
  | succ n =>
    have h : 0 ≤ psiNat n := Chebyshev.psi_nonneg _
    have h' : 0 ≤ Λ (n+1) := ArithmeticFunction.vonMangoldt_nonneg
    rw [augmented, psiMid, psiNat_succ, jump]
    linarith [show (0 : ℝ) ≤ ((n+1 : ℕ) : ℝ) * Λ (n+1) by positivity]

private theorem aug_bound :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, augmented k) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (2 : ℝ)) := by
  refine IsBigO.of_bound (2 * (Real.log 4 + 4)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [augmented_sum, Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (by positivity) (show 0 ≤ psiNat n from Chebyshev.psi_nonneg _)),
    Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (sq_nonneg _)]
  have hp : 0 ≤ psiNat n := Chebyshev.psi_nonneg _
  have hl : psiNat n ≤ (Real.log 4 + 4) * n :=
    Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)
  exact (mul_le_mul (by linarith : (n : ℝ) + 1/2 ≤ 2 * n)
    hl hp (by positivity)).trans_eq (by ring)

/-- The centered sawtooth includes the sign at the integer endpoints. -/
def saw (x : ℝ) : ℂ :=
  (Ioi (1 : ℝ)).indicator (fun u : ℝ =>
    ((((⌊u⌋₊ : ℝ) + 1/2 - u) * Chebyshev.psi u : ℝ) : ℂ)) x

private theorem saw_bound (x : ℝ) :
    ‖saw x‖ ≤ ‖(Real.log 4 + 4) * x‖ := by
  by_cases hx : 1 < x
  · have hx0 : 0 ≤ x := by linarith
    rw [saw, indicator_of_mem (mem_Ioi.mpr hx), Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (Chebyshev.psi_nonneg _)]
    have h : |(⌊x⌋₊ : ℝ) + 1/2 - x| ≤ 1 :=
      abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one x], by linarith [Nat.floor_le hx0]⟩
    exact (mul_le_of_le_one_left (Chebyshev.psi_nonneg _) h).trans
      ((Chebyshev.psi_le_const_mul_self hx0).trans (le_abs_self _))
  · rw [saw, indicator_of_notMem (show x ∉ Ioi (1 : ℝ) from hx), norm_zero]
    exact norm_nonneg _

private theorem saw_local : LocallyIntegrableOn saw (Ioi 0) := by
  have hm : Measurable saw :=
    (Complex.continuous_ofReal.measurable.comp
      ((((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
        Nat.measurable_floor).add_const (1/2) |>.sub measurable_id).mul
        psi_measurable)).indicator measurableSet_Ioi
  have hc : Continuous (fun x : ℝ => (Real.log 4 + 4) * x) :=
    continuous_const.mul continuous_id
  exact (hc.locallyIntegrable.locallyIntegrableOn _).mono hm.aestronglyMeasurable
    (Eventually.of_forall saw_bound)

private theorem saw_top : saw =O[atTop] (fun x : ℝ => x ^ (-(-1 : ℝ))) := by
  refine IsBigO.of_bound ‖Real.log 4 + 4‖ (Eventually.of_forall fun x => ?_)
  simpa only [norm_mul, neg_neg, Real.rpow_one] using saw_bound x

private theorem saw_zero (b : ℝ) : saw =O[𝓝[>] 0] (fun x : ℝ => x ^ (-b)) := by
  refine IsBigO.of_bound 0 ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds
    (zero_lt_one : (0 : ℝ) < 1))] with x hx
  rw [saw, indicator_of_notMem (show x ∉ Ioi (1 : ℝ) from not_lt.mpr hx.le),
    norm_zero, zero_mul]

def correction (s : ℂ) : ℂ := (s + 1) * mellin saw (-(s + 1))

theorem correction_diff {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ correction s := by
  have hd := mellin_differentiableAt_of_isBigO_rpow (s := -(s + 1))
    saw_local saw_top (by simp; linarith) (saw_zero ((-(s + 1)).re - 1)) (by linarith)
  exact (differentiableAt_id.add_const (1 : ℂ)).mul
    (hd.comp (f := fun w : ℂ => -(w + 1)) s
      (differentiableAt_id.add_const (1 : ℂ)).neg)

private theorem mellin_saw (s : ℂ) :
    mellin saw (-(s + 1)) =
      ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-(s + 1) - 1) * saw x := by
  rw [mellin]
  simp only [smul_eq_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · intro x hx
    simp [saw, indicator_of_notMem hx]
  · intro x hx
    have h : x ∉ Ioi (1 : ℝ) := fun e => hx (mem_Ioi.mpr
      (lt_trans zero_lt_one (mem_Ioi.mp e)))
    simp [saw, indicator_of_notMem h]

private theorem augmented_transform {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (augmented n : ℂ)) (s + 1) =
      (s + 1) * (-deriv riemannZeta s / (s * riemannZeta s)) + correction s := by
  have hs' : 2 < (s + 1).re := by simp; linarith
  rw [LSeries_eq_mul_integral_of_nonneg augmented (by norm_num : (0 : ℝ) ≤ 2)
    hs' aug_bound aug_nonneg, correction, mellin_saw, ← psi_mellin_identity hs, ← mul_add]
  have hi := mellinConvergent_of_isBigO_rpow (s := -(s + 1))
    saw_local saw_top (by simp; linarith) (saw_zero ((-(s + 1)).re - 1)) (by linarith)
  have hi' : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-(s + 1) - 1) * saw x) (Ioi 1) :=
    IntegrableOn.mono_set hi (Ioi_subset_Ioi zero_le_one)
  rw [← integral_add (psi_mellin_integrable hs) hi']
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hp : 0 < x := lt_trans zero_lt_one hx
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hpsi : psiNat ⌊x⌋₊ = Chebyshev.psi x := by
    unfold psiNat
    rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
  dsimp only
  rw [← Complex.ofReal_sum, augmented_sum, hpsi, saw, indicator_of_mem hx,
    show -(s + 1 + 1) = -(s + 1) - 1 by ring, Complex.cpow_sub _ _ hx0, Complex.cpow_one]
  push_cast
  field_simp
  ring

private theorem shift_identity {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (psiMid n : ℂ)) (s + 1) =
      LSeries (fun n => (augmented n : ℂ)) (s + 1) -
      LSeries (fun n => (Λ n : ℂ)) s := by
  have ha : LSeriesSummable (fun n => (augmented n : ℂ)) (s + 1) :=
    LSeriesSummable_of_sum_norm_bigO_and_nonneg aug_bound aug_nonneg (by norm_num)
      (by simp; linarith)
  have hl := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  unfold LSeries
  rw [← Summable.tsum_sub ha hl]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [LSeries.term_of_ne_zero hn, augmented, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_natCast, Complex.cpow_add _ _ hn', Complex.cpow_one]
  field_simp
  ring

/-- The exponential of the shifted Dirichlet series of the recovered
convolution logarithm. No claim of convergence of that series on the
critical line is used. -/
def original (F : ℕ → ℝ) (s : ℂ) : ℂ :=
  Complex.exp (LSeries (fun n => (logCoeff F n : ℂ)) (s + 1))

theorem continuation {s : ℂ} (hs : 1 < s.re) :
    original coeff s = model correction s := by
  have hs0 : s ≠ 0 := by intro he; norm_num [he] at hs
  simp only [original, log_coeff, shift_identity hs, augmented_transform hs,
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, model,
    logDeriv_apply]
  congr 1
  rw [mul_comm s (riemannZeta s), ← div_div, neg_div]
  field_simp
  ring

theorem midpoint_limit (t : ℝ) :
    Tendsto (fun u : ℝ => ‖model correction (ray (line t) u)‖ ^ u)
      (𝓝[>] 0) (𝓝 (detector t)) :=
  radial t (correction_diff (by norm_num [line])).continuousAt

end RiemannResearch.Analysis.MidpointDetector
