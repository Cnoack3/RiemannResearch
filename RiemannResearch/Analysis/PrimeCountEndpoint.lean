import RiemannResearch.Analysis.PrimeCountRounding
import RiemannResearch.Analysis.CountingTail
import RiemannResearch.Analysis.DirichletMeanSquare
import RiemannResearch.Analysis.MontgomeryPrimeLogFourier
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Passage from fixed exponents to the full-height prime sum

Goldston, JNT 27 (1987), Theorem 1 (1.9), gives the fixed exponent input.
This module proves the endpoint passage using the project's Montgomery–Vaughan
mean value bound and the first Mertens estimate. No conjecture about
pair statistics at frequencies above one is used.
-/

noncomputable section
open MeasureTheory Filter Set Zeta23 ArithmeticFunction
open scoped Topology
namespace RiemannResearch.Analysis.CountRounding
open CountingTail DirichletMeanSquare MontgomeryPrimeTrace ZeroOrdinate

def shortD (T b : ℝ) : ℝ := 2*Real.pi^2 * ((∫ t in Ioc (0:ℝ) T, err (T^b) t) / T)

def ShortGoldston : Prop := ∀ b : ℝ, 0 < b → b < 1 →
  Tendsto (fun T => shortD T b - spectral T) atTop (𝓝 (Real.log (1/b)))

def gap (T b : ℝ) : ℝ :=
  2*Real.pi^2 * ((∫ t in Ioc (0:ℝ) T, (estimate (T^b) t - estimate T t)^2) / T)

def coeff (n : ℕ) : ℝ := vonMangoldt n / (Real.sqrt n * Real.log n)

private theorem coeff_le {n : ℕ} {T b : ℝ} (ht : 1 < T) (hb : 0 < b)
    (hn : ⌊T ^ b⌋₊ < n) :
    coeff n ^ 2 ≤ (vonMangoldt n / n) / (b * Real.log T) := by
  have hh : T^b < n := Nat.lt_of_floor_lt hn
  have htp := zero_lt_one.trans ht
  have hp : 0 < (n:ℝ) := lt_trans (by positivity : 0 < T^b) hh
  have hL := Real.log_pos ht
  have h1 : b * Real.log T ≤ Real.log n := by
    rw [← Real.log_rpow htp]
    exact Real.log_le_log (by positivity) hh.le
  have h2 := lt_of_lt_of_le (mul_pos hb hL) h1
  have hn0 : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
  have h3 : vonMangoldt n * (b * Real.log T) ≤ Real.log n ^ 2 := by
    rw [sq]
    exact mul_le_mul (vonMangoldt_le_log) h1 (by positivity) h2.le
  unfold coeff
  rw [div_pow, mul_pow, Real.sq_sqrt hp.le]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h3 hn0]

private theorem join {a b c : ℕ} (h : a ≤ b) (k : b ≤ c) (f : ℕ → ℝ) :
    (∑ n ∈ Finset.Ioc a c, f n) =
      (∑ n ∈ Finset.Ioc a b, f n) + ∑ n ∈ Finset.Ioc b c, f n := by
  have hd : Disjoint (Finset.Ioc a b) (Finset.Ioc b c) := by
    rw [Finset.disjoint_left]
    exact fun _ ha hb => not_lt_of_ge (Finset.mem_Ioc.mp ha).2 (Finset.mem_Ioc.mp hb).1
  have he : Finset.Ioc a c = Finset.Ioc a b ∪ Finset.Ioc b c := by
    ext
    simp only [Finset.mem_union, Finset.mem_Ioc]
    omega
  rw [he, Finset.sum_union hd]

private theorem sum_coeff_le {T b : ℝ} (ht : 1 < T) (hb : 0 < b) (hu : b ≤ 1) :
    ∑ n ∈ Finset.Ioc ⌊T ^ b⌋₊ ⌊T⌋₊, coeff n ^ 2 ≤
      (primeLogCDF T 1 - primeLogCDF T b) / b := by
  have ha : ⌊T ^ b⌋₊ ≤ ⌊T⌋₊ := Nat.floor_le_floor
    (by simpa using Real.rpow_le_rpow_of_exponent_le ht.le hu)
  refine (Finset.sum_le_sum (s:=Finset.Ioc ⌊T ^ b⌋₊ ⌊T⌋₊)
    (fun n hn => coeff_le ht hb (Finset.mem_Ioc.mp hn).1)).trans (le_of_eq ?_)
  unfold primeLogCDF
  rw [Real.rpow_one, join (f:=fun n : ℕ => vonMangoldt n / (n:ℝ))
    (Nat.zero_le  ⌊T ^ b⌋₊) ha, ← Finset.sum_div]
  ring

theorem gap_estimate {T b : ℝ} (ht : 1 < T) (hb : 0 < b) (hu : b ≤ 1) :
    gap T b ≤ 106 * ((primeLogCDF T 1 - primeLogCDF T b) / b) := by
  classical
  have ht0 := zero_lt_one.trans ht
  let s := Finset.Ioc ⌊T ^ b⌋₊ ⌊T⌋₊
  let n : ↥s → ℕ := fun j => j.1
  let a : ↥s → ℂ := fun j => (coeff (n j) : ℂ)
  let w : ↥s → ℝ := fun j => Real.log (n j)
  have hN : ⌊T ^ b⌋₊ ≤ ⌊T⌋₊ := Nat.floor_le_floor
    (by simpa using Real.rpow_le_rpow_of_exponent_le ht.le hu)
  have hA : 1 ≤ ⌊T ^ b⌋₊ := Nat.le_floor (by simpa using Real.one_le_rpow ht.le hb.le)
  have hnj (j : ↥s) : 1 ≤ n j := hA.trans (Finset.mem_Ioc.mp j.2).1.le
  have hp := integral_log_polynomial_norm_sq_le a n Subtype.val_injective hnj ⌊T⌋₊
    (fun j => (Finset.mem_Ioc.mp j.2).2) 0 T
  have he (t : ℝ) : estimate (T^b) t - estimate T t = (polynomial a w t).im / Real.pi := by
    let f (k : ℕ) := vonMangoldt k * Real.sin (t*Real.log k) / (Real.sqrt k * Real.log k)
    have hfi (j : ↥s) : (a j * phase (w j) t).im = f (n j) := by
      have hi : (phase (w j) t).im = Real.sin (w j*t) := Complex.exp_ofReal_mul_I_im _
      change ((coeff (n j) : ℂ) * phase (w j) t).im = _
      rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero,
        hi, mul_comm (w j)]
      unfold coeff f w
      ring
    have hsum : (polynomial a w t).im = ∑ k ∈ s, f k := by
      rw [polynomial, Complex.im_sum]
      simp_rw [hfi]
      exact Finset.sum_coe_sort s f
    rw [hsum]
    change (smooth t - (∑ k ∈ Finset.Ioc 1 ⌊T ^ b⌋₊, f k) / Real.pi) -
      (smooth t - (∑ k ∈ Finset.Ioc 1 ⌊T⌋₊, f k) / Real.pi) = _
    rw [join hA hN f]
    unfold s
    ring
  have hd : Continuous (fun t => (estimate (T^b) t - estimate T t)^2) :=
    ((continuous_estimate _).sub (continuous_estimate _)).pow _
  have hq : (∫ t in (0:ℝ)..T, (estimate (T^b) t - estimate T t)^2) ≤
      (∫ t in (0:ℝ)..T, ‖polynomial a w t‖^2) / Real.pi^2 := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_mono_on ht0.le (hd.intervalIntegrable _ _)
      ((((polynomial_continuous a w).norm.pow 2).div_const _).intervalIntegrable _ _) ?_
    intro t _
    rw [he, div_pow]
    exact div_le_div_of_nonneg_right (sq_le_sq.mpr (by
      simpa using Complex.abs_im_le_norm (polynomial a w t))) (sq_nonneg _)
  have hco : (∑ j, ‖a j‖^2) = ∑ k ∈ s, coeff k ^ 2 := by
    simp only [a, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact Finset.sum_coe_sort s (fun k => coeff k ^ 2)
  have hs : 0 ≤ ∑ j, ‖a j‖^2 := by positivity
  have hct : T-0+52*(⌊T⌋₊:ℝ) ≤ 53*T := by linarith [Nat.floor_le ht0.le]
  have hpp : (∫ t in (0:ℝ)..T, ‖polynomial a w t‖^2) ≤ 53*T*∑ j, ‖a j‖^2 :=
    hp.trans (mul_le_mul_of_nonneg_right hct hs)
  rw [hco] at hpp
  unfold gap
  rw [← intervalIntegral.integral_of_le ht0.le]
  refine le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (hq.trans (div_le_div_of_nonneg_right hpp
      (sq_nonneg _))) ht0.le) (by positivity)) ?_
  calc
    _ = 106 * ∑ k ∈ s, coeff k ^ 2 := by field_simp [Real.pi_ne_zero]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_coeff_le ht hb hu) (by norm_num)

private theorem young_sq (x y r : ℝ) (hr : 0 < r) :
    |x^2-y^2| ≤ r*y^2 + (1+1/r)*(x-y)^2 := by
  have h1 : 0 ≤ (r*y-(x-y))^2 / r := div_nonneg (sq_nonneg _) hr.le
  have h2 : 0 ≤ (r*y+(x-y))^2 / r := div_nonneg (sq_nonneg _) hr.le
  apply abs_le.mpr
  constructor
  · field_simp at h2 ⊢
    nlinarith [mul_nonneg hr.le (sq_nonneg (x-y))]
  · field_simp at h1 ⊢
    nlinarith

theorem D_compare {T r : ℝ} (ht : 0 < T) (hr : 0 < r) (b : ℝ) :
    |D T - shortD T b| ≤ r * shortD T b + (1+1/r) * gap T b := by
  let μ := volume.restrict (Ioc (0:ℝ) T)
  let g (t : ℝ) := (estimate (T^b) t - estimate T t)^2
  have hc : Continuous g := ((continuous_estimate _).sub (continuous_estimate _)).pow _
  have hi : Integrable g μ := (hc.intervalIntegrable 0 T).1
  have he : |(∫ t, err T t ∂μ) - ∫ t, err (T^b) t ∂μ| ≤
      r * (∫ t, err (T^b) t ∂μ) + (1+1/r) * (∫ t, g t ∂μ) := by
    have hi1 : Integrable (err T) μ := err_integrable T T
    have hi2 : Integrable (err (T^b)) μ := err_integrable _ _
    rw [← integral_sub hi1 hi2, ← integral_const_mul, ← integral_const_mul (1+1/r),
      ← integral_add (hi2.const_mul _) (hi.const_mul _), ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono (hi1.sub hi2).norm ((hi2.const_mul _).add (hi.const_mul _)) ?_)
    intro t
    dsimp only [err,g]
    rw [Real.norm_eq_abs]
    have h := young_sq ((Ncount 0 t:ℝ) - estimate T t)
      ((Ncount 0 t:ℝ) - estimate (T^b) t) r hr
    rw [sub_sub_sub_cancel_left] at h
    exact h
  unfold D shortD gap
  rw [← mul_sub, ← sub_div, abs_mul, abs_div, abs_of_pos ht, abs_of_pos
    (show 0 < 2*Real.pi^2 by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he ht.le)
    (by positivity)) (le_of_eq ?_)
  unfold μ g
  ring

private theorem spectral_eventually (hm : UnitMoments) :
    ∀ᶠ T in atTop, spectral T ≤ 4 := by
  have h := (hm.1.mul_const (Real.pi^2/6)).sub hm.2
  have hc : (4:ℝ)/3 * (Real.pi^2/6) - 1/3 < 4 := by
    nlinarith [Real.pi_lt_four,Real.pi_pos]
  filter_upwards [h.eventually (gt_mem_nhds hc), eventually_ge_atTop (9:ℝ)] with T hh ht
  exact (spectral_bound ht).trans hh.le

private theorem cdf_limit {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun T => primeLogCDF T b) atTop (𝓝 b) := by
  have h : Tendsto (fun T => (Real.log 4 + 4) / Real.log T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_gt_atTop (1:ℝ), h.eventually (gt_mem_nhds hε)] with T ht he
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (primeLogCDF_error ht hb) he

/-- No uniformity in b is required. Choose the short polynomial first and
only afterwards take the large height limit. -/
theorem full_of_short (hg : ShortGoldston) (hm : UnitMoments) : GoldstonResidual := by
  unfold GoldstonResidual
  rw [Metric.tendsto_nhds]
  intro ε hε
  let r := min (1/2:ℝ) (ε / 500)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1/2 := min_le_left _ _
  have hre : r ≤ ε/500 := min_le_right _ _
  let b := 1/(1+r^2)
  have hb : 0 < b := by unfold b; positivity
  have hu : b < 1 := (div_lt_one (by positivity : 0 < 1+r^2)).mpr (by nlinarith)
  have hq : 1/b = 1+r^2 := by unfold b; rw [one_div, one_div, inv_inv]
  have hlog : |Real.log (1/b)| ≤ r^2 := by
    rw [hq, abs_of_nonneg (Real.log_nonneg (by nlinarith))]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+r^2)]
  have hgap := ((cdf_limit (b:=1) zero_le_one).sub (cdf_limit hb.le)).div_const b
  have hh : (1-b)/b < 2*r^2 := by
    rw [sub_div,hq,div_self hb.ne']
    nlinarith
  have hs := (Metric.tendsto_nhds.mp (hg b hb hu)) (r^2) (by positivity)
  filter_upwards [hs,hgap.eventually (gt_mem_nhds hh), spectral_eventually hm,
    eventually_gt_atTop (1:ℝ)] with T hT hqT hspec ht
  rw [Real.dist_eq,sub_zero]
  rw [Real.dist_eq] at hT
  have hdiff : |shortD T b - spectral T| ≤ 2*r^2 := by
    exact abs_le.mpr (by constructor <;>
      linarith only [(abs_lt.mp hT).1,(abs_lt.mp hT).2,(abs_le.mp hlog).1,(abs_le.mp hlog).2])
  have hd : shortD T b ≤ 5 := by nlinarith [(abs_le.mp hdiff).2]
  have he : gap T b ≤ 212*r^2 := by
    have he' := gap_estimate ht hb hu.le
    change (primeLogCDF T 1 - primeLogCDF T b) / b < 2*r^2 at hqT
    linarith
  have hc := D_compare (zero_lt_one.trans ht) hr b
  have hb' : (1+1/r) * (212*r^2) = 212*r^2 + 212*r := by field_simp
  have hsum := abs_sub_le (D T) (shortD T b) (spectral T)
  have hsmall : r^2 ≤ r := by nlinarith
  linarith only [hsum, hc, hdiff, mul_le_mul_of_nonneg_left hd hr.le,
    mul_le_mul_of_nonneg_left he (show 0 ≤ 1+1/r by positivity), hb', hsmall, hre, hε]

theorem rounding_of_short (hg : ShortGoldston) (hm : UnitMoments) :
    5/9 + 2/(3*Real.pi^2) ≤ liminf fraction atTop :=
  rounding_bound (full_of_short hg hm) hm

#print axioms gap_estimate
#print axioms full_of_short
#print axioms rounding_of_short
end RiemannResearch.Analysis.CountRounding
