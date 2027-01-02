import RiemannResearch.Analysis.TwoPrimeUnitLimit
import RiemannResearch.Analysis.TwoPrimeArithmetic
import RiemannResearch.Analysis.TwoPrimeMellinLaw
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Nat.Choose.Sum
import RiemannResearch.Analysis.MellinSampleRigidity
import RiemannResearch.Analysis.MellinSamplePositive
import RiemannResearch.Analysis.XiPoissonUnitCriterion
import RiemannResearch.Probability.SineProcessExistence

/-!
# The uniform page 12 expansion

Source: user-provided argument for (15) in UnitLimit_Two_Prime_Rigidity.
We use the binomial series twice, with a larger radius for the discarded
terms. A centered binomial transform gives the Chebyshev approximation.
All estimates are independent of zero statistics.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.TwoPrime
open MellinSampling MellinSamplePositive ActualZeroOrdinate AriasRodgersHeight PoissonWindow
open ThreePrimeFirstGap MontgomeryPositiveGap MicroscopicRankCover
open RiemannResearch.Probability.OrderedPalm

private def rise (a : ℝ) (j : ℕ) : ℝ :=
  (∏ i ∈ Finset.range j, (a + i)) / j.factorial

private theorem rise_nn {a : ℝ} (ha : 0 ≤ a) (j : ℕ) : 0 ≤ rise a j := by
  unfold rise
  positivity

private theorem choose_prod {K : Type} [Field K] [CharZero K] (a : K) (j : ℕ) :
    Ring.choose a j = (∏ i ∈ Finset.range j, (a - i)) / j.factorial := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)), mul_comm, ← nsmul_eq_mul,
    ← Ring.descPochhammer_eq_factorial_smul_choose]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ]
    simp [Polynomial.smeval_natCast]

private theorem rise_sum (a r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    HasSum (fun j => rise a j * r ^ j) ((1-r) ^ (-a)) := by
  have hnr : ‖-r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hr] using hr'
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -a)).hasSum
    (y := -r) (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_one,
        ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
      exact hnr)
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun j => ?_
  rw [binomialSeries_apply, choose_prod]
  rw [List.ofFn_const, List.prod_replicate, smul_eq_mul]
  have he (n : ℕ) :
      (∏ i ∈ Finset.range n, (-a - (i:ℝ))) * (-r)^n =
      (∏ i ∈ Finset.range n, (a + (i:ℝ))) * r^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, pow_succ, pow_succ,
        mul_mul_mul_comm, ih]
      ring
  unfold rise
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, he]

private theorem cpow_series (a z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun j => Ring.choose a j * z ^ j) ((1+z) ^ a) := by
  have h := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum
    (y := z) (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_one,
        ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
      exact hz)
  rw [zero_add] at h
  refine h.congr_fun fun j => ?_
  rw [binomialSeries_apply]
  simp [smul_eq_mul]

private theorem rise_partial {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hr' : r < 1) (I : Finset ℕ) :
    ∑ j ∈ I, rise a j * r^j ≤ (1-r)^(-a) := by
  apply ge_of_tendsto (rise_sum a r hr hr')
  filter_upwards [eventually_ge_atTop I] with J hJ
  exact Finset.sum_le_sum_of_subset_of_nonneg hJ fun j _ _ =>
    mul_nonneg (rise_nn ha j) (by positivity)

private def bpPhase (u : ℝ) := Complex.exp (Complex.I * (u : ℂ) * Real.log (3/2))

private theorem bin_eq (u : ℝ) (j : ℕ) :
    binomialReal u j = (bpPhase u * Ring.choose (Complex.I * (u : ℂ)) j * (1/16 : ℂ)^j).re := by
  simp only [binomialReal, bpPhase]
  rw [choose_prod, div_pow, one_pow]
  congr 1
  ring

private theorem bin_le {u a : ℝ} (hu : 0 ≤ u) (ha : u ≤ a) (j : ℕ) :
    |binomialReal u j| ≤ rise a j * (1/16 : ℝ)^j := by
  rw [bin_eq]
  refine (Complex.abs_re_le_norm _).trans ?_
  have hp : ‖bpPhase u‖ = 1 := by simp [bpPhase, Complex.norm_exp]
  rw [norm_mul, norm_mul, hp, one_mul, norm_pow, norm_div, norm_one, choose_prod,
    norm_div, norm_prod]
  norm_num [rise]
  gcongr with i
  refine (norm_sub_le _ _).trans ?_
  simpa [norm_mul, abs_of_nonneg hu] using ha

theorem binomial_majorant {R u : ℝ} (hR : 1 ≤ R) (hl : R ≤ u) (hh : u ≤ 2 * R)
    (I : Finset ℕ) :
    ∑ j ∈ I, |binomialReal u j| ≤ (16/15 : ℝ) ^ (2 * R) := by
  refine (Finset.sum_le_sum fun j _ => bin_le (by linarith) hh j).trans ?_
  have h := rise_partial (a := 2 * R) (r := 1/16) (by linarith) (by norm_num) (by norm_num) I
  rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num),
    show (1-1/16:ℝ)⁻¹ = 16/15 by norm_num] at h
  exact h

private theorem probe_series (u : ℝ) (x : unitInterval) :
    HasSum (fun j => binomialReal u j * (x:ℝ)^j) (vProbe u x) := by
  have hx := x.property.1
  have hx' := x.property.2
  have hz : ‖((x:ℝ):ℂ)/16‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
    norm_num
    linarith
  have h := (cpow_series (Complex.I * (u:ℂ)) _ hz).mul_left (bpPhase u)
  have e : (bpPhase u * (1 + ((x:ℝ):ℂ)/16)^(Complex.I * (u:ℂ))).re = vProbe u x := by
    have hp : 0 < 1+(x:ℝ)/16 := by positivity
    rw [show (1 + ((x:ℝ):ℂ)/16) = ((1 + (x:ℝ)/16 : ℝ):ℂ) by push_cast; rfl,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne'), ← Complex.ofReal_log hp.le,
      bpPhase, ← Complex.exp_add, vProbe_apply, Real.log_mul (by norm_num) hp.ne',
      ← Complex.exp_ofReal_mul_I_re]
    push_cast
    congr 2
    ring
  rw [← e]
  refine (Complex.hasSum_re h).congr_fun fun j => ?_
  rw [bin_eq, ← Complex.re_mul_ofReal, Complex.ofReal_pow]
  congr 1
  rw [mul_assoc, ← mul_pow]
  ring

private theorem quarter_small {R : ℝ} (hR : 1 ≤ R) :
    (1/4:ℝ) ^ binomialOrder R * (1-1/4:ℝ)^(-(2 * R)) ≤ Real.exp (-7*R) := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num),
      Real.rpow_def_of_pos (by norm_num), ← Real.exp_add, Real.exp_le_exp]
  have hj : 8*R ≤ (binomialOrder R:ℝ) := Nat.le_ceil _
  have hq : Real.log (1/4) ≤ -1 := by
    rw [one_div, Real.log_inv, neg_le_neg_iff, Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hq' : -(1/2) ≤ Real.log (1-1/4) := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (1-1/4)⁻¹)
    rw [Real.log_inv] at ht
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α:=ℝ) (binomialOrder R)),
    mul_le_mul_of_nonneg_right hq' (show 0 ≤ R by linarith)]

theorem binomial_remainder {R u : ℝ} (hR : 1 ≤ R) (hl : R ≤ u) (hh : u ≤ 2 * R)
    (x : unitInterval) :
    |vProbe u x - ∑ j ∈ Finset.range (binomialOrder R + 1), binomialReal u j * (x:ℝ)^j| ≤
      Real.exp (-7*R) := by
  let J := binomialOrder R
  have hx := x.property.1
  have hx' := x.property.2
  refine le_of_tendsto (((probe_series u x).tendsto_sum_nat.sub_const
    (∑ j ∈ Finset.range (J+1), binomialReal u j * (x:ℝ)^j)).abs) ?_
  filter_upwards [eventually_ge_atTop (J+1)] with m hm
  rw [← Finset.sum_range_add_sum_Ico _ hm, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ j ∈ Finset.Ico (J+1) m,
    (1/4:ℝ)^J * (rise (2 * R) j * (1/4)^j)) (Finset.sum_le_sum fun j hj => ?_) ?_
  · rw [abs_mul, abs_pow, abs_of_nonneg hx]
    refine (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx hx')).trans ?_
    refine (bin_le (by linarith) hh j).trans ?_
    rw [show (1/16:ℝ) = 1/4 * (1/4) by norm_num, mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (show J ≤ j by have := (Finset.mem_Ico.mp hj).1; omega))
      (mul_nonneg (rise_nn (by linarith) _) (by positivity))
  · rw [← Finset.mul_sum]
    refine le_trans ?_ (quarter_small hR)
    exact mul_le_mul_of_nonneg_left
      (rise_partial (by linarith) (by norm_num) (by norm_num) _) (by positivity)

def centeredWeight (d i : ℕ) : ℝ := (Nat.choose (2*d) i : ℝ) / 2^(2*d)
def centeredIndex (d i : ℕ) : ℕ := (i-d) + (d-i)

private theorem wt_nn (d i : ℕ) : 0 ≤ centeredWeight d i := by unfold centeredWeight; positivity

private theorem wt_sum (d : ℕ) : ∑ i ∈ Finset.range (2*d+1), centeredWeight d i = 1 := by
  unfold centeredWeight
  rw [← Finset.sum_div, ← Nat.cast_sum, Nat.sum_range_choose]
  push_cast
  exact div_self (by positivity)

private theorem wt_mgf (d : ℕ) (t : ℝ) :
    ∑ i ∈ Finset.range (2*d+1), centeredWeight d i * Real.exp (t * (i - (d:ℝ))) =
    Real.cosh (t/2) ^ (2*d) := by
  rw [Real.cosh_eq, div_pow, add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ 2*d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub hi']
  push_cast
  rw [show (i:ℝ)*(t/2) + (2*(d:ℝ)-i)* -(t/2) = t*(i-(d:ℝ)) by ring]
  unfold centeredWeight
  ring

private theorem wt_tilt (d : ℕ) (t c : ℝ) :
    ∑ i ∈ Finset.range (2*d+1), centeredWeight d i * Real.exp (t * (i - (d:ℝ)) - c) ≤
    Real.exp (d * t^2/4 - c) := by
  simp only [Real.exp_sub, ← mul_div_assoc, ← Finset.sum_div, wt_mgf]
  apply div_le_div_of_nonneg_right _ (Real.exp_pos _).le
  refine (pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) (2*d)).trans ?_
  rw [← Real.exp_nat_mul]
  push_cast
  exact le_of_eq (congrArg Real.exp (by ring))

theorem centered_binomial_tail (d n : ℕ) (hd : 0 < d) :
    (∑ i ∈ Finset.range (2*d+1), if n < centeredIndex d i then centeredWeight d i else 0) ≤
    2 * Real.exp (-((n:ℝ)^2) / d) := by
  let t := 2 * (n:ℝ) / d
  have ht : 0 ≤ t := by unfold t; positivity
  have h := add_le_add (wt_tilt d t (t*n)) (wt_tilt d (-t) (t*n))
  rw [neg_sq, ← two_mul, ← Finset.sum_add_distrib,
    show (d:ℝ)*t^2/4 - t*n = -((n:ℝ)^2)/d by
      unfold t
      have : (d:ℝ) ≠ 0 := by positivity
      field_simp
      ring] at h
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) h
  have hw := wt_nn d i
  split_ifs with hi
  · unfold centeredIndex at hi
    rcases (show d+n ≤ i ∨ i+n ≤ d by omega) with hl | hl
    · have hh : (d:ℝ)+n ≤ i := by exact_mod_cast hl
      exact le_add_of_le_of_nonneg
        (le_mul_of_one_le_right hw (Real.one_le_exp_iff.mpr (by nlinarith))) (by positivity)
    · have hh : (i:ℝ)+n ≤ d := by exact_mod_cast hl
      exact le_add_of_nonneg_of_le (by positivity)
        (le_mul_of_one_le_right hw (Real.one_le_exp_iff.mpr (by nlinarith)))
  · positivity

def shiftedCoeff (h : ℕ) := (shiftedPair h).1

private theorem sc_rec (h k : ℕ) :
    shiftedCoeff (h+2) k = (if k = 0 then 0 else 4 * shiftedCoeff (h+1) (k-1)) -
      2 * shiftedCoeff (h+1) k - shiftedCoeff h k := rfl

theorem shifted_l1 (h : ℕ) : ∀ n, ∑ k ∈ Finset.range (n+1), |shiftedCoeff h k| ≤ 7^h := by
  induction h using Nat.twoStepInduction with
  | zero => intro n; rw [Finset.sum_range_succ']; simp [shiftedCoeff, shiftedPair]
  | one =>
    intro n
    rw [Finset.sum_range_succ']
    cases n with
    | zero => norm_num [shiftedCoeff, shiftedPair]
    | succ n =>
      rw [Finset.sum_range_succ']
      norm_num [shiftedCoeff, shiftedPair]
  | more h ih ih' =>
    intro n
    have shift : (∑ k ∈ Finset.range (n+1),
        |if k = 0 then (0:ℝ) else 4 * shiftedCoeff (h+1) (k-1)|) ≤ 4 * 7^(h+1) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, abs_mul, if_true,
        abs_zero, add_zero, ← Finset.mul_sum]
      rw [abs_of_pos (by norm_num : (0:ℝ) < 4)]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_succ n)) (fun _ _ _ => abs_nonneg _)) (ih' n)
    simp_rw [sc_rec h]
    refine le_trans (Finset.sum_le_sum fun k _ =>
      (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)) ?_
    simp only [Finset.sum_add_distrib, abs_mul, ← Finset.mul_sum]
    rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hp := pow_nonneg (by norm_num : (0:ℝ) ≤ 7) h
    linarith only [shift, ih n, ih' n, hp, pow_succ (7:ℝ) h, pow_succ (7:ℝ) (h+1)]

private theorem sc_eval (y θ : ℝ) (hc : Real.cos θ = 2 * y - 1) (h : ℕ) :
    ∀ n, h ≤ n → ∑ k ∈ Finset.range (n+1), shiftedCoeff h k * y^k = Real.cos (h*θ) := by
  induction h using Nat.twoStepInduction with
  | zero => intro n _; simp [shiftedCoeff, shiftedPair]
  | one =>
    rintro (_|n) hn
    · omega
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp [shiftedCoeff, shiftedPair, hc]
    ring
  | more h ih ih' =>
    intro n hn
    have sh : (∑ k ∈ Finset.range (n+1),
        (if k = 0 then 0 else 4 * shiftedCoeff (h+1) (k-1)) * y^k) =
        4*y*Real.cos (↑(h+1)*θ) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, if_true, zero_mul, add_zero]
      cases n with
      | zero => omega
      | succ n =>
        rw [← ih' n (by omega), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [pow_succ]
        ring
    simp_rw [sc_rec h, sub_mul, mul_assoc (2:ℝ), Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    rw [sh, ih' n (by omega), ih n (by omega)]
    have e := Real.cos_add_cos ((h+2:ℕ)*θ) (h*θ)
    push_cast at *
    rw [show (((h:ℝ)+2)*θ + h*θ)/2 = (h+1:ℝ)*θ by ring,
      show (((h:ℝ)+2)*θ - h*θ)/2 = θ by ring, hc] at e
    linarith

private theorem wt_cos (d : ℕ) (θ : ℝ) :
    ∑ i ∈ Finset.range (2*d+1), centeredWeight d i * Real.cos (centeredIndex d i * θ) =
      (Real.cos (θ/2) ^ 2)^d := by
  let z : ℂ := (θ:ℂ)/2 * Complex.I
  have e : (∑ i ∈ Finset.range (2*d+1),
      (centeredWeight d i : ℂ) * Complex.exp (↑(((i:ℝ)-d)*θ) * Complex.I)) =
      ((Real.cos (θ/2) : ℂ)^2)^d := by
    have he : (Real.cos (θ/2) : ℂ) = (Complex.exp z + Complex.exp (-z))/2 := by
      rw [Complex.ofReal_cos, Complex.cos]
      unfold z
      push_cast
      ring_nf
    rw [he, ← pow_mul, div_pow, add_pow, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ 2*d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, Nat.cast_sub hi']
    unfold centeredWeight z
    push_cast
    ring_nf
  have h := congrArg Complex.re e
  rw [Complex.re_sum, ← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_re] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro i _
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  unfold centeredIndex
  rcases le_total d i with h | h
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, ← neg_sub (i:ℝ), neg_mul, Real.cos_neg]

private theorem l1_mix (I K : Finset ℕ) (b : ℕ → ℝ) (p : ℕ → ℕ → ℝ)
    (M : ℝ) (hp : ∀ i ∈ I, ∑ k ∈ K, |p i k| ≤ M) :
    (∑ k ∈ K, |∑ i ∈ I, b i * p i k|) ≤ (∑ i ∈ I, |b i|) * M := by
  refine (Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  simp_rw [abs_mul, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hp i hi) (abs_nonneg _)

private theorem eval_mix (I K : Finset ℕ) (b : ℕ → ℝ) (p : ℕ → ℕ → ℝ)
    (v : ℕ → ℝ) :
    (∑ k ∈ K, (∑ i ∈ I, b i * p i k) * v k) =
      ∑ i ∈ I, b i * ∑ k ∈ K, p i k * v k := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private def truncSc (n d i k : ℕ) :=
  if centeredIndex d i ≤ n then shiftedCoeff (centeredIndex d i) k else 0

private theorem cheb_eq (n d k : ℕ) :
    chebyshevCoeff n d k =
    ∑ i ∈ Finset.range (2*d+1), centeredWeight d i * truncSc n d i k := by
  unfold chebyshevCoeff
  refine Finset.sum_congr rfl fun i _ => ?_
  change (if centeredIndex d i ≤ n then
    centeredWeight d i * shiftedCoeff (centeredIndex d i) k else 0) = _
  by_cases h : centeredIndex d i ≤ n <;> simp [truncSc, h]

theorem cheb_l1 (n d : ℕ) :
    ∑ k ∈ Finset.range (n+1), |chebyshevCoeff n d k| ≤ 7^n := by
  simp_rw [cheb_eq]
  refine (l1_mix _ _ (centeredWeight d) (truncSc n d) (7^n) ?_).trans ?_
  · intro i _
    by_cases hi : centeredIndex d i ≤ n
    · simp only [truncSc, if_pos hi]
      exact (shifted_l1 _ _).trans (pow_le_pow_right₀ (by norm_num) hi)
    · simp only [truncSc, if_neg hi, abs_zero, Finset.sum_const_zero]
      positivity
  · simp only [abs_of_nonneg (wt_nn _ _), wt_sum, one_mul, le_refl]

theorem cheb_uniform {n d : ℕ} {R y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hd : 8 * R * d ≤ (n : ℝ) ^ 2) :
    |y^d - ∑ k ∈ Finset.range (n+1), chebyshevCoeff n d k * y^k| ≤
      2 * Real.exp (-8*R) := by
  let θ := Real.arccos (2*y-1)
  have hc : Real.cos θ = 2*y-1 := Real.cos_arccos (by linarith) (by linarith)
  have he : Real.cos (θ/2)^2 = y := by
    have h := Real.cos_two_mul (θ/2)
    rw [show 2*(θ/2) = θ by ring, hc] at h
    linarith
  have hw := wt_cos d θ
  rw [he] at hw
  simp_rw [cheb_eq]
  rw [eval_mix _ _ _ _ (fun k => y^k), ← hw, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ i ∈ Finset.range (2*d+1),
    if n < centeredIndex d i then centeredWeight d i else 0) (Finset.sum_le_sum fun i _ => ?_) ?_
  · by_cases hi : centeredIndex d i ≤ n
    · simp [truncSc, hi, not_lt.mpr hi, sc_eval y θ hc _ n hi]
    · simp only [truncSc, if_neg hi, if_pos (lt_of_not_ge hi), zero_mul, Finset.sum_const_zero,
        mul_zero, sub_zero, abs_mul, abs_of_nonneg (wt_nn _ _)]
      exact mul_le_of_le_one_right (wt_nn _ _) (Real.abs_cos_le_one _)
  · by_cases h : d = 0
    · subst d
      simp only [mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, centeredIndex,
        Nat.sub_self, not_lt.mpr (Nat.zero_le _), if_false]
      positivity
    · refine (centered_binomial_tail d n (Nat.pos_of_ne_zero h)).trans ?_
      gcongr
      rw [div_le_iff₀ (by positivity : (0:ℝ) < d)]
      linarith

private theorem majorant_le {R : ℝ} (hR : 1 ≤ R) :
    (16/15:ℝ)^(2 * R) ≤ Real.exp (0.27*R) := by
  rw [Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp]
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16/15)]

private theorem block_l1 (s : Finset Center) {R u : ℝ}
    (hR : 1 ≤ R) (hl : R ≤ u) (hh : u ≤ 2 * R) :
    (∑ k ∈ Finset.Icc 1 (blockDegree s R), |blockCoeff s R u k|) ≤
      Real.exp (0.27*R) * 7^blockDegree s R := by
  let n := blockDegree s R
  let I := Finset.range (binomialOrder R + 1)
  unfold blockCoeff
  refine (l1_mix I _ (binomialReal u) (fun j => chebyshevCoeff n (s.card*n*j))
    (7^n) ?_).trans (mul_le_mul_of_nonneg_right
      ((binomial_majorant hR hl hh I).trans (majorant_le hR)) (by positivity))
  intro j _
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _))
    (cheb_l1 n (s.card*n*j))
  exact fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)

private theorem degree_condition (s : Finset Center) {R : ℝ} (hR : 1 ≤ R)
    {j : ℕ} (hj : j ∈ Finset.range (binomialOrder R + 1)) :
    8*R*↑(s.card * blockDegree s R * j) ≤ (blockDegree s R:ℝ)^2 := by
  have h : 8*(s.card:ℝ)*R*(binomialOrder R:ℝ) ≤ blockDegree s R := Nat.le_ceil _
  have hj' : (j:ℝ) ≤ binomialOrder R := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hr : 0 ≤ R := by linarith
  have he : 8*(s.card:ℝ)*R*j ≤ (blockDegree s R:ℝ) :=
    (mul_le_mul_of_nonneg_left hj' (by positivity)).trans h
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) (blockDegree s R))]

private theorem exp_budget {R : ℝ} (hR : 1 ≤ R) :
    Real.exp (-7*R) + Real.exp (0.27*R) * (2 * Real.exp (-8*R)) ≤
      Real.exp (-4*R) := by
  rw [mul_left_comm (Real.exp _), ← Real.exp_add]
  have ha : Real.exp (0.27*R + -8*R) ≤ Real.exp (-7*R) :=
    Real.exp_le_exp.mpr (by linarith)
  have hb : 3 ≤ Real.exp (3*R) := by linarith [Real.add_one_le_exp (3*R)]
  have hc := mul_le_mul_of_nonneg_right hb (Real.exp_pos (-7*R)).le
  rw [← Real.exp_add, show 3*R + -7*R = -4*R by ring] at hc
  linarith

theorem block_pointwise {s : Finset Center} (hs : s.Nonempty) {R u : ℝ}
    (hR : 1 ≤ R) (hl : R ≤ u) (hh : u ≤ 2 * R) (x : unitInterval) :
    |vProbe u x - ∑ k ∈ Finset.range (blockDegree s R + 1),
      blockCoeff s R u k * (x:ℝ)^smallPower s R k| ≤ Real.exp (-4*R) := by
  let n := blockDegree s R
  let m := (s.card:ℝ) * n
  let y := (x:ℝ)^((1:ℝ)/m)
  have hx := x.property.1
  have hn : (0:ℝ) < n := lt_of_lt_of_le (by linarith : (0:ℝ) < 8*R) (degree_lower hs hR)
  have hc : (0:ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  have hm : 0 < m := by unfold m; positivity
  have hy : 0 ≤ y := Real.rpow_nonneg hx _
  have hy' : y ≤ 1 := Real.rpow_le_one hx x.property.2 (by positivity)
  have hk (k : ℕ) : (x:ℝ)^smallPower s R k = y^k := by
    unfold y
    rw [← Real.rpow_mul_natCast hx]
    change (x:ℝ)^((k:ℝ)/m) = _
    congr 1
    ring
  have hj (j : ℕ) : y^(s.card*n*j) = (x:ℝ)^j := by
    unfold y
    rw [← Real.rpow_mul_natCast hx, Nat.cast_mul, Nat.cast_mul]
    change (x:ℝ)^(1/m*(m*j)) = _
    rw [one_div, inv_mul_cancel_left₀ hm.ne', Real.rpow_natCast]
  simp_rw [hk, blockCoeff]
  rw [eval_mix _ _ (binomialReal u) (fun j => chebyshevCoeff n (s.card*n*j)) (fun k => y^k)]
  refine (abs_sub_le _ _ _).trans (le_trans
    (add_le_add (binomial_remainder hR hl hh x) ?_) (exp_budget hR))
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((binomial_majorant hR hl hh (Finset.range (binomialOrder R + 1))).trans
      (majorant_le hR)) (by positivity : 0 ≤ 2 * Real.exp (-8*R)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j h => ?_
  rw [← mul_sub, abs_mul, ← hj j]
  exact mul_le_mul_of_nonneg_left (cheb_uniform hy hy' (degree_condition s hR h)) (abs_nonneg _)

theorem expansion_bound : ExpansionBound := by
  intro s hs R hR u hl hh
  refine ⟨block_l1 s hR hl hh, fun P => ?_⟩
  let μ := (P : Measure unitInterval)
  let n := blockDegree s R
  let b := blockCoeff s R u
  let f (k : ℕ) (x : unitInterval) := b k * (x:ℝ)^smallPower s R k
  let F (x : unitInterval) := ∑ k ∈ Finset.range (n+1), f k x
  have hf (k : ℕ) : Integrable (f k) μ := by
    have hp : 0 ≤ smallPower s R k := by unfold smallPower; positivity
    have hc : Continuous (f k) :=
      continuous_const.mul (continuous_subtype_val.rpow_const (fun _ => Or.inr hp))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF : Integrable F μ := integrable_finsetSum _ (fun i _ => hf i)
  have hv : Integrable (fun x => vProbe u x) μ :=
    (vProbe u).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∫ x, F x ∂μ) = b 0 +
      ∑ k ∈ Finset.Icc 1 n, b k * fractional P (smallPower s R k) := by
    unfold F
    rw [integral_finsetSum _ (fun k _ => hf k),
      ← Finset.sum_range_add_sum_Ico _ (show 1 ≤ n+1 by omega), Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_range_one]
    congr 1
    · simp [f, smallPower, μ]
    · exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  change |(∫ x, vProbe u x ∂μ) - (b 0 + ∑ k ∈ Finset.Icc 1 n,
    b k * fractional P (smallPower s R k))| ≤ _
  rw [← he, ← integral_sub hv hF, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h := integral_mono (hv.sub hF).norm (integrable_const (Real.exp (-4*R)))
    (fun x => by rw [Real.norm_eq_abs]; exact block_pointwise hs hR hl hh x)
  simpa [μ] using h

/-- Page 12 with (15) discharged. Only (14) and (16) remain for the comparison. -/
theorem page12_reduction (rh : RiemannHypothesis) (h₁ : UnrestrictedLimit)
    (h₃ : DiscardBound) :
    Page12D ↔ UnitLimit ordinarySine :=
  page12_iff_unit rh (approximation_of_three h₁ expansion_bound h₃)

#print axioms page12_reduction

#print axioms expansion_bound
end RiemannResearch.Analysis.UnitProbe.TwoPrime
