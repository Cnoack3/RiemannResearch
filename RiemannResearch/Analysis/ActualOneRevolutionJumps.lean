import RiemannResearch.Analysis.ActualOneRevolutionCLT
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Probability.Moments.Covariance
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Endpoint jumps and the actual count together with its whole-turn harmonics

Maples–Rodgers, https://arxiv.org/abs/1404.3080, Theorem 1.2, Proposition 2.5
and §3 provide the analytic inputs described in RH/MesoscopicReflectedJumpCLT.md.
The contrast assumption below is an unscaled first absolute moment bound.
-/
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology NNReal ENNReal
namespace RiemannResearch.Analysis.OneRevolutionCLT

/-- Smooth part of the whole-turn test on the unit rescaled window. -/
def turnPhase (k : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (((k : ℂ) * (2 * Real.pi * Complex.I)) * x)

theorem turnPhase_endpoints (k : ℤ) : turnPhase k 0 = 1 ∧ turnPhase k 1 = 1 := by
  simp [turnPhase, Complex.exp_int_mul_two_pi_mul_I]

theorem turnPhase_integral {k : ℤ} (hk : k ≠ 0) :
    (∫ x in (0:ℝ)..1, turnPhase k x) = 0 := by
  unfold turnPhase
  rw [integral_exp_mul_complex]
  · simp [Complex.exp_int_mul_two_pi_mul_I]
  · exact mul_ne_zero (Int.cast_ne_zero.mpr hk)
      (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero)

/-- The actual harmonic is the tilted ordinate test; the phase uses physical
time and the horizontal tilt is real. -/
theorem actualWindowHarmonic_factor (cutoff u H t : ℝ) (k : ℤ) :
    actualWindowHarmonic cutoff u H t k = ActualZeroOrdinate.sum cutoff (fun ρ =>
      (if t < ρ.im ∧ ρ.im ≤ t+H then
        Complex.exp (((k:ℝ)*u*(ρ.im-t):ℝ) * Complex.I) else 0) *
      (Real.exp (((k:ℝ)*u)*(ρ.re-1/2)) : ℂ)) := by
  unfold actualWindowHarmonic
  congr 1
  funext ρ
  split_ifs
  · rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp
  · simp

/-- The phase accumulated across the physical window is exactly one full turn. -/
theorem one_turn_width {L m : ℝ} (hL : L ≠ 0) (hm : m ≠ 0) :
    (L/m) * (2*Real.pi*m/L) = 2*Real.pi := by field_simp


/-- Sublogarithmic growth makes the physical width tend to zero. -/
theorem physical_width_tendsto_zero {T m : ℕ → ℝ}
    (hm : m =o[atTop] (fun n => Real.log (T n))) :
    Tendsto (fun n => 2 * Real.pi * m n / Real.log (T n)) atTop (𝓝 0) := by
  simpa only [mul_div_assoc, mul_zero] using
    hm.tendsto_div_nhds_zero.const_mul (2 * Real.pi)

/-- The finite cutoff used by the harmonic contains every dyadic sample window
once T is large. -/
theorem eventually_window_within_cutoff {T m : ℕ → ℝ}
    (hT : Tendsto T atTop atTop) (hm : m =o[atTop] (fun n => Real.log (T n))) :
    ∀ᶠ n in atTop, ∀ x : unitInterval, 0 < T n * (1 + (x : ℝ)) ∧
      T n * (1 + (x : ℝ)) + 2 * Real.pi * m n / Real.log (T n) ≤ 3 * T n := by
  filter_upwards [hT.eventually_gt_atTop 1,
    (physical_width_tendsto_zero hm).eventually_lt_const zero_lt_one] with n ht hh x
  constructor
  · exact mul_pos (lt_trans zero_lt_one ht) (by linarith [x.property.1])
  · nlinarith [mul_nonneg (le_of_lt (lt_trans zero_lt_one ht)) (sub_nonneg.mpr x.property.2)]

/-- Sliding a fixed window through the dyadic interval is equivalent, after
integration, to sliding the entire dyadic interval through one window width. -/
theorem sliding_count_integral {T H : ℝ} (hT : 0 < T) (hH : 0 ≤ H) :
    (∫ t in T..2*T, (Zeta23.Ncount t (t+H) : ℝ)) =
      ∫ s in 0..H, (Zeta23.Ncount (T+s) (2*T+s) : ℝ) := by
  let F := fun t : ℝ => (Zeta23.Ncount 0 t : ℝ)
  have hm : Monotone F := fun x y h => by
    dsimp [F]
    exact_mod_cast Zeta23.Ncount_mono (a := 0) (c := 0) le_rfl h
  have hi (a b : ℝ) : IntervalIntegrable F volume a b := hm.intervalIntegrable
  have hshift (d a b : ℝ) : IntervalIntegrable (fun x => F (x+d)) volume a b :=
    ((hm.comp (monotone_id.add monotone_const)) : Monotone (fun x : ℝ => F (x+d))).intervalIntegrable
  have hd {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : (Zeta23.Ncount a b : ℝ) = F b - F a := by
    have h := congrArg ((↑) : ℕ → ℝ) (Zeta23.Ncount_add ha hab)
    push_cast at h
    dsimp [F]; linarith
  have he₁ : (∫ t in T..2*T, (Zeta23.Ncount t (t+H) : ℝ)) =
      ∫ t in T..2*T, F (t+H) - F t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith : T ≤ 2*T)]
    intro t ht
    exact hd (hT.le.trans ht.1) (by linarith)
  have he₂ : (∫ s in 0..H, (Zeta23.Ncount (T+s) (2*T+s) : ℝ)) =
      ∫ s in 0..H, F (s+2*T) - F (s+T) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hH]
    intro s hs
    change (Zeta23.Ncount (T+s) (2*T+s) : ℝ) = F (s+2*T) - F (s+T)
    rw [add_comm s (2*T), add_comm s T]
    exact hd (by linarith [hs.1]) (by linarith)
  rw [he₁, he₂, intervalIntegral.integral_sub (hshift _ _ _) (hi _ _),
    intervalIntegral.integral_sub (hshift _ _ _) (hshift _ _ _)]
  simp only [intervalIntegral.integral_comp_add_right, zero_add]
  rw [add_comm H (2*T), add_comm H T]
  linarith [intervalIntegral.integral_add_adjacent_intervals (hi T (T+H)) (hi (T+H) (2*T+H)),
    intervalIntegral.integral_add_adjacent_intervals (hi T (2*T)) (hi (2*T) (2*T+H))]

open Zeta23 in
private theorem shifted_dyadic_count_error :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop, ∀ s ∈ Icc (0:ℝ) 1,
      |(Ncount (T+s) (2*T+s) : ℝ) - T*Real.log T/(2*Real.pi)| ≤ B*T := by
  obtain ⟨C,T₀,hmain⟩ := (RvM.riemannVonMangoldt gammaFacts).main
  obtain ⟨A,hA,hloc⟩ := RvM.zetaZeroConfig_local_count
  have hA₀ : 0 ≤ A := by linarith
  let w := -Real.log (2*Real.pi) + 2*Real.log 2 - 1
  refine ⟨7*A + |C| + |w/(2*Real.pi)|, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop (3:ℝ)] with T h₀ hT s hs
  have ht : 0 < T := by linarith
  have h₁ := hloc T
  have h₂ := hloc (2*T)
  simp only [zetaZeroConfig_N, abs_of_pos ht, abs_of_pos (by positivity : 0 < 2*T)] at h₁ h₂
  have hloc₁ : (Ncount T (T+s) : ℝ) ≤ 3*A*T := by
    calc
      _ ≤ (Ncount T (T+1) : ℝ) := by exact_mod_cast Ncount_mono le_rfl (by linarith [hs.2] : T+s ≤ T+1)
      _ ≤ A * (3*T) := h₁.trans (mul_le_mul_of_nonneg_left (by
        linarith [Real.log_le_sub_one_of_pos (show 0 < T+3 by linarith)]) hA₀)
      _ = _ := by ring
  have hloc₂ : (Ncount (2*T) (2*T+s) : ℝ) ≤ 4*A*T := by
    calc
      _ ≤ (Ncount (2*T) (2*T+1) : ℝ) := by exact_mod_cast Ncount_mono le_rfl (by linarith [hs.2] : 2*T+s ≤ 2*T+1)
      _ ≤ A * (4*T) := h₂.trans (mul_le_mul_of_nonneg_left (by
        linarith [Real.log_le_sub_one_of_pos (show 0 < 2*T+3 by linarith)]) hA₀)
      _ = _ := by ring
  have he := congrArg ((↑) : ℕ → ℝ)
    ((Ncount_add (a := T) (b := T+s) (c := 2*T+s) (by linarith [hs.1]) (by linarith)).symm.trans
      (Ncount_add (a := T) (b := 2*T) (c := 2*T+s) (by linarith) (by linarith [hs.1])))
  push_cast at he
  have hmain' := hmain T h₀
  have hell : ell1 T = Real.log T + w := by
    rw [Assembly.ell1_eq]; have h := Assembly.log_eq_l_add ht
    dsimp [w, Assembly.c₀]; linarith
  simp only [zetaZeroConfig_N, hell] at hmain'
  have hw := abs_le.mp (show |T / (2*Real.pi)*w| ≤ |w/(2*Real.pi)| * T by
    rw [show T/(2*Real.pi)*w = (w/(2*Real.pi))*T by ring, abs_mul, abs_of_pos ht])
  have hC : C*Real.log T ≤ |C| * T :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.log_nonneg (by linarith))).trans
      (mul_le_mul_of_nonneg_left (le_trans (Real.log_le_sub_one_of_pos ht) (by linarith)) (abs_nonneg _))
  have hexpand : T/(2*Real.pi)*(Real.log T+w) =
      T*Real.log T/(2*Real.pi) + T/(2*Real.pi)*w := by ring
  rw [hexpand] at hmain'
  have hd := abs_le.mp (hmain'.trans hC)
  have h₀₁ := Nat.cast_nonneg (α := ℝ) (Ncount T (T+s))
  have h₀₂ := Nat.cast_nonneg (α := ℝ) (Ncount (2*T) (2*T+s))
  have hdelta : |(Ncount (T+s) (2*T+s) : ℝ) - (Ncount T (2*T) : ℝ)| ≤
      3*A*T + 4*A*T := abs_le.mpr (by constructor <;> linarith only [he, hloc₁, hloc₂, h₀₁, h₀₂])
  have hbase : |(Ncount T (2*T) : ℝ) - T*Real.log T/(2*Real.pi)| ≤
      |C| * T + |w/(2*Real.pi)| * T := abs_le.mpr (by
    constructor <;> linarith only [hd.1, hd.2, hw.1, hw.2])
  calc
    _ ≤ |(Ncount (T+s) (2*T+s) : ℝ) - (Ncount T (2*T) : ℝ)| +
        |(Ncount T (2*T) : ℝ) - T*Real.log T/(2*Real.pi)| := abs_sub_le _ _ _
    _ ≤ _ := by linarith only [hdelta, hbase]

/-- The unnormalized dyadic mean equals m+o(1) for a sublogarithmic
mesoscopic width. All counts use actual analytic multiplicities. -/
theorem dyadic_count_mean {T m : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (hm : Tendsto m atTop atTop) (hsub : m =o[atTop] (fun n => Real.log (T n))) :
    Tendsto (fun n => (∫ t in T n..2*T n, (Zeta23.Ncount t
      (t+2*Real.pi*m n/Real.log (T n)) : ℝ)) / T n - m n) atTop (𝓝 0) := by
  obtain ⟨B,hB,he⟩ := shifted_dyadic_count_error
  have hlim := physical_width_tendsto_zero hsub
  have hz := hlim.mul_const B
  rw [zero_mul] at hz
  apply squeeze_zero_norm' _ hz
  filter_upwards [hT.eventually he, hT.eventually_gt_atTop 1, hm.eventually_gt_atTop 0,
    hlim.eventually_lt_const zero_lt_one] with n hn ht hm' hH₁
  let H := 2*Real.pi*m n/Real.log (T n)
  let q := T n*Real.log (T n)/(2*Real.pi)
  have ht' : 0 < T n := zero_lt_one.trans ht
  have hL := Real.log_pos ht
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hq : H*q / T n = m n := by dsimp [H,q]; field_simp
  rw [sliding_count_integral ht' hH]
  let F := fun s : ℝ => (Zeta23.Ncount (T n+s) (2*T n+s) : ℝ)
  have hFi : IntervalIntegrable F volume 0 H := by
    let N := fun t : ℝ => (Zeta23.Ncount 0 t : ℝ)
    have mono (a : ℝ) : Monotone (fun s : ℝ => N (a+s)) := fun x y h => by
      change (Zeta23.Ncount 0 (a+x) : ℝ) ≤ (Zeta23.Ncount 0 (a+y) : ℝ)
      exact_mod_cast Zeta23.Ncount_mono (a := 0) (c := 0) le_rfl (by linarith : a+x ≤ a+y)
    apply ((mono (2*T n)).intervalIntegrable.sub (mono (T n)).intervalIntegrable).congr_ae
    apply ae_restrict_of_forall_mem measurableSet_uIoc
    intro s hs
    rw [uIoc_of_le hH] at hs
    dsimp [F,N]
    have hh := congrArg ((↑) : ℕ → ℝ) (Zeta23.Ncount_add (a := 0) (b := T n+s)
      (c := 2*T n+s) (by linarith [hs.1]) (by linarith))
    push_cast at hh; linarith
  have hbound := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hH (f := fun s => F s - q)
    (ae_of_all _ (fun s hs => hn s ⟨hs.1.le, hs.2.trans (le_of_lt hH₁)⟩))
    (intervalIntegrable_const (b := H) (a := (0:ℝ)) (c := B*T n))
  rw [intervalIntegral.integral_sub hFi intervalIntegrable_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    smul_eq_mul, Real.norm_eq_abs] at hbound
  change |(∫ s in 0..H, F s)/T n - m n| ≤ H*B
  calc
    _ = |(∫ s in 0..H, F s) - H*q| / T n := by
      rw [← hq, ← sub_div, abs_div, abs_of_pos ht']
    _ ≤ (H*(B*T n))/T n := div_le_div_of_nonneg_right hbound ht'.le
    _ = _ := by field_simp

/-- Reflection at each ordinate applies to any complex ordinate test and any real tilt. -/
theorem reflected_test_error (T slope : ℝ) (f : ℝ → ℂ) :
    ActualZeroOrdinate.sum T (fun ρ => f ρ.im * (Real.exp (slope * (ρ.re - 1/2)) : ℂ)) -
      ActualZeroOrdinate.sum T (fun ρ => f ρ.im) =
    ActualZeroOrdinate.sum T (fun ρ =>
      f ρ.im * ((Real.cosh (slope * (ρ.re - 1/2)) : ℂ) - 1)) := by
  have h := ActualZeroOrdinate.sum_reflect T
    (fun ρ => f ρ.im * (Real.exp (slope * (ρ.re - 1/2)) : ℂ))
  simp only [Zeta23.reflect_im, Zeta23.reflect_re] at h
  have hn (x : ℝ) : slope * (1 - x - 1/2) = -(slope * (x - 1/2)) := by ring
  simp_rw [hn] at h
  have hid (ρ : ℂ) : f ρ.im * ((Real.cosh (slope * (ρ.re - 1/2)) : ℂ) - 1) =
      (f ρ.im * (Real.exp (slope * (ρ.re - 1/2)) : ℂ) +
       f ρ.im * (Real.exp (-(slope * (ρ.re - 1/2))) : ℂ)) * (2:ℂ)⁻¹ - f ρ.im := by
    rw [Real.cosh_eq]; push_cast; ring
  simp_rw [hid]
  rw [ActualZeroOrdinate.sum_sub, ActualZeroOrdinate.sum_mul_const,
    ActualZeroOrdinate.sum_add, h]
  ring

/-- Evaluating the density-tail budget at a whole-turn harmonic costs O(1/m). -/
theorem whole_turn_tilt_budget {m L b k : ℝ} (hm : 0 < m) (hL : 0 < L)
    (hb : 0 < b) (hk : 2 * |k| ≤ b * m) :
    m * (k * L / m)^2 / ((b*L)^2 - (k*L/m)^2) ≤
      (2*k^2/b^2) / m := by
  have hs : 4*k^2 ≤ (b*m)^2 := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 2*|k|) hk 2
    nlinarith [sq_abs k]
  have hd : 0 < b^2*m^2-k^2 := by nlinarith [sq_pos_of_pos (mul_pos hb hm)]
  have he : m * (k*L/m)^2 / ((b*L)^2-(k*L/m)^2) =
      m*k^2/(b^2*m^2-k^2) := by field_simp
  rw [he]
  apply (div_le_div_iff₀ hd hm).2
  field_simp
  nlinarith [mul_nonneg (sq_nonneg k) (show 0 ≤ b^2*m^2-2*k^2 by nlinarith)]

/-- The density-tail loss is negligible at the Gaussian scale throughout the
fourth-root tilt regime. The ratio on the left of hsmall is
(s/L) sqrt(m)/(log m)^(1/4). -/
theorem small_tilt_budget {m q : ℕ → ℝ} (hm : Tendsto m atTop atTop)
    (b : ℝ) (hb : 0 < b)
    (hsmall : Tendsto (fun n => q n * Real.sqrt (m n) /
      (Real.log (m n)) ^ (1 / 4 : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => m n * (q n)^2 / ((b^2-(q n)^2)*Real.sqrt (Real.log (m n))))
      atTop (𝓝 0) := by
  have hfactor : Tendsto (fun n => (Real.log (m n)) ^ (1 / 4 : ℝ) / Real.sqrt (m n))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_eq_rpow] using
      ((isLittleO_log_rpow_rpow_atTop (1 / 4 : ℝ)
        (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp hm)
  have hq : Tendsto q atTop (𝓝 0) := by
    have h := hsmall.mul hfactor
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hm.eventually_gt_atTop 1] with n hn
    have hl := Real.log_pos hn
    have hr := Real.sqrt_pos.mpr (zero_lt_one.trans hn)
    field_simp
  have hn := (hsmall.pow 2).div (tendsto_const_nhds.sub (hq.pow 2))
    (show b^2-(0:ℝ)^2 ≠ 0 by simp [hb.ne'])
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, zero_div] at hn
  apply hn.congr'
  filter_upwards [hm.eventually_gt_atTop 1] with n hn'
  have hl := Real.log_pos hn'
  have hm' := (zero_lt_one.trans hn').le
  have hpow : ((Real.log (m n)) ^ (1 / 4 : ℝ))^2 = Real.sqrt (Real.log (m n)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le, Real.sqrt_eq_rpow]
    norm_num
  simp only [Pi.div_apply]
  rw [div_pow, mul_pow, Real.sq_sqrt hm', hpow, div_div]
  congr 1 <;> ring

/-- A distinct pair of jump locations contributes a uniformly bounded
oscillatory logarithmic integral. The frequency is 2π times their separation. -/
theorem oscillatory_jump_integral_bound {c M : ℝ} (hc : c ≠ 0) (hM : 1 ≤ M) :
    |∫ x in (1:ℝ)..M, Real.cos (c*x)/x| ≤ 3/|c| := by
  let F := fun x : ℝ => Real.sin (c*x)/x
  let g := fun x : ℝ => Real.sin (c*x)/x^2
  have hx : ∀ x ∈ uIcc (1:ℝ) M, x ≠ 0 := by
    rw [uIcc_of_le hM]
    intro x hx
    linarith [hx.1]
  have hcont : ContinuousOn (fun x : ℝ => Real.cos (c*x)/x) (uIcc 1 M) := by
    fun_prop (disch := assumption)
  have hg : ContinuousOn g (uIcc 1 M) := by
    exact ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn).div
      (continuous_id.pow 2).continuousOn (fun x hx' => pow_ne_zero _ (hx x hx'))
  have hd (x : ℝ) (hx' : x ∈ uIcc 1 M) :
      HasDerivAt F (c*(Real.cos (c*x)/x)-g x) x := by
    apply ((((hasDerivAt_id x).const_mul c).sin).div (hasDerivAt_id x) (hx x hx')).congr_deriv
    dsimp [g]; field_simp
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuousOn_const.mul hcont).sub hg).intervalIntegrable)
  have hcf : IntervalIntegrable (fun x : ℝ => c * (Real.cos (c*x)/x)) volume 1 M :=
    hcont.intervalIntegrable.const_mul c
  rw [intervalIntegral.integral_sub hcf hg.intervalIntegrable, intervalIntegral.integral_const_mul] at he
  have hinv : ContinuousOn (fun x : ℝ => 1/x^2) (uIcc 1 M) := by
    exact continuousOn_const.div (continuous_id.pow 2).continuousOn
      (fun x hx' => pow_ne_zero _ (hx x hx'))
  have hi : (∫ x in (1:ℝ)..M, 1/x^2) = 1 - 1/M := by
    have hd' (x : ℝ) (h : x ∈ uIcc 1 M) :
        HasDerivAt (fun y : ℝ => -(1/y)) (1/x^2) x := by
      exact (((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id x) (hx x h)).neg).congr_deriv
        (by simp [div_eq_mul_inv])
    simpa [sub_eq_add_neg, add_comm] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd' hinv.intervalIntegrable
  have hgb : |∫ x in (1:ℝ)..M, g x| ≤ 1 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hM (f := g)
      (ae_of_all _ (fun x _ => by
        change |Real.sin (c*x)/x^2| ≤ 1/x^2
        rw [abs_div, abs_of_nonneg (sq_nonneg x)]
        exact div_le_div_of_nonneg_right (abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)
          (sq_nonneg x))) hinv.intervalIntegrable
    rw [Real.norm_eq_abs, hi] at h
    linarith [one_div_nonneg.mpr (zero_le_one.trans hM)]
  have hF (x : ℝ) (hx' : 1 ≤ x) : |F x| ≤ 1 := by
    change |Real.sin (c*x)/x| ≤ 1
    rw [abs_div, abs_of_pos (zero_lt_one.trans_le hx'), div_le_one (zero_lt_one.trans_le hx')]
    exact (abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩).trans hx'
  apply (le_div_iff₀ (abs_pos.mpr hc)).2
  rw [mul_comm, ← abs_mul, abs_le]
  constructor <;> linarith [(abs_le.mp (hF M hM)).1, (abs_le.mp (hF M hM)).2,
    (abs_le.mp (hF 1 le_rfl)).1, (abs_le.mp (hF 1 le_rfl)).2,
    (abs_le.mp hgb).1, (abs_le.mp hgb).2]

/-- The leading Fourier energy of finitely many real jumps. Removing the diagonal
leaves an explicitly bounded oscillatory sum, uniformly in the upper cutoff. The
usual Fourier normalization multiplies both sides by 1/(2π²). -/
theorem jump_energy_diagonal {M : ℝ} (hM : 1 ≤ M) (A : Finset ℝ) (J : ℝ → ℝ) :
    |(∑ a ∈ A, ∑ b ∈ A, J a * J b *
        ∫ x in (1:ℝ)..M, Real.cos ((2*Real.pi*(a-b))*x)/x) -
      (∑ a ∈ A, (J a)^2) * Real.log M| ≤
    ∑ a ∈ A, ∑ b ∈ A.erase a, |J a*J b| * (3/|2*Real.pi*(a-b)|) := by
  classical
  let F := fun a b : ℝ => J a * J b *
    ∫ x in (1:ℝ)..M, Real.cos ((2*Real.pi*(a-b))*x)/x
  have hdiag (a : ℝ) : F a a = (J a)^2 * Real.log M := by
    simp [F, integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hM), pow_two]
  have hsplit (a : ℝ) (ha : a ∈ A) : (∑ b ∈ A, F a b) =
      (∑ b ∈ A.erase a, F a b) + (J a)^2 * Real.log M := by
    rw [← hdiag, Finset.sum_erase_add _ _ ha]
  change |(∑ a ∈ A, ∑ b ∈ A, F a b) - _| ≤ _
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, add_sub_cancel_right]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro a _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro b hb
  have hc : 2*Real.pi*(a-b) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
    (sub_ne_zero.mpr (Finset.mem_erase.mp hb).1.symm)
  dsimp only [F]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (oscillatory_jump_integral_bound hc hM) (abs_nonneg _)

theorem countScale_tendsto_zero {m : ℕ → ℝ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => countScale (m n)) atTop (𝓝 0) := by
  exact tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hm))

variable {Ω J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem scaled_contrast_in_measure {m : ℕ → ℝ} (hm : Tendsto m atTop atTop)
    (E : ℕ → Ω → ℂ) (C : ℝ≥0)
    (hM : ∀ n, AEMeasurable (fun x => (countScale (m n) : ℂ) * E n x) μ)
    (hC : ∀ᶠ n in atTop, eLpNorm (E n) 1 μ ≤ C) :
    TendstoInMeasure μ (fun n x => (countScale (m n) : ℂ) * E n x) atTop 0 := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    (fun n => (hM n).aestronglyMeasurable) aestronglyMeasurable_zero
  simp only [sub_zero]
  have hnorm : Tendsto (fun n => ‖(countScale (m n) : ℂ)‖ₑ) atTop (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (countScale_tendsto_zero hm)).enorm
  have hlim : Tendsto (fun n => ‖(countScale (m n) : ℂ)‖ₑ * (C : ℝ≥0∞)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hnorm (Or.inr (ENNReal.coe_ne_top (r := C)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [hC] with n hn
  change eLpNorm ((countScale (m n) : ℂ) • E n) 1 μ ≤ _
  rw [eLpNorm_const_smul]
  gcongr

/-- Coordinate none is the actual centered count; some j is the actual tilted harmonic. -/
theorem actual_count_and_harmonics_of_bounded_contrast [Finite J] [IsProbabilityMeasure μ]
    (T u H m : ℕ → ℝ) (start : ℕ → Ω → ℝ) (k : J → ℤ)
    (hs : ∀ n, Measurable (start n)) (hm : Tendsto m atTop atTop)
    (hcount : TendstoInDistribution (fun n x => normalizedCount (m n) (H n) (start n x))
      atTop id (fun _ => μ) (gaussianReal 0 1))
    (hbound : ∀ j, ∃ C : ℝ≥0, ∀ᶠ n in atTop, eLpNorm (fun x =>
      actualWindowHarmonic (3 * T n) (u n) (H n) (start n x) (k j) -
        (((Zeta23.Ncount (start n x) (start n x + H n) : ℝ) - m n : ℝ) : ℂ)) 1 μ ≤ C) :
    TendstoInDistribution (fun n x (i : Option J) => i.elim
      (normalizedCount (m n) (H n) (start n x) : ℂ)
      (fun j => (countScale (m n) : ℂ) *
        actualWindowHarmonic (3 * T n) (u n) (H n) (start n x) (k j)))
      atTop (fun z : ℝ => fun _ : Option J => (z : ℂ)) (fun _ => μ) (gaussianReal 0 1) := by
  apply finite_modes_diagonal_gaussian hcount
  · intro n
    apply aemeasurable_pi_lambda
    rintro (_ | j)
    · exact Complex.continuous_ofReal.measurable.comp_aemeasurable (hcount.forall_aemeasurable n)
    · exact ((measurable_actualWindowHarmonic _ _ _ _).comp (hs n)).aemeasurable.const_mul _
  · rintro (_ | j)
    · simp only [tendstoInMeasure_iff_norm, Option.elim_none, sub_self, Pi.zero_apply,
          norm_zero, tendsto_const_nhds_iff]
      intro ε hε
      simp [not_le.mpr hε]
    · obtain ⟨C,hC⟩ := hbound j
      have hmj (n : ℕ) := ((measurable_actualWindowHarmonic (3 * T n) (u n) (H n) (k j)).comp
        (hs n)).aemeasurable (μ := μ) |>.const_mul (countScale (m n) : ℂ)
      have hmc (n : ℕ) := Complex.continuous_ofReal.measurable.comp_aemeasurable
        (hcount.forall_aemeasurable n)
      simpa [normalizedCount, mul_sub, Complex.ofReal_mul] using
        scaled_contrast_in_measure hm _ C (fun n => by
          simpa [Pi.sub_def, Function.comp_def, normalizedCount, mul_sub] using
            (hmj n).sub (hmc n)) hC

/-- The law for the dyadic starting height, with no free choice of window or
frequency. Lebesgue probability on the unit interval parametrizes t=T(1+x). -/
theorem dyadic_one_revolution {J : Type*} [Finite J] (T m : ℕ → ℝ) (k : J → ℤ)
    (hm : Tendsto m atTop atTop)
    (hc : TendstoInDistribution (fun n (x : unitInterval) =>
      normalizedCount (m n) (2 * Real.pi * m n / Real.log (T n)) (T n * (1 + (x : ℝ))))
      atTop id (fun _ => volume) (gaussianReal 0 1))
    (hb : ∀ j, ∃ C : ℝ≥0, ∀ᶠ n in atTop, eLpNorm (fun x : unitInterval =>
      let t := T n * (1 + (x : ℝ))
      let H := 2 * Real.pi * m n / Real.log (T n)
      actualWindowHarmonic (3 * T n) (Real.log (T n) / m n) H t (k j) -
        (((Zeta23.Ncount t (t+H) : ℝ) - m n : ℝ) : ℂ)) 1 volume ≤ C) :
    TendstoInDistribution (fun n (x : unitInterval) (i : Option J) =>
      let t := T n * (1 + (x : ℝ))
      let H := 2 * Real.pi * m n / Real.log (T n)
      i.elim (normalizedCount (m n) H t : ℂ) (fun j => (countScale (m n) : ℂ) *
        actualWindowHarmonic (3 * T n) (Real.log (T n) / m n) H t (k j)))
      atTop (fun z : ℝ => fun _ : Option J => (z : ℂ)) (fun _ => volume) (gaussianReal 0 1) :=
  actual_count_and_harmonics_of_bounded_contrast T _ _ m _ k
    (fun _ => by fun_prop) hm hc hb

/-- Covariance of jump amplitudes driven by orthonormal real endpoint variables. -/
theorem covariance_jump_sum {A : Type*} [Fintype A] [DecidableEq A]
    [IsProbabilityMeasure μ] (G : A → Ω → ℝ)
    (hG : ∀ a, MemLp (G a) 2 μ)
    (hcov : ∀ a b, covariance (G a) (G b) μ = if a = b then 1 else 0)
    (v w : A → ℝ) :
    covariance (fun x => ∑ a, (v a / Real.sqrt 2) * G a x)
      (fun x => ∑ a, (w a / Real.sqrt 2) * G a x) μ = (∑ a, v a * w a) / 2 := by
  rw [covariance_fun_sum_fun_sum (fun a => (hG a).const_mul _) (fun a => (hG a).const_mul _)]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right, hcov, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [div_mul_div_comm, ← pow_two, h]

/-- The two adjacent interval jump vectors have unit variance and covariance -1/2. -/
theorem adjacent_interval_jump_gram :
    let v : Fin 3 → ℝ := ![1,-1,0]
    let w : Fin 3 → ℝ := ![0,1,-1]
    (∑ i, v i*v i)/2 = 1 ∧ (∑ i, w i*w i)/2 = 1 ∧ (∑ i, v i*w i)/2 = -1/2 := by
  simp only [Fin.sum_univ_three]
  change ((1*1+(-1)*(-1)+0*0 : ℝ)/2 = 1 ∧ (0*0+1*1+(-1)*(-1) : ℝ)/2 = 1 ∧
    (1*0+(-1)*1+0*(-1) : ℝ)/2 = -1/2) at *
  norm_num

/-- The jump covariance for the actual product of independent standard normal
endpoint variables, without any covariance or integrability premises. -/
theorem endpoint_gaussian_covariance {A : Type*} [Fintype A]
    (v w : A → ℝ) :
    covariance (fun x : A → ℝ => ∑ a, (v a / Real.sqrt 2) * x a)
      (fun x => ∑ a, (w a / Real.sqrt 2) * x a)
      (Measure.pi (fun _ : A => gaussianReal 0 1)) = (∑ a, v a * w a)/2 := by
  classical
  let ν := fun _ : A => gaussianReal 0 1
  have mp (i : A) := measurePreserving_eval ν i
  have hLp (i : A) : MemLp (Function.eval i) 2 (Measure.pi ν) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).comp_measurePreserving (mp i)
  apply covariance_jump_sum (fun i => Function.eval i) hLp
  intro i j
  by_cases he : i = j
  · subst j
    rw [if_pos rfl, covariance_self (mp i).aemeasurable]
    simpa [ν] using (mp i).variance_fun_comp (f := id) aemeasurable_id
  · rw [if_neg he]
    have hI := iIndepFun_pi (μ := ν) (X := fun _ => id) (fun _ => aemeasurable_id)
    exact (hI.indepFun he).covariance_eq_zero (hLp i) (hLp j)

private theorem charFun_map_projection {S E : Type*} [MeasurableSpace S]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {η : Measure S} {F : S → E} (t : E) (hF : AEMeasurable F η) :
    charFun (η.map F) t = charFun (η.map (fun x => InnerProductSpace.toDualMap ℝ E t (F x))) 1 := by
  rw [charFun_eq_charFunDual_toDualMap, charFunDual_eq_charFun_map_one,
    AEMeasurable.map_map_of_aemeasurable
      (InnerProductSpace.toDualMap ℝ E t).continuous.measurable.aemeasurable hF]
  rfl

/-- Cramér–Wold in the normalization of the endpoint law. Each scalar input may
have zero variance. A separate probability estimate transfers the horizontal tilt.
Real and imaginary test parts can be separate coordinates of E. -/
theorem joint_jump_limit_of_scalar_projections
    {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [IsProbabilityMeasure μ]
    (v : A → E) (U X : ℕ → Ω → E) (hX : ∀ n, AEMeasurable (X n) μ)
    (hproj : ∀ l : E →L[ℝ] ℝ, TendstoInDistribution (fun n x => l (U n x)) atTop
      (fun g : A → ℝ => l (∑ a, (g a / Real.sqrt 2) • v a))
      (fun _ => μ) (Measure.pi (fun _ : A => gaussianReal 0 1)))
    (htilt : ∀ l : E →L[ℝ] ℝ, TendstoInMeasure μ (fun n x => l (X n x) - l (U n x))
      atTop 0) :
    TendstoInDistribution X atTop (fun g : A → ℝ => ∑ a, (g a / Real.sqrt 2) • v a)
      (fun _ => μ) (Measure.pi (fun _ : A => gaussianReal 0 1)) := by
  let ν := Measure.pi (fun _ : A => gaussianReal 0 1)
  let Y : (A → ℝ) → E := fun g => ∑ a, (g a / Real.sqrt 2) • v a
  have hY : AEMeasurable Y ν := by
    apply Continuous.aemeasurable
    dsimp [Y]
    fun_prop
  refine ⟨hX, hY, ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_⟩
  let l := InnerProductSpace.toDualMap ℝ E t
  have h := tendstoInDistribution_of_tendstoInMeasure_sub (fun n x => l (X n x))
    (fun g => l (Y g)) (hproj l) (htilt l)
    (fun n => l.continuous.measurable.comp_aemeasurable (hX n))
  have hchar := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp h.tendsto 1
  change Tendsto (fun n => charFun (μ.map (X n)) t) atTop (𝓝 (charFun (ν.map Y) t))
  rw [charFun_map_projection t hY]
  simp_rw [fun n => charFun_map_projection t (hX n)]
  exact hchar

end RiemannResearch.Analysis.OneRevolutionCLT
