import RiemannResearch.Analysis.DyadicGUE2Profile
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.MontgomeryGapMesh
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Extracting the two moving-gap limits

Source: RH and the dyadic two-point law, Appendix A, (26)–(28).
The analytic uniform estimate and the small-argument asymptotic of the
prime-power transform are explicit hypotheses. No diagonal estimate
for prime pairs or RH theorem is assumed by the limit calculus itself.
-/

noncomputable section
open Filter Real
open scoped Topology
namespace RiemannResearch.Analysis.DyadicGUE2Moving

def phi (r : ℝ) := r / (log r * log (log r)^2)

theorem log_power (n : ℕ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x : ℝ => (log x)^n / x^s) atTop (𝓝 0) := by
  simpa only [Real.rpow_natCast] using
    (isLittleO_log_rpow_rpow_atTop (n:ℝ) hs).tendsto_div_nhds_zero

theorem fast_tail {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ => r^2 * exp (-(c * phi r))) atTop (𝓝 0) := by
  have h := log_power 4 (show (0:ℝ)<1 by norm_num)
  simp only [Real.rpow_one] at h
  apply squeeze_zero' (Eventually.of_forall fun r => by positivity)
    (g := fun r : ℝ => (r^2)⁻¹) _
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).inv_tendsto_atTop
  filter_upwards [h.eventually_le_const (show 0 < c/4 by positivity),
    eventually_gt_atTop (1:ℝ), tendsto_log_atTop.eventually (eventually_gt_atTop (1:ℝ))]
    with r hr hr₁ hr₂
  have lr : 0 < log r := by linarith
  have lr₂ := log_pos hr₂
  have h₁ := Real.log_le_sub_one_of_pos lr
  have h₂ : log (log r)^2 ≤ log r ^ 2 := by nlinarith
  have rp : 0 < r := by linarith
  have h₃ : 4 * log r ≤ c * phi r := by
    unfold phi
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    rw [div_le_div_iff₀ rp (by norm_num : (0:ℝ)<4)] at hr
    linarith only [hr,mul_le_mul_of_nonneg_left h₂ (sq_nonneg (log r))]
  have e := Real.exp_le_exp.mpr h₃
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log rp] at e
  rw [Real.exp_neg, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  simpa only [one_mul, ← pow_add] using e


def Expansion (A : ℝ → ℝ → ℝ) (B d P : ℝ → ℝ) : Prop :=
  ∃ c C R : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, R ≤ r → r ≤ T^((1:ℝ)/8) →
    |A r T - B T - d T / (log T)^2 * P (r / log T)| ≤
      C * (1 / T^((1:ℝ)/3) + exp (-(c * phi r)))

variable {A : ℝ → ℝ → ℝ} {B d P : ℝ → ℝ}


/-- The reciprocal mean density required by both limits is available
unconditionally for the actual occurrence count. -/
def normFactor (T : ℝ) := T * MontgomeryPositiveGap.unfoldingScale T /
  DyadicAnchoredSinePairs.mass (DyadicAnchoredSinePairs.block T)

theorem normFactor_limit : Tendsto normFactor atTop (𝓝 1) := by
  have h := DyadicAnchoredSinePairs.anchor_intensity_one.inv₀ (by norm_num)
  unfold normFactor
  simpa only [inv_div, inv_one] using h

/-- The prime-power transform in (26). The Λ coefficients at zero
and one vanish. Convergence is a separate analytic obligation. -/
def primePower (w : ℝ → ℝ) (a : ℝ) :=
  2 * ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n)^2 / (n:ℝ) *
    ∫ v : ℝ, w v * Real.cos (2 * Real.pi * a * Real.log n * v)

def sineCoefficient (w : ℝ → ℝ) :=
  (∫ v in (1:ℝ)..2, w v / v^2) / (2 * Real.pi^2)

/-- A bounded remainder at small frequency suffices for (28). -/
theorem leading {Q K : ℝ}
    (h : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), |P a + Q / a ^ 2| ≤ K) :
    Tendsto (fun a : ℝ => a^2 * P a) (𝓝[>] (0 : ℝ)) (𝓝 (-Q)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun a : ℝ => a^2 * K) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun x : ℝ => x) (𝓝[>] (0 : ℝ)) (𝓝 0)).pow 2).mul_const K
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [h, self_mem_nhdsWithin] with a ha hp
  have ap : 0 < a := hp
  rw [Real.norm_eq_abs, show a^2 * P a - -Q = a^2 * (P a + Q / a ^ 2) by
      field_simp; ring, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left ha (sq_nonneg _)

theorem scaled {r : ℝ → ℝ} {a : ℝ} (he : Expansion A B d P)
    (hr : Tendsto r atTop atTop)
    (ha : Tendsto (fun T => r T / log T) atTop (𝓝 a)) :
    Tendsto (fun T => (r T)^2 * (A (r T) T - B T) -
      d T * ((r T / log T)^2 * P (r T / log T))) atTop (𝓝 0) := by
  obtain ⟨c,C,R,hc,h⟩ := he
  have hlog : ∀ᶠ T : ℝ in atTop, 0 < log T := tendsto_log_atTop.eventually (eventually_gt_atTop 0)
  have hr₈ : Tendsto (fun T => r T / T^((1:ℝ)/8)) atTop (𝓝 0) := by
    have H := ha.mul (log_power 1 (by norm_num : (0:ℝ)<1/8))
    rw [mul_zero] at H
    refine H.congr' ?_
    filter_upwards [hlog] with t ht
    rw [pow_one, div_mul_div_cancel₀ ht.ne']
  have hr₃ : Tendsto (fun T => (r T)^2 / T^((1:ℝ)/3)) atTop (𝓝 0) := by
    have H := (ha.pow 2).mul (log_power 2 (by norm_num : (0:ℝ)<1/3))
    rw [mul_zero] at H
    refine H.congr' ?_
    filter_upwards [hlog] with t ht
    rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero 2 ht.ne')]
  have H := (hr₃.add ((fast_tail hc).comp hr)).const_mul C
  rw [zero_add, mul_zero] at H
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun t => abs_nonneg _) ?_ H
  filter_upwards [h, hr.eventually (eventually_ge_atTop R), hr₈.eventually_le_const zero_lt_one,
    eventually_gt_atTop (0:ℝ)] with t ht h₀ h₁ ht₀
  have h₂ := ht _ h₀ ((div_le_one (by positivity)).mp h₁)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (r t))
  change |(r t)^2 * (A (r t) t - B t) - d t * ((r t / log t)^2 * P (r t / log t))| ≤
    C * ((r t)^2 / t^((1:ℝ)/3) + (r t)^2 * exp (-(c * phi (r t))))
  rw [show (r t)^2 * (A (r t) t - B t) - d t * ((r t / log t)^2 * P (r t / log t)) =
    (r t)^2 * (A (r t) t - B t - d t / (log t)^2 * P (r t / log t)) by ring,
    abs_mul, abs_of_nonneg (sq_nonneg _)]
  apply h₃.trans
  exact le_of_eq (by ring)


/-- Formula (27). The coefficient P(a) may retain the prime-power oscillations. -/
theorem log_gap (he : Expansion A B d P) (hd : Tendsto d atTop (𝓝 1))
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun T => (log T)^2 * (A (a*log T) T - B T)) atTop (𝓝 (P a)) := by
  have hlog : ∀ᶠ T : ℝ in atTop, 0 < log T := tendsto_log_atTop.eventually (eventually_gt_atTop 0)
  have h : ∀ᶠ t : ℝ in atTop, a * log t / log t = a := by
    filter_upwards [hlog] with t ht
    rw [mul_div_cancel_right₀ _ ht.ne']
  have hs := scaled (r := fun t => a * log t) he (tendsto_log_atTop.const_mul_atTop ha)
    (a := a) (tendsto_const_nhds.congr' (h.mono fun _ => Eq.symm))
  have h' := (hs.add (hd.mul_const (a^2 * P a))).div_const (a^2)
  rw [zero_add, one_mul, mul_div_cancel_left₀ _ (pow_ne_zero _ ha.ne')] at h'
  refine h'.congr' ?_
  filter_upwards [h] with t ht
  rw [ht, sub_add_cancel, mul_pow, mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero _ ha.ne')]

/-- Formula (28). Only the leading small-argument coefficient of P is needed.
For the sine response Q is the inverse-square moment divided by 2π². -/
theorem sublog_gap {r : ℝ → ℝ} {Q : ℝ} (he : Expansion A B d P)
    (hd : Tendsto d atTop (𝓝 1))
    (hp : Tendsto (fun a : ℝ => a^2 * P a) (𝓝[>] (0 : ℝ)) (𝓝 (-Q)))
    (hr : Tendsto r atTop atTop)
    (ha : Tendsto (fun T => r T / log T) atTop (𝓝 0)) :
    Tendsto (fun T => (r T)^2 * (B T - A (r T) T)) atTop (𝓝 Q) := by
  have ha' : Tendsto (fun T => r T / log T) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ha, ?_⟩
    filter_upwards [hr.eventually (eventually_gt_atTop 0),
      tendsto_log_atTop.eventually (eventually_gt_atTop 0)] with t h₁ h₂
    exact div_pos h₁ h₂
  have h := ((scaled he hr ha).add (hd.mul (hp.comp ha'))).neg
  rw [zero_add, one_mul, neg_neg] at h
  refine h.congr (fun t => ?_)
  simp only [Function.comp_apply]
  ring


/-- Specialization to the actual distinct-label statistic. The smooth
background B is kept explicit. Both analytic inputs are visible. -/
theorem sample_limits (w B : ℝ → ℝ)
    (he : Expansion (DyadicGUE2Profile.sample w) B normFactor (primePower w))
    {K : ℝ} (hp : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ),
      |primePower w a + sineCoefficient w / a ^ 2| ≤ K) :
    (∀ a : ℝ, 0 < a →
      Tendsto (fun T => (log T)^2 * (DyadicGUE2Profile.sample w (a * log T) T - B T))
        atTop (𝓝 (primePower w a))) ∧
    (∀ r : ℝ → ℝ, Tendsto r atTop atTop →
      Tendsto (fun T => r T / log T) atTop (𝓝 0) →
      Tendsto (fun T => (r T)^2 * (B T - DyadicGUE2Profile.sample w (r T) T))
        atTop (𝓝 (sineCoefficient w))) :=
  ⟨fun _ ha => log_gap he normFactor_limit ha,
    fun _ hr h => sublog_gap he normFactor_limit (leading hp) hr h⟩

end RiemannResearch.Analysis.DyadicGUE2Moving
