import RiemannResearch.Analysis.ConreyBaluyotEndpointGridBudget
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Sharp finite-block missing mass and a Mills padding for the actual mollified moment

The two Gaussian tails are evaluated at the actual endpoint distances. Their
sum is maximal at either edge of the source block. The one-sided Mills bound
yields a negative logarithmic correction to the squared padding and retains
the original dyadic upper constant. These are analytic smoothing estimates.
The uniform signed moment bound on the arithmetic grid remains an input.

Sources: Baluyot, *On the Zeros of Riemann's Zeta-function* (2017), §3.3
(https://hdl.handle.net/1802/32855), for the window convention, and NIST DLMF
§7.8 (https://dlmf.nist.gov/7.8), for Gaussian tail inequalities.
-/

noncomputable section
open Set MeasureTheory Filter

namespace Real

/-- Positive half-tail at precision a. -/
def gaussianUpperTail (a h : ℝ) : ℝ := ∫ x in Ioi h, gaussianDensity a x

private theorem gaussianUpperTail_sub {a : ℝ} (ha : 0 < a) (h k : ℝ) :
    gaussianUpperTail a h - gaussianUpperTail a k = ∫ x in h..k, gaussianDensity a x :=
  intervalIntegral.integral_Ioi_sub_Ioi' (integrable_gaussianDensity ha).integrableOn
    (integrable_gaussianDensity ha).integrableOn

/-- Exact sum of the left and right omitted masses for a translated window. -/
theorem one_sub_gaussianWindow_eq_tails {a : ℝ} (ha : 0 < a) (A B t : ℝ) :
    1-gaussianWindow a A B t = gaussianUpperTail a (t-A)+gaussianUpperTail a (B-t) := by
  rw [gaussianWindow, intervalIntegral.integral_comp_sub_left, ← gaussianUpperTail_sub ha]
  have heven : (fun x : ℝ => gaussianDensity a (-x)) = gaussianDensity a := by
    funext x
    simp [gaussianDensity]
  have hn := integral_comp_neg_Iic (t-B) (gaussianDensity a)
  rw [heven, show -(t-B)=B-t by ring] at hn
  have h := intervalIntegral.integral_Iic_add_Ioi (b:=t-B)
    (integrable_gaussianDensity ha).integrableOn (integrable_gaussianDensity ha).integrableOn
  rw [hn,integral_gaussianDensity ha] at h
  unfold gaussianUpperTail
  linarith only [h]

/-- The worst two-tail loss on [A+H,B−H] occurs at an endpoint, even for
widths comparable to or exceeding the source-block length. -/
theorem gaussianWindow_sharp_endpoint_loss {a A B H t : ℝ} (ha : 0 < a) (hH : 0 ≤ H)
    (hAt : A+H ≤ t) (htB : t ≤ B-H) :
    1-gaussianWindow a A B t ≤ gaussianUpperTail a H+gaussianUpperTail a (B-A-H) := by
  rw [one_sub_gaussianWindow_eq_tails ha]
  have hxy : H ≤ t-A := by linarith only [hAt]
  let y := B-t-H
  have hy : 0 ≤ y := by dsimp only [y]; linarith only [htB]
  have hi : (∫ x in H..t-A, gaussianDensity a (x+y)) ≤
      ∫ x in H..t-A, gaussianDensity a x := by
    apply intervalIntegral.integral_mono_on hxy
      (((continuous_gaussianDensity _).comp
        (continuous_id.add continuous_const)).intervalIntegrable _ _)
      ((continuous_gaussianDensity _).intervalIntegrable _ _)
    intro x hx
    unfold gaussianDensity
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply Real.exp_le_exp.mpr
    have hsq : x^2 ≤ (x+y)^2 := by
      nlinarith only [mul_nonneg (hH.trans hx.1) hy, sq_nonneg y]
    change -a*(x+y)^2 ≤ -a*x^2
    nlinarith only [mul_le_mul_of_nonneg_left hsq ha.le]
  rw [intervalIntegral.integral_comp_add_right,
      show H+y=B-t by dsimp only [y]; ring,
      show t-A+y=B-A-H by dsimp only [y]; ring,
      ← gaussianUpperTail_sub ha, ← gaussianUpperTail_sub ha] at hi
  linarith only [hi]

theorem gaussianWindow_loss_at_left_endpoint {a : ℝ} (ha : 0 < a) (A B H : ℝ) :
    1-gaussianWindow a A B (A+H) = gaussianUpperTail a H+gaussianUpperTail a (B-A-H) := by
  rw [one_sub_gaussianWindow_eq_tails ha, add_sub_cancel_left,
    show B-(A+H)=B-A-H by ring]

theorem gaussianWindow_loss_at_right_endpoint {a : ℝ} (ha : 0 < a) (A B H : ℝ) :
    1-gaussianWindow a A B (B-H) = gaussianUpperTail a H+gaussianUpperTail a (B-A-H) := by
  rw [one_sub_gaussianWindow_eq_tails ha, show B-H-A=B-A-H by ring, show B-(B-H)=H by ring]
  exact add_comm _ _

private theorem integral_translate_Ioi_zero (f : ℝ → ℝ) (h : ℝ) :
    (∫ x in Ioi h, f (x-h)) = ∫ x in Ioi (0:ℝ), f x := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have he : (Ioi h).indicator (fun x : ℝ => f (x-h)) =
      fun x : ℝ => (Ioi 0).indicator f (x-h) := by
    funext x
    by_cases hx : h < x
    · simp [hx,sub_pos.mpr hx]
    · simp [hx,not_lt.mpr (sub_nonpos.mpr (le_of_not_gt hx))]
  rw [he,integral_sub_right_eq_self]

/-- Translating the positive half-line retains its mass 1/2. -/
theorem gaussianUpperTail_le_shift {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) :
    gaussianUpperTail a h ≤ Real.exp (-a*h^2)/2 := by
  let c := Real.exp (-a*h^2)
  have hi : gaussianUpperTail a h ≤ ∫ x in Ioi h, c*gaussianDensity a (x-h) := by
    apply integral_mono_ae (integrable_gaussianDensity ha).integrableOn
      (((integrable_gaussianDensity ha).comp_sub_right h).const_mul c).integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change gaussianDensity a x ≤ c*gaussianDensity a (x-h)
    dsimp only [gaussianDensity,c]
    rw [← mul_div_assoc, ← Real.exp_add]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply Real.exp_le_exp.mpr
    have hs : h^2+(x-h)^2 ≤ x^2 := by nlinarith only [mul_nonneg hh (sub_nonneg.mpr hx.le)]
    nlinarith only [mul_le_mul_of_nonneg_left hs ha.le]
  apply hi.trans_eq
  rw [integral_const_mul, integral_translate_Ioi_zero]
  simp only [gaussianDensity, div_eq_mul_inv, integral_mul_const, integral_gaussian_Ioi]
  dsimp only [c]
  field_simp [ne_of_gt (Real.sqrt_pos.2 (div_pos Real.pi_pos ha))]

theorem one_sub_gaussianWindow_le_exp {a A B H t : ℝ} (ha : 0 < a) (hH : 0 ≤ H)
    (hAt : A+H ≤ t) (htB : t ≤ B-H) :
    1-gaussianWindow a A B t ≤ Real.exp (-a*H^2) := by
  have hek := gaussianWindow_sharp_endpoint_loss ha hH hAt htB
  have hH' : H ≤ B-A-H := by linarith only [hAt,htB]
  have hi := gaussianUpperTail_sub ha H (B-A-H)
  linarith only [hek,gaussianUpperTail_le_shift ha hH,hi,
    intervalIntegral.integral_nonneg (μ := volume) hH' fun x _ => gaussianDensity_nonneg a x]

/-- Tangent exponential majorant on a half-line gives the classical Mills
upper bound for every positive distance. -/
theorem gaussianUpperTail_le_mills {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    gaussianUpperTail a h ≤ Real.exp (-a*h^2)/(2*a*h*Real.sqrt (Real.pi/a)) := by
  let b := -(2*a*h)
  have hb : b < 0 := neg_neg_of_pos (mul_pos (mul_pos (by norm_num) ha) hh)
  let C := Real.exp (a*h^2)/Real.sqrt (Real.pi/a)
  have hf : IntegrableOn (fun x : ℝ => C*Real.exp (b*x)) (Ioi h) :=
    (integrableOn_exp_mul_Ioi hb h).const_mul _
  have hi : gaussianUpperTail a h ≤ ∫ x in Ioi h, C*Real.exp (b*x) := by
    apply integral_mono_ae (integrable_gaussianDensity ha).integrableOn hf
    filter_upwards with x
    change gaussianDensity a x ≤ C*Real.exp (b*x)
    dsimp only [gaussianDensity,C]
    rw [div_mul_eq_mul_div, ← Real.exp_add]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply Real.exp_le_exp.mpr
    dsimp only [b]
    nlinarith only [mul_nonneg ha.le (sq_nonneg (x-h))]
  apply hi.trans_eq
  rw [integral_const_mul, integral_exp_mul_Ioi hb]
  dsimp only [C,b]
  have he : Real.exp (a*h^2)*Real.exp (-(2*a*h)*h) = Real.exp (-a*h^2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = (Real.exp (a*h^2)*Real.exp (-(2*a*h)*h))/(2*a*h*Real.sqrt (Real.pi/a)) := by ring
    _ = _ := by rw [he]

/-- The secant of the quadratic on any finite interval supplies a lower
bound approaching the Mills upper bound at fixed precision and large h. -/
theorem gaussianUpperTail_secant_lower {a h d : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (hd : 0 < d) :
    Real.exp (-a*h^2)*(1-Real.exp (-(a*(2*h+d))*d))/
      (a*(2*h+d)*Real.sqrt (Real.pi/a)) ≤ gaussianUpperTail a h := by
  let b := -(a*(2*h+d))
  have h2 : 0 < 2*h+d := by linarith
  have hb : b < 0 := neg_neg_of_pos (mul_pos ha h2)
  let C := Real.exp (-a*h^2)/Real.sqrt (Real.pi/a)
  have hhd : h ≤ h+d := by linarith
  have hi : (∫ x in h..h+d, C*Real.exp (b*(x-h))) ≤
      ∫ x in h..h+d, gaussianDensity a x := by
    apply intervalIntegral.integral_mono_on hhd
      ((show Continuous (fun x : ℝ => C*Real.exp (b*(x-h))) by fun_prop).intervalIntegrable _ _)
      ((continuous_gaussianDensity _).intervalIntegrable _ _)
    intro x hx
    dsimp only [gaussianDensity,C,b]
    rw [div_mul_eq_mul_div,← Real.exp_add]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg ha.le (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2))]
  change (∫ x in h..h+d, C * (fun t : ℝ => Real.exp (b*t)) (x-h)) ≤ _ at hi
  rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun z : ℝ => Real.exp (b*z)) h,
      sub_self,add_sub_cancel_left] at hi
  rw [← intervalIntegral.integral_Ioi_sub_Ioi (integrableOn_exp_mul_Ioi hb 0) hd.le,
      integral_exp_mul_Ioi hb,integral_exp_mul_Ioi hb, mul_zero,Real.exp_zero,
      ← gaussianUpperTail_sub ha] at hi
  have hnn : 0 ≤ gaussianUpperTail a (h+d) :=
    integral_nonneg fun x => gaussianDensity_nonneg a x
  apply le_trans _ (le_trans hi (sub_le_self _ hnn))
  dsimp only [C,b]
  apply le_of_eq
  have hn := (mul_pos ha h2).ne'
  have hs := (Real.sqrt_pos.2 (div_pos Real.pi_pos ha)).ne'
  field_simp [hn, hs, ha.ne', h2.ne'] <;> ring

/-- The leading Mills constant is sharp as the padding grows, even for a
single endpoint tail. This concerns the Gaussian smoothing loss. -/
theorem gaussianUpperTail_scaled_tendsto {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun h : ℝ => gaussianUpperTail a h /
      (Real.exp (-a*h^2)/(2*a*h*Real.sqrt (Real.pi/a)))) Filter.atTop (nhds 1) := by
  have hlin : Filter.Tendsto (fun h : ℝ => 2*h+1) Filter.atTop Filter.atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (max 0 b)] with h hh
    linarith only [hh,le_max_left (0:ℝ) b,le_max_right (0:ℝ) b]
  have haLin : Filter.Tendsto (fun h : ℝ => a*(2*h+1)) Filter.atTop Filter.atTop :=
    hlin.const_mul_atTop ha
  have he : Filter.Tendsto (fun h : ℝ => Real.exp (-(a*(2*h+1)))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp haLin)
  have hi := tendsto_inv_atTop_zero.comp hlin
  have hl : Filter.Tendsto (fun h : ℝ => (1-(2*h+1)⁻¹)*(1-Real.exp (-(a*(2*h+1)))))
      Filter.atTop (nhds 1) := by
    have hc : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
    simpa [Function.comp_def] using (hc.sub hi).mul (hc.sub he)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with h hh
    have hM : 0 < Real.exp (-a*h^2)/(2*a*h*Real.sqrt (Real.pi/a)) := by positivity
    apply (le_div_iff₀ hM).2
    have hsec := gaussianUpperTail_secant_lower (d:=1) ha hh.le (by norm_num)
    simp only [mul_one] at hsec
    apply le_trans _ hsec
    have h2 : 0 < 2*h+1 := by positivity
    have hs := Real.sqrt_pos.2 (div_pos Real.pi_pos ha)
    apply le_of_eq
    field_simp [ha.ne',hh.ne',hs.ne',h2.ne'] <;> ring
  · filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with h hh
    exact (div_le_one (by positivity)).2 (gaussianUpperTail_le_mills ha hh)

theorem one_sub_gaussianWindow_le_mills {a A B H t : ℝ} (ha : 0 < a) (hH : 0 < H)
    (hAt : A+H ≤ t) (htB : t ≤ B-H) :
    1-gaussianWindow a A B t ≤ Real.exp (-a*H^2)/(a*H*Real.sqrt (Real.pi/a)) := by
  have hek := gaussianWindow_sharp_endpoint_loss ha hH.le hAt htB
  have hh := gaussianUpperTail_le_mills ha hH
  have hH' : H ≤ B-A-H := by linarith only [hAt,htB]
  have hmono : gaussianUpperTail a (B-A-H) ≤ gaussianUpperTail a H := by
    have hi := gaussianUpperTail_sub ha H (B-A-H)
    linarith only [hi, intervalIntegral.integral_nonneg (μ := volume) hH'
      fun x _ => gaussianDensity_nonneg a x]
  calc
    _ ≤ 2*(Real.exp (-a*H^2)/(2*a*H*Real.sqrt (Real.pi/a))) := by
      linarith only [hek, hh,hmono]
    _ = _ := by ring

end Real

namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate

private theorem shortPaddedGaussianCore_lower_of_window (σ y ε l : ℝ) {Δ S r loss : ℝ}
    (hS : 0 < S) (hloss : ∀ t ∈ Icc S (2*S),
      1-Real.gaussianWindow (1/Δ^2) (S-Δ*r) (2*S+Δ*r) t ≤ loss) :
    (1-loss)*mollifiedSecondMoment σ y ε l S (2*S) ≤ shortPaddedGaussianCore σ y ε l Δ S r := by
  let f := fun t : ℝ => ‖mollifiedZeta σ y ε ((l:ℂ)+(t:ℂ)*Complex.I)‖^2
  have hf : ContinuousOn f (uIcc S (2*S)) :=
    (continuousOn_mollifiedZeta_vertical σ y ε l hS (by linarith)).norm.pow 2
  let win := Real.gaussianWindow (1/Δ^2) (S-Δ*r) (2*S+Δ*r)
  have hfub := Real.integral_mul_gaussianWindow (1/Δ^2) (S-Δ*r) (2*S+Δ*r) S (2*S) f hf
  change (∫ t in S..2*S, f t*win t) = shortPaddedGaussianCore σ y ε l Δ S r at hfub
  have hw : Continuous win := Real.continuous_gaussianWindow _ _ _
  change (1-loss)*(∫ t in S..2*S, f t) ≤ _
  rw [← hfub, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by linarith)
    (continuousOn_const.mul hf).intervalIntegrable (hf.mul hw.continuousOn).intervalIntegrable
  intro t ht
  change (1-loss)*f t ≤ f t*win t
  rw [mul_comm (f t)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  dsimp only [win]
  linarith only [hloss t ht]

/-- A finite block retains the Mills factor independently of the physical
width Δ, including widths much larger than S. -/
theorem shortPaddedGaussianCore_mills_lower (σ y ε l : ℝ) {Δ S r : ℝ}
    (hΔ : 0 < Δ) (hS : 0 < S) (hr : 0 < r) :
    (1-Real.exp (-r^2)/(Real.sqrt Real.pi*r))*mollifiedSecondMoment σ y ε l S (2*S) ≤
      shortPaddedGaussianCore σ y ε l Δ S r := by
  apply shortPaddedGaussianCore_lower_of_window σ y ε l hS
  intro t ht
  have hm := Real.one_sub_gaussianWindow_le_mills (a := 1/Δ^2) (by positivity) (mul_pos hΔ hr)
    (show S-Δ*r+Δ*r ≤ t by linarith only [ht.1])
    (show t ≤ 2*S+Δ*r-Δ*r by linarith only [ht.2])
  rw [show -(1/Δ^2)*(Δ*r)^2 = -r^2 by field_simp,
    show Real.pi/(1/Δ^2)=Real.pi*Δ^2 by field_simp,
    Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hΔ.le] at hm
  have he : (1/Δ^2)*(Δ*r)*(Real.sqrt Real.pi*Δ) = Real.sqrt Real.pi*r := by
    field_simp
  rw [he] at hm
  exact hm

/-- Finite-width, finite-length lower bound using the exact worst relative loss. -/
theorem shortPaddedGaussianCore_endpoint_lower (σ y ε l : ℝ) {Δ S r : ℝ}
    (hΔ : 0 < Δ) (hS : 0 < S) (hr : 0 ≤ r) :
    (1-(Real.gaussianUpperTail (1/Δ^2) (Δ*r) + Real.gaussianUpperTail (1/Δ^2) (Δ*r+S))) *
      mollifiedSecondMoment σ y ε l S (2*S) ≤
      shortPaddedGaussianCore σ y ε l Δ S r := by
  apply shortPaddedGaussianCore_lower_of_window σ y ε l hS
  intro t ht
  have hm := Real.gaussianWindow_sharp_endpoint_loss (a := 1/Δ^2) (by positivity)
    (mul_nonneg hΔ.le hr)
    (show S-Δ*r+Δ*r ≤ t by linarith only [ht.1])
    (show t ≤ 2*S+Δ*r-Δ*r by linarith only [ht.2])
  rw [show 2*S+Δ*r-(S-Δ*r)-Δ*r=Δ*r+S by ring] at hm
  exact hm

/-- At any finite width and padding, the reciprocal of the exact endpoint
retention factor transfers a corrected core bound to the unsmoothed moment. -/
theorem mollifiedSecondMoment_le_exact_endpoint_quotient (σ y ε l : ℝ) {Δ S r : ℝ}
    (hΔ : 0 < Δ) (hS : 0 < S) (hr : 0 ≤ r) :
    mollifiedSecondMoment σ y ε l S (2*S) ≤ shortPaddedGaussianCore σ y ε l Δ S r /
      (1-(Real.gaussianUpperTail (1/Δ^2) (Δ*r)+Real.gaussianUpperTail (1/Δ^2) (Δ*r+S))) := by
  have ha : 0 < 1/Δ^2 := by positivity
  have hAB : S-Δ*r < 2*S+Δ*r := by nlinarith only [hS,mul_nonneg hΔ.le hr]
  have hw : 0 < Real.gaussianWindow (1/Δ^2) (S-Δ*r) (2*S+Δ*r) S := by
    unfold Real.gaussianWindow
    apply intervalIntegral.intervalIntegral_pos_of_pos _ _ hAB
    · exact ((Real.continuous_gaussianDensity _).comp
        (continuous_const.sub continuous_id)).intervalIntegrable _ _
    · intro x
      exact div_pos (Real.exp_pos _) (Real.sqrt_pos.2 (div_pos Real.pi_pos ha))
  have he := Real.one_sub_gaussianWindow_eq_tails ha (S-Δ*r) (2*S+Δ*r) S
  rw [show S-(S-Δ*r)=Δ*r by ring,show 2*S+Δ*r-S=Δ*r+S by ring] at he
  apply (le_div_iff₀ (by linarith only [hw,he])).mpr
  rw [mul_comm]
  exact shortPaddedGaussianCore_endpoint_lower σ y ε l hΔ hS hr

/-- A negative log correction in the square of the strike-adapted padding. -/
def millsPadding (v : ℝ) : ℝ := Real.sqrt (Real.log 2 + v - Real.log (1+v)/2)

private theorem half_le_log_two : (1/2:ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  norm_num at h
  linarith

theorem millsPadding_tail_le {v : ℝ} (hv : 0 ≤ v) :
    0 < millsPadding v ∧ Real.exp (-(millsPadding v)^2)/(Real.sqrt Real.pi*millsPadding v) ≤
      Real.exp (-v)/2 := by
  let q := Real.log 2+v-Real.log (1+v)/2
  have hp : 0 < 1+v := by linarith
  have hq : (1+v)/2 ≤ q := by
    dsimp only [q]
    linarith only [half_le_log_two,Real.log_le_sub_one_of_pos hp]
  have hqpos : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hr : 0 < millsPadding v := Real.sqrt_pos.2 hqpos
  have hr2 : (millsPadding v)^2 = q := Real.sq_sqrt hqpos.le
  have hπ : 2 ≤ Real.pi := by linarith only [Real.pi_gt_three]
  have hd : Real.sqrt (1+v) ≤ Real.sqrt Real.pi*millsPadding v := by
    rw [show Real.sqrt Real.pi*millsPadding v = Real.sqrt (Real.pi*q) by
      rw [Real.sqrt_mul Real.pi_pos.le]; rfl]
    apply Real.sqrt_le_sqrt
    nlinarith only [hq,mul_nonneg (sub_nonneg.mpr hπ) hqpos.le]
  have hsq : Real.exp (Real.log (1+v)/2) = Real.sqrt (1+v) := by
    rw [← Real.sqrt_sq (Real.exp_pos _).le, sq, ← Real.exp_add,
      show Real.log (1+v)/2 + Real.log (1+v)/2 = Real.log (1+v) by ring, Real.exp_log hp]
  have he : Real.exp (-(millsPadding v)^2)=Real.exp (-v)*Real.sqrt (1+v)/2 := by
    rw [hr2,show -q = -v + Real.log (1+v)/2 - Real.log 2 by dsimp only [q]; ring,
      Real.exp_sub, Real.exp_add, hsq, Real.exp_log (by norm_num : (0:ℝ)<2)]
  refine ⟨hr,?_⟩
  apply (div_le_iff₀ (mul_pos (Real.sqrt_pos.2 Real.pi_pos) hr)).mpr
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hd (Real.exp_nonneg (-v))]

/-- The improved padding still gives the same height-uniform cost 2C+1. -/
theorem mollifiedSecondMoment_le_of_millsPadding (σ y ε l : ℝ) {Δ S w C : ℝ}
    (hΔ : 0 < Δ) (hS : 1 ≤ S) (hw : 0 ≤ w) (hC : 0 ≤ C)
    (hm : shortPaddedGaussianCore σ y ε l Δ S (millsPadding (w*Real.log S)) ≤ S+C*S^(1-w)) :
    mollifiedSecondMoment σ y ε l S (2*S) ≤ S+(2*C+1)*S^(1-w) := by
  have hSpos := zero_lt_one.trans_le hS
  let r := millsPadding (w*Real.log S)
  let L := Real.exp (-r^2)/(Real.sqrt Real.pi*r)
  obtain ⟨hr,hL⟩ := millsPadding_tail_le (mul_nonneg hw (Real.log_nonneg hS))
  have hb := (shortPaddedGaussianCore_mills_lower σ y ε l hΔ hSpos hr).trans hm
  have hL' : L ≤ S^(-w)/2 := by
    rw [Real.rpow_def_of_pos hSpos, show Real.log S*(-w)=-(w*Real.log S) by ring]
    exact hL
  have hhalf : L ≤ 1/2 := by
    have hh := Real.rpow_le_rpow_of_exponent_le hS (show -w ≤ 0 by linarith)
    rw [Real.rpow_zero] at hh
    linarith only [hh,hL']
  have hLS : L*S ≤ S^(1-w)/2 := calc
    _ ≤ (S^(-w)/2)*S := mul_le_mul_of_nonneg_right hL' hSpos.le
    _ = _ := by rw [sub_eq_add_neg,Real.rpow_add hSpos,Real.rpow_one]; ring
  have hp := mul_le_mul_of_nonneg_right hhalf
    (mul_nonneg (by linarith only [hC] : 0 ≤ 2*C+1) (Real.rpow_nonneg hSpos.le (1-w)))
  apply le_of_mul_le_mul_left (a:=1-L) _ (by linarith only [hhalf])
  change (1-L)*mollifiedSecondMoment σ y ε l S (2*S) ≤ S+C*S^(1-w) at hb
  nlinarith only [hb,hLS,hp]

/-- Single-width arithmetic budget on the actual grid at the Mills padding. -/
def GridMillsPaddedBudget (θ ε A p : ℝ) : Prop :=
  ∃ B K H : ℝ, 0 ≤ B ∧ 0 ≤ K ∧ 1 < H ∧ ∀ j : ℕ, let U := (2:ℝ)^j;
    2*H ≤ U → ∀ k : ℕ, A < (k:ℝ) →
      (4/3 - 2*θ) * (k:ℝ) < 2*Real.log (Real.log U) →
      (k:ℝ) ≤ Real.log U / 2 →
      let σ := 1/2 + (k:ℝ) / Real.log U;
      ∃ Δ : ℝ, 0 < Δ ∧
        shortPaddedGaussianCore σ ((U/2)^θ) ε σ Δ (U/2)
          (millsPadding (2*θ*(σ-1/2)*Real.log (U/2))) ≤
          U/2 + B*(U/2)^(1-2*θ*(σ-1/2)) + K*(U/2)*(Real.log U)^(-p)

theorem gridTransitionMoment_iff_millsPaddedBudget {θ ε A p : ℝ}
    (hθ : 0 < θ) (hθhi : θ < 2/3) (hp : transitionLogExponent (2*θ) ≤ p) :
    GridTransitionMoment θ ε A ↔ GridMillsPaddedBudget θ ε A p := by
  constructor
  · intro hm
    obtain ⟨B,H,hB,hH,hm⟩ := hm
    refine ⟨B,0,H,hB,le_rfl,hH,?_⟩
    intro j
    dsimp only
    intro hU k hk hl hhalf
    let U := (2:ℝ)^j
    let S := U/2
    let σ := 1/2+(k:ℝ)/Real.log U
    let w := 2*θ*(σ-1/2)
    have hS : 1 ≤ S := by dsimp only [S,U]; linarith only [hU,hH]
    have hc := (shortPaddedGaussianCore_bounds σ (S^θ) ε σ zero_lt_one
      (zero_lt_one.trans_le hS) (Real.sqrt_nonneg _ : 0 ≤ millsPadding (w*Real.log S))).2
    rw [show 2*S=U by dsimp only [S]; ring] at hc
    refine ⟨1,zero_lt_one,?_⟩
    simpa only [zero_mul,add_zero, millsPadding, w, σ, S, U] using hc.trans (hm j hU k hk hl hhalf)
  · rintro ⟨B,K,H,hB,hK,hH,hm⟩
    refine ⟨2*(B+K)+1,max H (Real.exp 1),by positivity,hH.trans_le (le_max_left _ _),?_⟩
    intro j
    dsimp only
    intro hU k hk hl hhalf
    let U := (2:ℝ)^j
    let S := U/2
    let σ := 1/2 + (k:ℝ)/Real.log U
    let w := 2*θ*(σ-1/2)
    have hUH : 2*H ≤ U := by dsimp only [U]; linarith only [hU,le_max_left H (Real.exp 1)]
    have hS : 0 < S := by dsimp only [S]; linarith only [hUH,hH]
    have hUpos : 0 < U := by linarith only [hUH,hH]
    have hLU : 1 ≤ Real.log U := by
      rw [← Real.log_exp 1]
      apply Real.log_le_log (Real.exp_pos _)
      dsimp only [U]
      linarith only [hU,Real.exp_pos 1,le_max_right H (Real.exp 1)]
    have hlog := zero_lt_one.trans_le hLU
    have hd : 0 ≤ σ-1/2 := by
      dsimp only [σ]
      linarith only [div_nonneg (Nat.cast_nonneg k) hlog.le]
    have hstrike : (σ-1/2)*Real.log U = k := by
      dsimp only [σ]
      rw [add_sub_cancel_left, div_mul_cancel₀ _ hlog.ne']
    have hstrip : (4/3-2*θ)*((σ-1/2)*Real.log U) ≤ 2*Real.log (Real.log U) := by
      rw [hstrike]
      exact hl.le
    have hfloor : (Real.log U)^(-p) ≤ S^(-w) :=
      logFloor_le_transition_diagonal (by linarith only [hθ]) (by linarith only [hθhi])
        hLU hUpos hd hstrip hp
    have hscale : S^(1-w) = S*S^(-w) := by
      rw [sub_eq_add_neg,Real.rpow_add hS,Real.rpow_one]
    obtain ⟨Δ,hΔ,hc⟩ := hm j hUH k hk hl hhalf
    have hcore : shortPaddedGaussianCore σ (S^θ) ε σ Δ S (millsPadding (w*Real.log S)) ≤
        S+(B+K)*S^(1-w) := hc.trans (by
      change S+B*S^(1-w)+K*S*(Real.log U)^(-p) ≤ S+(B+K)*S^(1-w)
      rw [hscale]
      linarith only [mul_le_mul_of_nonneg_left hfloor (mul_nonneg hK hS.le)])
    have hSone : 1 ≤ S := by dsimp only [S]; linarith only [hUH,hH]
    have hmoment := mollifiedSecondMoment_le_of_millsPadding σ (S^θ) ε σ hΔ hSone
      (mul_nonneg (by linarith only [hθ] : 0 ≤ 2*θ) hd) (add_nonneg hB hK) hcore
    simpa only [show 2*S=U by dsimp [S]; ring] using hmoment

/-- One signed corrected average per retained strike at slope 8/7 with
the negative logarithmic correction to the squared padding. -/
theorem uniformSelbergDensity_eightSevenths_of_gridMillsLogTwelve {ε A : ℝ}
    (hε : 0 ≤ ε) (hg : GridMillsPaddedBudget (4/7) ε A 12) : UniformSelbergDensity (8/7) := by
  have hm := (gridTransitionMoment_iff_millsPaddedBudget (θ:=4/7) (by norm_num) (by norm_num)
    (p:=12) (by norm_num [transitionLogExponent])).2 hg
  convert uniformSelbergDensity_of_gridTransitionMoment (θ:=4/7) (by norm_num) (by norm_num)
    hε hm using 1 <;> norm_num

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.uniformSelbergDensity_eightSevenths_of_gridMillsLogTwelve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniformSelbergDensity_eightSevenths_of_gridMillsLogTwelve

#print axioms Real.gaussianWindow_sharp_endpoint_loss
#print axioms Real.gaussianUpperTail_le_mills
#print axioms Real.gaussianUpperTail_scaled_tendsto
#print axioms mollifiedSecondMoment_le_exact_endpoint_quotient
#print axioms mollifiedSecondMoment_le_of_millsPadding
end RiemannResearch.Analysis.ConreyBaluyot
