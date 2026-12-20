import RiemannResearch.Analysis.AveragedLandauRectangle
import RiemannResearch.Analysis.TentFourierIntegral
import RiemannResearch.Analysis.FiniteOscillatoryKernel
import Mathlib.Tactic

/-!
# Two height averages with a common length

Each average retains the full lower boundary in the contour formula.
Taking their difference cancels that term and gains a second power
of the inverse frequency in the right-edge kernel.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate
open TentFourierIntegral

def slope (X H t : ℝ) := 2 / H^2 * max 0 (X+H-t)

theorem slope_cont (X H : ℝ) : Continuous (slope X H) := by
  unfold slope
  fun_prop

theorem slope_bound {X H : ℝ} (hh : 0 < H) {t : ℝ} (ht : X ≤ t) :
    |slope X H t| ≤ 2 / H := by
  unfold slope
  rw [abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (show max 0 (X+H-t) ≤ H from
    max_le hh.le (by linarith)) (by positivity : 0 ≤ 2/H^2)).trans_eq ?_
  field_simp

theorem slope_integral {X H a : ℝ} (_hh : 0 < H) (hhx : H ≤ X)
    (ha : a ≤ 2 * X) :
    (∫ t in a..2 * X, slope X H t) = (max 0 (X + H - a) / H) ^ 2 := by
  have hc := slope_cont X H
  have hz (y : ℝ) (hy : X+H ≤ y) (hy' : y ≤ 2*X) : (∫ t in y..2*X, slope X H t) = 0 := by
    suffices (∫ t in y..2*X, slope X H t) = ∫ _t in y..2*X, (0:ℝ) by simpa using this
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hy'] at ht
    simp only [slope,max_eq_left (show X+H-t ≤ 0 by linarith [ht.1]),mul_zero]
  rcases le_total (X+H) a with h|h
  · rw [hz a h ha,max_eq_left (by linarith)]
    simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a (X+H))
    (hc.intervalIntegrable (X+H) (2*X)),hz _ le_rfl (by linarith),add_zero,
    max_eq_right (by linarith : 0 ≤ X+H-a)]
  have he : (∫ t in a..X+H, slope X H t) = ∫ t in a..X+H, 2/H^2*(X+H-t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le h] at ht
    simp only [slope,max_eq_right (sub_nonneg.mpr ht.2)]
  rw [he,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    (f:=fun _ : ℝ => X+H) (g:=fun x : ℝ => x)
    intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,integral_id]
  ring

theorem slope_mass {X H : ℝ} (hh : 0 < H) (hhx : H ≤ X) :
    (∫ t in X..2 * X, (slope X H t : ℂ)) = 1 := by
  rw [intervalIntegral.integral_ofReal,
    slope_integral hh hhx (by linarith),add_sub_cancel_left,max_eq_right hh.le,div_self hh.ne']
  simp

def ramp (X H y : ℝ) := (max 0 (X+H-max X y) / H)^2

theorem ramp_eq {X H : ℝ} (hh : 0 < H) (hhx : H ≤ X) (y : ℝ) (hy : y ≤ 2 * X) :
    heightWeight X (slope X H) y = (ramp X H y : ℂ) := by
  rw [heightWeight_eq (hh.trans_le hhx) hy,intervalIntegral.integral_ofReal,
    slope_integral hh hhx (max_le (by linarith) hy)]
  rfl

theorem ramp_bounds {X H : ℝ} (hh : 0 < H) (y : ℝ) :
    0 ≤ ramp X H y ∧ ramp X H y ≤ 1 := by
  have hl : max 0 (X+H-max X y) / H ≤ 1 := by
    rw [div_le_one hh]
    exact max_le hh.le (by linarith [le_max_left X y])
  exact ⟨sq_nonneg _,by simpa [ramp] using pow_le_pow_left₀ (by positivity) hl 2⟩

theorem ramp_full {X H y : ℝ} (hh : 0 < H) (hy : y ≤ X) : ramp X H y = 1 := by
  simp [ramp,max_eq_left hy,max_eq_right hh.le,hh.ne']

theorem ramp_empty {X H y : ℝ} (hy : X + H ≤ y) : ramp X H y = 0 := by
  simp [ramp,max_eq_left (show X+H-max X y ≤ 0 by linarith [le_max_right X y])]

def phaseSlope (X H v : ℝ) :=
  heightAverage X (slope X H) (fun t => Complex.exp ((v:ℂ)*Complex.I*t))

theorem phaseSlope_exact {X H v : ℝ} (hh : 0 < H) (hhx : H ≤ X) (hv : v ≠ 0) :
    phaseSlope X H v * ((v:ℂ) * Complex.I) =
      ((2 / H ^ 2:ℝ):ℂ) * (finitePhaseKernel X (X + H) v -
        H * Complex.exp ((v:ℂ) * Complex.I * X)) := by
  let w := (v:ℂ)*Complex.I
  have hw : w ≠ 0 := mul_ne_zero (by exact_mod_cast hv) Complex.I_ne_zero
  let f := fun t : ℝ => (slope X H t:ℂ) * Complex.exp (w*t)
  have hf : Continuous f := (Complex.continuous_ofReal.comp (slope_cont X H)).mul (by fun_prop)
  have hz : (∫ t in X+H..2*X, f t) = 0 := by
    suffices (∫ t in X+H..2*X, f t) = ∫ _t in X+H..2*X, (0:ℂ) by simpa using this
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith : X+H ≤ 2*X)] at ht
    simp [f,slope,max_eq_left (sub_nonpos.mpr ht.1)]
  have he : phaseSlope X H v = ((2/H^2:ℝ):ℂ) *
      ∫ t in X..X+H, (((X+H:ℝ):ℂ) + (-1:ℂ) * t) * Complex.exp (w*t) := by
    change (∫ t in X..2*X, f t) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable X (X+H)) (hf.intervalIntegrable (X+H) (2*X)),hz,add_zero,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith : X ≤ X+H)] at ht
    simp only [f,slope,max_eq_right (sub_nonneg.mpr ht.2),Complex.ofReal_mul,Complex.ofReal_sub,
      neg_one_mul,mul_assoc]
    rw [sub_eq_add_neg]
  rw [he,integral_affine_mul_cexp _ _ _ hw,finitePhaseKernel,if_neg hv]
  change _ * w = ((2/H^2:ℝ):ℂ) * ((Complex.exp (w * ((X+H:ℝ):ℂ)) -
    Complex.exp (w * X)) / w - H * Complex.exp (w * X))
  push_cast
  field_simp
  ring

theorem phaseSlope_bound {X H v : ℝ} (hh : 0 < H) (hhx : H ≤ X) (hv : v ≠ 0) :
    ‖phaseSlope X H v‖ * |v| ≤ 4 / H := by
  have hn := congrArg norm (phaseSlope_exact hh hhx hv)
  rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 2/H^2)] at hn
  rw [hn]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity : 0 ≤ 2/H^2)).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,Complex.norm_exp]
  have hr : ((v:ℂ)*Complex.I*X).re = 0 := by simp
  rw [hr,Real.exp_zero,mul_one]
  have h := kernel_length (by linarith : X ≤ X+H) v
  refine (mul_le_mul_of_nonneg_left (add_le_add h (le_refl H))
    (by positivity : 0 ≤ 2/H^2)).trans_eq ?_
  field_simp
  ring

theorem slopeKernel_boundary {X H : ℝ} (hh : 0 < H) (hhx : H ≤ X) (A v : ℝ) :
    averagedKernel X A (slope X H) v * ((v:ℂ) * Complex.I) =
      phaseSlope X H v - Complex.exp ((v:ℂ) * Complex.I * A) := by
  let f := fun t : ℝ => Complex.exp ((v:ℂ)*Complex.I*t)
  have hc := Complex.continuous_ofReal.comp (slope_cont X H)
  have hi : Continuous (fun t => (slope X H t:ℂ)*f t) := hc.mul (by unfold f; fun_prop)
  have he (t : ℝ) : finitePhaseKernel A t v * ((v:ℂ)*Complex.I) = f t - f A := by
    by_cases hv : v = 0
    · simp [hv,f]
    rw [finitePhaseKernel,if_neg hv,div_mul_cancel₀ _ (mul_ne_zero
      (by exact_mod_cast hv) Complex.I_ne_zero)]
  change _ = (∫ t in X..2*X, (slope X H t:ℂ) * f t) - f A
  have hz : (∫ t in X..2*X, (slope X H t:ℂ) * f A) = f A := by
    rw [intervalIntegral.integral_mul_const,slope_mass hh hhx,one_mul]
  unfold averagedKernel heightAverage
  have hj : Continuous (fun t => (slope X H t:ℂ)*f A) := hc.mul continuous_const
  rw [← intervalIntegral.integral_mul_const,← hz,← intervalIntegral.integral_sub
    (hi.intervalIntegrable X (2*X)) (hj.intervalIntegrable X (2*X))]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [mul_assoc,he,mul_sub]

theorem slopeKernel_bound {X H : ℝ} (hh : 0 < H) (hhx : H ≤ X) {A : ℝ} (ha : 0 < A)
    (hax : A ≤ X) (v : ℝ) : ‖averagedKernel X A (slope X H) v‖ ≤ 2 * X := by
  have hx := hh.trans_le hhx
  have hle : X ≤ 2*X := by linarith
  unfold averagedKernel heightAverage
  have hi := (slope_cont X H).intervalIntegrable (μ:=volume) X (2*X)
  apply (intervalIntegral.norm_integral_le_of_norm_le hle _ (hi.mul_const (2*X))).trans_eq
  · rw [intervalIntegral.integral_mul_const,slope_integral hh hhx hle,add_sub_cancel_left,
      max_eq_right hh.le,div_self hh.ne',one_pow,one_mul]
  · filter_upwards with t ht
    have hn : 0 ≤ slope X H t := by unfold slope; positivity
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left
      ((kernel_length (hax.trans ht.1.le) v).trans (by linarith [ht.2])) hn

def edgeKernel (T H A v : ℝ) :=
  averagedKernel T A (slope T H) v - averagedKernel H A (slope H H) v

theorem edgeKernel_bound {T d A : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (ha : 0 < A)
    (ha' : A ≤ d * T) (ht : 0 < T) (v : ℝ) :
    ‖edgeKernel T (d * T) A v‖ ≤ (32 / d) * T / (1 + T * |v|) ^ 2 := by
  have hh := mul_pos hd ht
  have hhx := mul_le_of_le_one_left ht.le hd'
  have h₀ : ‖edgeKernel T (d*T) A v‖ ≤ 4*T := by
    refine (norm_sub_le _ _).trans ?_
    linarith only [slopeKernel_bound hh hhx ha (ha'.trans hhx) v,
      slopeKernel_bound hh le_rfl ha ha' v,hhx]
  rw [le_div_iff₀ (by positivity)]
  rcases le_or_gt (T*|v|) 1 with hs|hs
  · have hb := pow_le_pow_left₀ (by positivity : 0 ≤ 1+T*|v|)
      (by linarith : 1+T*|v| ≤ 2) 2
    apply (mul_le_mul h₀ hb (by positivity) (by positivity)).trans
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    nlinarith
  have hv : v ≠ 0 := by intro h; norm_num [h] at hs
  have he : edgeKernel T (d*T) A v * ((v:ℂ)*Complex.I) =
      phaseSlope T (d*T) v - phaseSlope (d*T) (d*T) v := by
    rw [edgeKernel,sub_mul,slopeKernel_boundary hh hhx,slopeKernel_boundary hh le_rfl]
    ring
  have he' := congrArg norm he
  rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] at he'
  have h₂ : ‖edgeKernel T (d*T) A v‖ * |v|^2 ≤ 8/(d*T) := by
    rw [sq,← mul_assoc,he']
    apply (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (abs_nonneg v)).trans
    rw [add_mul]
    exact (add_le_add (phaseSlope_bound hh hhx hv) (phaseSlope_bound hh le_rfl hv)).trans_eq
      (by ring)
  have hb := pow_le_pow_left₀ (by positivity : 0 ≤ 1+T*|v|)
    (by linarith : 1+T*|v| ≤ 2*(T*|v|)) 2
  apply (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans
  refine le_trans ?_ (show 8/(d*T)*(4*T^2) = (32/d)*T by field_simp; ring).le
  linarith only [mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ 4*T^2)]

/-- info: 'RiemannResearch.Analysis.AnnularPairs.phaseSlope_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phaseSlope_exact

/-- info: 'RiemannResearch.Analysis.AnnularPairs.edgeKernel_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edgeKernel_bound

end RiemannResearch.Analysis.AnnularPairs
