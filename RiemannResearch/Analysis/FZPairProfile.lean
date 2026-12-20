import RiemannResearch.Analysis.TentFourierIntegral
import RiemannResearch.Analysis.TentFourierInversion
import RiemannResearch.Analysis.MarkedFourierTail
import Mathlib.Tactic

/-!
# Nonuniqueness of the two-point profiles below frequency two

Keep the unit atom on either side fixed. The correction to the continuous
part has an ordinary absolutely convergent cosine transform. This is a
pair of candidate densities only. No point-process realization is claimed.
The comparison is with the Montgomery (1973) two-point prediction,
https://public.websites.umich.edu/~hlm/paircor1.pdf.
-/

noncomputable section
open MeasureTheory Set
namespace RiemannResearch.Analysis.PairProfile
open TentFourierIntegral TentFourierInversion MarkedFourierTail

def bump (x : ℝ) := tent 1 x - 4 * tent (1/2) x

def correction (x : ℝ) := (bump (x+3) + bump (x-3))/2

def gapChange (u : ℝ) := Real.cos (2*Real.pi*u*3) *
  (Real.sinc (Real.pi*u)^2 - Real.sinc (Real.pi*u/2)^2)

theorem gap_nonneg (u : ℝ) : 0 ≤ 1 - Real.sinc (Real.pi*u)^2 + gapChange u := by
  let x := Real.pi*u/2
  have h : Real.sinc (Real.pi*u) = Real.sinc x * Real.cos x := by
    rw [show Real.pi*u = 2*x by unfold x; ring]
    by_cases hx : x = 0
    · simp [hx]
    rw [Real.sinc_of_ne_zero (mul_ne_zero (by norm_num) hx),
      Real.sinc_of_ne_zero hx,Real.sin_two_mul]
    field_simp
  have h1 : Real.sinc x ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one x) 2
  have h2 : Real.sinc (Real.pi*u)^2 ≤ Real.sinc x ^ 2 := by
    rw [h,mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by
      nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x)])
  unfold gapChange
  linarith only [h1,mul_nonneg (sub_nonneg.mpr (Real.cos_le_one (2*Real.pi*u*3)))
    (sub_nonneg.mpr h2)]

theorem gap_at_one : 1 - Real.sinc (Real.pi*1)^2 + gapChange 1 = 1 - 4/Real.pi^2 := by
  have hc : Real.cos (2*Real.pi*1*3) = 1 := by
    rw [show 2*Real.pi*1*3 = (0+2*Real.pi)+2*Real.pi+2*Real.pi by ring]
    simp only [Real.cos_add_two_pi,Real.cos_zero]
  rw [gapChange,hc,mul_one,Real.sinc_of_ne_zero Real.pi_ne_zero,
    Real.sinc_of_ne_zero (half_pos Real.pi_pos).ne',Real.sin_pi,Real.sin_pi_div_two]
  field_simp [Real.pi_ne_zero]
  ring

theorem bump_zero {x : ℝ} (hx : 1 ≤ |x|) : bump x = 0 := by
  rw [bump,tent_eq_zero_of_le_abs hx,tent_eq_zero_of_le_abs (by linarith : 1/2 ≤ |x|)]
  ring

theorem bump_floor (x : ℝ) : -1 ≤ bump x := by
  unfold bump tent
  rcases le_total (1/2 : ℝ) |x| with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    linarith [le_max_right (1-|x|) (0:ℝ)]
  rw [max_eq_left (by linarith : 0 ≤ 1-|x|),max_eq_left (sub_nonneg.mpr h)]
  linarith [abs_nonneg x]

theorem band_unchanged {x : ℝ} (hx : |x| ≤ 2) : correction x = 0 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  rw [correction,bump_zero (by linarith [le_abs_self (x+3)] : 1 ≤ |x+3|),
    bump_zero (by linarith [neg_le_abs (x-3)] : 1 ≤ |x-3|)]
  norm_num

theorem spectral_nonneg (x : ℝ) : 0 ≤ min |x| 1 + correction x := by
  rcases le_total |x| 2 with h|h
  · rw [band_unchanged h,add_zero]
    exact le_min (abs_nonneg _) zero_le_one
  rw [min_eq_right (by linarith : 1 ≤ |x|),correction]
  linarith [bump_floor (x+3),bump_floor (x-3)]

theorem value_three : min |(3:ℝ)| 1 + correction 3 = 1/2 := by
  norm_num [correction,bump,tent,max_def,min_def]

private def wave (x u : ℝ) := Real.cos (2*Real.pi*u*x)
private def core (u : ℝ) := tentTransform 1 u - 4 * tentTransform (1/2) u

private theorem transform (v x : ℝ) (hv : 0 ≤ v) :
    Integrable (fun u => wave x u * tentTransform v u) ∧
    (∫ u : ℝ, wave x u * tentTransform v u) = tent v x := by
  let f := fun u : ℝ => Complex.exp (((2 * Real.pi * u * x : ℝ) : ℂ) * Complex.I) *
    (tentTransform v u : ℂ)
  have hi : Integrable f := by
    apply (tentTransform_integrable_complex v).norm.mono'
    · exact (show Continuous (fun u : ℝ =>
        Complex.exp (((2 * Real.pi * u * x : ℝ) : ℂ) * Complex.I)) by
        fun_prop).aestronglyMeasurable.mul (tentTransform_integrable_complex v).aestronglyMeasurable
    · filter_upwards with u
      simp [f, norm_mul, Complex.norm_exp]
  have he : (fun u => wave x u * tentTransform v u) = fun u => (f u).re := by
    funext u
    simp only [f,wave,Complex.mul_re,Complex.exp_ofReal_mul_I_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero]
  rw [he]
  refine ⟨hi.re,?_⟩
  have hr := integral_re hi
  change (∫ u : ℝ, (f u).re) = (∫ u : ℝ, f u).re at hr
  rw [hr,show (∫ u, f u) = (tent v x : ℂ) from
    integral_tentTransform_phase v hv x, Complex.ofReal_re]

private theorem core_transform (x : ℝ) :
    Integrable (fun u => wave x u * core u) ∧
    (∫ u : ℝ, wave x u * core u) = bump x := by
  obtain ⟨hi,he⟩ := transform 1 x zero_le_one
  obtain ⟨hj,hf⟩ := transform (1/2) x (by norm_num)
  have heq : (fun u => wave x u * core u) = fun u =>
      wave x u * tentTransform 1 u - 4 * (wave x u * tentTransform (1/2) u) := by
    funext u
    unfold core
    ring
  rw [heq, integral_sub hi (hj.const_mul 4),integral_const_mul,he,hf]
  exact ⟨hi.sub (hj.const_mul 4),rfl⟩

private theorem core_eq (u : ℝ) :
    core u = Real.sinc (Real.pi*u)^2 - Real.sinc (Real.pi*u/2)^2 := by
  by_cases h : u = 0
  · norm_num [h,core,tentTransform]
  have hp := mul_ne_zero Real.pi_ne_zero h
  rw [core,tentTransform,tentTransform,if_neg h,if_neg h,mul_one,
    show Real.pi*(1/2)*u = Real.pi*u/2 by ring,
    Real.sinc_of_ne_zero hp, Real.sinc_of_ne_zero (div_ne_zero hp (by norm_num))]
  field_simp
  ring

/-- Exact transform of the signed change. The spike and the diagonal
are common to both profiles. -/
theorem cosine_transform (x : ℝ) :
    Integrable (fun u => Real.cos (2*Real.pi*u*x) * gapChange u) ∧
    (∫ u : ℝ, Real.cos (2*Real.pi*u*x) * gapChange u) = correction x := by
  obtain ⟨hi,he⟩ := core_transform (x+3)
  obtain ⟨hj,hf⟩ := core_transform (x-3)
  have heq : (fun u => Real.cos (2*Real.pi*u*x) * gapChange u) =
      fun u => (wave (x+3) u * core u + wave (x-3) u * core u)/2 := by
    funext u
    unfold gapChange wave
    rw [core_eq, mul_add (2*Real.pi*u) x, mul_sub (2*Real.pi*u) x,
      Real.cos_add, Real.cos_sub]
    ring
  rw [heq,integral_div,integral_add hi hj,he,hf]
  exact ⟨(hi.add hj).div_const _,rfl⟩


def tentChange (r : ℝ) := ∫ x in (0:ℝ)..r, 2*(r-x)*correction x

private theorem triangle_change {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 3) :
    (∫ x in (0:ℝ)..3, (3-x)*tent v (x-3)) = v^3/6 := by
  let f := fun x : ℝ => (3-x)*tent v (x-3)
  have hf : Continuous f := by unfold f tent; fun_prop
  have hz : (∫ x in (0:ℝ)..(3-v), f x) = 0 := by
    refine Eq.trans (b := ∫ _ in (0:ℝ)..(3-v), (0:ℝ)) ?_ (by simp)
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (sub_nonneg.mpr hv')] at hx
    change (3-x)*tent v (x-3) = 0
    rw [tent_eq_zero_of_le_abs (by linarith [hx.2,neg_le_abs (x-3)] : v ≤ |x-3|),mul_zero]
  let p := fun x : ℝ => (3-x)^3/3 - v*(3-x)^2/2
  have hp (x : ℝ) : HasDerivAt p ((3-x)*(v-(3-x))) x := by
    have h := (hasDerivAt_id x).const_sub (3:ℝ)
    convert ((h.pow 3).div_const 3).sub (((h.pow 2).const_mul v).div_const 2) using 1 <;>
      first | rfl | (simp only [id_eq]; ring)
  change (∫ x in (0:ℝ)..3, f x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 (3-v))
    (hf.intervalIntegrable (3-v) 3),hz,zero_add]
  have he : (∫ x in (3-v)..3, f x) = ∫ x in (3-v)..3, (3-x)*(v-(3-x)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith : 3-v ≤ 3)] at hx
    change (3-x)*tent v (x-3) = _
    unfold tent
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2),max_eq_left (by linarith [hx.1])]
    ring
  rw [he,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hp x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold p
  ring

theorem dyadic_change : 4 * tentChange (3/2) - tentChange 3 = -(1/12) := by
  have hz : tentChange (3/2) = 0 := by
    unfold tentChange
    refine Eq.trans (b := ∫ _ in (0:ℝ)..(3/2), (0:ℝ)) ?_ (by simp)
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 3/2)] at hx
    change 2*(3/2-x)*correction x = 0
    rw [band_unchanged (by rw [abs_of_nonneg hx.1]; linarith [hx.2] : |x| ≤ 2),mul_zero]
  have hf (v : ℝ) : Continuous (fun x : ℝ => (3-x)*tent v (x-3)) := by
    unfold tent
    fun_prop
  have he : tentChange 3 = ∫ x in (0:ℝ)..3,
      (3-x)*tent 1 (x-3) - 4*((3-x)*tent (1/2) (x-3)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 3)] at hx
    change 2*(3-x)*correction x = _
    rw [correction,bump_zero (by linarith [hx.1,le_abs_self (x+3)] : 1 ≤ |x+3|),bump]
    ring
  rw [hz,he,intervalIntegral.integral_sub ((hf 1).intervalIntegrable _ _)
    (((hf (1/2)).intervalIntegrable _ _).const_mul 4),
    intervalIntegral.integral_const_mul,triangle_change zero_le_one (by norm_num),
    triangle_change (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  norm_num

/-- info: 'RiemannResearch.Analysis.PairProfile.cosine_transform' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cosine_transform

end RiemannResearch.Analysis.PairProfile
