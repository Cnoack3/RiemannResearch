import RiemannResearch.Analysis.TwinLogInversion
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The diagonal moment of the iterated box filter

The clipped reciprocal agrees with the original test on the support.
Convolution against the box preserves affine functions and adds exactly
one variance to the quadratic remainder.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Convolution Topology
namespace RiemannResearch.Analysis.TwinLogFilter

private def clip (x : ℝ) : ℂ := ↑((max (3/4:ℝ) (3/2-x))⁻¹)

private lemma clip_cts : Continuous clip := by
  have hn (x : ℝ) : max (3/4:ℝ) (3/2-x) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  exact Complex.continuous_ofReal.comp ((show Continuous (fun x : ℝ =>
    max (3/4:ℝ) (3/2-x)) by fun_prop).inv₀ hn)

private lemma clip_bd (x : ℝ) : ‖clip x‖ ≤ 2 := by
  have h : (3/4:ℝ) ≤ max (3/4:ℝ) (3/2-x) := le_max_left _ _
  have hp : 0 < max (3/4:ℝ) (3/2-x) := by linarith
  rw [clip, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
    ← one_div, div_le_iff₀ hp]
  linarith

private def DC (a : ℝ) (j : ℕ) := smooth a j ⋆[ContinuousLinearMap.mul ℂ ℂ] clip
private def D (a : ℝ) (j : ℕ) (y : ℝ) := (DC a j y).re

private theorem DC_cts (a : ℝ) (j : ℕ) : Continuous (DC a j) := by
  have hb : BddAbove (range fun x => ‖clip x‖) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨x,rfl⟩
    exact clip_bd x
  exact hb.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℂ ℂ)
    (smooth_int a j) clip_cts

private theorem box_re (a A y : ℝ) (g : ℝ → ℂ) (hg : Continuous g) :
    ((box a A ⋆[ContinuousLinearMap.mul ℂ ℂ] g) y).re =
      A * ∫ t in Icc (-a) a, (g (y-t)).re := by
  have h : (fun t => box a A t * g (y-t)) =
      (Icc (-a) a).indicator (fun t => (A:ℂ) * g (y-t)) := by
    funext t
    by_cases ht : t ∈ Icc (-a) a <;> simp [box, ht]
  have hi : IntegrableOn (fun t => g (y-t)) (Icc (-a) a) :=
    (hg.comp (continuous_const.sub continuous_id)).integrableOn_Icc
  have he : (∫ t in Icc (-a) a, (g (y-t)).re) =
      (∫ t in Icc (-a) a, g (y-t)).re := integral_re hi
  rw [convolution_mul, h, integral_indicator measurableSet_Icc, integral_const_mul, he]
  simp [Complex.mul_re]

private theorem D_step (a y : ℝ) (j : ℕ) : D a (j+1) y =
    1/(2*a) * ∫ t in Icc (-a) a, D a j (y-t) := by
  let L := ContinuousLinearMap.mul ℂ ℂ
  have hs := smooth_int a j
  have hb := box_int a (1/(2*a))
  have he : DC a (j+1) y = (box a (1/(2*a)) ⋆[L] DC a j) y := by
    rw [DC, smooth, DC]
    refine convolution_assoc' L L L L (fun x y z => mul_assoc x y z)
      (hb.ae_convolution_exists L hs) (Eventually.of_forall fun x => ?_) ?_
    · exact hs.mul_bdd
        (show Continuous (fun t : ℝ => clip (x-t)) from
          clip_cts.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun t => clip_bd (x-t))
    · have hi := (hb.convolution_integrand L hs).mul_bdd
        (show Continuous (fun p : ℝ × ℝ => clip (y-p.1)) from
          clip_cts.comp (continuous_const.sub continuous_fst)).aestronglyMeasurable
        (Eventually.of_forall fun p : ℝ × ℝ => clip_bd (y-p.1))
      change Integrable (fun p : ℝ × ℝ => box a (1/(2*a)) p.2 *
        (smooth a j (p.1-p.2) * clip (y-p.1))) (volume.prod volume)
      simp only [← mul_assoc]
      exact hi
  rw [D, he]
  exact box_re _ _ _ _ (DC_cts a j)

private def affine (y : ℝ) := Real.log (17/7) + (8/7-8/17)*y

private theorem D_zero (a y : ℝ) (hy : |y| ≤ 1 / 8) :
    D a 0 y = Real.log ((17/8-y)/(7/8-y)) := by
  rw [D, DC, smooth, box_re _ _ _ _ clip_cts, one_mul]
  have he : (∫ t in Icc (-(5/8:ℝ)) (5/8), (clip (y-t)).re) =
      ∫ t in Icc (-(5/8:ℝ)) (5/8), (3/2-y+t)⁻¹ := by
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    have h : (3/4:ℝ) ≤ 3/2-(y-t) := by linarith [(abs_le.mp hy).2, (mem_Icc.mp ht).1]
    rw [clip, Complex.ofReal_re, max_eq_right h, show 3/2-(y-t) = 3/2-y+t by ring]
  have h₁ : 0 < 7/8-y := by linarith [(abs_le.mp hy).2]
  have h₂ : 0 < 17/8-y := by linarith [(abs_le.mp hy).2]
  rw [he, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : -(5/8:ℝ) ≤ 5/8),
    intervalIntegral.integral_comp_add_left (fun t : ℝ => t⁻¹) (3/2-y),
    show 3/2-y + -(5/8) = 7/8-y by ring,
    show 3/2-y + 5/8 = 17/8-y by ring, integral_inv_of_pos h₁ h₂]

private theorem D_zero_bd (a y : ℝ) (hy : |y| ≤ 1 / 8) :
    y^2/4 ≤ D a 0 y - affine y ∧ D a 0 y - affine y ≤ 2*y^2 := by
  have h₁ : 0 < 7/8-y := by linarith [(abs_le.mp hy).2]
  have h₂ : 0 < 17/8-y := by linarith [(abs_le.mp hy).2]
  let r := ((17/8-y)/(7/8-y))/(17/7)
  have hp : 0 < r := by unfold r; positivity
  rw [D_zero a y hy, affine, ← sub_sub, ← Real.log_div (by positivity) (by norm_num)]
  constructor
  · have he : 1 - r⁻¹ - (8/7-8/17)*y = (8/7-8/17)*y^2/(17/8-y) := by
      unfold r
      rw [inv_div]
      have hu : 0 < 17 - y*8 := by linarith
      have hv : 0 < 7 - y*8 := by linarith
      field_simp
      ring_nf
      field_simp
      ring
    refine le_trans ?_ (sub_le_sub (Real.one_sub_inv_le_log_of_pos hp) (le_refl ((8/7-8/17)*y)))
    rw [he, le_div_iff₀ h₂]
    nlinarith only [mul_le_mul_of_nonneg_left (show 17/8-y ≤ 9/4 by
      linarith [(abs_le.mp hy).1]) (sq_nonneg y), sq_nonneg y]
  · have he : r - 1 - (8/7-8/17)*y = (8/7-8/17)*y^2/(7/8-y) := by
      unfold r
      have hu : 0 < 17 - y*8 := by linarith
      have hv : 0 < 7 - y*8 := by linarith
      field_simp
      ring_nf
      field_simp
      ring
    refine le_trans (sub_le_sub (Real.log_le_sub_one_of_pos hp) (le_refl ((8/7-8/17)*y))) ?_
    rw [he, div_le_iff₀ h₁]
    nlinarith only [mul_le_mul_of_nonneg_left (show 3/4 ≤ 7/8-y by
      linarith [(abs_le.mp hy).2]) (sq_nonneg y), sq_nonneg y]

private def poly (m y v : ℝ) := affine y + m*(y^2+v)

private theorem avg_poly {a : ℝ} (ha : 0 < a) (m y v : ℝ) :
    1/(2*a) * (∫ t in Icc (-a) a, poly m (y-t) v) = poly m y (v+a^2/3) := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self ha.le),
    intervalIntegral.integral_comp_sub_left (fun x => poly m x v) y]
  unfold poly affine
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add intervalIntegrable_const
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      intervalIntegrable_const, integral_pow, intervalIntegral.integral_const, smul_eq_mul]
  norm_num
  field_simp
  ring

private theorem D_bd {a : ℝ} (ha : 0 < a) (j : ℕ) (y : ℝ)
    (hy : |y| + j * a ≤ 1 / 8) :
    poly (1/4) y (j*a^2/3) ≤ D a j y ∧ D a j y ≤ poly 2 y (j*a^2/3) := by
  induction j generalizing y with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, poly] at hy ⊢
    obtain ⟨h₁,h₂⟩ := D_zero_bd a y hy
    constructor <;> linarith
  | succ j ih =>
    have hc : Continuous (D a j) := Complex.continuous_re.comp (DC_cts a j)
    have hf : IntegrableOn (fun t => D a j (y-t)) (Icc (-a) a) :=
      (hc.comp (continuous_const.sub continuous_id)).integrableOn_Icc
    have hg (m : ℝ) : IntegrableOn (fun t => poly m (y-t) (j*a^2/3)) (Icc (-a) a) :=
      (show Continuous (fun t => poly m (y-t) (j*a^2/3)) by
        unfold poly affine
        fun_prop).integrableOn_Icc
    have hi (t : ℝ) (ht : t ∈ Icc (-a) a) := ih (y-t) (by
      have htri : |y-t| ≤ |y|+|t| := by simpa using abs_sub_le y (0:ℝ) t
      push_cast at hy
      linarith [htri, (abs_le.mpr (mem_Icc.mp ht) : |t| ≤ a)])
    rw [D_step, Nat.cast_succ, show ((j:ℝ)+1)*a^2/3 = j*a^2/3 + a^2/3 by ring,
      ← avg_poly ha, ← avg_poly ha]
    exact ⟨mul_le_mul_of_nonneg_left (setIntegral_mono_on (hg _) hf measurableSet_Icc
      (fun t ht => (hi t ht).1)) (by positivity),
      mul_le_mul_of_nonneg_left (setIntegral_mono_on hf (hg _) measurableSet_Icc
      (fun t ht => (hi t ht).2)) (by positivity)⟩

def diagonalMoment (k : ℕ) : ℝ :=
  ∫ x : ℝ, (smooth (1/(8*(k:ℝ))) k x).re / (3/2+x)

private theorem moment_eq {k : ℕ} (hk : 0 < k) :
    diagonalMoment k = D (1/(8*(k:ℝ))) k 0 := by
  let a := 1/(8*(k:ℝ))
  have ha : 0 < a := by unfold a; positivity
  have hka : (k : ℝ)*a = 1/8 := by unfold a; field_simp
  have hi : Integrable (fun t => smooth a k t * clip (0-t)) :=
    (smooth_int a k).mul_bdd
      (show Continuous (fun t : ℝ => clip (0-t)) from
        clip_cts.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun t => clip_bd (0-t))
  have he : (∫ t, (smooth a k t * clip (0-t)).re) = D a k 0 := integral_re hi
  change (∫ x : ℝ, (smooth a k x).re / (3/2+x)) = D a k 0
  rw [← he]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  by_cases hx : (3/4:ℝ) ≤ 3/2+x
  · rw [clip, show 3/2-(0-x) = 3/2+x by ring, max_eq_right hx]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
  · have hz : smooth a k x = 0 := by
      apply smooth_constant ha
      intro y hy
      rw [hka] at hy
      have hm : y ∉ Icc (-(5/8:ℝ)) (5/8) := by
        intro hm
        linarith [(mem_Icc.mp hm).1, (abs_le.mp hy).1]
      simp [box, hm]
    simp [hz]

theorem diagonalMoment_bounds {k : ℕ} (hk : 0 < k) :
    1/(768*(k:ℝ)) ≤ diagonalMoment k - Real.log (17/7) ∧
      diagonalMoment k - Real.log (17/7) ≤ 1/(96*(k:ℝ)) := by
  let a := 1/(8*(k:ℝ))
  have ha : 0 < a := by unfold a; positivity
  have hka : (k : ℝ)*a = 1/8 := by unfold a; field_simp
  have hv : (k:ℝ)*a^2/3 = 1/(192*(k:ℝ)) := by unfold a; field_simp; ring
  obtain ⟨h₁,h₂⟩ := D_bd ha k 0 (by rw [abs_zero, zero_add, hka])
  rw [hv] at h₁ h₂
  unfold poly affine at h₁ h₂
  rw [moment_eq hk]
  change 1/(768*(k:ℝ)) ≤ D a k 0 - _ ∧ D a k 0 - _ ≤ _
  rw [show 1/(768*(k:ℝ)) = (1/4)*(1/(192*(k:ℝ))) by field_simp; norm_num,
    show 1/(96*(k:ℝ)) = 2*(1/(192*(k:ℝ))) by field_simp; norm_num]
  constructor <;> linarith

theorem diagonalMoment_limit : Tendsto diagonalMoment atTop (𝓝 (Real.log (17/7))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (tendsto_const_div_atTop_nhds_zero_nat (1/96:ℝ)).eventually (gt_mem_nhds hε)]
    with k hk ht
  obtain ⟨h₁,h₂⟩ := diagonalMoment_bounds hk
  rw [Real.dist_eq, abs_of_nonneg (le_trans (by positivity) h₁)]
  refine h₂.trans_lt ?_
  rw [show (1:ℝ)/(96*(k:ℝ)) = (1/96)/k by field_simp]
  exact ht

end RiemannResearch.Analysis.TwinLogFilter
