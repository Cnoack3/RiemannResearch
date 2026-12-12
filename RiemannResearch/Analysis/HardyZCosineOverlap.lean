import RiemannResearch.Analysis.HardyZCosineTriple
import RiemannResearch.RH.WeilExplicitFormula.ThmD.Window
import RiemannResearch.RH.WeilExplicitFormula.ThmD.ZeroSideD
import RiemannResearch.RH.WeilExplicitFormula.ThmD.WindowCore
import RiemannResearch.RH.WeilExplicitFormula.Poisson.PaperFT
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A quantitative overlap for the tapered Montgomery–Taylor window

All frequencies here are angular. The estimate is uniform over the
near-endpoint family, so we will be able to let the bandwidth increase to one.
-/
noncomputable section
open MeasureTheory Filter Zeta23 Zeta23.ThmD Real
open scoped Topology
namespace RiemannResearch.Analysis.CriticalSignDetector

private def rawCos (a x : ℝ) :=
  ∫ t in (-(1:ℝ)/2)..(1/2), cos (a*t) * cos (x*t)

private theorem raw_identity (a x : ℝ) :
    (x^2 - a^2) * rawCos a x =
      2 * transverse (cos (a / 2)) (a * sin (a / 2)) x := by
  let F (t : ℝ) := x * cos (a*t) * sin (x*t) - a * sin (a*t) * cos (x*t)
  have hd (t : ℝ) : HasDerivAt F ((x^2-a^2) * (cos (a*t) * cos (x*t))) t := by
    have ha := (hasDerivAt_id' t).const_mul a
    have hx := (hasDerivAt_id' t).const_mul x
    have h := (((ha.cos.const_mul x).mul hx.sin).sub ((ha.sin.const_mul a).mul hx.cos))
    convert h using 1 <;> first | rfl | ring
  unfold rawCos
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun t _ => hd t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [F, transverse, neg_div, mul_neg, Real.sin_neg, Real.cos_neg, mul_one_div]
  ring

private lemma sine_lower {x : ℝ} (hx : 0 ≤ x) : x - x^3/6 ≤ sin x := by
  let f (t : ℝ) := sin t - t + t^3/6
  have hd (t : ℝ) : HasDerivAt f (cos t - 1 + 3*t^2/6) t := by
    convert ((Real.hasDerivAt_sin t).sub (hasDerivAt_id' t)).add
      (((hasDerivAt_id' t).pow 3).div_const 6) using 1 <;> first | rfl | ring
  have hm : Monotone f := monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
    (fun t => by rw [(hd t).deriv]; linarith [Real.one_sub_sq_div_two_le_cos (x := t)])
  have h := hm hx
  simp only [f,Real.sin_zero] at h
  linarith

private theorem amplitude_bounds {l : ℝ} (hl : 99 / 100 ≤ l) (hu : l ≤ 1) :
    let a := Real.sqrt 2 * l
    1/2 ≤ cos (a / 2)^2 ∧ 89/100 ≤ a * sin (a / 2) ∧ (a * sin (a / 2))^2 ≤ 2 ∧
      a^2 ≤ 2 := by
  let a := Real.sqrt 2 * l
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hp := Real.sqrt_nonneg 2
  have hlo : 7/5 ≤ a := by
    dsimp [a]
    nlinarith [show 140/99 ≤ Real.sqrt 2 by nlinarith]
  have hhi : a^2 ≤ 2 := by
    dsimp [a]
    rw [mul_pow, hs]
    nlinarith
  have ha : 0 < a := by linarith
  refine ⟨?_,?_,?_,hhi⟩
  · have hc : 3/4 ≤ cos (a / 2) := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := a/2)]
    change 1/2 ≤ cos (a / 2)^2
    nlinarith
  · change 89/100 ≤ a * sin (a / 2)
    have hs' := mul_le_mul_of_nonneg_left (sine_lower (by positivity : 0 ≤ a/2)) ha.le
    have h₁ : a^2 ≤ 2 := hhi
    have h₂ : 49/25 ≤ a^2 := by nlinarith
    have h₃ : a^4 ≤ 4 := by nlinarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg a)]
    linarith
  · change (a * sin (a / 2))^2 ≤ 2
    rw [mul_pow]
    have h : sin (a / 2) ^ 2 ≤ 1 := by
      linarith [Real.sin_sq_add_cos_sq (a/2), sq_nonneg (cos (a/2))]
    exact (mul_le_of_le_one_right (sq_nonneg _) h).trans hhi

private theorem raw_large {a x : ℝ} (ha : a ^ 2 ≤ 2)
    (hb : x ^ 2 + 2 < 660 * |transverse (cos (a / 2)) (a * sin (a / 2)) x|) :
    1 / 330 ≤ |rawCos a x| := by
  have hk : |x^2 - a^2| ≤ x^2+2 := by
    rw [abs_le]
    constructor <;> nlinarith
  have he := congrArg abs (raw_identity a x)
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at he
  by_contra! h
  have h₁ := mul_le_mul_of_nonneg_right hk (abs_nonneg (rawCos a x))
  have h₂ := mul_lt_mul_of_pos_left h (show 0 < x^2+2 by positivity)
  linarith only [h₁,h₂,he,hb]

variable {P : Zeta23.Params} {T : ℝ}

private theorem cosine_transform (hP : P.Valid) (h8 : 8 * P.w ≤ P.L T) (r : ℝ) :
    AdmWindow.VPhiR (P.phiD T) r =
      ∫ t, P.phiD T t ^ 2 * cos (r*t) := by
  have hW := admWindow_params hP h8
  have hF : Integrable (fun t : ℝ => ((P.phiD T t ^ 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * r * t)) :=
    (Continuous.mul
      (show Continuous (fun t : ℝ => ((P.phiD T t ^ 2 : ℝ) : ℂ)) from
        Complex.continuous_ofReal.comp (hW.continuous.pow 2))
      (show Continuous (fun t : ℝ => Complex.exp (Complex.I * r * t)) by
        fun_prop)).integrable_of_hasCompactSupport
      (hW.vSqC_hasCompactSupport.mul_right)
  unfold AdmWindow.VPhiR AdmWindow.VPhi paperFT
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hF]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp [-Complex.ofReal_pow, Complex.reCLM_apply, Complex.mul_re, Complex.exp_re, Complex.mul_im]

/-- The two ramps cost at most twice their width, uniformly in frequency. -/
private theorem overlap_error (hP : P.Valid) (h8 : 8 * P.w ≤ P.L T) (r : ℝ) :
    |AdmWindow.VPhiR (P.phiD T) r -
      P.L T * rawCos (Real.sqrt 2 * P.lam) (P.L T * r)| ≤ 2*P.w := by
  let L := P.L T
  have hw : 0 < P.w := by linarith [hP.one_le_w]
  have hwL : 2 * P.w ≤ L := by dsimp [L]; linarith
  have hL : 0 < L := by linarith
  let f (t : ℝ) := vStar P.lam t * cos (L*r*t)
  have hc := edge_estimate (h := fun t => f (t/L))
    (p := fun t => Taper.phi P.ϱ L P.w t ^ 2) hL hw hwL
    (fun t => by
      unfold f vStar
      rw [abs_mul]
      exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _))
    (fun _ => sq_nonneg _)
    (fun t => pow_le_one₀ (Taper.phi_nonneg hP.taper t) (Taper.phi_le_one hP.taper t))
    (fun _ ht => by rw [Taper.phi_eq_one hP.taper hw ht, one_pow])
    (fun _ ht => by rw [Taper.phi_eq_zero hP.taper hw ht, zero_pow two_ne_zero])
    ((Taper.phi_continuous hP.taper hw hwL).pow 2)
    (by unfold f vStar; fun_prop)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (by linarith : -(L/2) ≤ L/2), integral_scale (v := f) hL] at hc
  have he (t : ℝ) :
      P.phiD T t ^ 2 * cos (r*t) = f (t/L) * Taper.phi P.ϱ L P.w t ^ 2 := by
    have h := congrFun (phiD_sq_eq hP.taper hP.lam_pos hP.lam_le_one hw hwL) t
    change phiD P.ϱ P.lam L P.w t ^ 2 * _ = _
    rw [h]
    unfold f
    rw [show L*r*(t/L) = r*t by field_simp]
    ring
  rw [cosine_transform hP h8]
  simp_rw [he]
  exact hc

def overlapRate : ℝ := 3 / 1000

theorem overlap_triple (hP : P.Valid) (hl : 99 / 100 ≤ P.lam)
    (hL : 86400 * P.w ≤ P.L T) (r s : ℝ)
    (hr : |P.L T * r| ≤ 24) (hs : |P.L T * s| ≤ 24) (ht : |P.L T * (r + s)| ≤ 24) :
    overlapRate * P.L T ≤ |AdmWindow.VPhiR (P.phiD T) r| ∨
    overlapRate * P.L T ≤ |AdmWindow.VPhiR (P.phiD T) s| ∨
    overlapRate * P.L T ≤ |AdmWindow.VPhiR (P.phiD T) (r + s)| := by
  let a := Real.sqrt 2 * P.lam
  obtain ⟨hu,ha,hv,hb⟩ := amplitude_bounds hl hP.lam_le_one
  have hp : 0 < P.L T := by linarith [hP.one_le_w]
  have aux (x : ℝ)
      (hh : (P.L T*x)^2+2 < 660 * |transverse (cos (a / 2)) (a * sin (a / 2)) (P.L T*x)|) :
      overlapRate * P.L T ≤ |AdmWindow.VPhiR (P.phiD T) x| := by
    have hh' := raw_large hb hh
    have he := overlap_error hP (by linarith [hP.one_le_w] : 8 * P.w ≤ P.L T) x
    have he' := (abs_sub_abs_le_abs_sub _ _).trans (show
      |P.L T * rawCos a (P.L T*x) - AdmWindow.VPhiR (P.phiD T) x| ≤ 2*P.w by
        rw [abs_sub_comm]; exact he)
    rw [abs_mul, abs_of_pos hp] at he'
    unfold overlapRate
    linarith only [hL, hp, he', mul_le_mul_of_nonneg_left hh' hp.le]
  have he := transverse_weighted hu ha hv hr hs (by rw [← mul_add]; exact ht)
  rw [← mul_add] at he
  exact he.imp (aux r) (Or.imp (aux s) (aux (r + s)))

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.overlap_triple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms overlap_triple

end RiemannResearch.Analysis.CriticalSignDetector
