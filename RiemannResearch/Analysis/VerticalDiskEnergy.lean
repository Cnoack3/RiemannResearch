import RiemannResearch.Analysis.AnalyticCircleSquareBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Tactic

/-! # Propagating vertical mean squares to a nearby disk

We apply the submean inequality after integrating in height. A quadratic
holomorphic exponential suppresses the outer semicircle, leaving only
the known vertical mean square on the diameter.
-/
noncomputable section
open Set Filter Metric Real MeasureTheory
open scoped Topology ComplexConjugate
namespace RiemannResearch.Analysis.VerticalDisk
open AnalyticCircleSquareBounds

theorem parametric_continuous {K : Set ℂ} {a b : ℝ} (hab : a ≤ b)
    {f : ℂ → ℝ → ℝ} (hc : ContinuousOn (Function.uncurry f) (K ×ˢ Icc a b)) :
    ContinuousOn (fun z => ∫ t in a..b, f z t) K := by
  let g : K → ℝ → ℝ := fun z t => f z (max a (min b t))
  have hg : Continuous (Function.uncurry g) := by
    apply hc.comp_continuous (f := fun p : K × ℝ => ((p.1:ℂ),max a (min b p.2)))
      (by fun_prop)
    exact fun p => ⟨p.1.property, le_max_left _ _, max_le hab (min_le_left _ _)⟩
  rw [continuousOn_iff_continuous_domRestrict]
  apply (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := g) hg a b).congr
  intro z
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hab] at ht
  dsimp [g]
  rw [min_eq_right ht.2,max_eq_right ht.1]

theorem mean_exchange {c : ℂ} {R a b : ℝ} (hab : a ≤ b)
    {f : ℂ → ℝ → ℝ} (hc : ContinuousOn (Function.uncurry f) (sphere c |R| ×ˢ Icc a b)) :
    (∫ t in a..b, circleAverage (fun z => f z t) c R) =
      circleAverage (fun z => ∫ t in a..b, f z t) c R := by
  let g := fun t θ : ℝ => f (circleMap c R θ) t
  have hg : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ Icc 0 (2*π)) := by
    apply hc.comp (f := fun p : ℝ × ℝ => (circleMap c R p.2,p.1))
      (((continuous_circleMap c R).comp continuous_snd).prodMk continuous_fst).continuousOn
    exact fun p hp => ⟨circleMap_mem_sphere' c R p.2,hp.1⟩
  have hi : Integrable (Function.uncurry g)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc 0 (2*π)))) := by
    rw [Measure.prod_restrict]
    exact (hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simp only [circleAverage_def,smul_eq_mul,MeasureTheory.integral_const_mul,
    intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le Real.two_pi_pos.le]
  exact congrArg (fun x : ℝ => (2*π)⁻¹*x) (integral_integral_swap hi)

theorem circle_norm_sq (c : ℂ) (R : ℝ) :
    circleAverage (fun z : ℂ => ‖z‖^2) c R = ‖c‖^2 + R^2 := by
  let g := fun z : ℂ => 2 * conj c * (z-c)
  have hg : Differentiable ℂ g := by unfold g; fun_prop
  have he : circleAverage (fun z => (g z).re) c R = 0 := by
    rw [show (fun z => (g z).re) = Complex.reCLM ∘ g from rfl,
      Complex.reCLM.circleAverage_comp_comm (hg.continuous.continuousOn.circleIntegrable'),
      (hg.diffContOnCl (s := ball c |R|)).circleAverage]
    simp [g]
  calc
    _ = circleAverage (fun z => (g z).re + (‖c‖^2+R^2)) c R := by
      apply circleAverage_congr_sphere
      intro z hz
      have h : ‖z-c‖^2 = R^2 := by rw [mem_sphere_iff_norm.mp hz,sq_abs]
      rw [← h]
      dsimp [g]
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
        Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,show (2:ℂ).re = 2 by norm_num,
        show (2:ℂ).im = 0 by norm_num]
      ring
    _ = _ := by
      rw [circleAverage_fun_add (f₁ := fun z => (g z).re) (f₂ := fun _ => ‖c‖^2+R^2)
        ((Complex.continuous_re.comp hg.continuous).continuousOn.circleIntegrable')
        (continuous_const.continuousOn.circleIntegrable'), he,zero_add,circleAverage_const]

theorem mean_continuous {K : Set ℝ} {c : ℂ} {R : ℝ}
    {f : ℂ → ℝ → ℝ} (hc : ContinuousOn (Function.uncurry f) (sphere c |R| ×ˢ K)) :
    ContinuousOn (fun t => circleAverage (fun z => f z t) c R) K := by
  let g := fun t : K => fun θ : ℝ => f (circleMap c R θ) t
  have hg : Continuous (Function.uncurry g) := by
    apply hc.comp_continuous (f := fun p : K × ℝ => (circleMap c R p.2,(p.1:ℝ)))
      (((continuous_circleMap c R).comp continuous_snd).prodMk
        (continuous_subtype_val.comp continuous_fst))
    exact fun p => ⟨circleMap_mem_sphere' c R p.2,p.1.property⟩
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_const (y := (2*π)⁻¹)).smul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := g) hg 0 (2*π))

/-- Integrated submean inequality on a compact interval. -/
theorem integrated_submean {K : Set ℂ} {a b : ℝ} (hab : a ≤ b)
    {f : ℂ → ℝ → ℂ} (hc : ContinuousOn (Function.uncurry f) (K ×ˢ Icc a b))
    (hf : ∀ t ∈ Icc a b, AnalyticOnNhd ℂ (fun z => f z t) K)
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hs : closedBall c r ⊆ K) :
    (∫ t in a..b, ‖f c t‖^2) ≤
      circleAverage (fun z => ∫ t in a..b, ‖f z t‖^2) c r := by
  have hdom : sphere c |r| ⊆ K := by rw [abs_of_pos hr]; exact sphere_subset_closedBall.trans hs
  have hh : ContinuousOn (Function.uncurry (fun z t => ‖f z t‖^2))
      (sphere c |r| ×ˢ Icc a b) := (hc.norm.pow 2).mono (prod_mono hdom (Subset.refl _))
  rw [← mean_exchange hab hh]
  have hv : ContinuousOn (fun t => ‖f c t‖^2) (Icc a b) :=
    (hc.norm.pow 2).comp (f := fun t => (c,t)) (by fun_prop)
      (fun t ht => ⟨hs (mem_closedBall_self hr.le),ht⟩)
  apply intervalIntegral.integral_mono_on hab
    (by apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hab]; exact hv)
    (by apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hab]; exact mean_continuous hh)
  intro t ht
  apply sq_norm_center_le_circleAverage (f := fun z => f z t)
  rw [abs_of_pos hr]
  exact ⟨(hf t ht).differentiableOn.mono (ball_subset_closedBall.trans hs),
    (hf t ht).continuousOn.mono (by rw [closure_ball _ hr.ne']; exact hs)⟩

/-- The maximum of the integrated square, with a strictly subharmonic
perturbation, is attained on the diameter or outer arc. -/
theorem half_disk_max {a b s M : ℝ} (hab : a ≤ b)
    {f : ℂ → ℝ → ℂ}
    (hc : ContinuousOn (Function.uncurry f) (closedBall 0 (1/8) ×ˢ Icc a b))
    (hf : ∀ t ∈ Icc a b, AnalyticOnNhd ℂ (fun z => f z t) (closedBall 0 (1/8)))
    (hh : ∀ z : ℂ, ‖z‖ ≤ 1/8 → 0 ≤ s*z.re → (s*z.re = 0 ∨ ‖z‖ = 1/8) →
      (∫ t in a..b, ‖f z t‖^2) ≤ M)
    {w : ℂ} (hw : ‖w‖ ≤ 1/8) (hw' : 0 ≤ s*w.re) :
    (∫ t in a..b, ‖f w t‖^2) ≤ M+1 := by
  let D := closedBall (0:ℂ) (1/8) ∩ {z : ℂ | 0 ≤ s*z.re}
  let E := fun z => ∫ t in a..b, ‖f z t‖^2
  let P := fun z : ℂ => E z + ‖z‖^2
  have hE : ContinuousOn E (closedBall 0 (1/8)) :=
    parametric_continuous (f := fun z t => ‖f z t‖^2) hab (hc.norm.pow 2)
  have hP : ContinuousOn P D := (hE.mono inter_subset_left).add (continuous_norm.pow 2).continuousOn
  have hD : IsCompact D := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (by fun_prop))
  have hwD : w ∈ D := ⟨by simpa using hw,hw'⟩
  obtain ⟨z,hz,hm⟩ := hD.exists_isMaxOn ⟨w,hwD⟩ hP
  have hz1 : ‖z‖ ≤ 1/8 := by simpa using hz.1
  have hz2 : 0 ≤ s*z.re := hz.2
  by_cases hu : s*z.re = 0 ∨ ‖z‖ = 1/8
  · have h := hh z hz1 hz2 hu
    have hp : P w ≤ P z := hm hwD
    unfold P E at hp
    nlinarith only [hp,h,sq_nonneg ‖w‖,pow_le_pow_left₀ (norm_nonneg z) hz1 2]
  push Not at hu
  have hzn : D ∈ 𝓝 z := by
    have ha : z ∈ ball (0:ℂ) (1/8) := by simpa using lt_of_le_of_ne hz1 hu.2
    have hb : {z : ℂ | 0 < s*z.re} ∈ 𝓝 z :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds (lt_of_le_of_ne hz2 (Ne.symm hu.1))
    exact inter_mem (mem_of_superset (isOpen_ball.mem_nhds ha) ball_subset_closedBall)
      (mem_of_superset hb fun u hx => le_of_lt (show 0 < s*u.re from hx))
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hzn
  have hsub : sphere z |r| ⊆ D := by rw [abs_of_pos hr]; exact sphere_subset_closedBall.trans hs
  have he : E z ≤ circleAverage E z r :=
    integrated_submean hab hc hf hr (hs.trans inter_subset_left)
  have hbound : circleAverage P z r ≤ P z :=
    circleAverage_mono_on_of_le_circle (hP.mono hsub).circleIntegrable' fun _ hu => hm (hsub hu)
  unfold P at hbound
  rw [circleAverage_fun_add (f₁ := E) (f₂ := fun a : ℂ => ‖a‖^2) (hE.mono (hsub.trans inter_subset_left)).circleIntegrable'
    (continuous_norm.pow 2).continuousOn.circleIntegrable',circle_norm_sq] at hbound
  linarith [sq_pos_of_pos hr]

end RiemannResearch.Analysis.VerticalDisk
