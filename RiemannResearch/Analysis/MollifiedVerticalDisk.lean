import RiemannResearch.Analysis.VerticalDiskPropagation
import RiemannResearch.Analysis.ConreyBaluyotSquareRootEnergy
import RiemannResearch.Analysis.ConreyBaluyotMovingEnergy
import RiemannResearch.Analysis.ConreyBaluyotEffectiveCutoff
import RiemannResearch.Analysis.ConreyBaluyotMovingMain
import RiemannResearch.Analysis.ConreyBaluyotMollifierLinearGrowth
import RiemannResearch.Analysis.FZJensenTube
import RiemannResearch.RH.WeilExplicitFormula.RvM.ZetaGrowth
import Mathlib.Tactic

/-! # Mean-square control on disks around the moving square-root row

We freeze the polynomial and translate its product with zeta. The known
energy is required only on its original line. All estimates concern
the actual mollifier, including the clipped cutoff.
-/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.VerticalDisk
open ConreyBaluyot FZInterval ActualZeroOrdinate

def mult (T : ℝ) (k : ℕ) :=
  integerMollifier (movingSigma T k) (movingScale T 2) (movingLength T 2)

def err (T : ℝ) (k : ℕ) (z : ℂ) (t : ℝ) :=
  (riemannZeta * mult T k) (FZInterval.center T t k + z) - 1

def inner (T : ℝ) := Icc (T/2+1) (T-1)

theorem center_im (T t r : ℝ) : (FZInterval.center T t r).im = t := by simp [FZInterval.center]
theorem center_re (T t r : ℝ) : (FZInterval.center T t r).re = 1/2+r/Real.log T := by simp [FZInterval.center]

theorem pole_free {T t : ℝ} (ht : 8 ≤ T) (hi : t ∈ inner T) (k : ℕ)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) : FZInterval.center T t k + z ≠ 1 := by
  intro he
  have hh := congrArg Complex.im he
  rw [Complex.add_im,center_im,Complex.one_im] at hh
  linarith [hi.1,(abs_le.mp (Complex.abs_im_le_norm z)).1]

theorem analytic_mult (T : ℝ) (k : ℕ) (z : ℂ) : AnalyticAt ℂ (mult T k) z :=
  analyticAt_integerMollifier _ _ _ _

theorem err_continuous {T : ℝ} (ht : 8 ≤ T) (k : ℕ) :
    ContinuousOn (Function.uncurry (err T k)) (closedBall 0 (1 / 8) ×ˢ inner T) := by
  let g := fun p : ℂ × ℝ => FZInterval.center T p.2 k + p.1
  have hg : Continuous g := by unfold g FZInterval.center; fun_prop
  intro p hp
  have hn := pole_free ht hp.2 k (z := p.1) (by simpa using hp.1)
  exact ((((analyticAt_riemannZeta hn).mul (analytic_mult T k _)).continuousAt.comp (f := g)
    (hg.continuousAt (x := p))).sub continuousAt_const).continuousWithinAt

theorem err_analytic {T : ℝ} (ht : 8 ≤ T) (k : ℕ) (t : ℝ) (hi : t ∈ inner T) :
    AnalyticOnNhd ℂ (fun z => err T k z t) (closedBall 0 (1 / 8)) := by
  intro z hz
  have hn := pole_free ht hi k (z := z) (by simpa using hz)
  exact (((analyticAt_riemannZeta hn).mul (analytic_mult T k _)).comp
    (f := fun w => FZInterval.center T t k + w) (by fun_prop)).sub analyticAt_const

theorem err_poly {T : ℝ} (ht : 8 ≤ T) {k : ℕ} (hk : 2 ≤ k)
    (hy : 1 ≤ movingScale T 2) (z : ℂ) (hz : ‖z‖ ≤ 1 / 8) (t : ℝ) (hi : t ∈ inner T) :
    ‖err T k z t‖ ≤ T^4 := by
  let s := FZInterval.center T t k + z
  have ht0 : 0 < T := by linarith
  have hl := Real.log_pos (show 1 < T by linarith)
  have hσ : 1/2 < movingSigma T k := by
    unfold movingSigma
    exact lt_add_of_pos_right _ (by positivity)
  have hre : 1/4 ≤ s.re := by
    unfold s
    rw [Complex.add_re,center_re]
    unfold movingSigma at hσ
    linarith [(abs_le.mp (Complex.abs_re_le_norm z)).1]
  have him : 1 ≤ |s.im| ∧ |s.im| ≤ T := by
    unfold s
    rw [Complex.add_im,center_im]
    have hh := abs_le.mp (Complex.abs_im_le_norm z)
    constructor
    · exact (show 1 ≤ t+z.im by linarith [hi.1,hh.1]).trans (le_abs_self _)
    · exact abs_le.mpr ⟨by linarith [hi.1,hh.1],by linarith [hi.2,hh.2]⟩
  have hζ := Zeta23.RvM.riemannZeta_linear_growth (δ := (1/4:ℝ)) (by norm_num) hre him.1
  norm_num at hζ
  have hm : ‖mult T k s‖ ≤ 3*T := by
    have hy' : movingScale T 2 ≤ T := by
      rw [movingScale,← Real.le_log_iff_exp_le ht0]
      push_cast
      linarith
    apply (norm_integerMollifier_le hσ (zero_lt_one.trans_le hy)
      (show 0 ≤ s.re by linarith) (movingLength T 2)).trans
    simpa [coeffTailBudget] using (geometric_denominator_inv_le hy).trans
      (mul_le_mul_of_nonneg_left hy' (by norm_num : (0:ℝ) ≤ 3))
  change ‖riemannZeta s * mult T k s - 1‖ ≤ _
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_one]
  have hp := mul_le_mul (show ‖riemannZeta s‖ ≤ 7*T by linarith [him.2]) hm
    (norm_nonneg _) (by positivity)
  have hs : 64 ≤ T^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hs (sq_nonneg T)]

theorem line_restrict {T : ℝ} (ht : 8 ≤ T) (k : ℕ)
    (z : ℂ) (hz : ‖z‖ ≤ 1 / 8) (hr : z.re = 0) :
    (∫ t in T/2+1..T-1, ‖err T k z t‖^2) ≤ gridEnergy T k 2 := by
  have he (t : ℝ) : err T k z t = gridProduct T k 2 (t+z.im)-1 := by
    have hz' : FZInterval.center T t k + z = FZInterval.center T (t+z.im) k := by
      apply Complex.ext <;> simp [center_re,center_im,hr]
    rw [err,hz']
    rfl
  let g := fun t => ‖gridProduct T k 2 t - 1‖^2
  have hi : IntervalIntegrable g volume (T/2) T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith : T/2 ≤ T)]
    have hc : Continuous (fun t => FZInterval.center T t k) := by unfold FZInterval.center; fun_prop
    intro t hx
    have hn : FZInterval.center T t k ≠ 1 := by
      intro hh
      have h := congrArg Complex.im hh
      rw [center_im,Complex.one_im] at h
      linarith [hx.1]
    exact ((((analyticAt_riemannZeta hn).mul (analytic_mult T k _)).continuousAt.comp (f := fun t => FZInterval.center T t k)
      (hc.continuousAt (x := t))).sub (continuousAt_const (y := (1:ℂ)))).norm.pow 2 |>.continuousWithinAt
  simp_rw [he]
  change (∫ t in T/2+1..T-1, g (t+z.im)) ≤ _
  rw [intervalIntegral.integral_comp_add_right]
  have hh := abs_le.mp (Complex.abs_im_le_norm z)
  exact intervalIntegral.integral_mono_interval (by linarith [hh.1] : T/2 ≤ T/2+1+z.im)
    (by linarith) (by linarith [hh.2] : T-1+z.im ≤ T) (Eventually.of_forall fun t => sq_nonneg _) hi

def rim (T : ℝ) (k : ℕ) (t : ℝ) :=
  Real.circleAverage (fun z => ‖err T k z t‖^2) 0 (12 * (k / Real.log T))

def diskCost (T : ℝ) (k : ℕ) (t : ℝ) :=
  4*‖err T k 0 t‖^2 + Real.exp (-12290*(k:ℝ)) * rim T k t

theorem rim_nonneg (T : ℝ) (k : ℕ) (t : ℝ) : 0 ≤ rim T k t :=
  Real.circleAverage_nonneg_of_nonneg fun _ _ => sq_nonneg _

theorem diskCost_nonneg (T : ℝ) (k : ℕ) (t : ℝ) : 0 ≤ diskCost T k t :=
  add_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (rim_nonneg T k t))

theorem rim_bound {T C : ℝ} (ht : 8 ≤ T) {k : ℕ} (hk : 2 ≤ k)
    (hy : 1 ≤ movingScale T 2) (hr : 12 * (k / Real.log T) ≤ 1 / 8)
    (hC : 1 ≤ C) (he : gridEnergy T k 2 ≤ C * T * Real.exp (-(k : ℝ))) :
    ContinuousOn (rim T k) (inner T) ∧
    (∫ t in T/2+1..T-1, rim T k t) ≤ Real.exp (12288*(k:ℝ)) * ((C+1)*T) := by
  have ht1 : 1 < T := by linarith
  have hl := Real.log_pos ht1
  have hab : T/2+1 ≤ T-1 := by linarith
  let R := 12*((k:ℝ)/Real.log T)
  have hr0 : 0 < R := by unfold R; positivity
  have hCp : 0 < C := by linarith
  have hsub : sphere (0:ℂ) |R| ⊆ closedBall 0 (1 / 8) :=
    sphere_subset_closedBall.trans (closedBall_subset_closedBall (by rwa [abs_of_pos hr0]))
  have hc : ContinuousOn (Function.uncurry (fun z t => ‖err T k z t‖^2))
      (sphere 0 |R| ×ˢ inner T) :=
    ((err_continuous ht k).norm.pow 2).mono (prod_mono hsub (Subset.refl _))
  refine ⟨mean_continuous hc,?_⟩
  unfold rim
  rw [mean_exchange hab hc]
  apply Real.circleAverage_mono_on_of_le_circle
    (parametric_continuous hab hc).circleIntegrable'
  intro z hz
  have hnorm : ‖z‖ = R := by simpa [abs_of_pos hr0] using (mem_sphere.mp hz)
  have hb (w : ℂ) (hw : ‖w‖ ≤ 1 / 8) (hw' : w.re = 0) :
      (∫ t in T/2+1..T-1, ‖err T k w t‖^2) ≤ C*T :=
    (line_restrict ht k w hw hw').trans (he.trans
      (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by simp))))
  apply (propagate ht1 hab (by linarith) hC (err_continuous ht k) (err_analytic ht k)
    (err_poly ht hk hy) hb (hnorm.le.trans hr)).trans_eq
  rw [hnorm,show 1024*Real.log T*R = 12288*(k:ℝ) by unfold R; field_simp; ring]

theorem diskCost_bound {B : ℝ} (hB : 0 < B) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k:ℝ) ≤ B*Real.log (Real.log T) →
      12 * (k / Real.log T) ≤ 1 / 8 ∧ ContinuousOn (diskCost T k) (inner T) ∧
      (∫ t in T/2+1..T-1, diskCost T k t) ≤ D*T*Real.exp (-(k : ℝ)) := by
  let C := 2*(128*Real.pi*64000)+2704
  have hC : 1 ≤ C := by unfold C; linarith [Real.pi_pos]
  have hCp : 0 < C := by linarith
  refine ⟨5*C+1,by positivity,?_⟩
  filter_upwards [squareRoot_energy hB,eventually_ge_atTop (8:ℝ),movingLength_bounds hB,
    (moving_ratio_tendsto_zero B).eventually_le_const (by norm_num : (0:ℝ) < 1/96)]
      with T he ht hy hcap
  intro k hk hb
  have hl := Real.log_pos (by linarith : 1 < T)
  have hab : T/2+1 ≤ T-1 := by linarith
  have hy1 := (hy 2 le_rfl (((Nat.cast_le (α:=ℝ)).mpr hk).trans hb)).1
  rw [← mul_div_assoc] at hcap
  have hr : 12*((k:ℝ)/Real.log T) ≤ 1 / 8 := by
    linarith only [hcap,div_le_div_of_nonneg_right hb hl.le]
  obtain ⟨hc,hcirc⟩ := rim_bound ht hk (by linarith) hr hC (he k hk hb)
  have h0 : ContinuousOn (fun t => ‖err T k 0 t‖^2) (inner T) :=
    ((err_continuous ht k).norm.pow 2).comp (f := fun t => (0,t)) (by fun_prop)
      (fun _ h => ⟨mem_closedBall_self (by norm_num),h⟩)
  refine ⟨hr,(continuousOn_const.mul h0).add (continuousOn_const.mul hc),?_⟩
  have hi : IntervalIntegrable (fun t => ‖err T k 0 t‖^2) volume (T/2+1) (T-1) := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hab]; exact h0
  have hj : IntervalIntegrable (rim T k) volume (T/2+1) (T-1) := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hab]; exact hc
  unfold diskCost
  rw [intervalIntegral.integral_add (hi.const_mul _) (hj.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  have hline := (line_restrict ht k 0 (by simp) rfl).trans (he k hk hb)
  apply (add_le_add (mul_le_mul_of_nonneg_left hline (by norm_num : (0:ℝ) ≤ 4))
    (mul_le_mul_of_nonneg_left hcirc (Real.exp_pos _).le)).trans
  rw [← mul_assoc (Real.exp _),← Real.exp_add]
  have hh : Real.exp (-12290*(k:ℝ)+12288*k) ≤ Real.exp (-(k : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  change 4*(C*T*_)+_ ≤ _
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ (C+1)*T by positivity)]

end RiemannResearch.Analysis.VerticalDisk
