import RiemannResearch.Analysis.VerticalDiskEnergy
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # From one vertical line to a shrinking disk

The damping polynomial is z² − s z with s = ±1 chosen separately on
the two half disks. At radius 1/8 its real part is at most −1/64.
-/
noncomputable section
open Set Filter Metric MeasureTheory
namespace RiemannResearch.Analysis.VerticalDisk

def damp (T s : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((256*Real.log T:ℝ) * (z^2 - (s:ℂ)*z))

theorem norm_damp {T s : ℝ} (z : ℂ) :
    ‖damp T s z‖ = Real.exp (256*Real.log T*(2*z.re^2-‖z‖^2-s*z.re)) := by
  rw [damp,Complex.norm_exp]
  congr 1
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [pow_two,Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

private theorem damp_amplitude {T s : ℝ} (ht : 1 < T) (hs : s = 1 ∨ s = -1)
    {z : ℂ} (hz : ‖z‖ ≤ 1/8) (hx : 0 ≤ s*z.re) :
    ‖damp T s z‖ ≤ 1 ∧ (‖z‖ = 1/8 → ‖damp T s z‖ ≤ (T^4)⁻¹) ∧
      1 ≤ Real.exp (1024*Real.log T*‖z‖) * ‖damp T s z‖^2 := by
  have hr := abs_le.mp (Complex.abs_re_le_norm z)
  have hl := Real.log_pos ht
  have ha : 2*z.re^2 ≤ s*z.re := by
    rcases hs with rfl|rfl <;> nlinarith [hr.1,hr.2]
  have hb : 2*z.re^2-‖z‖^2-s*z.re ≥ -2*‖z‖ := by
    rcases hs with rfl|rfl <;> nlinarith [hr.1,hr.2,norm_nonneg z]
  rw [norm_damp]
  refine ⟨Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (by linarith [sq_nonneg ‖z‖])),?_,?_⟩
  · intro he
    rw [← Real.exp_log (show 0 < T^4 by positivity),← Real.exp_neg,
      Real.log_pow,Real.exp_le_exp,he]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left ha hl.le]
  · rw [← Real.exp_nat_mul,← Real.exp_add,Real.one_le_exp_iff]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hb hl.le]

/-- A polynomial pointwise bound on the fixed disk and a mean-square bound
on the diameter suffice. The length need not be exactly T. -/
theorem propagate {T a b C : ℝ} (ht : 1 < T) (hab : a ≤ b) (hlen : b-a ≤ T)
    (hC : 1 ≤ C) {f : ℂ → ℝ → ℂ}
    (hc : ContinuousOn (Function.uncurry f) (closedBall 0 (1/8) ×ˢ Icc a b))
    (hf : ∀ t ∈ Icc a b, AnalyticOnNhd ℂ (fun z => f z t) (closedBall 0 (1/8)))
    (hpoly : ∀ z : ℂ, ‖z‖ ≤ 1/8 → ∀ t ∈ Icc a b, ‖f z t‖ ≤ T^4)
    (hline : ∀ z : ℂ, ‖z‖ ≤ 1/8 → z.re = 0 → (∫ t in a..b, ‖f z t‖^2) ≤ C*T)
    {w : ℂ} (hw : ‖w‖ ≤ 1/8) :
    (∫ t in a..b, ‖f w t‖^2) ≤ Real.exp (1024*Real.log T*‖w‖) * ((C+1)*T) := by
  obtain ⟨s,hs,hsw⟩ : ∃ s : ℝ, (s=1 ∨ s= -1) ∧ 0 ≤ s*w.re := by
    rcases le_total 0 w.re with h|h
    · exact ⟨1,Or.inl rfl,by linarith⟩
    · exact ⟨-1,Or.inr rfl,by linarith⟩
  let g := fun z t => damp T s z * f z t
  have hd : Differentiable ℂ (damp T s) := by unfold damp; fun_prop
  have hgc : ContinuousOn (Function.uncurry g) (closedBall 0 (1/8) ×ˢ Icc a b) :=
    (hd.continuous.comp continuous_fst).continuousOn.mul hc
  have hga (t : ℝ) (h : t ∈ Icc a b) :
      AnalyticOnNhd ℂ (fun z => g z t) (closedBall 0 (1/8)) :=
    fun z hz => (hd.analyticAt z).mul (hf t h z hz)
  have hi (z : ℂ) (hz : ‖z‖ ≤ 1/8) :
      IntervalIntegrable (fun t => ‖g z t‖^2) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (hgc.norm.pow 2).comp (f := fun t => (z,t)) (by fun_prop)
      (fun _ ht' => ⟨by simpa using hz,ht'⟩)
  have hbd (z : ℂ) (hz : ‖z‖ ≤ 1/8) (hx : 0 ≤ s*z.re) (he : s*z.re = 0 ∨ ‖z‖ = 1/8) :
      (∫ t in a..b, ‖g z t‖^2) ≤ C*T := by
    have h := damp_amplitude ht hs hz hx
    rcases he with he|he
    · have hz0 := (mul_eq_zero.mp he).resolve_left (by rcases hs with rfl|rfl <;> norm_num)
      simp only [g,norm_mul,mul_pow,intervalIntegral.integral_const_mul]
      exact (mul_le_of_le_one_left (intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _))
        (pow_le_one₀ (norm_nonneg _) h.1)).trans (hline z hz hz0)
    · apply (intervalIntegral.integral_mono_on hab (hi z hz)
        (intervalIntegrable_const (c := (1:ℝ))) ?_).trans
      · rw [intervalIntegral.integral_const,smul_eq_mul,mul_one]
        exact hlen.trans (le_mul_of_one_le_left (by linarith) hC)
      intro t ht'
      apply pow_le_one₀ (norm_nonneg _)
      dsimp only [g]
      rw [norm_mul]
      exact (mul_le_mul (h.2.1 he) (hpoly z hz t ht') (norm_nonneg _) (by positivity)).trans_eq
        (inv_mul_cancel₀ (by positivity))
  have h := half_disk_max hab hgc hga hbd hw hsw
  simp only [g,norm_mul,mul_pow,intervalIntegral.integral_const_mul] at h
  have he := (damp_amplitude ht hs hw hsw).2.2
  apply (le_mul_of_one_le_left
    (intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg ‖f w t‖)) he).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [h,ht]) (Real.exp_pos _).le

end RiemannResearch.Analysis.VerticalDisk
