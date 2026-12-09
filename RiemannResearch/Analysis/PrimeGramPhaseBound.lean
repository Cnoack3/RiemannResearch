import RiemannResearch.Analysis.PrimeGramVolterra
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Quadratic real-part bounds for products of oscillatory integrals
The radius adds under multiplication. The comparison mass multiplies.
-/
noncomputable section
open MeasureTheory Set
open scoped BigOperators Interval
namespace RiemannResearch.Analysis.PrimeGramCurvature

structure PhaseBound (z : ℂ) (m r : ℝ) : Prop where
  norm_le : ‖z‖ ≤ m
  im_le : |z.im| ≤ r*m
  re_le : |z.re-m| ≤ r^2*m/2

theorem PhaseBound.mul {z w : ℂ} {m n r s : ℝ}
    (hz : PhaseBound z m r) (hw : PhaseBound w n s) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    PhaseBound (z*w) (m*n) (r+s) := by
  have hm := (norm_nonneg _).trans hz.norm_le
  have hn := (norm_nonneg _).trans hw.norm_le
  have hzr := (Complex.abs_re_le_norm z).trans hz.norm_le
  have hwr := (Complex.abs_re_le_norm w).trans hw.norm_le
  constructor
  · rw [norm_mul]
    exact mul_le_mul hz.norm_le hw.norm_le (norm_nonneg _) hm
  · rw [Complex.mul_im]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ m*(s*n) + (r*m)*n := by
        simp only [abs_mul]
        exact add_le_add (mul_le_mul hzr hw.im_le (abs_nonneg _) hm)
          (mul_le_mul hz.im_le hwr (abs_nonneg _) (by positivity))
      _ = _ := by ring
  · rw [Complex.mul_re,show z.re*w.re-z.im*w.im-m*n =
        (z.re-m)*w.re+m*(w.re-n)-z.im*w.im by ring]
    calc
      _ ≤ |(z.re-m)*w.re|+|m*(w.re-n)|+|z.im*w.im| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (r^2*m/2)*n+m*(s^2*n/2)+(r*m)*(s*n) := by
        simp only [abs_mul,abs_of_nonneg hm]
        exact add_le_add (add_le_add (mul_le_mul hz.re_le hwr (abs_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left hw.re_le hm))
          (mul_le_mul hz.im_le hw.im_le (abs_nonneg _) (by positivity))
      _ = _ := by ring

theorem PhaseBound.conj {z : ℂ} {m r : ℝ} (h : PhaseBound z m r) :
    PhaseBound (star z) m r := by
  constructor
  · simpa using h.norm_le
  · simpa [Complex.star_def] using h.im_le
  · simpa [Complex.star_def] using h.re_le

theorem PhaseBound.radius_mono {z : ℂ} {m r s : ℝ} (h : PhaseBound z m r)
    (hr : 0 ≤ r) (hrs : r ≤ s) : PhaseBound z m s := by
  have hm := (norm_nonneg _).trans h.norm_le
  exact ⟨h.norm_le,h.im_le.trans (mul_le_mul_of_nonneg_right hrs hm),
    h.re_le.trans (by gcongr)⟩

theorem wave_phaseBound (c u t : ℝ) :
    PhaseBound (wave c u t) 1 |c*u*t| := by
  have he : wave c u t = Complex.exp (((c*u*t:ℝ):ℂ)*Complex.I) := by rw [wave,mul_comm]
  rw [he]
  constructor
  · rw [Complex.norm_exp_ofReal_mul_I]
  · simp only [Complex.exp_ofReal_mul_I_im,mul_one]
    exact (Real.abs_sin_le_abs (x:=c*u*t))
  · simp only [Complex.exp_ofReal_mul_I_re,mul_one,sq_abs]
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
    linarith only [Real.one_sub_sq_div_two_le_cos (x:=c*u*t)]

theorem phaseBound_integral {t r : ℝ} (ht : 0 ≤ t) (f : ℝ → ℂ) (m : ℝ → ℝ)
    (hf : Continuous f) (hm : Continuous m) (h : ∀ s ∈ Icc (0:ℝ) t, PhaseBound (f s) (m s) r) :
    PhaseBound (∫ s in (0:ℝ)..t, f s) (∫ s in (0:ℝ)..t, m s) r := by
  have hi := hf.intervalIntegrable (μ:=volume) 0 t
  have hr : Continuous (fun s ↦ (f s).re-m s) := (Complex.continuous_re.comp hf).sub hm
  constructor
  · apply (intervalIntegral.norm_integral_le_integral_norm ht).trans
    exact intervalIntegral.integral_mono_on ht (hf.norm.intervalIntegrable _ _)
      (hm.intervalIntegrable _ _) fun s hs ↦ (h s hs).norm_le
  · have he : (∫ s in (0:ℝ)..t, f s).im = ∫ s in (0:ℝ)..t, (f s).im :=
      (Complex.imCLM.intervalIntegral_comp_comm hi).symm
    rw [he,← intervalIntegral.integral_const_mul]
    apply (intervalIntegral.abs_integral_le_integral_abs ht).trans
    exact intervalIntegral.integral_mono_on ht ((Complex.continuous_im.comp hf).abs.intervalIntegrable _ _)
      ((continuous_const.mul hm).intervalIntegrable _ _) fun s hs ↦ (h s hs).im_le
  · have he : (∫ s in (0:ℝ)..t, f s).re = ∫ s in (0:ℝ)..t, (f s).re :=
      (Complex.reCLM.intervalIntegral_comp_comm hi).symm
    rw [he,← intervalIntegral.integral_sub (f:=fun s ↦ (f s).re) ((Complex.continuous_re.comp hf).intervalIntegrable _ _)
      (hm.intervalIntegrable _ _),show r^2*(∫ s in (0:ℝ)..t, m s)/2 =
        (r^2/2)*(∫ s in (0:ℝ)..t, m s) by ring,← intervalIntegral.integral_const_mul]
    apply (intervalIntegral.abs_integral_le_integral_abs ht).trans
    exact intervalIntegral.integral_mono_on ht (hr.abs.intervalIntegrable _ _)
      ((continuous_const.mul hm).intervalIntegrable _ _) fun s hs ↦ (h s hs).re_le.trans_eq (by ring)

theorem volterra_phaseBound {h : ℝ} (hh : 0 ≤ h) (c : ℝ) (us : List ℝ) (b : ℝ)
    (hs : ∀ u ∈ us, |u| ≤ h) (hb : |b| ≤ h) {t : ℝ} (ht : 0 ≤ t) :
    PhaseBound (volterra c us b t) (t^us.length/us.length.factorial) (|c| * h*t) := by
  have radius (u : ℝ) (hu : |u| ≤ h) {s : ℝ} (hs : 0 ≤ s) :
      PhaseBound (wave c u s) 1 (|c| * h*s) := by
    apply (wave_phaseBound c u s).radius_mono (abs_nonneg _)
    rw [abs_mul,abs_mul,abs_of_nonneg hs]
    gcongr
  induction us generalizing t with
  | nil => simpa [volterra] using radius b hb ht
  | cons u us ih =>
    let f := fun s ↦ wave c u (t-s)*volterra c us b s
    let m := fun s : ℝ ↦ s^us.length / (us.length.factorial:ℝ)
    have hrest : ∀ v ∈ us, |v| ≤ h := fun _ hv ↦ hs _ (List.mem_cons_of_mem _ hv)
    have hpt (s : ℝ) (hst : s ∈ Icc (0:ℝ) t) : PhaseBound (f s) (m s) (|c| * h*t) := by
      have h₁ := radius u (hs u (by simp)) (sub_nonneg.mpr hst.2)
      have h₂ := ih hrest hst.1
      have hx := h₁.mul h₂ (mul_nonneg (mul_nonneg (abs_nonneg c) hh) (sub_nonneg.mpr hst.2)) (mul_nonneg (mul_nonneg (abs_nonneg c) hh) hst.1)
      rw [one_mul,show |c| * h*(t-s)+|c| * h*s = |c| * h*t by ring] at hx
      exact hx
    have hf : Continuous f := ((wave_cont c u).comp (continuous_const.sub continuous_id)).mul
      (volterra_cont c us b)
    have hm : Continuous m := by dsimp [m]; fun_prop
    rw [volterra_cons]
    have he := phaseBound_integral ht f m hf hm hpt
    have hint : (∫ s in (0:ℝ)..t,m s) = t^(us.length+1)/(us.length+1).factorial := by
      dsimp only [m]
      rw [intervalIntegral.integral_div,integral_pow,Nat.factorial_succ]
      push_cast
      have hd : (us.length:ℝ)+1 ≠ 0 := by positivity
      have hf : (us.length.factorial:ℝ) ≠ 0 := by positivity
      simp only [zero_pow (Nat.succ_ne_zero _),sub_zero]
      field_simp <;> ring
    rw [hint] at he
    exact he


theorem PhaseBound.add {z w : ℂ} {m n r : ℝ}
    (hz : PhaseBound z m r) (hw : PhaseBound w n r) :
    PhaseBound (z+w) (m+n) r := by
  constructor
  · exact (norm_add_le ..).trans (add_le_add hz.norm_le hw.norm_le)
  · rw [Complex.add_im]
    exact (abs_add_le ..).trans ((add_le_add hz.im_le hw.im_le).trans_eq (by ring))
  · rw [Complex.add_re,show z.re+w.re-(m+n)=(z.re-m)+(w.re-n) by ring]
    exact (abs_add_le ..).trans ((add_le_add hz.re_le hw.re_le).trans_eq (by ring))

theorem PhaseBound.weight {z : ℂ} {m r w : ℝ} (hz : PhaseBound z m r) (hw : 0 ≤ w) :
    PhaseBound ((w:ℂ)*z) (w*m) r := by
  constructor
  · simpa [norm_mul,Real.norm_eq_abs,abs_of_nonneg hw] using mul_le_mul_of_nonneg_left hz.norm_le hw
  · simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      abs_mul,abs_of_nonneg hw]
    exact (mul_le_mul_of_nonneg_left hz.im_le hw).trans_eq (by ring)
  · simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      ← mul_sub,abs_mul,abs_of_nonneg hw]
    exact (mul_le_mul_of_nonneg_left hz.re_le hw).trans_eq (by ring)

theorem phaseBound_sum {α : Type*} (s : Finset α) {z : α → ℂ} {m : α → ℝ} {r : ℝ}
    (h : ∀ i ∈ s, PhaseBound (z i) (m i) r) : PhaseBound (∑ i ∈ s, z i) (∑ i ∈ s,m i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact ⟨by simp,by simp,by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih (fun j hj ↦ h _ (Finset.mem_insert_of_mem hj)))

theorem phaseBound_prod {α : Type*} (s : Finset α) {z : α → ℂ} {m : α → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ i ∈ s, PhaseBound (z i) (m i) r) :
    PhaseBound (∏ i ∈ s, z i) (∏ i ∈ s, m i) (s.card*r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact ⟨by simp,by simp,by simp⟩
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.card_insert_of_notMem hi]
    have H := (h _ (Finset.mem_insert_self _ _)).mul (ih (fun j hj ↦ h _ (Finset.mem_insert_of_mem hj))) hr (by positivity)
    convert H using 1 <;> push_cast <;> ring

end RiemannResearch.Analysis.PrimeGramCurvature
