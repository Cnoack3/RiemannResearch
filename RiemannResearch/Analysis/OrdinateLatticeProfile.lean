import RiemannResearch.Analysis.OrdinateAnnularCenter
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed lattice values of the centered logarithmic profile

At a nonzero harmonic the same unit mass controls both components.
These identities concern the deterministic profile. A logarithmic prime
frequency generally differs from the corresponding lattice frequency.
-/

noncomputable section
open MeasureTheory

namespace RiemannResearch.Analysis.OrdinateLatticeProfile
open ZeroOrdinate OrdinateAnnularCenter

def defect (w t : ℝ) : ℝ := 1 - Real.cos (w * t)

private theorem pos_interval {x : ℝ} (hx : x ∈ Set.uIcc (1 : ℝ) 2) : 0 < x := by
  rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
  exact zero_lt_one.trans_le hx.1

private theorem parts {w : ℝ} (hc : Real.cos w = 1)
    (f g : ℝ → ℝ) (hd : ∀ t ∈ Set.uIcc (1 : ℝ) 2, HasDerivAt f (g t) t)
    (hi : IntervalIntegrable g volume 1 2) :
    w * (∫ t in (1 : ℝ)..2, f t * Real.cos (w * t)) =
      -(∫ t in (1 : ℝ)..2, g t * Real.sin (w * t)) ∧
    w * (∫ t in (1 : ℝ)..2, f t * Real.sin (w * t)) =
      -(∫ t in (1 : ℝ)..2, g t * defect w t) := by
  have hs : Real.sin w = 0 := by nlinarith [Real.sin_sq_add_cos_sq w]
  have hs2 : Real.sin (w * 2) = 0 := by rw [mul_two, Real.sin_add, hs]; ring
  have hc2 : Real.cos (w * 2) = 1 := by rw [mul_two, Real.cos_add, hs, hc]; ring
  have hm (t : ℝ) : HasDerivAt (fun x => w * x) w t := by
    simpa using (hasDerivAt_id' t).const_mul w
  have ds (t : ℝ) (_ : t ∈ Set.uIcc (1 : ℝ) 2) :
      HasDerivAt (fun x => Real.sin (w * x)) (w * Real.cos (w * t)) t := by
    simpa only [mul_comm] using (hm t).sin
  have dc (t : ℝ) (_ : t ∈ Set.uIcc (1 : ℝ) 2) :
      HasDerivAt (defect w) (w * Real.sin (w * t)) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).sub (hm t).cos
    simp only [zero_sub, neg_mul, neg_neg] at h
    rw [mul_comm w (Real.sin _)]
    exact h
  have h1 : Continuous (fun t : ℝ => w * Real.cos (w * t)) :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id'))
  have h2 : Continuous (fun t : ℝ => w * Real.sin (w * t)) :=
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id'))
  have a := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd ds hi
    (h1.intervalIntegrable 1 2)
  have b := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd dc hi
    (h2.intervalIntegrable 1 2)
  have e (x y : ℝ) : x * (w * y) = w * (x * y) := by ring
  have d1 : defect w 1 = 0 := by simp [defect, hc]
  have d2 : defect w 2 = 0 := by simp [defect, hc2]
  simp only [e, intervalIntegral.integral_const_mul, mul_one, hs2, hs,
    mul_zero, sub_zero, zero_sub] at a
  simp only [e, intervalIntegral.integral_const_mul, d1, d2, mul_zero, sub_zero, zero_sub] at b
  exact ⟨a,b⟩

private theorem coordinates (w : ℝ) (f : ℝ → ℝ) (hf : IntervalIntegrable f volume 1 2) :
    (∫ t in (1 : ℝ)..2, f t • phase w t).re =
      (∫ t in (1 : ℝ)..2, f t * Real.cos (w * t)) ∧
    (∫ t in (1 : ℝ)..2, f t • phase w t).im =
      (∫ t in (1 : ℝ)..2, f t * Real.sin (w * t)) := by
  have hm : Continuous (fun t : ℝ => w * t) := continuous_const.mul continuous_id'
  have hp : Continuous (phase w) :=
    ((Complex.continuous_ofReal.comp hm).mul continuous_const).cexp
  have hi : IntervalIntegrable (fun t => f t • phase w t) volume 1 2 :=
    hf.smul_continuousOn hp.continuousOn
  have hr := Complex.reCLM.integral_comp_comm hi.1
  have hj := Complex.imCLM.integral_comp_comm hi.1
  simp only [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  constructor
  · simpa [phase, -Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re] using hr.symm
  · simpa [phase, -Complex.ofReal_mul, Complex.exp_ofReal_mul_I_im] using hj.symm

private theorem flat_cancel {w : ℝ} (hw : w ≠ 0) (hc : Real.cos w = 1) :
    flat w = 0 ∧ (∫ t in (1 : ℝ)..2, defect w t) = 1 := by
  obtain ⟨a,b⟩ := parts hc (fun _ => 1) (fun _ => 0)
    (fun t _ => hasDerivAt_const t 1) intervalIntegrable_const
  simp only [one_mul, zero_mul, intervalIntegral.integral_zero, neg_zero] at a b
  have ha := (mul_eq_zero.mp a).resolve_left hw
  have hb := (mul_eq_zero.mp b).resolve_left hw
  obtain ⟨r,i⟩ := coordinates w (fun _ => 1) intervalIntegrable_const
  simp only [one_smul, one_mul, ha, hb] at r i
  constructor
  · exact Complex.ext r i
  · have h : Continuous (fun t : ℝ => Real.cos (w * t)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id')
    unfold defect
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (h.intervalIntegrable 1 2), ha]
    norm_num

private theorem inv_cont : ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc (1 : ℝ) 2) :=
  continuousOn_id.inv₀ (fun _ hx => (pos_interval hx).ne')

/-- The normalized defect density and both signed moments, for either frequency sign. -/
theorem signed_moments {w : ℝ} (hw : w ≠ 0) (hc : Real.cos w = 1) :
    (∫ t in (1 : ℝ)..2, defect w t) = 1 ∧
    -(w * (profile w).im) = (∫ t in (1 : ℝ)..2, t⁻¹ * defect w t) ∧
    -(w ^ 2 * (profile w).re) = (∫ t in (1 : ℝ)..2, (t ^ 2)⁻¹ * defect w t) := by
  obtain ⟨hf,hm⟩ := flat_cancel hw hc
  have hlog : ContinuousOn Real.log (Set.uIcc (1 : ℝ) 2) :=
    continuousOn_id.log (fun _ hx => (pos_interval hx).ne')
  obtain ⟨r,i⟩ := coordinates w Real.log hlog.intervalIntegrable
  obtain ⟨a,b⟩ := parts hc Real.log (fun t => t⁻¹)
    (fun _ hx => Real.hasDerivAt_log (pos_interval hx).ne') inv_cont.intervalIntegrable
  have hi : ContinuousOn (fun t : ℝ => -(t ^ 2)⁻¹) (Set.uIcc (1 : ℝ) 2) :=
    ((continuousOn_id.pow 2).inv₀ (fun _ hx => pow_ne_zero 2 (pos_interval hx).ne')).neg
  have c := (parts hc (fun t => t⁻¹) (fun t => -(t ^ 2)⁻¹)
    (fun _ hx => hasDerivAt_inv (pos_interval hx).ne') hi.intervalIntegrable).2
  simp only [neg_mul, intervalIntegral.integral_neg, neg_neg] at c
  simp only [profile, hf, mul_zero, sub_zero, moment, r, i]
  refine ⟨hm,?_,?_⟩
  · rw [b, neg_neg]
  · rw [pow_two, mul_assoc, a, mul_neg, neg_neg, c]

private theorem compare {w : ℝ} (hm : (∫ t in (1 : ℝ)..2, defect w t) = 1)
    (g : ℝ → ℝ) (hg : ContinuousOn g (Set.uIcc (1 : ℝ) 2))
    (B : ℝ) (hb : ∀ t ∈ Set.Icc (1 : ℝ) 2, B ≤ g t ∧ g t ≤ 1) :
    B ≤ (∫ t in (1 : ℝ)..2, g t * defect w t) ∧
      (∫ t in (1 : ℝ)..2, g t * defect w t) ≤ 1 := by
  have hd : Continuous (defect w) :=
    continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id'))
  have hn (t : ℝ) : 0 ≤ defect w t := sub_nonneg.mpr (Real.cos_le_one _)
  have hi := (hg.mul hd.continuousOn).intervalIntegrable (μ := volume)
  have hlo := intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 2)
    ((continuous_const (y := B)).mul hd |>.intervalIntegrable 1 2) hi
    (fun t ht => mul_le_mul_of_nonneg_right (hb t ht).1 (hn t))
  have hhi := intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 2)
    hi (hd.intervalIntegrable 1 2) (fun t ht => mul_le_of_le_one_left (hn t) (hb t ht).2)
  simp only [Pi.mul_apply] at hlo hhi
  rw [intervalIntegral.integral_const_mul, hm, mul_one] at hlo
  rw [hm] at hhi
  exact ⟨hlo,hhi⟩

/-- Explicit bounds at every nonzero integer harmonic. -/
theorem lattice_bounds (n : ℤ) (hn : n ≠ 0) :
    let w := (n : ℝ) * (2 * Real.pi)
    (1 / 2 ≤ -(w * (profile w).im) ∧ -(w * (profile w).im) ≤ 1) ∧
    (1 / 4 ≤ -(w ^ 2 * (profile w).re) ∧ -(w ^ 2 * (profile w).re) ≤ 1) := by
  let w := (n : ℝ) * (2 * Real.pi)
  have hw : w ≠ 0 := mul_ne_zero (by exact_mod_cast hn) (by positivity)
  obtain ⟨hm,hi,hr⟩ := signed_moments hw (Real.cos_int_mul_two_pi n)
  change (1 / 2 ≤ -(w * (profile w).im) ∧ -(w * (profile w).im) ≤ 1) ∧
    (1 / 4 ≤ -(w ^ 2 * (profile w).re) ∧ -(w ^ 2 * (profile w).re) ≤ 1)
  rw [hi,hr]
  constructor
  · apply compare hm _ inv_cont
    intro t ht
    have ht0 := zero_lt_one.trans_le ht.1
    simp only [← one_div]
    exact ⟨one_div_le_one_div_of_le ht0 ht.2, (div_le_iff₀ ht0).mpr (by simpa using ht.1)⟩
  · apply compare hm _ ((continuousOn_id.pow 2).inv₀
      (fun _ hx => pow_ne_zero 2 (pos_interval hx).ne'))
    intro t ht
    have ht0 := zero_lt_one.trans_le ht.1
    change 1 / 4 ≤ (t ^ 2)⁻¹ ∧ (t ^ 2)⁻¹ ≤ 1
    have hp : 0 < t ^ 2 := by positivity
    simp only [← one_div]
    exact ⟨one_div_le_one_div_of_le hp (by nlinarith [ht.2]),
      (div_le_iff₀ hp).mpr (by nlinarith [ht.1])⟩

/--
info: 'RiemannResearch.Analysis.OrdinateLatticeProfile.signed_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signed_moments

/--
info: 'RiemannResearch.Analysis.OrdinateLatticeProfile.lattice_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lattice_bounds

end RiemannResearch.Analysis.OrdinateLatticeProfile
