import RiemannResearch.Analysis.OrdinateWindowVariance
import RiemannResearch.Analysis.ActualZeroWindowVariance
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import Mathlib.Tactic

/-!
# Translation losses of full count windows

Translate the window on the whole real line, using the fixed finite
list through T. Widths may exceed the first ordinate. There are no
clipping terms. A discrete second difference of the triangle is the
energy of two windows minus a squared translation difference.
-/

noncomputable section
open MeasureTheory Set Zeta23
namespace RiemannResearch.Analysis.MontgomeryPositiveGap
open ActualZeroOrdinate ActualZeroWindowVariance OrdinateWindowVariance

def fullPulseCount (T h t : ℝ) : ℝ :=
  ∑ i : Copies T, pulse (i.1.1.im-h) i.1.1.im t

theorem fullPulseCount_add (T t : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    fullPulseCount T (a+b) t = fullPulseCount T a t + fullPulseCount T b (t+a) := by
  unfold fullPulseCount
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [pulse, Set.indicator, mem_Ioc]
  split_ifs <;> norm_num
  all_goals grind

private theorem pulseProduct (a b c d : ℝ) :
    Integrable (fun t => pulse a b t * pulse c d t) := by
  simp_rw [pulse_mul]
  exact pulse_integrable _ _

private theorem fullPulseCount_sq (T h t : ℝ) :
    fullPulseCount T h t ^ 2 = ∑ i : Copies T, ∑ j : Copies T,
      pulse (i.1.1.im-h) i.1.1.im t * pulse (j.1.1.im-h) j.1.1.im t := by
  simp only [fullPulseCount,pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem fullPulseCount_integrable (T h : ℝ) :
    Integrable (fun t => fullPulseCount T h t ^ 2) := by
  simp_rw [fullPulseCount_sq]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    pulseProduct _ _ _ _

theorem integral_fullPulseCount_sq (T h : ℝ) :
    (∫ t : ℝ, fullPulseCount T h t ^ 2) / T = actualPhysicalTriangleEnergy T h := by
  simp_rw [fullPulseCount_sq]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    pulseProduct _ _ _ _)]
  unfold actualPhysicalTriangleEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => pulseProduct _ _ _ _)]
  simp_rw [pulse_mul, integral_pulse, overlap_triangle]

def physicalTranslationLoss (T x h : ℝ) :=
  (∫ t : ℝ, (fullPulseCount T h t - fullPulseCount T h (t+x)) ^ 2) / T

theorem physicalTranslationLoss_eq (T : ℝ) {x h : ℝ} (hh : 0 ≤ h) (hx : h ≤ x) :
    physicalTranslationLoss T x h =
      2*actualPhysicalTriangleEnergy T x + 2*actualPhysicalTriangleEnergy T h -
        actualPhysicalTriangleEnergy T (x+h) - actualPhysicalTriangleEnergy T (x-h) := by
  let f := fun a t => fullPulseCount T a t ^ 2
  have hi (a : ℝ) : Integrable (f a) := fullPulseCount_integrable T a
  have hs (a b : ℝ) : Integrable (fun t => f a (t+b)) := (hi a).comp_add_right b
  have he (t : ℝ) :
      (fullPulseCount T h t - fullPulseCount T h (t+x)) ^ 2 =
      (f x t + f x (t+h)) + (f h t + f h (t+x)) - f (x+h) t - f (x-h) (t+h) := by
    have hx' := hh.trans hx
    have hd := sub_nonneg.mpr hx
    have h₁ := fullPulseCount_add T t hh hd
    have h₂ := fullPulseCount_add T (t+h) hd hh
    rw [show h+(x-h)=x by ring] at h₁
    rw [sub_add_cancel,show t+h+(x-h)=t+x by ring] at h₂
    unfold f
    rw [fullPulseCount_add T t hx' hh, h₁, h₂]
    ring
  unfold physicalTranslationLoss
  simp_rw [he]
  have h1 : Integrable (fun t => f x t + f x (t+h)) := (hi x).add (hs x h)
  have h2 : Integrable (fun t => f h t + f h (t+x)) := (hi h).add (hs h x)
  have h3 : Integrable (fun t => (f x t + f x (t+h)) + (f h t + f h (t+x))) := h1.add h2
  have h4 : Integrable (fun t => (f x t + f x (t+h)) + (f h t + f h (t+x)) - f (x+h) t) :=
    h3.sub (hi (x+h))
  rw [integral_sub h4 (hs (x-h) h),
    integral_sub h3 (hi (x+h)), integral_add h1 h2,
    integral_add (hi x) (hs x h),integral_add (hi h) (hs h x),
    integral_add_right_eq_self (f x) h, integral_add_right_eq_self (f h) x,
    integral_add_right_eq_self (f (x-h)) h]
  simp only [← integral_fullPulseCount_sq, f]
  ring

def windowLoss (T r s : ℝ) :=
  physicalTranslationLoss T (r/(Real.log T/(2*Real.pi))) (s/(Real.log T/(2*Real.pi)))

theorem windowLoss_nonneg {T : ℝ} (ht : 1 < T) (r s : ℝ) : 0 ≤ windowLoss T r s :=
  div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (zero_lt_one.trans ht).le

theorem windowLoss_eq {T r s : ℝ} (ht : 1 < T) (hs : 0 ≤ s) (hr : s ≤ r) :
    windowLoss T r s = 2*unfoldedWindowEnergy T r + 2*unfoldedWindowEnergy T s -
      unfoldedWindowEnergy T (r+s) - unfoldedWindowEnergy T (r-s) := by
  have h := div_nonneg (Real.log_pos ht).le (by positivity : 0 ≤ 2*Real.pi)
  unfold windowLoss unfoldedWindowEnergy
  rw [physicalTranslationLoss_eq T (div_nonneg hs h) (div_le_div_of_nonneg_right hr h),
    add_div,sub_div]

theorem translation_second_upper {T r s : ℝ} (ht : 1 < T) (hs : 0 ≤ s) (hr : s ≤ r) :
    unfoldedWindowEnergy T (r+s) + unfoldedWindowEnergy T (r-s) ≤
      2*unfoldedWindowEnergy T r + 2*unfoldedWindowEnergy T s := by
  linarith only [windowLoss_eq ht hs hr, windowLoss_nonneg ht r s]

end RiemannResearch.Analysis.MontgomeryPositiveGap
