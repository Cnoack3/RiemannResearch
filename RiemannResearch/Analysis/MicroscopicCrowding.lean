import RiemannResearch.Analysis.MicroscopicDiskCount
import RiemannResearch.Analysis.OrdinateWindowVariance
import Mathlib.Tactic

/-! # A uniform cost for crowded microscopic windows

Each exterior copy is paid for on an interval of length twice the strip
width. Its total cost is bounded by the unconditional Selberg estimate.
The remaining copies fit into the smaller Jensen disk.
-/

noncomputable section
open Filter Set MeasureTheory Metric Zeta23
namespace RiemannResearch.Analysis.VerticalDisk
open ActualZeroOrdinate FZInterval OrdinateWindowVariance MovingOrdinateArc

def exterior (T a t : ℝ) :=
  ∑ i : Copies T, (if a < |i.1.1.re - 1/2| then (1:ℝ) else 0) *
    pulse (i.1.1.im-2*a) i.1.1.im t

theorem exterior_nonneg (T a t : ℝ) : 0 ≤ exterior T a t := by
  apply Finset.sum_nonneg
  intro i _
  simp only [pulse, Set.indicator]
  split_ifs <;> norm_num

theorem exterior_integrable (T a : ℝ) : Integrable (exterior T a) := by
  unfold exterior
  exact integrable_finsetSum _ fun i _ => (pulse_integrable _ _).const_mul _

theorem integral_exterior (T a : ℝ) (ha : 0 ≤ a) :
    (∫ t : ℝ, exterior T a t) = strictTail T a * (2*a) := by
  rw [strictTail_eq_realSum, realSum_eq_copies, Finset.sum_mul]
  unfold exterior
  rw [integral_finsetSum _ (fun i _ => (pulse_integrable _ _).const_mul _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_pulse, sub_sub_cancel, max_eq_left (by linarith)]

theorem window_le_disk_add_exterior {T t h : ℝ} {k : ℕ} (ht : 8 ≤ T)
    (hi : t ∈ inner T) (hk : 2 ≤ k) (hr : 12*(k/Real.log T) ≤ 1/8)
    (hh : h ≤ k/Real.log T) :
    (Ncount t (t+h) : ℝ) ≤ diskCount T (FZInterval.center T t k) (3*(k/Real.log T))
      + exterior T (k/Real.log T) t := by
  have hl := Real.log_pos (show 1 < T by linarith)
  have hp : 0 < (k:ℝ) / Real.log T := div_pos (by exact_mod_cast (show 0 < k by omega)) hl
  have he := clipped_height_count_eq T h t
  rw [max_eq_right (by linarith [hi.1] : 0 ≤ t), min_eq_right (by linarith [hi.2])] at he
  rw [← he, diskCount_eq, exterior, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  change (if t < i.1.1.im ∧ i.1.1.im ≤ t+h then (1:ℝ) else 0) ≤ _
  by_cases hc : t < i.1.1.im ∧ i.1.1.im ≤ t+h
  · rw [if_pos hc]
    by_cases hx : (k:ℝ)/Real.log T < |i.1.1.re - 1/2|
    · have hm : t ∈ Ioc (i.1.1.im - 2*((k:ℝ)/Real.log T)) i.1.1.im :=
        ⟨by linarith [hc.2], hc.1.le⟩
      rw [if_pos hx, pulse, Set.indicator_of_mem hm]
      split <;> norm_num
    · have hx' := abs_le.mp (le_of_not_gt hx)
      have hd : dist i.1.1 (FZInterval.center T t k) ≤ 3*((k:ℝ)/Real.log T) := by
        rw [dist_eq_norm]
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        rw [Complex.sub_re, Complex.sub_im, center_re, center_im, abs_of_pos (sub_pos.mpr hc.1)]
        have hb : |i.1.1.re - (1/2+(k:ℝ)/Real.log T)| ≤ 2*((k:ℝ)/Real.log T) :=
          abs_le.mpr ⟨by linarith [hx'.1],by linarith [hx'.2]⟩
        linarith [hc.2]
      rw [if_pos hd, if_neg hx, zero_mul, add_zero]
  · rw [if_neg hc]
    simp only [pulse, Set.indicator]
    split_ifs <;> norm_num

def cost (T : ℝ) (k : ℕ) (t : ℝ) := diskCost T k t + exterior T (k/Real.log T) t

theorem cost_nonneg (T : ℝ) (k : ℕ) (t : ℝ) : 0 ≤ cost T k t :=
  add_nonneg (diskCost_nonneg _ _ _) (exterior_nonneg _ _ _)

/-- A nonnegative majorant for the crowded event, simultaneous in the
window length and the integer level up to any fixed multiple of log log T. -/
theorem microscopic_crowding {B : ℝ} (hB : 0 < B) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k:ℝ) ≤ B*Real.log (Real.log T) →
      IntervalIntegrable (cost T k) volume (T/2+1) (T-1) ∧
      (∫ t in T/2+1..T-1, cost T k t) ≤ D*T*Real.exp (-(k:ℝ)/2) ∧
      ∀ t ∈ inner T, ∀ h : ℝ, h ≤ k/Real.log T →
        31000*(k:ℝ) < (Ncount t (t+h):ℝ) → 1 ≤ cost T k t := by
  obtain ⟨D,hD,hf⟩ := diskCost_bound hB
  obtain ⟨C,H,hC,_,hd⟩ := uniformSelbergDensity_one
  refine ⟨D+8*C,by positivity,?_⟩
  filter_upwards [hf,eventually_ge_atTop (8:ℝ),eventually_ge_atTop H] with T hf ht htH
  intro k hk hkB
  obtain ⟨hr,hc,hi⟩ := hf k hk hkB
  have ht0 : 0 < T := by linarith
  have hl := Real.log_pos (by linarith : 1 < T)
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have ha : 0 ≤ (k:ℝ)/Real.log T := by positivity
  have hab : T/2+1 ≤ T-1 := by linarith
  have hdisk : IntervalIntegrable (diskCost T k) volume (T/2+1) (T-1) := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hab]; exact hc
  have he := exterior_integrable T (k/Real.log T)
  refine ⟨hdisk.add he.intervalIntegrable,?_,?_⟩
  · unfold cost
    rw [intervalIntegral.integral_add hdisk he.intervalIntegrable]
    have hh := strictTail_of_selbergDensity T C 1 (k/Real.log T) ht0
      ⟨ha,by linarith⟩ (hd T htH)
    rw [show -(1*Real.log T)*((k:ℝ)/Real.log T) = -(k:ℝ) by field_simp] at hh
    have he' : (∫ t in T/2+1..T-1, exterior T (k/Real.log T) t) ≤
        4*C*T*((k:ℝ)*Real.exp (-(k:ℝ))) := by
      rw [intervalIntegral.integral_of_le hab]
      refine (setIntegral_le_integral he (Eventually.of_forall (exterior_nonneg _ _))).trans ?_
      rw [integral_exterior T _ ha]
      apply (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 2*((k:ℝ)/Real.log T))).trans
      exact le_of_eq (by field_simp <;> ring)
    have he2 : (k:ℝ)*Real.exp (-(k:ℝ)) ≤ 2*Real.exp (-(k:ℝ)/2) := by
      have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((k:ℝ)/2))
        (Real.exp_pos (-(k:ℝ))).le
      rw [← Real.exp_add,show (k:ℝ)/2 + -(k:ℝ) = -(k:ℝ)/2 by ring] at h
      linarith [Real.exp_pos (-(k:ℝ))]
    apply (add_le_add hi he').trans
    have he1 := Real.exp_le_exp.mpr (show -(k:ℝ) ≤ -(k:ℝ)/2 by linarith)
    linarith only [mul_le_mul_of_nonneg_left he1 (by positivity : 0 ≤ D*T),
      mul_le_mul_of_nonneg_left he2 (by positivity : 0 ≤ 4*C*T)]
  · intro t hit h hh hn
    by_contra! hbad
    unfold cost at hbad
    have hgood := good_disk_count ht hit hk hr (by linarith [exterior_nonneg T (k/Real.log T) t])
    have hw := window_le_disk_add_exterior ht hit hk hr hh
    linarith [diskCost_nonneg T k t]

end RiemannResearch.Analysis.VerticalDisk
