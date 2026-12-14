import RiemannResearch.Analysis.FZKernelLocalization
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# A complex translate of the smoothed interval

The signed endpoint error is an exact integral over the opposite part of
the circle. The nearest endpoint bound works also at a discontinuity.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

theorem offset_abs {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    |offset x t| = min |x-t| (1-|x-t|) := by
  obtain ⟨hx,hx'⟩ := hx
  obtain ⟨ht,ht'⟩ := ht
  have h (k : ℤ) (h1 : (k:ℝ) ≤ x-t+1/2) (h2 : x-t+1/2 < (k:ℝ)+1) :
      offset x t = x-t-k := by
    rw [offset,Int.fract,Int.floor_eq_iff.mpr ⟨h1,h2⟩]
    ring
  by_cases h0 : x-t < -(1/2)
  · rw [h (-1) (by norm_num; linarith) (by norm_num; linarith)]
    push_cast
    rw [abs_of_nonneg (by linarith : 0 ≤ x-t- -1),abs_of_neg (by linarith : x-t<0),
      min_eq_right (by linarith)]
    ring
  by_cases h3 : x-t < 1/2
  · rw [h 0 (by norm_num; linarith) (by norm_num; linarith),Int.cast_zero,sub_zero]
    have he : |x-t| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    exact (min_eq_left (by linarith)).symm
  rw [h 1 (by norm_num; linarith) (by norm_num; linarith),Int.cast_one,
    abs_of_nonpos (by linarith : x-t-1 ≤ 0),abs_of_nonneg (by linarith : 0 ≤ x-t),
    min_eq_right (by linarith)]
  ring

theorem crossing {x y t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (h : x ≤ y ∧ y ≤ t ∨ t ≤ y ∧ y ≤ x) :
    min |offset x 0| |offset x y| ≤ |offset x t| := by
  rw [offset_abs hx (left_mem_Icc.mpr zero_le_one),offset_abs hx hy,offset_abs hx ht,
    sub_zero,abs_of_nonneg hx.1]
  apply le_min
  · refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
    rcases h with ⟨a,b⟩|⟨a,b⟩ <;>
      apply abs_le.mpr <;>
      constructor <;> linarith [le_abs_self (x-t),neg_le_abs (x-t)]
  · refine (min_le_left _ _).trans ?_
    rcases h with ⟨a,b⟩|⟨a,b⟩
    · rw [abs_of_nonpos (by linarith : x-t ≤ 0)]
      exact (min_le_left _ _).trans (by linarith [ht.2])
    · rw [abs_of_nonneg (by linarith : 0 ≤ x-t)]
      exact (min_le_right _ _).trans (by linarith [ht.1])

def smoothed (n : ℕ) (x v y : ℝ) := ∫ t in (0 : ℝ)..y, (kernel n x v t).re

theorem full_smoothed {n : ℕ} (hn : 0 < n) (x v : ℝ) :
    smoothed n x v 1 = 1 := by
  have h : Integrable (kernel n x v) unitMeasure :=
    (kernel_cont n x v).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [smoothed,intervalIntegral.integral_of_le zero_le_one]
  exact (integral_re h).trans (by rw [kernel_mass hn]; rfl)

theorem smooth_residual {n : ℕ} (hn : 0 < n) (x v y : ℝ) :
    (if x < y then (1 : ℝ) else 0) - smoothed n x v y =
      if x < y then ∫ t in y..1, (kernel n x v t).re else
        -(∫ t in (0 : ℝ)..y, (kernel n x v t).re) := by
  split
  · have hc : Continuous (fun t => (kernel n x v t).re) :=
      Complex.continuous_re.comp (kernel_cont n x v)
    have hh := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      (hc.intervalIntegrable (0 : ℝ) y) (hc.intervalIntegrable y 1)
    have hm := full_smoothed hn x v
    unfold smoothed at hm ⊢
    linarith
  · rw [zero_sub,smoothed]

theorem opposite_arc {n : ℕ} (hn : 0 < n) {L H x v y a b : ℝ}
    (hL : 0 ≤ L) (hH : L ≤ H*n) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, x ≤ y ∧ y ≤ t ∨ t ≤ y ∧ y ≤ x) :
    |∫ t in a..b, (kernel n x v t).re| ≤
      (1 + H) * (3 + H)*Real.exp (6 * n * |v|)/(1 + L * min |offset x 0| |offset x y|)^2 := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hh : 0 ≤ H := nonneg_of_mul_nonneg_left (hL.trans hH) hn'
  let W := (1 + L * min |offset x 0| |offset x y|)^2
  let B := (1 + H) * (3 + H)*Real.exp (4*n*|v|) / n
  have hw : 0 < W := by unfold W; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  let f (t : ℝ) := ‖packet n x v t‖^2
  have hf : IntegrableOn f (Ioc (0 : ℝ) 1) volume :=
    ((packet_cont n x v).norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hi : Ioc a b ⊆ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc ha hb
  rw [intervalIntegral.integral_of_le hab,le_div_iff₀ hw,← Real.norm_eq_abs]
  have hh' : IntegrableOn (kernel n x v) (Ioc a b) :=
    (kernel_cont n x v).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine (mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) hw.le).trans ?_
  rw [← integral_mul_const]
  have hdom : (∫ t in Ioc a b, ‖(kernel n x v t).re‖ * W) ≤ ∫ t in Ioc a b, B*f t := by
    refine integral_mono_ae (hh'.re.norm.mul_const _) ((hf.mono_set hi).const_mul _) ?_
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=a) (b:=b))] with t ht
    have hm := crossing hx hy (Ioc_subset_Icc_self (hi ht)) (h t (Ioc_subset_Icc_self ht))
    refine le_trans ?_ (kernel_pointwise hn hL hH x v t)
    rw [Real.norm_eq_abs]
    refine mul_le_mul (Complex.abs_re_le_norm _) ?_ hw.le (norm_nonneg _)
    unfold W
    gcongr
  refine hdom.trans ?_
  rw [integral_const_mul]
  have hp := setIntegral_mono_set (μ:=volume) (f:=f) hf
    (ae_of_all _ fun t => sq_nonneg _) (Filter.Eventually.of_forall fun _ h => hi h)
  refine (mul_le_mul_of_nonneg_left (hp.trans (packet_energy_le n x v)) hB).trans_eq ?_
  dsimp [B]
  field_simp
  rw [← Real.exp_add]
  ring_nf


theorem smoothed_error {n : ℕ} (hn : 0 < n) {L H x v y b : ℝ}
    (hL : 0 ≤ L) (hH : L ≤ H*n) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hv : 6 * n * |v| ≤ b) :
    |(if x < y then (1 : ℝ) else 0) - smoothed n x v y| ≤
      (1 + H) * (3 + H) * (soft L x 0 (Real.exp b) + soft L x y (Real.exp b)) := by
  have hHp : 0 ≤ H := nonneg_of_mul_nonneg_left (hL.trans hH) (by positivity)
  refine le_trans (b := (1 + H) * (3 + H)*Real.exp (6 * n * |v|) /
    (1 + L * min |offset x 0| |offset x y|)^2) ?_ ?_
  · rw [smooth_residual hn]
    split
    · rename_i h
      exact opposite_arc hn hL hH hx hy hy.1 le_rfl hy.2 fun _ ht => Or.inl ⟨h.le,ht.1⟩
    · rename_i h
      rw [abs_neg]
      exact opposite_arc hn hL hH hx hy le_rfl hy.2 hy.1 fun _ ht => Or.inr ⟨ht.2,le_of_not_gt h⟩
  · rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold soft
    rcases le_total |offset x 0| |offset x y| with h | h
    · rw [min_eq_left h]
      exact (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hv) (sq_nonneg _)).trans
        (le_add_of_nonneg_right (by positivity))
    · rw [min_eq_right h]
      exact (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hv) (sq_nonneg _)).trans
        (le_add_of_nonneg_left (by positivity))

end RiemannResearch.Analysis.FZInterval
