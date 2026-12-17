/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.WeightedHorizontalMultiplicity

/-!
# Fixed physical shifts from the small-support form factor

The external hypothesis is the integrated consequence of H. L. Montgomery,
The pair correlation of zeros of the zeta function (1973), theorem after (1),
https://public.websites.umich.edu/~hlm/paircor1.pdf. See FixedShiftMontgomery.md
for its deduction and a separate prime-power interpretation of the comparison.
No assertion of the one-sided simplicity bound is made here.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.WeightedHorizontalMultiplicity
open ActualZeroOrdinate ActualZeroCollisionCertificate

/-- A fixed slack strictly below two suffices, even along sparse cutoffs. -/
theorem fixed_slack_iff (hl : FixedShiftLimit) {c : ℝ} (hc : 0 < c) (hc' : c < 2) :
    (∃ᶠ H in atTop, ∃ᶠ T in atTop, comparison (fun _ => 1) H T < c) ↔
      RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  constructor
  · intro h
    apply MontgomeryFormFactor.frequently_collision_lt_count_add_two_iff_global.mp
    refine h.mono fun H hf => ?_
    have ht := comparison_tendsto hl (fun _ => 1) H
    rw [defect_one] at ht
    by_contra! hbad
    have hb : (Ncount 0 H : ℝ) + 2 ≤ (actualCollision H : ℝ) := by exact_mod_cast hbad
    obtain ⟨T,hT,hT'⟩ := (hf.and_eventually
      (ht.eventually (lt_mem_nhds (show c < (actualCollision H : ℝ) - Ncount 0 H by
        linarith)))).exists
    exact (not_lt_of_ge hT'.le) hT
  · intro h
    apply Eventually.frequently
    filter_upwards with H
    have ht := comparison_tendsto hl (fun _ => 1) H
    rw [(defect_zero_iff (fun _ => zero_lt_one) H).mpr
      (MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global.mpr h H)] at ht
    exact (ht.eventually (gt_mem_nhds hc)).frequently

def scale (T : ℝ) := Real.log T / (2 * Real.pi)

def full (T d : ℝ) : ℝ :=
  (∑ i : Copies T, ∑ j : Copies T,
    let v := copyOrdinate T i - copyOrdinate T j
    weight v * test (scale T * (v - d))) / (T * scale T)

private theorem test_neg (x : ℝ) : test (-x) = test x := by
  simp [test, mul_neg, neg_div]

theorem full_eq (T d : ℝ) :
    full T d = shifted T d + (actualCollision T : ℝ) / (T * scale T) * test (scale T * d) := by
  let p (v : ℝ) := if 0 < v then weight v * test (scale T * (v - d)) else 0
  let q (v : ℝ) := if 0 < v then weight v * test (scale T * (v + d)) else 0
  have he (x y : ℝ) :
      weight (x-y) * test (scale T * (x-y-d)) =
        p (x-y) + q (y-x) + (if x = y then (1:ℝ) else 0) * test (scale T * d) := by
    rcases lt_trichotomy x y with h|h|h
    · have hw : weight (x-y) = weight (y-x) := by unfold weight; rw [← neg_sub y x, neg_sq]
      simp only [p, q, if_neg (not_lt.mpr (sub_nonpos.mpr h.le)), if_pos (sub_pos.mpr h),
        if_neg h.ne, zero_add, zero_mul, add_zero, hw]
      rw [show x-y-d = -(y-x+d) by ring, mul_neg, test_neg]
    · subst y
      norm_num [p, q, weight, test_neg]
    · simp [p, q, sub_pos.mpr h, not_lt.mpr (sub_nonpos.mpr h.le), h.ne']
  have hp (v : ℝ) :
      (if 0 < v then weight v * (test (scale T * (v-d)) + test (scale T * (v+d))) else 0)
        = p v + q v := by unfold p q; split <;> simp [mul_add]
  unfold full shifted
  change _ = (∑ i : Copies T, ∑ j : Copies T,
    let v := copyOrdinate T i - copyOrdinate T j
    if 0 < v then weight v * (test (scale T * (v-d)) + test (scale T * (v+d))) else 0) /
      (T * scale T) + _
  simp only [he, hp, Finset.sum_add_distrib, ← Finset.sum_mul, actualCollision,
    OrdinateCollisionCertificate.occurrenceCollision, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_comm (f := fun i j => q (copyOrdinate T j - copyOrdinate T i))]
  ring

open MeasureTheory MontgomeryFormFactor MontgomeryPoisson OrdinateCollisionCertificate

def tent (T d R : ℝ) : ℝ :=
  2 / R * ∫ a in (0:ℝ)..R,
    (1 - a/R) * Real.cos (Real.log T * d * a) * formFactor T a

private theorem half_transform {R : ℝ} (hr : 0 < R) (v : ℝ) :
    2 / R * (∫ a in (0:ℝ)..R, (1 - a/R) * Real.cos (v*a)) = sincSquared R v := by
  rw [← triangular_cos_transform hr]
  let f : ℝ → ℝ := fun u => (1 - |u| / R) * Real.cos (v * u)
  have hcont : Continuous f := by dsimp [f]; fun_prop
  have heven : ∀ u : ℝ, f (-u) = f u := by
    intro u
    simp [f, mul_neg, Real.cos_neg]
  have hneg : (∫ u in (-R)..0, f u) = ∫ u in (0 : ℝ)..R, f u := by
    have h := intervalIntegral.integral_comp_neg (f := f) (a := (0 : ℝ)) (b := R)
    simpa only [heven, neg_zero] using h.symm
  have hpos : (∫ u in (0 : ℝ)..R, f u) =
      ∫ u in (0 : ℝ)..R, (1 - u / R) * Real.cos (v * u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hr.le] at hu
    simp [f, abs_of_nonneg hu.1]
  have hwhole : (∫ u in (-R)..R, f u) =
      2 * ∫ u in (0 : ℝ)..R, (1 - u / R) * Real.cos (v * u) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-R) 0) (hcont.intervalIntegrable 0 R), hneg, hpos]
    ring
  change _ = (1 / R) * (∫ u in (-R)..R, f u)
  rw [hwhole]
  ring

theorem tent_eq (T d : ℝ) {R : ℝ} (hr : 0 < R) :
    tent T d R =
    (∑ i : Copies T, ∑ j : Copies T,
      let v := copyOrdinate T i - copyOrdinate T j
      weight v * sincSquared R (Real.log T * (v-d))) / (T * scale T) := by
  let t := copyOrdinate T
  let L := Real.log T
  let g (i j : Copies T) (a : ℝ) :=
    weight (t i - t j) * ((1-a/R) * Real.cos (L * (t i - t j - d) * a))
  have hg (i j : Copies T) : Continuous (g i j) := by unfold g; fun_prop
  have he (a : ℝ) :
      (1-a/R) * Real.cos (L*d*a) * (pairSum t (a*L)).re = ∑ i, ∑ j, g i j a := by
    have hs : (∑ i, ∑ j, g i j a) = ∑ i, ∑ j, (g i j a + g j i a) / 2 := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => g j i a)]
      ring
    rw [hs, pairSum_re_cos]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only [g]
    rw [show L * (t i - t j - d) * a = a*L*(t i-t j)-L*d*a by ring,
        show L * (t j - t i - d) * a = -(a*L*(t i-t j)+L*d*a) by ring,
        Real.cos_neg, Real.cos_add, Real.cos_sub,
        show weight (t j - t i) = weight (t i - t j) by
          unfold weight; rw [← neg_sub (t i) (t j), neg_sq]]
    unfold weight cauchyWeight
    ring
  unfold tent formFactor scale
  simp only [← mul_div_assoc]
  change 2/R * (∫ a in (0:ℝ)..R, (1-a/R) * Real.cos (L*d*a) *
    (pairSum t (a*L)).re / (T * L / (2 * Real.pi))) = _
  simp_rw [he]
  rw [intervalIntegral.integral_div, ← mul_div_assoc]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (continuous_finsetSum _ (fun j _ => hg i j)).intervalIntegrable 0 R)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hg i j).intervalIntegrable 0 R),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold g
  rw [intervalIntegral.integral_const_mul, mul_left_comm, half_transform hr]

theorem test_eq (T x : ℝ) :
    test (scale T * x) = sincSquared (1/4) (Real.log T * x) -
      sincSquared (1/2) (Real.log T * x) := by
  unfold test scale sincSquared
  rw [show Real.pi * (Real.log T / (2 * Real.pi) * x) / 4 =
        (1/4) * (Real.log T * x) / 2 by field_simp,
      show Real.pi * (Real.log T / (2 * Real.pi) * x) / 2 =
        (1/2) * (Real.log T * x) / 2 by field_simp]

theorem full_tents (T d : ℝ) :
    full T d = tent T d (1/4) - tent T d (1/2) := by
  rw [tent_eq T d (by norm_num : (0:ℝ) < 1/4), tent_eq T d (by norm_num : (0:ℝ) < 1/2)]
  simp only [full, test_eq]
  simp only [mul_sub, Finset.sum_sub_distrib, sub_div]

private theorem sq_decay {v : ℝ} (hv : v ≠ 0) :
    Tendsto (fun R : ℝ => sincSquared R v) atTop (𝓝 0) := by
  have hi : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hb : Tendsto (fun R : ℝ => (4 / v ^ 2) * (R⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using (hi.pow 2).const_mul (4 / v ^ 2)
  apply squeeze_zero' (Eventually.of_forall fun R => sincSquared_nonneg R v) ?_ hb
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  calc
    _ ≤ 4 / (R ^ 2 * v ^ 2) := sincSquared_le_inverse_square hR.ne' hv
    _ = _ := by field_simp [hR.ne', hv]


theorem test_decay (d : ℝ) : Tendsto (fun T => test (scale T * d)) atTop (𝓝 0) := by
  by_cases hd : d = 0
  · simp [hd, test]
  have h (r : ℝ) (hr : r ≠ 0) :
      Tendsto (fun T => sincSquared r (Real.log T * d)) atTop (𝓝 0) := by
    simp_rw [sincSquared,
      show ∀ T, r * (Real.log T * d) = Real.log T * (r * d) from fun T => by ring]
    exact (sq_decay (mul_ne_zero hr hd)).comp Real.tendsto_log_atTop
  simp_rw [test_eq]
  simpa using (h (1/4) (by norm_num)).sub (h (1/2) (by norm_num))

theorem collision_bound (T : ℝ) (ht : 1 < T) :
    (actualCollision T : ℝ) / (T * scale T) ≤ tent T 0 (1/2) := by
  rw [tent_eq T 0 (by norm_num : (0:ℝ) < 1/2)]
  have h := collision_div_main_le_fejerFormFactor ht (by norm_num : (0:ℝ) < 1/2)
  rw [fejerFormFactor_eq_kernelEnergy T (by norm_num : (0:ℝ) < 1/2)] at h
  simp only [sub_zero, scale, ← mul_div_assoc]
  exact h

def TentLimit : Prop :=
  ∀ d R : ℝ, 0 < R → R ≤ 1/2 →
    Tendsto (fun T => tent T d R) atTop (𝓝 (weight d / R + if d = 0 then R/3 else 0))

theorem fixed_of_tents (h : TentLimit) : FixedShiftLimit := by
  intro d
  have hb := h 0 (1/2) (by norm_num) le_rfl
  have he : Tendsto (fun T => (actualCollision T : ℝ) / (T * scale T) * test (scale T * d))
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
      (show Tendsto (fun T => tent T 0 (1/2) * |test (scale T * d)|) atTop (𝓝 0) by
        simpa using hb.mul (test_decay d).abs)
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
    have hT := zero_lt_one.trans ht
    have hl := Real.log_pos ht
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (actualCollision T : ℝ) / (T * scale T) by
      unfold scale; positivity)]
    exact mul_le_mul_of_nonneg_right (collision_bound T ht) (abs_nonneg _)
  have hf := ((h d (1/4) (by norm_num) (by norm_num)).sub
    (h d (1/2) (by norm_num) le_rfl)).sub he
  have hk := (hf.const_sub (2 * weight d)).const_mul 12
  simp only [← full_tents, full_eq, add_sub_cancel_right] at hk
  convert hk using 2
  split <;> ring

private theorem bound_diff {R : ℝ} (hr : 0 ≤ R) {f g b : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hb : Continuous b)
    (h : ∀ x ∈ Set.Icc 0 R, |f x - g x| ≤ b x) :
    |(∫ x in (0:ℝ)..R, f x) - (∫ x in (0:ℝ)..R, g x)| ≤ ∫ x in (0:ℝ)..R, b x := by
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  exact (intervalIntegral.abs_integral_le_integral_abs hr).trans
    (intervalIntegral.integral_mono_on hr ((hf.sub hg).abs.intervalIntegrable _ _)
      (hb.intervalIntegrable _ _) h)

def peak (l x : ℝ) := l * Real.exp (-2*l*x)
def window (l d R x : ℝ) := (1-x/R) * Real.cos (l*d*x)

/-- Montgomery (1973), theorem after (1), used only in integrated absolute
error on the positive half band. The classical theorem itself is external. -/
def SmallSupport : Prop :=
  ∀ R : ℝ, 0 < R → R ≤ 1/2 →
    Tendsto (fun T => ∫ x in (0:ℝ)..R, |formFactor T x - (peak (Real.log T) x + x)|)
      atTop (𝓝 0)

private theorem peak_est {l R : ℝ} (hl : 0 < l) (hr : 0 < R) (d : ℝ) :
    |(∫ x in (0:ℝ)..R, window l d R x * peak l x) - weight d / 2| ≤
      ((2 + |d|)/(4+d^2)/R) * (1/(2*l)) := by
  let A (x : ℝ) := Real.exp (-2*l*x) *
    ((-2*Real.cos (l*d*x) + d*Real.sin (l*d*x))/(4+d^2))
  let B (x : ℝ) := (1-x/R) * A x
  let C := (2 + |d|)/(4+d^2)/R
  let f (x : ℝ) := window l d R x * peak l x
  have hd : 0 < 4 + d^2 := by positivity
  have ha (x : ℝ) : HasDerivAt A (Real.cos (l*d*x) * peak l x) x := by
    have hu : HasDerivAt (fun y => l*d*y) (l*d) x := by
      simpa using (hasDerivAt_id x).const_mul (l*d)
    have hv : HasDerivAt (fun y => -2*l*y) (-2*l) x := by
      simpa using (hasDerivAt_id x).const_mul (-2*l)
    have h := hv.exp.mul (((hu.cos.const_mul (-2)).add (hu.sin.const_mul d)).div_const (4+d^2))
    unfold A peak
    convert h using 1 <;> first | rfl | (simp only [Pi.add_apply]; field_simp; ring)
  have hg (x : ℝ) : HasDerivAt B (f x - A x / R) x := by
    have h := (((hasDerivAt_id x).div_const R).const_sub 1).mul (ha x)
    unfold B f window
    convert h using 1 <;> first | rfl | (simp only [id_eq]; ring)
  have he (x : ℝ) : HasDerivAt (fun y => -Real.exp (-2*l*y)/(2*l)) (Real.exp (-2*l*x)) x := by
    have hv : HasDerivAt (fun y => -2*l*y) (-2*l) x := by
      simpa using (hasDerivAt_id x).const_mul (-2*l)
    convert hv.exp.neg.div_const (2*l) using 1 <;> first | rfl | field_simp
  have hf : Continuous f := by unfold f window peak; fun_prop
  have hc : Continuous A := by unfold A; fun_prop
  have h := bound_diff hr.le hf (hg := (hf.sub (hc.div_const R)))
    (b := fun x => C * Real.exp (-2*l*x)) (by fun_prop) (by
      intro x _
      change |f x - (f x - A x / R)| ≤ _
      rw [sub_sub_cancel, abs_div, abs_of_pos hr]
      unfold A C
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_of_pos hd]
      have hh := abs_add_le (-2*Real.cos (l*d*x)) (d*Real.sin (l*d*x))
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
      have hx := Real.abs_cos_le_one (l*d*x)
      have hy := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (l*d*x)) (abs_nonneg d)
      have hz : |-2*Real.cos (l*d*x) + d*Real.sin (l*d*x)| ≤ 2 + |d| := by linarith
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hz hd.le) (Real.exp_pos _).le) hr.le).trans_eq
        (by ring))
  change |(∫ x in (0:ℝ)..R, f x) - (∫ x in (0:ℝ)..R, f x - A x / R)| ≤ _ at h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hg x)
    ((hf.sub (hc.div_const R)).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => he x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)] at h
  rw [show B R - B 0 = weight d / 2 by simp [B,A,weight,hr.ne']; ring] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (show 0 ≤ C by unfold C; positivity))
  simp only [mul_zero, Real.exp_zero, neg_div, sub_neg_eq_add]
  exact add_le_of_nonpos_left (neg_nonpos.mpr (by positivity))

private theorem ramp_est {l R d : ℝ} (hl : 0 < l) (hr : 0 < R) (hd : d ≠ 0) :
    |∫ x in (0:ℝ)..R, window l d R x * x| ≤ R * (1 / (l * |d|)) := by
  let f (x : ℝ) := window l d R x * x
  let A (x : ℝ) := (1 - 2*x/R) * Real.sin (l*d*x) / (l*d)
  let B (x : ℝ) := (1-x/R) * x * Real.sin (l*d*x) / (l*d)
  have hg (x : ℝ) : HasDerivAt B (f x + A x) x := by
    have hu : HasDerivAt (fun y => l*d*y) (l*d) x := by
      simpa using (hasDerivAt_id x).const_mul (l*d)
    have h := (((((hasDerivAt_id x).div_const R).const_sub 1).mul
      (hasDerivAt_id x)).mul hu.sin).div_const (l*d)
    unfold B f window A
    convert h using 1 <;> first | rfl | (simp only [Pi.mul_apply, id_eq]; field_simp; ring)
  have hf : Continuous f := by unfold f window; fun_prop
  have hc : Continuous A := by unfold A; fun_prop
  have h := bound_diff hr.le hf (hg := hf.add hc)
    (b := fun _ => 1/(l*|d|)) continuous_const (by
      intro x hx
      change |f x - (f x + A x)| ≤ _
      rw [show f x - (f x + A x) = - A x by ring, abs_neg]
      unfold A
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hl]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hx' : |1-2*x/R| ≤ 1 := by
        rw [abs_le]
        constructor <;> field_simp <;> linarith [hx.1, hx.2]
      exact (mul_le_mul hx' (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _))
  change |(∫ x in (0:ℝ)..R, f x) - (∫ x in (0:ℝ)..R, f x + A x)| ≤ _ at h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hg x)
    ((hf.add hc).intervalIntegrable _ _), intervalIntegral.integral_const] at h
  simpa [B,hr.ne',smul_eq_mul] using h

private theorem ramp_limit {R : ℝ} (hr : 0 < R) (d : ℝ) :
    Tendsto (fun T => ∫ x in (0:ℝ)..R, window (Real.log T) d R x * x)
      atTop (𝓝 (if d = 0 then R^2/6 else 0)) := by
  by_cases hd : d = 0
  · subst d
    simp only [window, mul_zero, zero_mul, Real.cos_zero, mul_one, if_true]
    let p := fun x : ℝ => x ^ 2 / 2 - x ^ 3 / (3 * R)
    have hp (x : ℝ) : HasDerivAt p ((1 - x / R) * x) x := by
      have h := (((hasDerivAt_id x).pow 2).div_const 2).sub
        (((hasDerivAt_id x).pow 3).div_const (3 * R))
      convert h using 1 <;> first | rfl | (simp only [id_eq]; field_simp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hp x)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      show p R - p 0 = R^2/6 by unfold p; field_simp; ring]
    exact tendsto_const_nhds
  rw [if_neg hd]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  have hi := tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
    (show Tendsto (fun T => R * (1 / (Real.log T * |d|))) atTop (𝓝 0) by
      simpa [one_div, mul_inv, Function.comp_def] using (hi.const_mul |d|⁻¹).const_mul R)
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
  exact ramp_est (Real.log_pos ht) hr hd

theorem tents_of_small_support (hm : SmallSupport) : TentLimit := by
  intro d R hr hr'
  let p (T x : ℝ) := peak (Real.log T) x
  let w (T x : ℝ) := window (Real.log T) d R x
  have hw (T : ℝ) : Continuous (w T) := by unfold w window; fun_prop
  have hp (T : ℝ) : Continuous (p T) := by unfold p peak; fun_prop
  have hF (T : ℝ) : Continuous (formFactor T) := by
    unfold formFactor
    simp_rw [pairSum_re_cos]
    fun_prop
  have he : Tendsto (fun T =>
      (∫ x in (0:ℝ)..R, w T x * formFactor T x) -
      (∫ x in (0:ℝ)..R, w T x * (p T x + x))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ (hm R hr hr')
    filter_upwards with T
    refine bound_diff hr.le ((hw T).mul (hF T)) ((hw T).mul ((hp T).add continuous_id))
      ((hF T).sub ((hp T).add continuous_id)).abs ?_
    intro x hx
    change |w T x * formFactor T x - w T x * (p T x + x)| ≤ |formFactor T x - (p T x + x)|
    rw [← mul_sub, abs_mul]
    apply mul_le_of_le_one_left (abs_nonneg _)
    unfold w window
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ((div_le_one hr).mpr hx.2))]
    exact mul_le_one₀ (sub_le_self _ (div_nonneg hx.1 hr.le)) (abs_nonneg _) (Real.abs_cos_le_one _)
  have hpeak : Tendsto (fun T => ∫ x in (0:ℝ)..R, w T x * p T x) atTop (𝓝 (weight d/2)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    have hi := tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
    let C := (2 + |d|)/(4+d^2)/R
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
      (show Tendsto (fun T => C * (1 / (2 * Real.log T))) atTop (𝓝 0) by
        simpa [one_div, mul_inv, Function.comp_def] using (hi.mul_const (2:ℝ)⁻¹).const_mul C)
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
    exact peak_est (Real.log_pos ht) hr d
  have hs := (he.add (hpeak.add (ramp_limit hr d))).const_mul (2/R)
  have heq (T : ℝ) : (∫ x in (0:ℝ)..R, w T x * (p T x + x)) =
      (∫ x in (0:ℝ)..R, w T x * p T x) + (∫ x in (0:ℝ)..R, w T x * x) := by
    simp_rw [mul_add]
    exact intervalIntegral.integral_add (((hw T).mul (hp T)).intervalIntegrable _ _)
      (((hw T).mul continuous_id).intervalIntegrable _ _)
  change Tendsto (fun T => 2/R * ((∫ x in (0:ℝ)..R, w T x * formFactor T x) -
    (∫ x in (0:ℝ)..R, w T x * (p T x + x)) + ((∫ x in (0:ℝ)..R, w T x * p T x) +
    (∫ x in (0:ℝ)..R, w T x * x)))) _ _ at hs
  simp only [heq, sub_add_cancel] at hs
  rw [show weight d / R + (if d = 0 then R/3 else 0) =
      2/R * (0 + (weight d/2 + if d = 0 then R^2/6 else 0)) by
    split <;> field_simp <;> ring]
  exact hs

theorem fixedShiftLimit_of_montgomery
    (montgomery : RiemannHypothesis → SmallSupport) (rh : RiemannHypothesis) :
    FixedShiftLimit :=
  fixed_of_tents (tents_of_small_support (montgomery rh))

theorem simple_iff_fixed_slack
    (montgomery : RiemannHypothesis → SmallSupport) (rh : RiemannHypothesis)
    {c : ℝ} (hc : 0 < c) (hc' : c < 2) :
    (∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1) ↔
    (∃ᶠ H in atTop, ∃ᶠ T in atTop, comparison (fun _ => 1) H T < c) := by
  rw [fixed_slack_iff (fixedShiftLimit_of_montgomery montgomery rh) hc hc', and_iff_right rh]

/-- Transfer a one-sided upper bound through any arithmetic approximation
with vanishing signed error at each fixed cutoff. -/
theorem arithmetic_iff (hl : FixedShiftLimit) (P : ℝ → ℝ → ℝ)
    (hP : ∀ H : ℝ, Tendsto (fun T => P H T - comparison (fun _ => 1) H T)
      atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) (hc' : c < 2) :
    (∃ᶠ H in atTop, ∃ᶠ T in atTop, P H T < c) ↔
      RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  constructor
  · intro h
    apply (fixed_slack_iff hl (show 0 < (c+2)/2 by linarith) (by linarith)).mp
    refine h.mono fun H hf => ?_
    have he := (hP H).eventually (lt_mem_nhds (show (c-2)/2 < 0 by linarith))
    exact (hf.and_eventually he).mono fun T ⟨ht,he'⟩ => by linarith
  · intro h
    have hf := (fixed_slack_iff hl (half_pos hc) (by linarith)).mpr h
    refine hf.mono fun H ht => ?_
    have he := (hP H).eventually (gt_mem_nhds (half_pos hc))
    exact (ht.and_eventually he).mono fun T ⟨ht',he'⟩ => by linarith

end RiemannResearch.Analysis.WeightedHorizontalMultiplicity
