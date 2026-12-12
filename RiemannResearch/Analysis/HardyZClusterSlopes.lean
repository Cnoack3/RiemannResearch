import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Close roots of a complex-valued function of a real argument

The two endpoints use complementary Taylor weights. This controls a
whole cluster by the integral of the second derivative without a
separation constant or a real-valued Rolle theorem.
-/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace RiemannResearch.Analysis.CriticalSignDetector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {f v w : ℝ → E} {a b : ℝ}

/-- Integral remainder at an arbitrary center c, keeping the sign. -/
theorem weighted_second_identity (hf : ∀ x, HasDerivAt f (v x) x)
    (hv : ∀ x, HasDerivAt v (w x) x) (hw : Continuous w) (a b c : ℝ) :
    (∫ x in a..b, (x-c) • w x) =
      ((b-c) • v b - f b) - ((a-c) • v a - f a) := by
  have h (t : ℝ) :
      HasDerivAt (fun x => (x-c) • v x - f x) ((t-c) • w t) t := by
    have ht := (((hasDerivAt_id' t).sub_const c).smul (hv t)).sub (hf t)
    simp only [one_smul, add_sub_cancel_right] at ht
    exact ht
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((show Continuous (fun x => (x-c) • w x) from
      (continuous_id.sub continuous_const).smul hw).intervalIntegrable a b)

theorem endpoint_slopes_le (hf : ∀ x, HasDerivAt f (v x) x)
    (hv : ∀ x, HasDerivAt v (w x) x) (hw : Continuous w)
    (hab : a < b) (ha : f a = 0) (hb : f b = 0) :
    ‖v a‖ + ‖v b‖ ≤ ∫ t in a..b, ‖w t‖ := by
  have hi (c : ℝ) : Continuous (fun x => ‖(x-c) • w x‖) :=
    ((continuous_id.sub continuous_const).smul hw).norm
  have h₁ := intervalIntegral.norm_integral_le_integral_norm
    (μ := volume) (f := fun x => (x-b) • w x) hab.le
  have h₂ := intervalIntegral.norm_integral_le_integral_norm
    (μ := volume) (f := fun x => (x-a) • w x) hab.le
  rw [weighted_second_identity hf hv hw, ha, hb, sub_self, zero_smul,
    sub_zero, sub_zero, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hab.le), neg_sub] at h₁
  rw [weighted_second_identity hf hv hw, ha, hb, sub_self, zero_smul,
    sub_zero, sub_zero, sub_zero, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hab.le)] at h₂
  have h := add_le_add h₁ h₂
  rw [← mul_add, ← intervalIntegral.integral_add ((hi b).intervalIntegrable _ _)
    ((hi a).intervalIntegrable _ _)] at h
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  refine h.trans_eq ?_
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hab.le] at ht
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ht.2),
    abs_of_nonneg (sub_nonneg.mpr ht.1)]
  ring

/-- Sum across any ordered cluster of at least two roots. The first
and last slope each occur once in the adjacent-pair estimate. -/
theorem cluster_slopes_le (hf : ∀ x, HasDerivAt f (v x) x)
    (hv : ∀ x, HasDerivAt v (w x) x) (hw : Continuous w)
    (t : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n)
    (ht : ∀ i < n, t i < t (i + 1)) (hz : ∀ i ≤ n, f (t i) = 0) :
    (∑ i ∈ Finset.range (n+1), ‖v (t i)‖) ≤ ∫ u in t 0..t n, ‖w u‖ := by
  induction n with
  | zero => omega
  | succ n ih =>
    have he := endpoint_slopes_le hf hv hw (ht n (by omega))
      (hz n (by omega)) (hz (n+1) le_rfl)
    by_cases h : n = 0
    · subst n
      simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] using he
    · have hh := ih (by omega) (fun i hi => ht i (by omega)) (fun i hi => hz i (by omega))
      rw [Finset.sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals
        (hw.norm.intervalIntegrable (t 0) (t n)) (hw.norm.intervalIntegrable (t n) (t (n+1)))]
      exact add_le_add hh ((le_add_of_nonneg_left (norm_nonneg _)).trans he)

/-- Taylor approximation for the norm, valid also when the weight vanishes. -/
theorem right_linear_error (hf : ∀ x, HasDerivAt f (v x) x)
    (hv : ∀ x, HasDerivAt v (w x) x) (hw : Continuous w)
    (hab : a ≤ b) (ha : f a = 0) :
    |‖f b‖ - (b-a) * ‖v a‖| ≤ (b-a) * ∫ t in a..b, ‖w t‖ := by
  have hi : Continuous (fun x => ‖(x-b) • w x‖) :=
    ((continuous_id.sub continuous_const).smul hw).norm
  have he := weighted_second_identity hf hv hw a b b
  rw [sub_self, zero_smul, ha, sub_zero, zero_sub, ← neg_sub b a, neg_smul,
    neg_sub_neg] at he
  calc
    _ = |‖(b-a) • v a‖ - ‖f b‖| := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab), abs_sub_comm]
    _ ≤ ‖(b-a) • v a - f b‖ := abs_norm_sub_norm_le _ _
    _ = ‖∫ x in a..b, (x-b) • w x‖ := by rw [he]
    _ ≤ ∫ x in a..b, ‖(x-b) • w x‖ := intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ _ := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hab (hi.intervalIntegrable _ _)
        ((continuous_const.mul hw.norm).intervalIntegrable _ _)
      intro x hx
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub]
      exact mul_le_mul_of_nonneg_right (sub_le_sub_left hx.1 b) (norm_nonneg _)

/-- A false sign change coming from order at least three has a second
extra power of cell length. This holds for normed-vector mollifiers too. -/
theorem triple_endpoint_le {z : ℝ → E} (hf : ∀ x, HasDerivAt f (v x) x)
    (hv : ∀ x, HasDerivAt v (w x) x) (hw : ∀ x, HasDerivAt w (z x) x)
    (hz : Continuous z) (hab : a ≤ b) (ha : f a = 0) (hv₀ : v a = 0) (hw₀ : w a = 0) :
    ‖f b‖ ≤ (b-a)^2 * ∫ t in a..b, ‖z t‖ := by
  have hc : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have h (x : ℝ) (hx : x ∈ Icc a b) :
      ‖v x‖ ≤ (b-a) * ∫ t in a..b, ‖z t‖ := by
    have he := right_linear_error hv hw hz hx.1 hv₀
    rw [hw₀, norm_zero, mul_zero, sub_zero, abs_of_nonneg (norm_nonneg _)] at he
    apply he.trans
    exact mul_le_mul (sub_le_sub hx.2 le_rfl)
      (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (Filter.Eventually.of_forall fun t => norm_nonneg (z t)) (hz.norm.intervalIntegrable _ _))
      (intervalIntegral.integral_nonneg hx.1 (fun t _ => norm_nonneg _)) (sub_nonneg.mpr hab)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hf t) (hc.intervalIntegrable a b)
  rw [ha, sub_zero] at he
  calc
    _ = ‖∫ t in a..b, v t‖ := by rw [he]
    _ ≤ ∫ t in a..b, ‖v t‖ := intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ _t in a..b, (b-a) * (∫ u in a..b, ‖z u‖) :=
      intervalIntegral.integral_mono_on hab (hc.norm.intervalIntegrable _ _)
        intervalIntegrable_const h
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, sq, mul_assoc]

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.weighted_second_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weighted_second_identity

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.endpoint_slopes_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms endpoint_slopes_le

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.cluster_slopes_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cluster_slopes_le

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.right_linear_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms right_linear_error

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.triple_endpoint_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms triple_endpoint_le

end RiemannResearch.Analysis.CriticalSignDetector
