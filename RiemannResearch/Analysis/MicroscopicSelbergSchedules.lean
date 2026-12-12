import RiemannResearch.Analysis.MicroscopicSelbergRates
import RiemannResearch.Analysis.MicroscopicSelbergTrimmed
import RiemannResearch.Analysis.MicroscopicSelbergDiagonal
import RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
import RiemannResearch.Analysis.MontgomeryArgumentWindowVariance
import RiemannResearch.Analysis.SelbergPrimeCubeIncrement

/-! # Admissible Selberg cutoffs and optimization

The comparison holds simultaneously for all widths in any sublogarithmic
range. The minimization is for the explicit uniform bound, not the unknown
signed error. Source: user-provided schedule and optimization question.
-/
noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
open ActualZeroOrdinate ActualZeroDiscrepancy MontgomeryPositiveGap

/-- No regularity or monotonicity is imposed on Y. -/
structure AdmissibleCutoff (Y : ℝ → ℝ) : Prop where
  pos : ∀ᶠ T in atTop, 0 < Y T
  sublinear : Tendsto (fun T => Y T / T) atTop (𝓝 0)
  scale : Tendsto (fun T => Real.log (Y T) / Real.log T) atTop (𝓝 1)

theorem AdmissibleCutoff.range {Y : ℝ → ℝ} (h : AdmissibleCutoff Y) :
    ∀ᶠ T : ℝ in atTop, 1 < Y T ∧ Y T ≤ T ∧ 1/2 ≤ Real.log (Y T) / Real.log T := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), h.pos,
    h.sublinear.eventually (gt_mem_nhds zero_lt_one),
    h.scale.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with T ht hy hu hr
  refine ⟨?_, (div_lt_one (zero_lt_one.trans ht)).mp hu |>.le, hr.le⟩
  have hp := (lt_div_iff₀ (Real.log_pos ht)).mp hr
  have hL : 0 < Real.log (Y T) := lt_trans (by have := Real.log_pos ht; positivity) hp
  by_contra! hle
  exact hL.not_ge (Real.log_nonpos hy.le hle)

theorem trimmed_admissible : AdmissibleCutoff trimmed := by
  exact ⟨trimmed_atTop.eventually (eventually_gt_atTop 0), trimmed_sublinear, trimmed_scale⟩

theorem AdmissibleCutoff.const_mul {Y : ℝ → ℝ} (h : AdmissibleCutoff Y) {c : ℝ}
    (hc : 0 < c) : AdmissibleCutoff (fun T => c * Y T) := by
  refine ⟨h.pos.mono fun _ hy => mul_pos hc hy, ?_, ?_⟩
  · simpa only [mul_div_assoc, mul_zero] using h.sublinear.const_mul c
  · have hl := (Real.tendsto_log_atTop.const_div_atTop (Real.log c)).add h.scale
    rw [zero_add] at hl
    apply hl.congr'
    filter_upwards [h.pos] with T hy
    rw [Real.log_mul hc.ne' hy.ne', add_div]

def logPowerCutoff (a T : ℝ) : ℝ := T / (Real.log T)^a

theorem logPowerCutoff_ratio {T : ℝ} (hT : 1 < T) (a : ℝ) :
    logPowerCutoff a T / T = 1 / (Real.log T)^a := by
  have ht := zero_lt_one.trans hT
  have hl := Real.log_pos hT
  unfold logPowerCutoff
  field_simp

theorem logPowerCutoff_band {T : ℝ} (hT : 1 < T) (a : ℝ) :
    1 - Real.log (logPowerCutoff a T) / Real.log T =
      a * (Real.log (Real.log T) / Real.log T) := by
  have ht := zero_lt_one.trans hT
  have hl := Real.log_pos hT
  rw [logPowerCutoff, Real.log_div ht.ne' (by positivity), Real.log_rpow hl,
    sub_div, div_self hl.ne']
  ring

theorem logPowerCutoff_admissible {a : ℝ} (ha : 0 < a) :
    AdmissibleCutoff (logPowerCutoff a) := by
  constructor
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
    exact div_pos (zero_lt_one.trans ht) (Real.rpow_pos_of_pos (Real.log_pos ht) _)
  · have he := (tendsto_rpow_atTop ha).comp Real.tendsto_log_atTop
    apply (he.const_div_atTop 1).congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
    exact (logPowerCutoff_ratio ht a).symm
  · have h0 := trimmed_scale.const_sub 1
    rw [sub_self] at h0
    have hl := (h0.const_mul a).const_sub 1
    rw [mul_zero, sub_zero] at hl
    apply hl.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
    have h1 := logPowerCutoff_band ht 1
    rw [logPowerCutoff, Real.rpow_one, one_mul] at h1
    unfold trimmed
    rw [h1]
    linarith only [logPowerCutoff_band ht a]

/-- Both rates use the same height threshold for every q and exponent
whose actual cutoff is in range. -/
theorem logPowerCutoff_errors :
    ∃ K > (0 : ℝ), ∀ᶠ T : ℝ in atTop, ∀ a : ℝ, 1 ≤ logPowerCutoff a T →
      logPowerCutoff a T ≤ T → ∀ q : ℝ,
      cutoffLandauAbs T (logPowerCutoff a T) q ≤ 4 * Real.pi * K * q^2 / (Real.log T)^a ∧
      |incrementCovariance T (shift T q) (polynomial (primeCutoff (logPowerCutoff a T)))
          (polynomial (primeCutoff (logPowerCutoff a T))) -
        primeDiagonal T (shift T q) (primeCutoff (logPowerCutoff a T))| ≤
          104 * (Real.log 4 + 4) * q^2 / (Real.log T)^(a+1) := by
  obtain ⟨K,hK,h⟩ := cutoff_landau_bounds
  refine ⟨K,hK,?_⟩
  filter_upwards [h,eventually_gt_atTop (1 : ℝ)] with T hb hT
  intro a hY hYT q
  have hl := Real.log_pos hT
  constructor
  · apply (hb _ (zero_le_one.trans hY) (by linarith) q).1.trans_eq
    rw [logPowerCutoff_ratio hT]
    ring
  · apply (prime_increment_error_scaled hT hY hYT q).trans_eq
    rw [logPowerCutoff_ratio hT, Real.rpow_add hl, Real.rpow_one]
    ring

/-- Exact optimizer of this upper bound, up to the constants in it. -/
def optimalCutoff (A T : ℝ) : ℝ := (4 / Real.pi^2 / A) * trimmed T

theorem optimalCutoff_admissible {A : ℝ} (hA : 0 < A) :
    AdmissibleCutoff (optimalCutoff A) :=
  trimmed_admissible.const_mul (by positivity : 0 < 4 / Real.pi^2 / A)

theorem optimalCutoff_minimizes {A T Y : ℝ} (hA : 0 < A) (hT : 1 < T) (hY : 0 < Y) :
    cutoffLoss A T (optimalCutoff A T) ≤ cutoffLoss A T Y := by
  have ht := zero_lt_one.trans hT
  have hL := Real.log_pos hT
  let X := optimalCutoff A T
  have hx : 0 < X := by unfold X optimalCutoff trimmed; positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hY hx)
  rw [Real.log_div hY.ne' hx.ne'] at h
  have he : A * (X/T) = 4 / Real.pi^2 / Real.log T := by
    unfold X optimalCutoff trimmed
    field_simp
  have hf : A * (Y/T) = (4 / Real.pi^2 / Real.log T) * (Y / X) := by
    rw [← he]
    field_simp
  change cutoffLoss A T X ≤ _
  unfold cutoffLoss
  rw [he, hf]
  have hi := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4 / Real.pi^2 / Real.log T)
  simp only [div_eq_mul_inv] at hi ⊢
  linarith only [hi]

private theorem log_pow_over_sqrt (n : ℕ) :
    Tendsto (fun T : ℝ => Real.log T ^ n / Real.sqrt T) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (Real.tendsto_log_atTop.comp Real.tendsto_sqrt_atTop)).const_mul ((2:ℝ)^n)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
  simp only [Function.comp_apply]
  rw [Real.exp_neg, Real.exp_log (Real.sqrt_pos.mpr ht), Real.log_sqrt ht.le,
    ← mul_assoc, ← mul_pow, show 2 * (Real.log T / 2) = Real.log T by ring, ← div_eq_mul_inv]

theorem widthLoss_tendsto (D K C : ℝ) {Q : ℝ → ℝ}
    (hQ : Tendsto (fun T => Q T / Real.log T) atTop (𝓝 0)) :
    Tendsto (fun T => widthLoss D K C T (Q T)) atTop (𝓝 0) := by
  have hn (n : ℕ) (h : n ≠ 0) :
      Tendsto (fun T => (Q T)^n / Real.sqrt T) atTop (𝓝 0) := by
    have he := (hQ.pow n).mul (log_pow_over_sqrt n)
    rw [zero_pow h, mul_zero] at he
    apply he.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
    have hl := Real.log_pos ht
    rw [div_pow, ← mul_div_assoc, div_mul_cancel₀ _ (pow_ne_zero n hl.ne')]
  have he := (((hn 1 (by decide)).const_mul D).const_mul 2).add
    ((hn 2 (by decide)).const_mul (8 * Real.pi * K))
  simpa only [widthLoss, pow_one, ← mul_div_assoc, zero_pow (by decide : 2 ≠ 0),
    mul_zero, add_zero] using he.add ((hQ.pow 2).const_mul C)

theorem AdmissibleCutoff.loss_tendsto {Y : ℝ → ℝ} (h : AdmissibleCutoff Y) (A : ℝ) :
    Tendsto (fun T => cutoffLoss A T (Y T)) atTop (𝓝 0) := by
  simpa only [cutoffLoss, mul_zero, sub_self, add_zero] using
    (h.sublinear.const_mul A).add ((h.scale.const_sub 1).const_mul (4 / Real.pi^2))

/-- One threshold in T for every real width up to Q(T) = o(log T).
There is no lower cutoff on the widths. The estimate is absolute. -/
theorem admissible_comparison_uniform {Y Q : ℝ → ℝ} (hy : AdmissibleCutoff Y)
    (hQ : Tendsto (fun T => Q T / Real.log T) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 < q → q ≤ Q T →
      |pureArgumentWidthMoment T q - (lowVariance q + cutoffTrace T (Y T) q)| < ε := by
  obtain ⟨D,hD,K,hK,C,hC,A,_,δ,hδ,hb⟩ := comparison_uniform
  have he := (widthLoss_tendsto D K C hQ).add (hy.loss_tendsto A)
  rw [add_zero] at he
  have hs : Tendsto (fun T => shift T (Q T)) atTop (𝓝 0) := by
    have ht := hQ.mul_const (2*Real.pi)
    rw [zero_mul] at ht
    apply ht.congr'
    filter_upwards with T
    rw [shift, div_div_eq_mul_div]
    ring
  filter_upwards [hy.range,hb,he.eventually (gt_mem_nhds hε),
    hs.eventually (gt_mem_nhds hδ),eventually_gt_atTop (1 : ℝ)] with T hY h hi hd ht
  intro q hq hqQ
  have hl := Real.log_pos ht
  have hs' : shift T q ≤ shift T (Q T) :=
    div_le_div_of_nonneg_right hqQ (by positivity : 0 ≤ Real.log T / (2 * Real.pi))
  apply (h _ hY.1 hY.2.1 hY.2.2 q hq (hs'.trans hd.le)).trans_lt
  apply lt_of_le_of_lt _ hi
  refine add_le_add ?_ le_rfl
  unfold widthLoss
  gcongr

/-- Specialization to a fixed real width. -/
theorem admissible_comparison {Y : ℝ → ℝ} (hy : AdmissibleCutoff Y)
    {q : ℝ} (hq : 0 < q) :
    Tendsto (fun T => pureArgumentWidthMoment T q - (lowVariance q + cutoffTrace T (Y T) q))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [admissible_comparison_uniform (Q := fun _ => q) hy
    (Real.tendsto_log_atTop.const_div_atTop q) hε] with T h
  rw [Real.dist_eq, sub_zero]
  exact h q hq le_rfl

/-- Cutoff changes are negligible even on moving sublogarithmic ranges. -/
theorem cutoff_stability {Y Z Q : ℝ → ℝ} (hy : AdmissibleCutoff Y)
    (hz : AdmissibleCutoff Z) (hQ : Tendsto (fun T => Q T / Real.log T) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 < q → q ≤ Q T →
      |cutoffTrace T (Y T) q - cutoffTrace T (Z T) q| < ε := by
  filter_upwards [admissible_comparison_uniform hy hQ (half_pos hε),
    admissible_comparison_uniform hz hQ (half_pos hε)] with T h1 h2
  intro q hq h
  obtain ⟨a,b⟩ := abs_lt.mp (h1 q hq h)
  obtain ⟨c,d⟩ := abs_lt.mp (h2 q hq h)
  rw [abs_lt]
  constructor <;> linarith only [a,b,c,d]

theorem cutoff_sub_trimmed {Y : ℝ → ℝ} (hy : AdmissibleCutoff Y) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun T => cutoffTrace T (Y T) q - trimmedTrace T q) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [cutoff_stability (Q := fun _ => q) hy trimmed_admissible
    (Real.tendsto_log_atTop.const_div_atTop q) hε] with T h
  rw [Real.dist_eq, sub_zero]
  exact h q hq le_rfl

/--
info: 'RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace.admissible_comparison_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms admissible_comparison_uniform

/--
info: 'RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace.optimalCutoff_minimizes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms optimalCutoff_minimizes

/--
info: 'RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace.logPowerCutoff_errors' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logPowerCutoff_errors

end RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
