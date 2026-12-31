import RiemannResearch.Analysis.MellinSampleRows
import RiemannResearch.Analysis.MellinSampleCrossing
import RiemannResearch.Analysis.MellinSampleRigidity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From pointwise grid bounds to one-sided length

Average only the positive excess over a fixed bound. Its integral tends
to zero even when the starting index depends on the phase. An incomplete
row at the right endpoint costs at most two mesh lengths.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.MellinSampleRows
open MellinSampleCrossing UnitProbe.MellinSampling

def GridBound (d : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) d), ∀ᶠ n : ℕ in atTop,
    |row d F n x| / (4*(n:ℝ)) ≤ 0.000000377192

theorem mesh_sign {F : ℝ → ℝ} (hf : Measurable F) (hev : ∀ t, F (-t) = F t)
    {d : ℝ} (hd : 0 < d) (hb : GridBound d F) :
    ∀ᶠ n : ℕ in atTop, -(∫ t in (0:ℝ)..(2*n*d), signTest (F t)) ≤
      0.000000377194 * (2*n*d) := by
  let μ := volume.restrict (Ioc (0:ℝ) d)
  let e := fun (n : ℕ) (x : ℝ) => max (|row d F n x| / (4*(n:ℝ)) - 0.000000377192) 0
  have hm (n : ℕ) : Measurable (e n) :=
    (((row_measurable d hf n).abs.div_const _).sub_const _).max measurable_const
  have hi : Integrable (fun _ => (1:ℝ)) μ := integrableOn_const (by simp)
  have hdom (n : ℕ) : ∀ᵐ x ∂μ, ‖e n x‖ ≤ 1 := by
    apply ae_of_all
    intro x
    have hq : |row d F n x| / (4*(n:ℝ)) ≤ 1 := by
      by_cases h : n = 0
      · simp [h]
      rw [div_le_iff₀ (by positivity : (0:ℝ) < 4*n), one_mul]
      exact row_bound d F n x
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ e n x from le_max_right _ _)]
    exact max_le (by linarith) (by norm_num)
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => e n x) atTop (𝓝 0) := by
    filter_upwards [hb] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hx] with n hn
    exact (max_eq_right (sub_nonpos.mpr hn)).symm
  have hl := tendsto_integral_filter_of_dominated_convergence (F := e)
    (f := fun _ => (0:ℝ)) (μ := μ) (l := atTop)
    (fun _ => (1:ℝ)) (Eventually.of_forall fun n => (hm n).aestronglyMeasurable)
    (Eventually.of_forall hdom) hi ht
  simp only [integral_zero] at hl
  filter_upwards [hl.eventually (gt_mem_nhds
    (by positivity : (0:ℝ) < 0.000000000002*d)), eventually_gt_atTop (0:ℕ)] with n h hn
  change (∫ x, e n x ∂μ) < _ at h
  have hn' : (0:ℝ) < 4*n := by positivity
  have hc : Integrable (fun _ => (0.000000377192:ℝ)) μ := integrableOn_const (by simp)
  have he : Integrable (e n) μ := hi.mono' (hm n).aestronglyMeasurable (hdom n)
  have hr : Integrable (row d F n) μ := by
    have hconst : Integrable (fun _ => 4*(n:ℝ)) μ := integrableOn_const (by simp)
    refine hconst.mono' (row_measurable d hf n).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    exact row_bound d F n x
  have hle : (∫ x, -row d F n x ∂μ) ≤
      ∫ x, (e n x + 0.000000377192) * (4*(n:ℝ)) ∂μ := by
    apply integral_mono hr.neg ((he.add hc).mul_const _)
    intro x
    apply (neg_le_abs _).trans
    exact (div_le_iff₀ hn').mp (sub_le_iff_le_add.mp (le_max_left _ _))
  rw [integral_neg,integral_mul_const,integral_add he hc] at hle
  have heq : (∫ x, (0.000000377192:ℝ) ∂μ) = d * 0.000000377192 := by
    unfold μ
    rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hd.le, smul_eq_mul]
  rw [heq, show (∫ x, row d F n x ∂μ) = _ from average_row hf hev hd n] at hle
  linarith only [hle,mul_lt_mul_of_pos_right h hn']

theorem length_lower {F : ℝ → ℝ} (hf : Measurable F) (hev : ∀ t, F (-t) = F t)
    {d : ℝ} (hd : 0 < d) (hb : GridBound d F) :
    ∀ᶠ R : ℝ in atTop, 0.499999811402 ≤ lengthRatio F R := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (mesh_sign hf hev hd hb)
  have h2 : 0 < 2*d := by positivity
  filter_upwards [eventually_ge_atTop ((N:ℝ)*(2*d)),
    eventually_ge_atTop (2000000000000*d), eventually_gt_atTop (0:ℝ)] with R hn hr hR
  let n := ⌊R/(2*d)⌋₊
  have hn' : N ≤ n := Nat.le_floor ((le_div_iff₀ h2).mpr hn)
  let r := 2*(n:ℝ)*d
  have hle : r ≤ R := by
    have h : (n:ℝ) ≤ R/(2*d) := Nat.floor_le (by positivity)
    unfold r
    linarith only [(le_div_iff₀ h2).mp h]
  have hlt : R < r + 2*d := by
    have h : R/(2*d) < (n:ℝ) + 1 := Nat.lt_floor_add_one _
    unfold r
    linarith only [(div_lt_iff₀ h2).mp h]
  have htail := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => signTest (F t)) (a := r) (b := R) (C := 1)
    (fun x _ => by rw [Real.norm_eq_abs, abs_signTest])
  rw [Real.norm_eq_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr hle)] at htail
  have hfull := intervalIntegral.integral_add_adjacent_intervals
    (sign_int hf 0 r) (sign_int hf r R)
  rw [intervalIntegral.integral_of_le hR.le, sign_integral F hf hR] at hfull
  have hrow : -(∫ t in (0:ℝ)..r, signTest (F t)) ≤ 0.000000377194 * r := hN n hn'
  unfold lengthRatio
  rw [le_div_iff₀ hR]
  linarith only [hfull, hrow, (abs_le.mp htail).1, hlt, hr, hle]

end RiemannResearch.Analysis.MellinSampleRows
