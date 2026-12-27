/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergEdge
import RiemannResearch.Analysis.QuadraticSelbergChart
import RiemannResearch.Analysis.QuadraticSelbergCauchy
import RiemannResearch.Analysis.PositiveLaplaceContinuation
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# The outer endpoint is a singularity

The existence of a right-hand germ would make the positive moment
series summable at a strictly positive argument. Mass arbitrarily near
the endpoint makes even the term test fail at every such argument.
There is no atom hypothesis or rate of concentration.
-/

noncomputable section
open Filter Set MeasureTheory Metric
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

open RiemannResearch.Analysis.PositiveLaplace
variable {B : ℝ}
local notation "K" => Set.Icc (-B) B

theorem edgeMoment_nonneg (μ : Measure (Set.Icc (-B) B))
    (n : ℕ) : 0 ≤ edgeMoment μ n :=
  integral_nonneg fun x => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _

private theorem edge_term_le (μ : Measure (Set.Icc (-B) B)) [IsProbabilityMeasure μ]
    (hB : 0 < B) {w : ℂ} {s : ℝ} (hw : w.re ≤ s) (n : ℕ) :
    ‖PositiveLaplace.term (edgeMoment μ n) (edgeRate n) w‖ ≤ (Real.exp s ^ 2) ^ n := by
  have hm : edgeMoment μ n ≤ 1 := by
    apply le_trans (b := ∫ _ : K, (1 : ℝ) ∂μ)
    · refine integral_mono_of_nonneg
        (Eventually.of_forall fun x => ?_) (integrable_const _) (Eventually.of_forall fun x => ?_)
      · change 0 ≤ ((x : ℝ) / B) ^ (2*n)
        rw [pow_mul]
        exact pow_nonneg (sq_nonneg _) _
      · change ((x : ℝ) / B) ^ (2*n) ≤ 1
        apply le_trans (le_abs_self _)
        rw [abs_pow, abs_div, abs_of_pos hB]
        exact pow_le_one₀ (by positivity) ((div_le_one hB).mpr (abs_le.mpr x.property))
    · simp
  rw [PositiveLaplace.term, edgeRate, Complex.ofReal_natCast, Complex.exp_nat_mul,
    norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (edgeMoment_nonneg μ n),
    Complex.norm_exp, ← pow_mul]
  exact (mul_le_of_le_one_left (by positivity) hm).trans
    (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hw) _)

private theorem edge_uniform (μ : Measure (Set.Icc (-B) B)) [IsProbabilityMeasure μ]
    (hB : 0 < B) {s : ℝ} (hs : s < 0) {U : Set ℂ}
    {F : ℂ → ℂ} (hu : ∀ w ∈ U, w.re < s) (hi : ∀ w ∈ U, B < (edgeChart B w).im)
    (he : ∀ w ∈ U, F w = 1 - poleTransform μ (edgeChart B w)) :
    TendstoLocallyUniformlyOn (PositiveLaplace.head (edgeMoment μ) edgeRate) F atTop U := by
  have hq : Real.exp s ^ 2 < 1 :=
    pow_lt_one₀ (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr hs) (by norm_num)
  have h := tendstoUniformlyOn_tsum_nat (s := U)
    (f := fun n w => PositiveLaplace.term (edgeMoment μ n) (edgeRate n) w)
    (summable_geometric_of_lt_one (sq_nonneg _) hq)
    (fun n w hw => edge_term_le μ hB (hu w hw).le n)
  apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with n hn w hw
  rw [he w hw, ← (edge_hasSum μ hB ((hu w hw).trans hs) (hi w hw)).tsum_eq]
  exact hn w hw

private theorem summable_across (μ : Measure (Set.Icc (-B) B)) [IsProbabilityMeasure μ]
    (hB : 0 < B) (hg : RightGerm (poleTransform μ) B) :
    ∃ y : ℝ, 0 < y ∧ Summable (fun n => edgeMoment μ n * Real.exp (edgeRate n * y)) := by
  obtain ⟨G, ha, he⟩ := rightGerm_above μ hg
  let F (w : ℂ) := 1 - G (edgeChart B w)
  have h0 : edgeChart B 0 = (B : ℂ) * Complex.I := by simp [edgeChart]
  rw [← h0] at ha he
  have hF : AnalyticAt ℂ F 0 := analyticAt_const.sub (ha.comp (edgeChart_analytic B 0))
  have ht := (edgeChart_analytic B 0).continuousAt.eventually he
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp (hF.eventually_analyticAt.and ht)
  let U := ball (0 : ℂ) r ∩ {w : ℂ | w.re < -r/4} ∩ {w : ℂ | B < (edgeChart B w).im}
  have ho : IsOpen U := by
    have hc : Continuous (edgeChart B) :=
      continuous_iff_continuousAt.mpr fun w => (edgeChart_analytic B w).continuousAt
    exact (isOpen_ball.inter (isOpen_lt Complex.continuous_re continuous_const)).inter
      (isOpen_lt continuous_const (Complex.continuous_im.comp hc))
  have hball (u : ℝ) (hu : u ∈ Icc (-r/2) (r/2)) : dist (u : ℂ) 0 < r := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith only [hu.1, hu.2, hr]
  have hx : ((-r/2 : ℝ) : ℂ) ∈ U := by
    exact ⟨⟨hball _ ⟨le_rfl, by linarith⟩, show -r/2 < -r/4 by linarith⟩,
      edgeChart_above hB (by linarith)⟩
  refine ⟨r/2, by positivity, summable_of_real_continuation
    (Eventually.of_forall (edgeMoment_nonneg μ)) (fun n => by unfold edgeRate; positivity)
    (by linarith : -r/2 ≤ r/2) ho hx (F := F) ?_ (fun u hu => (hb (hball u hu)).1)⟩
  exact edge_uniform μ hB (show -r/4 < 0 by linarith) (fun w hw => hw.1.2)
    (fun w hw => hw.2) (fun w hw => congrArg (fun v => 1 - v) ((hb hw.1.1).2 hw.2))

/-- No continuation from the right at the top endpoint. -/
theorem no_rightGerm_of_moments (μ : Measure (Set.Icc (-B) B)) [IsProbabilityMeasure μ]
    (hB : 0 < B)
    (hM : ∀ b : ℝ, 0 < b → b < B → ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, c * b ^ (2*n) ≤ ∫ x, (x : ℝ) ^ (2*n) ∂μ) :
    ¬ RightGerm (poleTransform μ) B := by
  intro hg
  obtain ⟨y, hy, hs⟩ := summable_across μ hB hg
  obtain ⟨c, hc, hlow⟩ := hM (B / Real.exp y) (by positivity)
    (div_lt_self hB (Real.one_lt_exp_iff.mpr hy))
  apply hc.not_ge
  apply ge_of_tendsto hs.tendsto_atTop_zero
  refine Eventually.of_forall fun n => ?_
  rw [edgeMoment, edgeRate, Real.exp_nat_mul]
  simp_rw [div_pow]
  rw [integral_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity),
    ← div_le_iff₀ (by positivity), mul_div_assoc]
  simpa only [div_pow] using hlow n

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.edgeMoment_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edgeMoment_nonneg

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.no_rightGerm_of_moments'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_rightGerm_of_moments

end RiemannResearch.Analysis.QuadraticSelbergWindow
