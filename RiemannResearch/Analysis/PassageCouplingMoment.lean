/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Weak convergence from the compact error in the Brownian passage coupling

For each row number the coupling may be different. Its second marginal is the
fixed target law. The stretched exponential moment from Dauvergne–Ortmann–Virág
Theorem 1.3 gives weak convergence of the first marginal. The statement uses
the metric on the field space, which is the compact sup metric for continuous
fields. See https://arxiv.org/pdf/1812.00309#page=3 .
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology NNReal
namespace RiemannResearch.Analysis.PassageCouplingMoment

/-- In the paper's notation the exponential base is exp(rate). -/
def weight (rate r : ℝ) : ℝ := Real.exp (rate * r^(3/2:ℝ))

theorem weight_mono {rate r s : ℝ} (hrate : 0 ≤ rate) (hr : 0 ≤ r) (hrs : r ≤ s) :
    weight rate r ≤ weight rate s := Real.exp_le_exp.mpr
  (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr hrs (by norm_num)) hrate)

theorem weight_ge_one {rate r : ℝ} (hrate : 0 ≤ rate) (hr : 0 ≤ r) : 1 ≤ weight rate r :=
  Real.one_le_exp (mul_nonneg hrate (Real.rpow_nonneg hr _))

theorem weight_gt_one {rate δ : ℝ} (hrate : 0 < rate) (hδ : 0 < δ) : 1 < weight rate δ :=
  Real.one_lt_exp_iff.mpr (mul_pos hrate (Real.rpow_pos_of_pos hδ _))

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- Finite coupling comparison. The denominator is positive for every
strictly positive test threshold. -/
theorem integral_test_gap (e : E) (q : ProbabilityMeasure (E × E))
    {rate δ : ℝ} (hrate : 0 < rate) (hδ : 0 < δ)
    (hI : Integrable (fun z : E × E => weight rate (dist z.1 z.2)) (q : Measure (E × E)))
    (f : E → ℝ) {L : ℝ≥0} (hL : LipschitzWith L f) {M : ℝ}
    (hM : ∀ x y, dist (f x) (f y) ≤ M) :
    |(∫ z : E × E, f z.1 ∂(q : Measure (E × E))) -
      ∫ z : E × E, f z.2 ∂(q : Measure (E × E))| ≤
      (L:ℝ)*δ + M/(weight rate δ-1) *
        ((∫ z : E × E, weight rate (dist z.1 z.2) ∂(q : Measure (E × E)))-1) := by
  let μ : Measure (E × E) := q
  let w (z : E × E) := weight rate (dist z.1 z.2)
  have hD := sub_pos.mpr (weight_gt_one hrate hδ)
  have hM0 : 0 ≤ M := dist_nonneg.trans (hM e e)
  let c := M/(weight rate δ-1)
  have hc : 0 ≤ c := div_nonneg hM0 hD.le
  have hconst : c * (weight rate δ-1) = M := div_mul_cancel₀ M hD.ne'
  have hi (g : E × E → E) (hg : Measurable g) : Integrable (fun z => f (g z)) μ := by
    apply (integrable_const (M + |f e|)).mono'
      (hL.continuous.measurable.comp hg).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs]
    calc
      |f (g z)| = |(f (g z)-f e)+f e| := by rw [sub_add_cancel]
      _ ≤ |f (g z)-f e| + |f e| := abs_add_le _ _
      _ ≤ M + |f e| := add_le_add (by simpa only [Real.dist_eq] using hM (g z) e) le_rfl
  have h₁ := hi Prod.fst measurable_fst
  have h₂ := hi Prod.snd measurable_snd
  have hb (z : E × E) : |f z.1 - f z.2| ≤ (L:ℝ)*δ + c*(w z-1) := by
    by_cases hd : dist z.1 z.2 ≤ δ
    · have h : |f z.1-f z.2| ≤ (L:ℝ)*δ :=
        (by simpa only [Real.dist_eq] using hL.dist_le_mul z.1 z.2 :
          |f z.1-f z.2| ≤ (L:ℝ)*dist z.1 z.2).trans (mul_le_mul_of_nonneg_left hd L.coe_nonneg)
      exact h.trans (le_add_of_nonneg_right (mul_nonneg hc (sub_nonneg.mpr
        (weight_ge_one hrate.le dist_nonneg))))
    · have hg := mul_le_mul_of_nonneg_left
        (sub_le_sub_right (weight_mono hrate.le hδ.le (le_of_not_ge hd)) 1) hc
      have h := hM z.1 z.2
      rw [Real.dist_eq] at h
      exact h.trans (hconst.symm.le.trans (hg.trans (le_add_of_nonneg_left
        (mul_nonneg L.coe_nonneg hδ.le))))
  have hwi : Integrable w μ := hI
  have hdif : Integrable (fun z => c * (w z - 1)) μ :=
    (hwi.sub (integrable_const (1 : ℝ))).const_mul c
  change |(∫ z, f z.1 ∂μ) - ∫ z, f z.2 ∂μ| ≤ (L:ℝ)*δ + c*((∫ z, w z ∂μ)-1)
  rw [← integral_sub h₁ h₂]
  calc
    _ ≤ ∫ z, |f z.1-f z.2| ∂μ := by simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ:=μ) (fun z : E × E => f z.1-f z.2)
    _ ≤ ∫ z, (L:ℝ)*δ + c*(w z-1) ∂μ :=
      integral_mono_ae (h₁.sub h₂).abs ((integrable_const _).add hdif) (ae_of_all _ hb)
    _ = _ := by
      rw [integral_add (integrable_const ((L : ℝ) * δ)) hdif, integral_const_mul c (fun z => w z - 1),
        integral_sub hwi (integrable_const (1 : ℝ))]
      simp [μ]

/-- It suffices to couple the marginals separately for each row number. -/
theorem tendsto_of_coupled_weight (e : E)
    (laws : ℕ → ProbabilityMeasure E) (target : ProbabilityMeasure E)
    (q : ℕ → ProbabilityMeasure (E × E)) {rate : ℝ} (hrate : 0 < rate)
    (hmarg : ∀ᶠ n : ℕ in atTop,
      (laws n : Measure E) = (q n : Measure (E × E)).map Prod.fst ∧
      (target : Measure E) = (q n : Measure (E × E)).map Prod.snd)
    (hi : ∀ᶠ n : ℕ in atTop, Integrable (fun z : E × E => weight rate (dist z.1 z.2))
      (q n : Measure (E × E)))
    (hmom : Tendsto (fun n => ∫ z : E × E, weight rate (dist z.1 z.2)
      ∂(q n : Measure (E × E))) atTop (𝓝 1)) :
    Tendsto laws atTop (𝓝 target) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨M,hM⟩ ⟨L,hL⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (2*((L:ℝ)+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsm : (L:ℝ)*δ < ε := by
    have he : 2*((L:ℝ)+1)*δ = ε := by
      dsimp [δ]
      field_simp [show (L:ℝ)+1 ≠ 0 by positivity]
    nlinarith only [he,hδ,mul_nonneg L.coe_nonneg hδ.le]
  have ht := (hmom.sub_const 1).const_mul (M/(weight rate δ-1))
  simp only [sub_self,mul_zero] at ht
  filter_upwards [hi,hmarg,ht.eventually_lt_const (sub_pos.mpr hsm)] with n hi hmar hsmall
  rw [Real.dist_eq,hmar.1,hmar.2,integral_map measurable_fst.aemeasurable hL.continuous.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hL.continuous.aestronglyMeasurable]
  have h := integral_test_gap e (q n) hrate hδ hi f hL hM
  exact h.trans_lt (by linarith only [hsmall])

end RiemannResearch.Analysis.PassageCouplingMoment
