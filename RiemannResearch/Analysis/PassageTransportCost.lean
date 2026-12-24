/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PassageCouplingMoment
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! # Transport costs of a stretched exponential coupling

Source: user-provided argument for the factorial comparison. We optimize the
linear multiplier over deterministic discrepancies and use log Jensen below
the critical exponent. The DOV input is stated in Theorem 1.3 of
https://arxiv.org/abs/1812.00309. All arguments here are implications.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal
namespace RiemannResearch.Analysis.PassageCouplingMoment

/-- Retain the constant term in the exponential series. -/
theorem power_le_excess {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 0 < k) :
    x ^ k / (k.factorial : ℝ) ≤ Real.exp x - 1 := by
  have h := Real.sum_le_exp_of_nonneg hx (k + 1)
  rw [Finset.sum_range_succ] at h
  have h0 := Finset.single_le_sum (f := fun j : ℕ => x ^ j / (j.factorial : ℝ))
    (fun _ _ => by positivity) (Finset.mem_range.mpr hk)
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h0
  linarith only [h, h0]

/-- The best linear constant for a single nonnegative discrepancy. -/
def multiplier (κ p : ℝ) : ℝ :=
  sSup ((fun d : ℝ => d ^ p / (weight κ d - 1)) '' Ioi 0)

theorem multiplier_spec {κ p : ℝ} (hκ : 0 < κ) (hp : 3 / 2 ≤ p)
    {k : ℕ} (hk : 2 * p / 3 ≤ (k : ℝ)) :
    multiplier κ p ≤ max (1 / κ) ((k.factorial : ℝ) / κ ^ k) ∧
    ∀ d : ℝ, 0 ≤ d → d ^ p ≤ multiplier κ p * (weight κ d - 1) := by
  let R (d : ℝ) := d ^ p / (weight κ d - 1)
  let C := max (1 / κ) ((k.factorial : ℝ) / κ ^ k)
  have hk0 : 0 < k := by
    exact_mod_cast (show 0 < (k : ℝ) by linarith)
  have hb : ∀ d ∈ Ioi (0 : ℝ), R d ≤ C := by
    intro d hd
    have hd0 : 0 < d := hd
    have hw := sub_pos.mpr (weight_gt_one hκ hd0)
    apply (div_le_iff₀ hw).mpr
    rcases le_total d 1 with hu | hu
    · refine (Real.rpow_le_rpow_of_exponent_ge hd0 hu hp).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hw.le)
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hκ, mul_comm]
      unfold weight
      linarith only [Real.add_one_le_exp (κ * d ^ (3 / 2 : ℝ))]
    · have he : p ≤ (3 / 2 : ℝ) * (k : ℝ) := by linarith
      refine (Real.rpow_le_rpow_of_exponent_le hu he).trans ?_
      rw [Real.rpow_mul hd0.le, Real.rpow_natCast]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hw.le)
      have h := power_le_excess (mul_nonneg hκ.le (Real.rpow_nonneg hd0.le (3 / 2 : ℝ))) hk0
      rw [mul_pow, div_le_iff₀ (by positivity : 0 < (k.factorial : ℝ))] at h
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < κ ^ k)]
      unfold weight
      simpa only [mul_comm] using h
  have hu : C ∈ upperBounds (R '' Ioi 0) := by
    rintro _ ⟨d, hd, rfl⟩
    exact hb d hd
  refine ⟨csSup_le ⟨R 1, (1 : ℝ), by simp, rfl⟩ hu, ?_⟩
  intro d hd
  rcases hd.eq_or_lt with rfl | hd'
  · have hp0 : 0 < p := by linarith
    simp [weight, Real.zero_rpow hp0.ne', Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  · exact (div_le_iff₀ (sub_pos.mpr (weight_gt_one hκ hd'))).mp
      (le_csSup (show BddAbove (R '' Ioi 0) from ⟨C, hu⟩) ⟨d, hd', rfl⟩)

/-- A bound valid for all positive exponents, with argument the actual
exponential moment (one plus the excess). -/
def budget (κ p M : ℝ) : ℝ :=
  if p ≤ 3 / 2 then (Real.log M / κ) ^ (2 * p / 3) else multiplier κ p * (M - 1)

theorem budget_tendsto {κ p : ℝ} (hp : 0 < p) {M : ℕ → ℝ}
    (h : Tendsto M atTop (𝓝 1)) :
    Tendsto (fun n => budget κ p (M n)) atTop (𝓝 0) := by
  unfold budget
  split_ifs
  · have hr : 0 < 2 * p / 3 := by positivity
    have ht := ((h.log one_ne_zero).div_const κ).rpow_const (p := 2 * p / 3) (Or.inr hr.le)
    simpa only [Real.log_one, zero_div, Real.zero_rpow hr.ne'] using ht
  · simpa using (h.sub_const 1).const_mul (multiplier κ p)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Generic probability-space interpolation, including the integrability conclusion. -/
theorem small_power [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) (h0 : ∀ x, 0 ≤ X x)
    (hi : Integrable X μ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    Integrable (fun x => X x ^ r) μ ∧ (∫ x, X x ^ r ∂μ) ≤ (∫ x, X x ∂μ) ^ r := by
  have hc : Continuous (fun y : ℝ => y ^ r) := by fun_prop (disch := positivity)
  have hj : Integrable (fun x => X x ^ r) μ := by
    apply (hi.add (integrable_const (1 : ℝ))).mono' (hc.measurable.comp hX).aestronglyMeasurable
    filter_upwards with x
    change ‖X x ^ r‖ ≤ X x + 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (h0 x) _)]
    rcases le_total (X x) 1 with h | h
    · exact (Real.rpow_le_one (h0 x) h hr.le).trans (le_add_of_nonneg_left (h0 x))
    · exact (Real.rpow_le_rpow_of_exponent_le h hr').trans (by simp)
  exact ⟨hj, (Real.concaveOn_rpow hr.le hr').le_map_integral hc.continuousOn isClosed_Ici
    (ae_of_all μ h0) hi hj⟩

/-- Both integrability and the sharp small-power or optimal linear estimate.
The probability measure may be chosen afresh for each row count. -/
theorem moment_budget [IsProbabilityMeasure μ] {d : Ω → ℝ} (hd : Measurable d) (h0 : ∀ x, 0 ≤ d x)
    {κ p : ℝ} (hκ : 0 < κ) (hp : 0 < p)
    (hi : Integrable (fun x => weight κ (d x)) μ) :
    Integrable (fun x => d x ^ p) μ ∧
      (∫ x, d x ^ p ∂μ) ≤ budget κ p (∫ x, weight κ (d x) ∂μ) := by
  let X (x : Ω) := d x ^ (3 / 2 : ℝ)
  have hX : Measurable X := by unfold X; fun_prop
  have hX0 (x) : 0 ≤ X x := Real.rpow_nonneg (h0 x) _
  have hm : Measurable (fun x => d x ^ p) := by fun_prop
  unfold budget
  split_ifs with hs
  · have hx : Integrable X μ := by
      apply (hi.div_const κ).mono' hX.aestronglyMeasurable
      filter_upwards with x
      change ‖X x‖ ≤ Real.exp (κ * X x) / κ
      rw [Real.norm_eq_abs, abs_of_nonneg (hX0 x), le_div_iff₀ hκ, mul_comm]
      linarith only [Real.add_one_le_exp (κ * X x)]
    have hr : 0 < 2 * p / 3 := by positivity
    have hv := small_power hX hX0 hx hr (by linarith)
    have he : (fun x => X x ^ (2 * p / 3)) = fun x => d x ^ p := by
      ext x
      unfold X
      rw [← Real.rpow_mul (h0 x), show (3 / 2 : ℝ) * (2 * p / 3) = p by ring]
    rw [he] at hv
    refine ⟨hv.1, hv.2.trans (Real.rpow_le_rpow (integral_nonneg hX0) ?_ hr.le)⟩
    have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all μ (fun _ => mem_univ _)) (hx.const_mul κ) hi
    change Real.exp (∫ x, κ * X x ∂μ) ≤ ∫ x, weight κ (d x) ∂μ at hj
    rw [integral_const_mul] at hj
    rw [le_div_iff₀ hκ, mul_comm]
    exact (Real.log_exp _).symm.le.trans (Real.log_le_log (Real.exp_pos _) hj)
  · have hb := (multiplier_spec hκ (le_of_not_ge hs) (Nat.le_ceil (2 * p / 3))).2
    have hv := (hi.sub (integrable_const (1 : ℝ))).const_mul (multiplier κ p)
    have hj : Integrable (fun x => d x ^ p) μ := by
      apply hv.mono' hm.aestronglyMeasurable
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (h0 x) _)]
      exact hb _ (h0 x)
    refine ⟨hj, (integral_mono hj hv (fun x => hb _ (h0 x))).trans_eq ?_⟩
    change (∫ x, multiplier κ p * (weight κ (d x) - 1) ∂μ) = _
    rw [integral_const_mul, integral_sub hi (integrable_const _)]
    simp

/-- Upgrading the mean-square mesh estimate with a deterministic cap.
At p=2 the extra factor is exactly one. -/
theorem capped_cost {d : Ω → ℝ} (hd : Measurable d) (h0 : ∀ x, 0 ≤ d x)
    {B p : ℝ} (hb : ∀ x, d x ≤ B) (hp : 2 ≤ p)
    (hi : Integrable (fun x => d x ^ (2 : ℕ)) μ) :
    Integrable (fun x => d x ^ p) μ ∧
    (∫ x, d x ^ p ∂μ) ≤ B ^ (p - 2) * ∫ x, d x ^ (2 : ℕ) ∂μ := by
  have hle (x) : d x ^ p ≤ B ^ (p - 2) * d x ^ (2 : ℕ) := by
    rcases (h0 x).eq_or_lt with h | h
    · rw [← h, Real.zero_rpow (by linarith : p ≠ 0)]
      simp
    calc
      _ = d x ^ (p - 2) * d x ^ (2 : ℝ) := by rw [← Real.rpow_add h, sub_add_cancel]
      _ ≤ _ := by
        rw [Real.rpow_two]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h.le (hb x)
          (sub_nonneg.mpr hp)) (sq_nonneg _)
  have hj : Integrable (fun x => d x ^ p) μ := by
    apply (hi.const_mul (B ^ (p - 2))).mono' (hd.pow measurable_const).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (h0 x) _)]
    exact hle x
  refine ⟨hj, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono hj (hi.const_mul _) hle

section Laws

variable {E F : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [MetricSpace F] [MeasurableSpace F] [BorelSpace F]
  [SecondCountableTopology F]

/-- Membership of the law in P_p tested at a base point. -/
def finiteAt (p : ℝ) (o : E) (ν : ProbabilityMeasure E) : Prop :=
  Integrable (fun x => dist x o ^ p) (ν : Measure E)

/-- The extended Wasserstein distance. Only integrable costs participate in
the infimum, so the zero convention for undefined Bochner integrals cannot
produce a false upper bound. The empty infimum is infinity. -/
def wasserstein (p : ℝ) (ν η : ProbabilityMeasure E) : ℝ≥0∞ :=
  ⨅ q : Measure (E × E), ⨅ _ : q.map Prod.fst = (ν : Measure E) ∧
    q.map Prod.snd = (η : Measure E) ∧ Integrable (fun z => dist z.1 z.2 ^ p) q,
    ENNReal.ofReal ((∫ z, dist z.1 z.2 ^ p ∂q) ^ (1 / p : ℝ))

/-- The coupling inequality also works for random variables on another space. -/
theorem wasserstein_le {ν η : ProbabilityMeasure E} {X Y : Ω → E}
    (hx : Measurable X) (hy : Measurable Y)
    (hν : (ν : Measure E) = μ.map X) (hη : (η : Measure E) = μ.map Y)
    {p : ℝ} (hi : Integrable (fun x => dist (X x) (Y x) ^ p) μ) :
    wasserstein p ν η ≤ ENNReal.ofReal ((∫ x, dist (X x) (Y x) ^ p ∂μ) ^ (1 / p : ℝ)) := by
  let z (x) := (X x, Y x)
  have hz : Measurable z := hx.prodMk hy
  have hd : Measurable (fun w : E × E => dist w.1 w.2 ^ p) := by fun_prop
  have ht : Integrable (fun w : E × E => dist w.1 w.2 ^ p) (μ.map z) :=
    (integrable_map_measure hd.aestronglyMeasurable hz.aemeasurable).mpr hi
  unfold wasserstein
  refine iInf_le_of_le (μ.map z) (iInf_le_of_le ⟨(Measure.map_map measurable_fst hz).trans
    hν.symm, (Measure.map_map measurable_snd hz).trans hη.symm, ht⟩ ?_)
  rw [integral_map hz.aemeasurable hd.aestronglyMeasurable]

/-- It suffices to check a moment of one marginal. Interchange X and Y
for the other direction, using symmetry of the distance. -/
theorem finiteAt_of_coupling {ν η : ProbabilityMeasure E} {X Y : Ω → E}
    (hx : Measurable X) (hy : Measurable Y)
    (hν : (ν : Measure E) = μ.map X) (hη : (η : Measure E) = μ.map Y)
    {p : ℝ} (hp : 0 < p) {o : E} (hs : finiteAt p o η)
    (hi : Integrable (fun x => dist (X x) (Y x) ^ p) μ) : finiteAt p o ν := by
  have hd : Measurable (fun x : E => dist x o ^ p) := by fun_prop
  unfold finiteAt at *
  rw [hη, integrable_map_measure hd.aestronglyMeasurable hy.aemeasurable] at hs
  rw [hν, integrable_map_measure hd.aestronglyMeasurable hx.aemeasurable]
  apply ((hi.add hs).const_mul ((2 : ℝ) ^ p)).mono' (hd.comp hx).aestronglyMeasurable
  filter_upwards with x
  change ‖dist (X x) o ^ p‖ ≤ (2 : ℝ) ^ p * (dist (X x) (Y x) ^ p + dist (Y x) o ^ p)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ dist (X x) o ^ p)]
  have h (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
    have hm : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
    refine (Real.rpow_le_rpow (by positivity) hm hp.le).trans ?_
    rw [Real.mul_rpow (by norm_num) (ha.trans (le_max_left a b))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases le_total a b with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  exact (Real.rpow_le_rpow dist_nonneg (dist_triangle (X x) (Y x) o) hp.le).trans
    (h _ _ dist_nonneg dist_nonneg)

/-- One deterministic observation of the coupled source, with no loss in
the bound. The observation may depend on the sample size. -/
theorem observation_bound {ν η : ProbabilityMeasure E} (q : ProbabilityMeasure (E × E))
    (hq : (ν : Measure E) = (q : Measure (E × E)).map Prod.fst ∧
      (η : Measure E) = (q : Measure (E × E)).map Prod.snd)
    (f : E → F) (hf : LipschitzWith 1 f) {p : ℝ} (hp : 0 < p)
    (hi : Integrable (fun z : E × E => dist z.1 z.2 ^ p) (q : Measure (E × E))) :
    wasserstein p (ν.map hf.continuous.measurable.aemeasurable)
      (η.map hf.continuous.measurable.aemeasurable) ≤
      ENNReal.ofReal ((∫ z, dist z.1 z.2 ^ p ∂(q : Measure (E × E))) ^ (1 / p : ℝ)) := by
  have hm := hf.continuous.measurable
  have hle (z : E × E) : dist (f z.1) (f z.2) ^ p ≤ dist z.1 z.2 ^ p := by
    apply Real.rpow_le_rpow dist_nonneg _ hp.le
    simpa using hf.dist_le_mul z.1 z.2
  have hj : Integrable (fun z : E × E => dist (f z.1) (f z.2) ^ p)
      (q : Measure (E × E)) := by
    apply hi.mono' (((hm.comp measurable_fst).dist (hm.comp measurable_snd)).pow
      measurable_const).aestronglyMeasurable
    filter_upwards with z
    change ‖dist (f z.1) (f z.2) ^ p‖ ≤ dist z.1 z.2 ^ p
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ dist (f z.1) (f z.2) ^ p)]
    exact hle z
  refine (wasserstein_le (hm.comp measurable_fst) (hm.comp measurable_snd) ?_ ?_ hj).trans
    (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
      (integral_nonneg (fun _ => by positivity)) (integral_mono hj hi hle) (by positivity)))
  · change (ν : Measure E).map f = _
    rw [hq.1, Measure.map_map hm measurable_fst]
  · change (η : Measure E).map f = _
    rw [hq.2, Measure.map_map hm measurable_snd]

/-- Convergence with explicit witnesses on all sufficiently late indices. -/
def vanishingCosts (p : ℝ) (ν : ℕ → ProbabilityMeasure E) (η : ProbabilityMeasure E) : Prop :=
  ∃ q : ℕ → ProbabilityMeasure (E × E),
    (∀ᶠ n in atTop, (ν n : Measure E) = (q n : Measure (E × E)).map Prod.fst ∧
      (η : Measure E) = (q n : Measure (E × E)).map Prod.snd ∧
      Integrable (fun z : E × E => dist z.1 z.2 ^ p) (q n : Measure (E × E))) ∧
    Tendsto (fun n => ∫ z, dist z.1 z.2 ^ p ∂(q n : Measure (E × E))) atTop (𝓝 0)

theorem costs_of_weight {ν : ℕ → ProbabilityMeasure E} {η : ProbabilityMeasure E}
    {q : ℕ → ProbabilityMeasure (E × E)} {κ p : ℝ} (hκ : 0 < κ) (hp : 0 < p)
    (hm : ∀ᶠ n in atTop, (ν n : Measure E) = (q n : Measure (E × E)).map Prod.fst ∧
      (η : Measure E) = (q n : Measure (E × E)).map Prod.snd)
    (hi : ∀ᶠ n in atTop, Integrable (fun z : E × E => weight κ (dist z.1 z.2))
      (q n : Measure (E × E)))
    (hl : Tendsto (fun n => ∫ z, weight κ (dist z.1 z.2) ∂(q n : Measure (E × E)))
      atTop (𝓝 1)) : vanishingCosts p ν η := by
  have hd : Measurable (fun z : E × E => dist z.1 z.2) := by fun_prop
  refine ⟨q, ?_, ?_⟩
  · filter_upwards [hm, hi] with n hn h
    exact ⟨hn.1, hn.2, (moment_budget hd (fun _ => dist_nonneg) hκ hp h).1⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (budget_tendsto (κ := κ) hp hl) ?_ ?_
    · exact Eventually.of_forall fun _ => integral_nonneg fun _ => by positivity
    · filter_upwards [hi] with n h
      exact (moment_budget hd (fun _ => dist_nonneg) hκ hp h).2

variable {ν : ℕ → ProbabilityMeasure E} {η : ProbabilityMeasure E} {p : ℝ}

theorem vanishingCosts.finiteAt (h : vanishingCosts p ν η) (hp : 0 < p)
    {o : E} (hs : finiteAt p o η) : ∀ᶠ n in atTop, finiteAt p o (ν n) := by
  obtain ⟨q, hq, _⟩ := h
  filter_upwards [hq] with n hn
  exact finiteAt_of_coupling measurable_fst measurable_snd hn.1 hn.2.1 hp hs hn.2.2

private theorem root_tendsto {a : ℕ → ℝ} (hp : 0 < p) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => ENNReal.ofReal ((a n) ^ (1 / p : ℝ))) atTop (𝓝 0) := by
  have hpos : 0 < 1 / p := by positivity
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (ha.rpow_const (p := 1 / p) (Or.inr hpos.le))
  simpa only [Function.comp_def, Real.zero_rpow hpos.ne', ENNReal.ofReal_zero] using ht

theorem vanishingCosts.tendsto (h : vanishingCosts p ν η) (hp : 0 < p) :
    Tendsto (fun n => wasserstein p (ν n) η) atTop (𝓝 0) := by
  obtain ⟨q, hq, hl⟩ := h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (root_tendsto hp hl)
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hq] with n hn
  exact wasserstein_le measurable_fst measurable_snd hn.1 hn.2.1 hn.2.2

theorem vanishingCosts.observations (h : vanishingCosts p ν η) (hp : 0 < p)
    (f : ℕ → E → F) (hf : ∀ n, LipschitzWith 1 (f n)) :
    Tendsto (fun n => wasserstein p ((ν n).map (hf n).continuous.measurable.aemeasurable)
      (η.map (hf n).continuous.measurable.aemeasurable)) atTop (𝓝 0) := by
  obtain ⟨q, hq, hl⟩ := h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (root_tendsto hp hl)
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hq] with n hn
  exact observation_bound (q n) ⟨hn.1, hn.2.1⟩ (f n) (hf n) hp hn.2.2

end Laws

/-- info: 'RiemannResearch.Analysis.PassageCouplingMoment.moment_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms moment_budget

/-- info: 'RiemannResearch.Analysis.PassageCouplingMoment.capped_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms capped_cost

/-- info: 'RiemannResearch.Analysis.PassageCouplingMoment.vanishingCosts.tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vanishingCosts.tendsto

/-- info: 'RiemannResearch.Analysis.PassageCouplingMoment.vanishingCosts.finiteAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vanishingCosts.finiteAt

/-- info: 'RiemannResearch.Analysis.PassageCouplingMoment.vanishingCosts.observations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vanishingCosts.observations

end RiemannResearch.Analysis.PassageCouplingMoment
