/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.ParetoPrimeFeatureUniform
import RiemannResearch.RH.ParetoPrimeFeatureEscape
import RiemannResearch.RH.ParetoPrimePeriodPalmObstruction
import RiemannResearch.Analysis.HilbertNuclearRankOne
import RiemannResearch.Analysis.HilbertNuclearNorm
import RiemannResearch.Analysis.NuclearSynthesis
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The actual prime feature in trace norm

Source: user-provided actual prime feature review and PRIME_PERIOD_PALM_WINDOWS.md.
The operator acts on L²(W,dx). A constant phase cancels from the rank-one kernel.
The leading-order convergence uses only finite measure. The quantitative
finite-order result is local on a bounded measurable window.
-/

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimeFeature
open Filter Set MeasureTheory
open scoped Topology ENNReal
open RiemannResearch.Analysis.SquareSummableSynthesis (rankOne)
open RiemannResearch.Analysis.HilbertNuclear (traceNorm rankOne_distance rankOne_smul_self)

/-- The unfolded compression acts on dx restricted to W. -/
abbrev Window (W : Set ℝ) := Lp ℂ 2 (volume.restrict W)

theorem continuous_actual {p : ℕ} (hp : p.Prime) (c : ℝ) :
    Continuous (actualPrimeUnfoldedFeature p c) := by
  have hprobe : Continuous (probe p c) := by
    unfold probe MellinFrequency.criticalPoint
    fun_prop
  have hf : Continuous (fun x => actualMellinZetaQuotient (probe p c x)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hq : ContinuousAt actualMellinZetaQuotient (probe p c x) :=
      (actualMellinZetaQuotient_analyticAt (c + 2 * Real.pi * x / Real.log (p : ℝ))).continuousAt
    exact hq.comp (f := probe p c) (hprobe.continuousAt (x := x))
  have hC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [funext (feature_formula hp c)]
  simp_rw [Complex.cpow_def_of_ne_zero hC]
  exact (continuous_const.mul
    (continuous_const.sub (continuous_const.mul hprobe.neg).cexp)).mul hf

theorem actual_memLp {p : ℕ} (hp : p.Prime) (c : ℝ) (W : Set ℝ) :
    MemLp (actualPrimeUnfoldedFeature p c) 2 (volume.restrict W) := by
  exact (memLp_two_iff_integrable_sq_norm
    (continuous_actual hp c).aestronglyMeasurable).mpr
    (actualPrimeUnfoldedFeature_integrable hp c).integrableOn

def vector {p : ℕ} (hp : p.Prime) (c : ℝ) (W : Set ℝ) : Window W :=
  (actual_memLp hp c W).toLp _

def scaledVector {p : ℕ} (hp : p.Prime) (c : ℝ) (m : ℕ) (W : Set ℝ) : Window W :=
  (phase p c * (scale p m : ℂ)) • vector hp c W

theorem scaledVector_ae {p : ℕ} (hp : p.Prime) (c : ℝ) (m : ℕ) (W : Set ℝ) :
    (scaledVector hp c m W : ℝ → ℂ) =ᵐ[volume.restrict W] corrected p c m := by
  unfold scaledVector vector
  rw [← MemLp.toLp_const_smul]
  exact MemLp.coeFn_toLp _

def compression {p : ℕ} (hp : p.Prime) (c : ℝ) (W : Set ℝ) :
    Window W →L[ℂ] Window W := rankOne (vector hp c W) (vector hp c W)

theorem scaled_compression_eq {p : ℕ} (hp : p.Prime) (c : ℝ) (m : ℕ) (W : Set ℝ) :
    ((Real.log (p : ℝ) ^ (2*m+1) : ℝ) : ℂ) • compression hp c W =
      rankOne (scaledVector hp c m W) (scaledVector hp c m W) := by
  have hl : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  rw [scaledVector, rankOne_smul_self, norm_mul, phase_norm hp, one_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, scale, mul_pow, Real.sq_sqrt hl.le,
    show 2*m+1 = m*2+1 by omega, pow_succ, pow_mul, compression]

theorem continuous_profile (m : ℕ) (a : ℂ) : Continuous (profile m a) := by
  unfold profile carrier frequency
  fun_prop

theorem profile_memLp (m : ℕ) (a : ℂ) {W : Set ℝ} (hw : MeasurableSet W)
    {R : ℝ} (_hR : 0 ≤ R) (hsub : W ⊆ Icc (-R) R) :
    MemLp (profile m a) 2 (volume.restrict W) := by
  have hf : volume W < ⊤ := (measure_mono hsub).trans_lt (measure_Icc_lt_top (μ := volume))
  let _ : IsFiniteMeasure (volume.restrict W) := ⟨by simpa using hf⟩
  apply MemLp.of_bound (continuous_profile m a).aestronglyMeasurable
    ((2*Real.pi*R)^m * ‖a‖ / ‖(normalizer : ℂ)‖)
  filter_upwards [ae_restrict_mem hw] with x hx
  rw [profile, norm_div, norm_mul, norm_mul, carrier_norm, one_mul, norm_pow, frequency_norm]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (abs_le.mpr (hsub hx)) (by positivity)) m)
    (norm_nonneg _)) (norm_nonneg _)

def target {m : ℕ} {a : ℂ} {W : Set ℝ}
    (hv : MemLp (profile m a) 2 (volume.restrict W)) : Window W :=
  hv.toLp (profile m a)

theorem TaylorData.vector_rate {c : ℝ} {m : ℕ} {a : ℂ} (h : TaylorData c m a)
    {W : Set ℝ} (hw : MeasurableSet W) {R : ℝ} (hR : 0 ≤ R) (hsub : W ⊆ Icc (-R) R)
    (hv : MemLp (profile m a) 2 (volume.restrict W)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime,
      ‖scaledVector hp c m W - target hv‖ ≤ K / Real.log (p : ℝ) := by
  obtain ⟨B, hB, hb⟩ := h.uniform R hR
  have hf : volume W < ⊤ := (measure_mono hsub).trans_lt (measure_Icc_lt_top (μ := volume))
  let _ : IsFiniteMeasure (volume.restrict W) := ⟨by simpa using hf⟩
  let hu : MemLp (fun _ : ℝ => (1 : ℂ)) 2 (volume.restrict W) := memLp_const 1
  let u : Window W := hu.toLp _
  refine ⟨B * ‖u‖, by positivity, ?_⟩
  filter_upwards [hb] with p hbp
  intro hp
  let b := B / Real.log (p : ℝ)
  have hb₀ : 0 ≤ b := div_nonneg hB (Real.log_nonneg (by exact_mod_cast hp.pos))
  have he : ((b : ℂ) • u : Window W) =ᵐ[volume.restrict W] fun _ => (b : ℂ) := by
    dsimp only [u]
    rw [← MemLp.toLp_const_smul]
    exact (MemLp.coeFn_toLp _).trans (Eventually.of_forall fun x => by simp)
  have hdiff : (scaledVector hp c m W - target hv : Window W) =ᵐ[volume.restrict W]
      fun x => corrected p c m x - profile m a x := by
    filter_upwards [Lp.coeFn_sub (scaledVector hp c m W) (target hv),
      scaledVector_ae hp c m W, hv.coeFn_toLp] with x hx hx' hx''
    exact hx.trans (congrArg₂ (· - ·) hx' hx'')
  calc
    _ ≤ ‖(b : ℂ) • u‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hdiff, he, ae_restrict_mem hw] with x hx he' hxw
      rw [hx, he', Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb₀]
      exact hbp hp x (abs_le.mpr (hsub hxw))
    _ = _ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb₀]
      unfold b
      ring

/-- Trace-norm rate for the original compression. Its column is uncorrected. -/
theorem TaylorData.traceNorm_rate {c : ℝ} {m : ℕ} {a : ℂ} (h : TaylorData c m a)
    {W : Set ℝ} (hw : MeasurableSet W) {R : ℝ} (hR : 0 ≤ R) (hsub : W ⊆ Icc (-R) R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime,
      let v := target (profile_memLp m a hw hR hsub)
      traceNorm (((Real.log (p : ℝ) ^ (2*m+1) : ℝ) : ℂ) • compression hp c W -
        rankOne v v) ≤ ENNReal.ofReal (K / Real.log (p : ℝ)) := by
  let hv := profile_memLp m a hw hR hsub
  let v := target hv
  obtain ⟨B,hB,hb⟩ := h.vector_rate hw hR hsub hv
  have ht : Tendsto (fun p : ℕ => B / Real.log (p : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨B * (1+2*‖v‖), by positivity, ?_⟩
  filter_upwards [hb, ht.eventually_le_const zero_lt_one] with p hpB hle
  intro hp
  dsimp only
  rw [scaled_compression_eq]
  apply (rankOne_distance _ _).trans
  apply ENNReal.ofReal_le_ofReal
  let u := scaledVector hp c m W
  have he : ‖u-v‖ ≤ B / Real.log (p : ℝ) := hpB hp
  have hu : ‖u‖ ≤ 1+‖v‖ := by
    have hi := norm_add_le (u-v) v
    rw [sub_add_cancel] at hi
    exact hi.trans (add_le_add_left (he.trans hle) _)
  calc
    _ ≤ (B / Real.log (p : ℝ)) * (1+2*‖v‖) :=
      mul_le_mul he (by change ‖u‖ + ‖v‖ ≤ _; linarith) (by positivity)
        ((norm_nonneg _).trans he)
    _ = _ := by ring

theorem TaylorData.traceNorm_tendsto {c : ℝ} {m : ℕ} {a : ℂ} (h : TaylorData c m a)
    (P : ℕ → ℕ) (hP : Tendsto P atTop atTop) (hp : ∀ j, (P j).Prime)
    {W : Set ℝ} (hw : MeasurableSet W) {R : ℝ} (hR : 0 ≤ R) (hsub : W ⊆ Icc (-R) R) :
    let v := target (profile_memLp m a hw hR hsub)
    Tendsto (fun j => traceNorm (((Real.log (P j : ℝ) ^ (2*m+1) : ℝ) : ℂ) •
      compression (hp j) c W - rankOne v v)) atTop (𝓝 0) := by
  obtain ⟨K, _, hK⟩ := h.traceNorm_rate hw hR hsub
  have ht : Tendsto (fun j => K / Real.log (P j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hP))
  have he := (ENNReal.tendsto_ofReal ht)
  rw [ENNReal.ofReal_zero] at he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => bot_le) ((hP.eventually hK).mono fun j hj => hj (hp j))

/-- The leading profile is square integrable even if a finite-volume
window is unbounded. No measurability assumption on the set is needed. -/
theorem leading_memLp (a : ℂ) {W : Set ℝ} (hf : volume W ≠ ⊤) :
    MemLp (profile 0 a) 2 (volume.restrict W) := by
  let _ : IsFiniteMeasure (volume.restrict W) := ⟨by simpa using hf.lt_top⟩
  apply MemLp.of_bound (continuous_profile 0 a).aestronglyMeasurable (‖a‖ / ‖(normalizer : ℂ)‖)
  exact ae_of_all _ fun x => by simp [profile, carrier_norm]

private theorem corrected_zero_bound {p : ℕ} (hp : p.Prime) (c x : ℝ) :
    ‖corrected p c 0 x‖ ≤ 28 := by
  have hL : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hh : ‖corrected p c 0 x‖^2 ≤ 784 := by
    rw [corrected, norm_mul, norm_mul, phase_norm hp, one_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs, scale, pow_zero, one_mul, Real.sq_sqrt hL.le, mul_comm]
    exact (le_div_iff₀ hL).mp (actualPrimeUnfoldedFeature_norm_sq_le hp c x)
  nlinarith

private theorem window_norm_sq {W : Set ℝ} (u : Window W) :
    ‖u‖^2 = ∫ x in W, ‖u x‖^2 := by
  have h := L2.inner_def (𝕜 := ℂ) u u
  simp only [inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

theorem leading_vector_tendsto (c : ℝ) (P : ℕ → ℕ) (hP : Tendsto P atTop atTop)
    (hp : ∀ j, (P j).Prime) {W : Set ℝ} (hf : volume W ≠ ⊤) :
    Tendsto (fun j => scaledVector (hp j) c 0 W) atTop
      (𝓝 (target (leading_memLp (actualMellinZetaQuotient (MellinFrequency.criticalPoint c)) hf))) := by
  let a := actualMellinZetaQuotient (MellinFrequency.criticalPoint c)
  let v := target (leading_memLp a hf)
  let u (j : ℕ) := scaledVector (hp j) c 0 W
  have hpt (x : ℝ) : Tendsto (fun j => corrected (P j) c 0 x) atTop (𝓝 (profile 0 a x)) :=
    ((TaylorData.leading c).tendstoUniformlyOn P hP hp (abs_nonneg x)).tendsto_at
      (abs_le.mp (le_refl |x|))
  have hlim : Tendsto (fun j => ∫ x in W, ‖corrected (P j) c 0 x - profile 0 a x‖^2)
      atTop (𝓝 (∫ _ in W, (0 : ℝ))) := by
    apply tendsto_integral_of_dominated_convergence
      (fun _ => (28 + ‖a‖ / ‖(normalizer : ℂ)‖)^2)
    · intro j
      have hu : Continuous (corrected (P j) c 0) :=
        continuous_const.mul (continuous_actual (hp j) c)
      exact ((hu.sub (continuous_profile 0 a)).norm.pow 2).aestronglyMeasurable
    · exact integrableOn_const hf
    · intro j
      apply ae_of_all
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _)
      apply (norm_sub_le _ _).trans
      simpa only [profile, norm_div, norm_mul, carrier_norm, pow_zero, mul_one, one_mul]
        using add_le_add (corrected_zero_bound (hp j) c x) (le_refl (‖profile 0 a x‖))
    · apply ae_of_all
      intro x
      simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
        (((hpt x).sub (tendsto_const_nhds (x := profile 0 a x))).norm.pow 2)
  rw [integral_zero] at hlim
  have hs : Tendsto (fun j => ‖u j-v‖^2) atTop (𝓝 0) := by
    apply hlim.congr'
    filter_upwards with j
    rw [window_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (u j) v, scaledVector_ae (hp j) c 0 W,
      (leading_memLp a hf).coeFn_toLp] with x hsub hu hv
    have he : (u j - v) x = corrected (P j) c 0 x - profile 0 a x :=
      hsub.trans (congrArg₂ (· - ·) hu hv)
    rw [he]
  have hr := (Real.continuous_sqrt.tendsto 0).comp hs
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, dist_eq_norm]
    using hr

theorem leading_traceNorm_tendsto (c : ℝ) (P : ℕ → ℕ) (hP : Tendsto P atTop atTop)
    (hp : ∀ j, (P j).Prime) {W : Set ℝ} (hf : volume W ≠ ⊤) :
    let v := target (leading_memLp (actualMellinZetaQuotient (MellinFrequency.criticalPoint c)) hf)
    Tendsto (fun j => traceNorm ((Real.log (P j : ℝ) : ℂ) • compression (hp j) c W -
      rankOne v v)) atTop (𝓝 0) := by
  let v := target (leading_memLp (actualMellinZetaQuotient (MellinFrequency.criticalPoint c)) hf)
  let u (j : ℕ) := scaledVector (hp j) c 0 W
  have hu : Tendsto u atTop (𝓝 v) := leading_vector_tendsto c P hP hp hf
  have ht : Tendsto (fun j => ‖u j-v‖ * (‖u j‖ + ‖v‖)) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_mul] using
      ((hu.sub (tendsto_const_nhds (x := v))).norm.mul
        (hu.norm.add (tendsto_const_nhds (x := ‖v‖))))
  have he := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards with j
  have hc := scaled_compression_eq (hp j) c 0 W
  norm_num only [mul_zero, zero_add, pow_one] at hc
  rw [hc]
  exact rankOne_distance _ _

/-- Every center has an intrinsic finite order and a nonzero scalar.
The estimate and both limits use the actual unfolded feature. -/
theorem intrinsic_limit (c : ℝ) (P : ℕ → ℕ) (hP : Tendsto P atTop atTop)
    (hp : ∀ j, (P j).Prime) {W : Set ℝ} (hw : MeasurableSet W)
    {R : ℝ} (hR : 0 ≤ R) (hsub : W ⊆ Icc (-R) R) :
    let m := order c
    let a := coefficient c m
    let v := target (profile_memLp m a hw hR hsub)
    analyticOrderAt riemannZeta (MellinFrequency.criticalPoint c) = m ∧ a ≠ 0 ∧
    TendstoUniformlyOn (fun j => corrected (P j) c m) (profile m a) atTop (Icc (-R) R) ∧
    Tendsto (fun j => traceNorm (((Real.log (P j : ℝ) ^ (2*m+1) : ℝ) : ℂ) •
      compression (hp j) c W - rankOne v v)) atTop (𝓝 0) := by
  exact ⟨(actualMellinZetaQuotient_analyticOrderAt c).symm.trans (order_eq c),
    coefficient_ne_zero c, (TaylorData.intrinsic c).tendstoUniformlyOn P hP hp hR,
    (TaylorData.intrinsic c).traceNorm_tendsto P hP hp hw hR hsub⟩

#print axioms TaylorData.traceNorm_rate
#print axioms TaylorData.traceNorm_tendsto
#print axioms leading_traceNorm_tendsto
#print axioms intrinsic_limit

end RiemannResearch.RH.Pareto.PrimeFeature
