/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.ParetoPrimeFeatureFiniteOrderRate
import RiemannResearch.RH.ParetoPrimeFeatureEscape
import RiemannResearch.RH.ParetoResiduePhysicalAsymptotic
import RiemannResearch.RH.ParetoPrimePeriodPalmObstruction
import RiemannResearch.RH.MellinCriticalPoint
import RiemannResearch.RH.WeilExplicitFormula.Statement.Seam
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform phase-corrected prime Mellin features

Source: user-provided actual prime feature review and PRIME_PERIOD_PALM_WINDOWS.md.
The factor depending on p and the center is unimodular and independent of x.
The residual oscillation exp(-2πix) is part of the limiting vector.
The quantitative estimate uses the physical generator bound with dt/(2π)
and the unfolded feature against dx.
-/

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimeFeature
open Filter Set MeasureTheory
open scoped Topology
open MellinFrequency (criticalPoint criticalPoint_re criticalPoint_ne_zero criticalPoint_ne_one)
open ZetaTwoProbability

def normalizer : ℝ := Real.sqrt (Real.log (2 * Real.pi) - Real.eulerMascheroniConstant)
def amplitude (p : ℕ) : ℝ := Real.sqrt (p : ℝ) * ‖actualPrimeGenerator p‖
def frequency (x : ℝ) : ℂ := ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I
def carrier (x : ℝ) : ℂ := Complex.exp (-frequency x)
def probe (p : ℕ) (c x : ℝ) : ℂ :=
  criticalPoint (c + 2 * Real.pi * x / Real.log (p : ℝ))

/-- Minus the inverse of the central conductor phase. -/
def phase (p : ℕ) (c : ℝ) : ℂ :=
  -(((Real.sqrt (p : ℝ) : ℝ) : ℂ) * (p : ℂ) ^ (-criticalPoint c))⁻¹

def scale (p m : ℕ) : ℝ := Real.log (p : ℝ)^m * Real.sqrt (Real.log (p : ℝ))

def corrected (p : ℕ) (c : ℝ) (m : ℕ) (x : ℝ) : ℂ :=
  phase p c * (scale p m : ℂ) * actualPrimeUnfoldedFeature p c x

def profile (m : ℕ) (a : ℂ) (x : ℝ) : ℂ :=
  carrier x * frequency x ^ m * a / (normalizer : ℂ)

theorem carrier_norm (x : ℝ) : ‖carrier x‖ = 1 := by
  simp [carrier, frequency, Complex.norm_exp]

theorem frequency_norm (x : ℝ) : ‖frequency x‖ = 2 * Real.pi * |x| := by
  rw [frequency, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_pos (show 0 < 2 * Real.pi by positivity)]

theorem phase_norm {p : ℕ} (hp : p.Prime) (c : ℝ) : ‖phase p c‖ = 1 := by
  have hr : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hb : ‖(p : ℂ) ^ (-criticalPoint c)‖ ^ 2 = 1 / (p : ℝ) := by
    rw [← norm_pow, pow_two, ← Complex.cpow_add _ _ hC,
      Complex.norm_natCast_cpow_of_pos hp.pos, Complex.add_re, Complex.neg_re, criticalPoint_re]
    norm_num [Real.rpow_neg_one, one_div]
  have hx : Real.sqrt (p : ℝ) * ‖(p : ℂ) ^ (-criticalPoint c)‖ = 1 := by
    have hs : (Real.sqrt (p : ℝ) * ‖(p : ℂ) ^ (-criticalPoint c)‖)^2 = 1 := by
      rw [mul_pow, Real.sq_sqrt hr.le, hb, mul_one_div, div_self hr.ne']
    nlinarith [mul_nonneg (Real.sqrt_nonneg (p : ℝ)) (norm_nonneg ((p : ℂ) ^ (-criticalPoint c)))]
  rw [phase, norm_neg, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), hx, inv_one]

theorem probe_sub (p : ℕ) (c x : ℝ) :
    probe p c x - criticalPoint c = frequency x / (Real.log (p : ℝ) : ℂ) := by
  dsimp only [probe, frequency, MellinFrequency.criticalPoint]
  push_cast
  ring

theorem conductor_split {p : ℕ} (hp : p.Prime) (c x : ℝ) :
    (p : ℂ) ^ (-probe p c x) = (p : ℂ) ^ (-criticalPoint c) * carrier x := by
  have hL : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hl : (Real.log (p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hlog : Complex.log (p : ℂ) = (Real.log (p : ℝ) : ℂ) := by
    simp
  rw [Complex.cpow_def_of_ne_zero hC, Complex.cpow_def_of_ne_zero hC,
    carrier, ← Complex.exp_add, hlog]
  congr 1
  have hx := probe_sub p c x
  rw [show probe p c x = frequency x / (Real.log (p : ℝ) : ℂ) + criticalPoint c by
    exact sub_eq_iff_eq_add.mp hx]
  field_simp
  ring

theorem feature_formula {p : ℕ} (hp : p.Prime) (c x : ℝ) :
    actualPrimeUnfoldedFeature p c x =
      ((Real.sqrt (Real.log (p : ℝ)) : ℂ)⁻¹ * (‖actualPrimeGenerator p‖ : ℂ)⁻¹) *
        (1 / (p : ℂ) - (p : ℂ) ^ (-probe p c x)) *
        actualMellinZetaQuotient (probe p c x) := by
  let s := probe p c x
  have hs : s ≠ 0 := criticalPoint_ne_zero _
  have hM : paretoMellin (actualPrimeGenerator p) s =
      (1 / (p : ℂ) - (p : ℂ) ^ (-s)) * actualMellinZetaQuotient s := by
    apply mul_left_cancel₀ hs
    rw [actualPrimeGenerator_mellin_zeta p hp.pos s (by simp [s, probe]) (criticalPoint_ne_one _)]
    unfold actualMellinZetaQuotient
    field_simp
  change (Real.sqrt (Real.log (p : ℝ))⁻¹ : ℂ) * paretoMellin (actualPrimeUnit p) s = _
  rw [actualPrimeUnit, paretoMellin_smul, hM, Complex.real_smul, Real.sqrt_inv]
  push_cast
  dsimp only [s]
  ring

/-- Exact complex identity before estimating the lower order term. -/
theorem corrected_eq {p : ℕ} (hp : p.Prime) (c : ℝ) (m : ℕ) (x : ℝ) :
    corrected p c m x =
      (carrier x + phase p c / (Real.sqrt (p : ℝ) : ℂ)) *
      ((Real.log (p : ℝ) : ℂ)^m * actualMellinZetaQuotient (probe p c x)) /
        (amplitude p : ℂ) := by
  have hr : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hL := Real.log_pos (show 1 < (p : ℝ) by exact_mod_cast hp.one_lt)
  have hl := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hL).ne'
  have hu := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne'
  have hb := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (actualPrimeGenerator_ne_zero hp)).ne'
  have hC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hz : (p : ℂ) ^ (-criticalPoint c) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hC)
  have hs : (Real.sqrt (p : ℝ) : ℂ)^2 = (p : ℂ) := by
    exact_mod_cast Real.sq_sqrt hr.le
  rw [corrected, feature_formula hp, conductor_split hp, amplitude, scale, phase]
  push_cast
  field_simp
  ring_nf
  simp only [hs]
  ring

theorem log_le_two_sqrt {p : ℕ} (hp : p.Prime) :
    Real.log (p : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
  have hr : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hh := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hr)
  rw [Real.log_sqrt hr.le] at hh
  linarith

private theorem inv_error {b d A : ℝ} (hb : 1 / 2 ≤ b) (hbd : b ≤ d)
    (he : d ^ 2 - b ^ 2 ≤ A) : |b⁻¹ - d⁻¹| ≤ 4 * A := by
  have hb₀ : 0 < b := by linarith
  have hd₀ := hb₀.trans_le hbd
  have hn : 0 ≤ d-b := sub_nonneg.mpr hbd
  have h₁ : d-b ≤ A := by nlinarith [mul_nonneg hn (show 0 ≤ d+b-1 by linarith)]
  have h₂ : 1 ≤ 4*(b*d) := by nlinarith
  have hle : d⁻¹ ≤ b⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hb₀ hbd
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  rw [show b⁻¹ - d⁻¹ = (d-b)/(b*d) by field_simp]
  apply (div_le_iff₀ (mul_pos hb₀ hd₀)).mpr
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (hn.trans h₁)]

theorem amplitude_bounds {p : ℕ} (hp : p.Prime) :
    1/2 ≤ amplitude p ∧ amplitude p ≤ normalizer ∧
      |(amplitude p)⁻¹ - normalizer⁻¹| ≤ 4 * (zetaTwo + 4) / Real.sqrt (p : ℝ) := by
  have hr : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hr₁ : (1 : ℝ) ≤ p := by exact_mod_cast hp.pos
  have hd := Real.sqrt_pos.mpr hr
  have hd₁ : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by nlinarith [Real.sq_sqrt hr.le]
  have he : amplitude p ^ 2 = (p : ℝ) * ‖actualPrimeGenerator p‖^2 := by
    rw [amplitude, mul_pow, Real.sq_sqrt hr.le]
  have hb : 1/2 ≤ amplitude p := by
    have hh := mul_le_mul_of_nonneg_left (actualPrimeGenerator_norm_sq_lower hp.one_lt) hr.le
    rw [← he, show (p : ℝ) * (1/(4*(p : ℝ))) = 1/4 by field_simp] at hh
    have h₀ : 0 ≤ amplitude p := by unfold amplitude; positivity
    nlinarith
  obtain ⟨hlo,hhi⟩ := actualPrimeGenerator_scaled_norm_bounds p hp.pos
  rw [← he] at hlo hhi
  have hc : 0 ≤ Real.log (2 * Real.pi) - Real.eulerMascheroniConstant := by
    linarith only [hlo, sq_nonneg (amplitude p), one_div_pos.mpr hr]
  have hd₂ : normalizer ^ 2 = Real.log (2 * Real.pi) - Real.eulerMascheroniConstant :=
    Real.sq_sqrt hc
  have hbd : amplitude p ≤ normalizer := by
    nlinarith [show 0 ≤ normalizer from Real.sqrt_nonneg _, one_div_pos.mpr hr]
  refine ⟨hb,hbd,?_⟩
  rw [mul_div_assoc]
  apply inv_error hb hbd
  rw [hd₂]
  apply hhi.trans
  have hZ : 0 ≤ zetaTwo + 2 := by linarith [zetaTwo_pos]
  calc
    _ ≤ (Real.sqrt (p : ℝ) * (zetaTwo + 4)) / (p : ℝ) := by
      apply div_le_div_of_nonneg_right _ hr.le
      linarith only [log_le_two_sqrt hp, mul_le_mul_of_nonneg_left hd₁ hZ]
    _ = _ := by
      apply (div_eq_div_iff hr.ne' hd.ne').mpr
      rw [mul_right_comm, ← pow_two, Real.sq_sqrt hr.le, mul_comm]

def symbol (p : ℕ) (c x : ℝ) : ℂ :=
  (carrier x + phase p c / (Real.sqrt (p : ℝ) : ℂ)) / (amplitude p : ℂ)

theorem symbol_error {p : ℕ} (hp : p.Prime) (c x : ℝ) :
    ‖symbol p c x - carrier x / (normalizer : ℂ)‖ ≤
      (2 + 4 * (zetaTwo + 4)) / Real.sqrt (p : ℝ) := by
  obtain ⟨hb, _, he⟩ := amplitude_bounds hp
  have hd := Real.sqrt_pos.mpr (show (0:ℝ) < p by exact_mod_cast hp.pos)
  have hinv : (amplitude p)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith : 0 < amplitude p)]
    linarith
  have hsplit : symbol p c x - carrier x / (normalizer : ℂ) =
      (phase p c / (Real.sqrt (p : ℝ) : ℂ)) * ((amplitude p)⁻¹ : ℝ) +
        carrier x * (((amplitude p)⁻¹ - normalizer⁻¹ : ℝ) : ℂ) := by
    unfold symbol
    push_cast
    simp only [div_eq_mul_inv]
    ring
  rw [hsplit]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_div, phase_norm hp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hd, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (by linarith : 0 < amplitude p)),
    norm_mul, carrier_norm, one_mul, Complex.norm_real, Real.norm_eq_abs, add_div]
  apply add_le_add _ he
  simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using
    mul_le_mul_of_nonneg_left hinv (inv_pos.mpr hd).le

theorem symbol_norm {p : ℕ} (hp : p.Prime) (c x : ℝ) : ‖symbol p c x‖ ≤ 4 := by
  have hb := (amplitude_bounds hp).1
  have hd : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ p by exact_mod_cast hp.pos)
  rw [symbol, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith : 0 < amplitude p)]
  apply (div_le_iff₀ (by linarith : 0 < amplitude p)).mpr
  apply (norm_add_le _ _).trans
  rw [carrier_norm, norm_div, phase_norm hp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith : 0 < Real.sqrt (p : ℝ))]
  linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hd]

/-- A Taylor factor records vanishing up to order m. The coefficient may be
zero unless the order is specified to be exact. -/
def TaylorData (c : ℝ) (m : ℕ) (a : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g (criticalPoint c) ∧ g (criticalPoint c) = a ∧
    actualMellinZetaQuotient =ᶠ[𝓝 (criticalPoint c)] fun s => (s - criticalPoint c)^m * g s

theorem TaylorData.leading (c : ℝ) :
    TaylorData c 0 (actualMellinZetaQuotient (criticalPoint c)) := by
  exact ⟨actualMellinZetaQuotient, actualMellinZetaQuotient_analyticAt c, rfl,
    Eventually.of_forall fun s => by simp⟩

theorem TaylorData.of_order {c : ℝ} {m : ℕ}
    (hm : analyticOrderAt actualMellinZetaQuotient (criticalPoint c) = m) :
    TaylorData c m (iteratedDeriv m actualMellinZetaQuotient (criticalPoint c) /
      (m.factorial : ℂ)) := by
  obtain ⟨g, hg, _, ha, hf⟩ := actualMellinZetaQuotient_factor c m hm
  exact ⟨g,hg,ha,hf⟩

/-- Uniform on a fixed real box, including the origin. -/
theorem TaylorData.uniform {c : ℝ} {m : ℕ} {a : ℂ} (h : TaylorData c m a)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p : ℕ in atTop, p.Prime → ∀ x : ℝ, |x| ≤ R →
      ‖corrected p c m x - profile m a x‖ ≤ K / Real.log (p : ℝ) := by
  obtain ⟨g, hg, hga, hf⟩ := h
  obtain ⟨B,hB,hb⟩ := hg.differentiableAt.hasDerivAt.isBigO_sub.exists_pos
  have hlocal : ∀ᶠ s in 𝓝 (criticalPoint c), ‖g s - a‖ ≤ B * ‖s - criticalPoint c‖ := by
    rw [← hga]
    exact hb.bound
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hf.and hlocal)
  let M := 2 * Real.pi * R
  have hM : 0 ≤ M := by unfold M; positivity
  let D := 2 + 4 * (zetaTwo + 4)
  have hD : 0 ≤ D := by dsimp only [D]; linarith [zetaTwo_pos]
  have hlog : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun p : ℕ => M / Real.log (p : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  refine ⟨M^m * (4 * B * M + 2 * D * ‖a‖), by positivity, ?_⟩
  filter_upwards [hsmall.eventually (Iio_mem_nhds hδ)] with p hpδ
  intro hp x hx
  have hl : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hl' := Complex.ofReal_ne_zero.mpr hl.ne'
  have hd := Real.sqrt_pos.mpr (show 0 < (p : ℝ) by exact_mod_cast hp.pos)
  have hw : ‖frequency x‖ ≤ M := by
    rw [frequency_norm]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  have hs : ‖probe p c x - criticalPoint c‖ ≤ M / Real.log (p : ℝ) := by
    rw [probe_sub, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]
    exact div_le_div_of_nonneg_right hw hl.le
  obtain ⟨heq, hrem⟩ := hball (show probe p c x ∈ Metric.ball (criticalPoint c) δ by
    rw [Metric.mem_ball, dist_eq_norm]; exact hs.trans_lt hpδ)
  have hscaled : (Real.log (p : ℝ) : ℂ)^m * actualMellinZetaQuotient (probe p c x) =
      frequency x ^ m * g (probe p c x) := by
    dsimp only at heq
    rw [heq, probe_sub, div_pow]
    field_simp
  have hdiff : corrected p c m x - profile m a x =
      frequency x ^ m * (symbol p c x * (g (probe p c x) - a) +
        (symbol p c x - carrier x / (normalizer : ℂ)) * a) := by
    rw [corrected_eq hp, hscaled, profile, symbol]
    ring
  have hsym : ‖symbol p c x - carrier x / (normalizer : ℂ)‖ ≤ 2*D / Real.log (p : ℝ) := by
    apply (symbol_error hp c x).trans
    apply (div_le_div_iff₀ hd hl).mpr
    change D * Real.log (p : ℝ) ≤ _
    linarith only [mul_le_mul_of_nonneg_left (log_le_two_sqrt hp) hD]
  rw [hdiff, norm_mul, norm_pow]
  calc
    _ ≤ M^m * (4 * (B * (M / Real.log (p : ℝ))) +
        (2*D / Real.log (p : ℝ)) * ‖a‖) := by
      apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw m) _ (norm_nonneg _) (by positivity)
      apply (norm_add_le _ _).trans
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul (symbol_norm hp c x)
        (hrem.trans (mul_le_mul_of_nonneg_left hs hB.le)) (norm_nonneg _) (by norm_num))
        (mul_le_mul_of_nonneg_right hsym (norm_nonneg _))
    _ = _ := by ring

/-- The intrinsic analytic order is finite for every real center. -/
def order (c : ℝ) : ℕ := (analyticOrderAt riemannZeta (criticalPoint c)).toNat

def coefficient (c : ℝ) (m : ℕ) : ℂ :=
  iteratedDeriv m actualMellinZetaQuotient (criticalPoint c) / (m.factorial : ℂ)

theorem order_eq (c : ℝ) :
    analyticOrderAt actualMellinZetaQuotient (criticalPoint c) = order c := by
  rw [actualMellinZetaQuotient_analyticOrderAt]
  exact (ENat.natCast_toNat (Zeta23.analyticOrderAt_riemannZeta_ne_top
    (criticalPoint_ne_one c))).symm

theorem coefficient_ne_zero (c : ℝ) : coefficient c (order c) ≠ 0 :=
  actualMellinZetaQuotient_leadingCoefficient_ne_zero c (order c) (order_eq c)

theorem TaylorData.intrinsic (c : ℝ) : TaylorData c (order c) (coefficient c (order c)) :=
  TaylorData.of_order (order_eq c)

/-- A first-order expansion at a zero, including multiple zeros. -/
theorem TaylorData.at_zero {c : ℝ} (hz : riemannZeta (criticalPoint c) = 0) :
    TaylorData c 1 (deriv riemannZeta (criticalPoint c) / criticalPoint c) := by
  let z := criticalPoint c
  have hzero : actualMellinZetaQuotient z = 0 := by
    simp [actualMellinZetaQuotient, z, hz]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show order c ≠ 0 by
    intro h
    have hv := (actualMellinZetaQuotient_analyticAt c).analyticOrderAt_eq_zero.mp
      (by rw [order_eq, h, Nat.cast_zero])
    exact hv hzero)
  have hd := order_eq c
  rw [hk] at hd
  obtain ⟨g, hg, _, _, hf⟩ := actualMellinZetaQuotient_factor c (k+1) hd
  let u := fun s : ℂ => (s-z)^k * g s
  have hu : AnalyticAt ℂ u z := by
    exact ((analyticAt_id.sub analyticAt_const).pow _).mul hg
  have he : actualMellinZetaQuotient =ᶠ[𝓝 z] fun s => (s-z)*u s := by
    filter_upwards [hf] with s hs
    change actualMellinZetaQuotient s = (s-z)^(k+1)*g s at hs
    rw [hs, pow_succ]
    dsimp only [u]
    ring
  have hd₁ : HasDerivAt actualMellinZetaQuotient (u z) z := by
    have h' := ((hasDerivAt_id z).sub_const z).mul hu.differentiableAt.hasDerivAt
    have h'' : HasDerivAt (fun s => (s-z)*u s) (u z) z := by
      refine h'.congr_deriv ?_
      simp
    exact h''.congr_of_eventuallyEq he
  have hd₂ : HasDerivAt actualMellinZetaQuotient
      (deriv riemannZeta z / z) z := by
    have h := (differentiableAt_riemannZeta (criticalPoint_ne_one c)).hasDerivAt.div
      (hasDerivAt_id z) (criticalPoint_ne_zero c)
    refine h.congr_deriv ?_
    change (deriv riemannZeta z * z - riemannZeta z * 1) / z^2 = deriv riemannZeta z / z
    rw [show riemannZeta z = 0 from hz]
    have hn : z ≠ 0 := criticalPoint_ne_zero c
    field_simp
    ring
  exact ⟨u, hu, hd₁.unique hd₂, by simpa only [pow_one] using he⟩

theorem TaylorData.tendstoUniformlyOn {c : ℝ} {m : ℕ} {a : ℂ} (h : TaylorData c m a)
    (P : ℕ → ℕ) (hP : Tendsto P atTop atTop) (hp : ∀ j, (P j).Prime)
    {R : ℝ} (hR : 0 ≤ R) :
    TendstoUniformlyOn (fun j => corrected (P j) c m) (profile m a)
      atTop (Icc (-R) R) := by
  obtain ⟨K, _, hk⟩ := h.uniform R hR
  have ht : Tendsto (fun j => K / Real.log (P j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hP))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hP.eventually hk, ht.eventually (Iio_mem_nhds hε)] with j hj hj'
  intro x hx
  rw [dist_comm, dist_eq_norm]
  exact (hj (hp j) x (abs_le.mpr hx)).trans_lt hj'

/-- The phase correction is constant in the unfolded coordinate. -/
theorem phase_eq_neg_exp {p : ℕ} (hp : p.Prime) (c : ℝ) :
    phase p c = -Complex.exp (((c * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
  have hr : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hlog : Complex.log (p : ℂ) = (Real.log (p : ℝ) : ℂ) := by simp
  have he : (Real.sqrt (p : ℝ) : ℂ) =
      Complex.exp ((Real.log (p : ℝ) : ℂ) / 2) := by
    have hs : Real.sqrt (p : ℝ) = Real.exp (Real.log (p : ℝ) / 2) := by
      rw [← Real.log_sqrt hr.le, Real.exp_log (Real.sqrt_pos.mpr hr)]
    rw [hs, Complex.ofReal_exp]
    push_cast
    rfl
  rw [phase, he, Complex.cpow_def_of_ne_zero hC, hlog, ← Complex.exp_add,
    ← Complex.exp_neg]
  congr 2
  dsimp only [MellinFrequency.criticalPoint]
  push_cast
  ring

/-- Remainder in the original, unscaled feature. -/
theorem TaylorData.remainder {c : ℝ} {m : ℕ} {a : ℂ} (h : TaylorData c m a)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p : ℕ in atTop, p.Prime → ∀ x : ℝ, |x| ≤ R →
      ‖actualPrimeUnfoldedFeature p c x - profile m a x / (phase p c * (scale p m : ℂ))‖ ≤
        K / (Real.log (p : ℝ)^(m+1) * Real.sqrt (Real.log (p : ℝ))) := by
  obtain ⟨K, hK, hk⟩ := h.uniform R hR
  refine ⟨K, hK, ?_⟩
  filter_upwards [hk] with p hpk
  intro hp x hx
  have hL := Real.log_pos (show 1 < (p : ℝ) by exact_mod_cast hp.one_lt)
  have hs : 0 < scale p m := by unfold scale; positivity
  let z := phase p c * (scale p m : ℂ)
  have hn : ‖z‖ = scale p m := by
    unfold z
    rw [norm_mul, phase_norm hp, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  have hz : z ≠ 0 := norm_pos_iff.mp (hn.symm ▸ hs)
  have he : actualPrimeUnfoldedFeature p c x - profile m a x / z =
      (corrected p c m x - profile m a x) / z := by
    rw [sub_div, corrected]
    exact congrArg (fun u => u - profile m a x / z) (mul_div_cancel_left₀ _ hz).symm
  change ‖actualPrimeUnfoldedFeature p c x - profile m a x / z‖ ≤ _
  rw [he, norm_div, hn]
  apply (div_le_div_of_nonneg_right (hpk hp x hx) hs.le).trans_eq
  rw [scale, pow_succ]
  ring

#print axioms TaylorData.uniform
#print axioms TaylorData.intrinsic
#print axioms TaylorData.at_zero
#print axioms TaylorData.tendstoUniformlyOn
#print axioms TaylorData.remainder

end RiemannResearch.RH.Pareto.PrimeFeature
