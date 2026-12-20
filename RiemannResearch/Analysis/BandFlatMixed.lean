/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.BandBulk
import RiemannResearch.Analysis.BandFlatLimit
import RiemannResearch.Analysis.BandHorizontalPrefix

/-! # The mixed term with the flat background

The Abel transform of the horizontal prefix has two endpoint terms and the
ordinary transform multiplied by α log T. In the mixed product with the
flat background we use |α| times the modulus of that background, which is
bounded by 1/π. Plancherel then applies to the prefix itself. The bound
for the continuous bulk error follows from its physical density. The
resulting mixed term agrees asymptotically with the flat energy on every
fixed band of positive radius, including bands extending past frequency
one. The square of the horizontal Abel amplitude still requires a sharp
arithmetic estimate.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open ActualZeroOrdinate MontgomeryPositiveGap ZeroOrdinate

private def flatCross (T r α : ℝ) : ℝ :=
  zeroSumFilter r α * ((ordinateSum T (α * Real.log T) - flatBandAmplitude T α) *
    conj (flatBandAmplitude T α)).re

private theorem flatCross_continuous (T r : ℝ) : Continuous (flatCross T r) := by
  have hF := continuous_flatBandAmplitude T
  exact (flatFilter_continuous r).mul (Complex.continuous_re.comp
    (((flatProjected_continuous T).sub hF).mul (Complex.continuous_conj.comp hF)))

private theorem flatMixed_sub_eq {B : ℝ} (hB : 0 ≤ B) (T r : ℝ) :
    flatBandMixed T r B - flatBandEnergy T r B =
      (∫ α in (-B)..B, flatCross T r α) / flatBandMass T := by
  have hF := continuous_flatBandAmplitude T
  have hm : IntervalIntegrable (fun α => zeroSumFilter r α *
      (ordinateSum T (α * Real.log T) * conj (flatBandAmplitude T α)).re) volume (-B) B :=
    ((flatFilter_continuous r).mul (Complex.continuous_re.comp
      ((flatProjected_continuous T).mul (Complex.continuous_conj.comp hF)))).intervalIntegrable _ _
  have hf : IntervalIntegrable (fun α => zeroSumFilter r α * ‖flatBandAmplitude T α‖ ^ 2)
      volume (-B) B := ((flatFilter_continuous r).mul (hF.norm.pow 2)).intervalIntegrable _ _
  unfold flatBandMixed flatBandEnergy flatCross
  simp only [sub_mul, Complex.sub_re, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq, mul_sub]
  rw [intervalIntegral.integral_sub hm hf]
  simp only [intervalIntegral.integral_of_le (neg_le_self hB),
    integral_Ioc_eq_integral_Ioo, sub_div]

private theorem flat_young (x y : ℝ) {L : ℝ} (hL : 0 < L) :
    x * y ≤ L * x ^ 2 + y ^ 2 / L := by
  have hh : x * y - L * x ^ 2 ≤ y ^ 2 / L := by
    apply (le_div_iff₀ hL).mpr
    nlinarith only [sq_nonneg (L * x - y), sq_nonneg (L * x), sq_nonneg y]
  linarith only [hh]

theorem band_residual_norm_bound {T K : ℝ} (hT : 1 < T)
    (hc : ∀ t ∈ Icc (1 : ℝ) T, |bandHorizontalPrefix t| ≤ K * Real.log T) (α : ℝ) :
    ‖ordinateSum T (α * Real.log T) - flatBandAmplitude T α‖ ≤
      2 * K * Real.log T + ‖bandPrefixTransform T α‖ * (|α| * Real.log T) +
        ‖bandBulkFlatError T α‖ := by
  let u := α * Real.log T
  let H := fun t => (bandHorizontalPrefix t : ℂ) * phase u t
  let P := bandPrefixTransform T α * ((u : ℂ) * Complex.I)
  let E := bandBulkFlatError T α
  have hL := Real.log_pos hT
  have he : ordinateSum T u - flatBandAmplitude T α = (H T - H 1 - P) + E := by
    unfold E bandBulkFlatError bandTransform
    rw [ordinateSum_eq_horizontal_add_bulk hT.le, show u = α * Real.log T from rfl,
      bandPrefix_abel_eq hT.le]
    dsimp only [H, P, u]
    ring
  have hn (t : ℝ) : ‖H t‖ = |bandHorizontalPrefix t| := by
    simp only [H, norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hp : ‖P‖ = ‖bandPrefixTransform T α‖ * (|α| * Real.log T) := by
    simp only [P, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      u, abs_of_pos hL]
  have hh : ‖H T - H 1‖ ≤ 2 * K * Real.log T := by
    have h := norm_sub_le (H T) (H 1)
    rw [hn, hn] at h
    linarith only [h, hc T ⟨hT.le, le_rfl⟩, hc 1 ⟨le_rfl, hT.le⟩]
  change ‖ordinateSum T u - flatBandAmplitude T α‖ ≤ _
  rw [he, ← hp]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add hh (le_refl _))) (le_refl _))

private theorem flatCross_bound {T K : ℝ} (hT : 1 < T)
    (hc : ∀ t ∈ Icc (1 : ℝ) T, |bandHorizontalPrefix t| ≤ K * Real.log T) (r α : ℝ) :
    |flatCross T r α| ≤ 8 * r ^ 2 * ((4 * K ^ 2 + 1) * (Real.log T) ^ 3 +
      (2 * ‖flatBandAmplitude T α‖ ^ 2 + ‖bandPrefixTransform T α‖ ^ 2) / Real.log T +
      Real.log T * ‖bandBulkFlatError T α‖ ^ 2) := by
  let L := Real.log T
  let f := ‖flatBandAmplitude T α‖
  let x := ‖bandPrefixTransform T α‖
  let e := ‖bandBulkFlatError T α‖
  let z := ordinateSum T (α * Real.log T) - flatBandAmplitude T α
  have hL : 0 < L := Real.log_pos hT
  have hf : 0 ≤ f := norm_nonneg _
  have hx : 0 ≤ x := norm_nonneg _
  have ha : |α| * f ≤ 1 := (flatBandAmplitude_frequency_bound hT α).trans (by
    apply (div_le_iff₀ Real.pi_pos).mpr
    linarith [Real.pi_gt_three])
  have hh : ‖z‖ * f ≤ 2 * K * L * f + L * x + e * f := calc
    _ ≤ (2 * K * L + x * (|α| * L) + e) * f :=
      mul_le_mul_of_nonneg_right (band_residual_norm_bound hT hc α) hf
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left ha (mul_nonneg hL.le hx)]
  have hb : ‖z‖ * f ≤ (4 * K ^ 2 + 1) * L ^ 3 + (2 * f ^ 2 + x ^ 2) / L + L * e ^ 2 := calc
    _ ≤ _ := hh
    _ ≤ (L * (2 * K * L) ^ 2 + f ^ 2 / L) + (L * L ^ 2 + x ^ 2 / L) + (L * e ^ 2 + f ^ 2 / L) :=
      add_le_add (add_le_add (flat_young _ _ hL) (flat_young _ _ hL)) (flat_young _ _ hL)
    _ = _ := by ring
  have hr : |(z * conj (flatBandAmplitude T α)).re| ≤ ‖z‖ * f := by
    have h := Complex.abs_re_le_norm (z * conj (flatBandAmplitude T α))
    simpa only [norm_mul, Complex.norm_conj] using h
  unfold flatCross
  rw [abs_mul, abs_of_nonneg (zeroSumFilter_nonneg _ _)]
  exact mul_le_mul (flatFilter_le _ _) (hr.trans hb) (abs_nonneg _) (by positivity)

theorem flatBandMixed_sub_energy_estimate :
    ∃ K ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ᶠ T : ℝ in atTop, ∀ r B : ℝ, 0 ≤ B →
      |flatBandMixed T r B - flatBandEnergy T r B| ≤
        8 * r ^ 2 * (K * B * (Real.log T ^ 2 / T) + C / Real.log T) := by
  obtain ⟨K, hK, hk⟩ := bandPrefixTransform_bounds
  obtain ⟨C, hC, hc⟩ := bandBulkFlat_error_integral
  refine ⟨4 * Real.pi * (4 * K ^ 2 + 1), by positivity,
    2 + (2 * Real.pi * K) ^ 2 + C, by positivity, ?_⟩
  filter_upwards [hk, eventually_gt_atTop (1 : ℝ)] with T hpre hT
  intro r B hB
  let L := Real.log T
  let D := flatBandMass T
  let H := (4 * K ^ 2 + 1) * L ^ 3
  let A := fun α => ‖flatBandAmplitude T α‖ ^ 2
  let P := fun α => ‖bandPrefixTransform T α‖ ^ 2
  let E := fun α => ‖bandBulkFlatError T α‖ ^ 2
  have hL : 0 < L := Real.log_pos hT
  have hD : 0 < D := flatBandMass_pos hT
  have hTp : 0 < T := zero_lt_one.trans hT
  have ha : IntervalIntegrable A volume (-B) B :=
    ((continuous_flatBandAmplitude T).norm.pow 2).intervalIntegrable _ _
  have hp : IntervalIntegrable P volume (-B) B := (hpre.2.1.norm.pow 2).intervalIntegrable _ _
  have he : IntervalIntegrable E volume (-B) B :=
    ((continuous_bandBulkFlatError T).norm.pow 2).intervalIntegrable _ _
  have hx : IntervalIntegrable (fun α => (2 * A α + P α) / L) volume (-B) B :=
    ((ha.const_mul 2).add hp).div_const L
  have hy := he.const_mul L
  have hconst : IntervalIntegrable (fun _ : ℝ => H) volume (-B) B := intervalIntegrable_const
  have hsum : IntervalIntegrable (fun α => H + (2 * A α + P α) / L) volume (-B) B :=
    hconst.add hx
  have hint : (∫ α in (-B)..B, |flatCross T r α|) ≤
      8 * r ^ 2 * (2 * B * H + (2 * D + (2 * Real.pi * K) ^ 2 * D) / L + L * (C / L ^ 2 * D)) := by
    have hi : (∫ α in (-B)..B, |flatCross T r α|) ≤
        ∫ α in (-B)..B, 8 * r ^ 2 * (H + (2 * A α + P α) / L + L * E α) :=
      intervalIntegral.integral_mono_on (neg_le_self hB)
        ((flatCross_continuous T r).abs.intervalIntegrable _ _)
        (((hconst.add hx).add hy).const_mul _) (fun α _ => flatCross_bound hT hpre.1 r α)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hsum hy,
      intervalIntegral.integral_add hconst hx, intervalIntegral.integral_const,
      intervalIntegral.integral_div, intervalIntegral.integral_add (ha.const_mul 2) hp,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, smul_eq_mul,
      show B - -B = 2 * B by ring] at hi
    have ha' : (∫ α in (-B)..B, A α) ≤ D := flatBandAmplitude_energy_le hT hB
    have hp' : (∫ α in (-B)..B, P α) ≤ (2 * Real.pi * K) ^ 2 * D := hpre.2.2 B hB
    have he' : (∫ α in (-B)..B, E α) ≤ C / L ^ 2 * D := (div_le_iff₀ hD).mp (hc hT hB)
    apply hi.trans
    gcongr
  rw [flatMixed_sub_eq hB, abs_div, abs_of_pos hD]
  calc
    _ ≤ (8 * r ^ 2 * (2 * B * H + (2 * D + (2 * Real.pi * K) ^ 2 * D) / L +
        L * (C / L ^ 2 * D))) / D :=
      div_le_div_of_nonneg_right
        ((intervalIntegral.abs_integral_le_integral_abs (neg_le_self hB)).trans hint) hD.le
    _ = _ := by
      dsimp only [H, D, L, flatBandMass]
      have hl := (Real.log_pos hT).ne'
      field_simp
      ring

theorem flatBandMixed_sub_energy_tendsto {B : ℝ → ℝ} (hB : ∀ᶠ T : ℝ in atTop, 0 ≤ B T)
    (hsize : Tendsto (fun T : ℝ => B T * (Real.log T ^ 2 / T)) atTop (𝓝 0)) (r : ℝ) :
    Tendsto (fun T : ℝ => flatBandMixed T r (B T) - flatBandEnergy T r (B T)) atTop (𝓝 0) := by
  obtain ⟨K, _, C, _, hest⟩ := flatBandMixed_sub_energy_estimate
  have hz : Tendsto (fun T : ℝ => 8 * r ^ 2 * (K * B T * (Real.log T ^ 2 / T) + C / Real.log T))
      atTop (𝓝 0) := by
    have hk : Tendsto (fun T : ℝ => K * B T * (Real.log T ^ 2 / T)) atTop (𝓝 0) := by
      simpa only [mul_zero, mul_assoc] using hsize.const_mul K
    simpa only [mul_zero, zero_add] using
      (hk.add (Real.tendsto_log_atTop.const_div_atTop C)).const_mul (8 * r ^ 2)
  apply squeeze_zero_norm' _ hz
  filter_upwards [hB, hest] with T hb he
  exact he r (B T) hb

theorem flatBandMixed_tendsto (r : ℝ) {B : ℝ} (hB : 0 < B) :
    Tendsto (fun T : ℝ => flatBandMixed T r B) atTop (𝓝 (4 * r ^ 2)) := by
  have hl : Tendsto (fun T : ℝ => (Real.log T) ^ 2 / T) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp Real.tendsto_log_atTop
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simp only [Function.comp_apply, Real.exp_neg, Real.exp_log hT, div_eq_mul_inv]
  have hs : Tendsto (fun T : ℝ => B * (Real.log T ^ 2 / T)) atTop (𝓝 0) := by
    simpa using hl.const_mul B
  have he := flatBandMixed_sub_energy_tendsto (B := fun _ => B)
    (Eventually.of_forall fun _ => hB.le) hs r
  simpa only [sub_add_cancel, zero_add] using he.add (flatBandEnergy_tendsto r hB)

end RiemannResearch.Analysis.MontgomeryPrimeTrace
