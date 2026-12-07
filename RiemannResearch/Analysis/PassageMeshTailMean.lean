/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Row means from the exponential KMT tail

For a shifted exponential upper tail the excess mean is bounded by its exact
integrated envelope. This gives the expected mesh error directly from the
tail version of the KMT approximation, without a separate integrability input.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace RiemannResearch.Analysis.PassageMeshTailMean

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem mean_of_exponential_tail {X : Ω → ℝ} (hX : AEMeasurable X μ) (h0 : 0 ≤ᵐ[μ] X)
    {a K rate : ℝ} (hK : 0 ≤ K) (hrate : 0 < rate)
    (htail : ∀ t : ℝ, 0 < t → μ.real {ω | a+t < X ω} ≤ K * Real.exp (-rate*t)) :
    Integrable X μ ∧ (∫ ω, X ω ∂μ) ≤ a + K/rate := by
  let Y (ω : Ω) := max (X ω-a) 0
  let g (t : ℝ) := K * Real.exp (-rate*t)
  let ν := volume.restrict (Ioi (0:ℝ))
  have hYm : AEMeasurable Y μ := (hX.sub_const a).max aemeasurable_const
  have hYn : 0 ≤ᵐ[μ] Y := ae_of_all μ fun _ => le_max_right _ _
  have hgn : 0 ≤ᵐ[ν] g := ae_of_all _ fun t => mul_nonneg hK (Real.exp_pos _).le
  have hgi : Integrable g ν := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hrate) 0).const_mul K
  have hset (t : ℝ) (ht : 0<t) : {ω | t < Y ω} = {ω | a+t < X ω} := by
    ext ω
    change (t < max (X ω-a) 0) ↔ a+t < X ω
    rw [lt_max_iff,or_iff_left (not_lt.mpr ht.le)]
    constructor <;> intro h <;> linarith
  have hbound : (∫⁻ ω, ENNReal.ofReal (Y ω) ∂μ) ≤ ∫⁻ t, ENNReal.ofReal (g t) ∂ν := by
    rw [lintegral_eq_lintegral_meas_lt μ hYn hYm]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [hset t ht]
    calc
      μ {ω | a+t < X ω} = ENNReal.ofReal (μ.real {ω | a+t < X ω}) :=
        (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (htail t ht)
  have hgf := (hasFiniteIntegral_iff_ofReal hgn).mp hgi.hasFiniteIntegral
  have hYi : Integrable Y μ :=
    ⟨hYm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hYn).mpr (lt_of_le_of_lt hbound hgf)⟩
  have hEY : (∫ ω, Y ω ∂μ) ≤ ∫ t, g t ∂ν := by
    rw [integral_eq_lintegral_of_nonneg_ae hYn hYi.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae hgn hgi.aestronglyMeasurable]
    exact ENNReal.toReal_mono hgf.ne hbound
  have heg : (∫ t, g t ∂ν) = K/rate := by
    change (∫ t in Ioi (0:ℝ), K*Real.exp (-rate*t)) = _
    rw [integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos hrate)]
    simp only [mul_zero,Real.exp_zero,neg_div_neg_eq]
    ring
  have hp (ω : Ω) : X ω ≤ a+Y ω := by
    have h := le_max_left (X ω-a) 0
    dsimp [Y]
    linarith
  have hdom : Integrable (fun ω => a+Y ω) μ := (integrable_const _).add hYi
  have hXi : Integrable X μ := hdom.mono' hX.aestronglyMeasurable (by
    filter_upwards [h0] with ω h
    rw [Real.norm_eq_abs,abs_of_nonneg h]
    exact hp ω)
  refine ⟨hXi,(integral_mono hXi hdom hp).trans ?_⟩
  rw [integral_add (integrable_const _) hYi]
  simpa only [integral_const,probReal_univ,one_smul] using add_le_add_right (hEY.trans_eq heg) a

/-- Version on the physical clock. A mesh error is rescaled by sqrt m before
applying the KMT inequality. -/
theorem scaled_mesh_mean {m : ℕ} (hm : 0<m) {E : Ω → ℝ}
    (hE : AEMeasurable E μ) (h0 : 0 ≤ᵐ[μ] E) {a K rate : ℝ} (hK : 0 ≤ K) (hrate : 0<rate)
    (htail : ∀ t : ℝ, 0 < t →
      μ.real {ω | a+t < Real.sqrt m*E ω} ≤ K*Real.exp (-rate*t)) :
    Integrable E μ ∧ (∫ ω, E ω ∂μ) ≤ (a+K/rate)/Real.sqrt m := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hs := Real.sqrt_pos.mpr hm0
  obtain ⟨hi,he⟩ := mean_of_exponential_tail μ
    (X:=fun ω => Real.sqrt m*E ω) (aemeasurable_const.mul hE)
    (h0.mono fun ω h => mul_nonneg hs.le h) hK hrate htail
  have hback := hi.const_mul (Real.sqrt m)⁻¹
  have hb (ω : Ω) : (Real.sqrt m)⁻¹*(Real.sqrt m*E ω)=E ω := by
    rw [← mul_assoc,inv_mul_cancel₀ hs.ne',one_mul]
  have hei : Integrable E μ := by simpa only [Pi.mul_apply,Pi.one_apply,hb] using hback
  refine ⟨hei,(le_div_iff₀ hs).mpr ?_⟩
  rw [integral_const_mul] at he
  simpa only [mul_comm] using he

/-- Expected interpolation error of order log m / sqrt m as required by the
cubic passage law. The source inequality is only needed at positive excesses. -/
theorem logarithmic_mesh_mean {m : ℕ} (hm : 0<m) {E : Ω → ℝ}
    (hE : AEMeasurable E μ) (h0 : 0 ≤ᵐ[μ] E) {C K rate : ℝ} (hK : 0 ≤ K) (hrate : 0<rate)
    (htail : ∀ t : ℝ, 0 < t →
      μ.real {ω | C*Real.log (2+(m:ℝ))+t < Real.sqrt m*E ω} ≤ K*Real.exp (-rate*t)) :
    Integrable E μ ∧ (∫ ω, E ω ∂μ) ≤
      (C+(K/rate)/Real.log 2)*Real.log (2+(m:ℝ))/Real.sqrt m := by
  obtain ⟨hi,he⟩ := scaled_mesh_mean μ hm hE h0 hK hrate htail
  refine ⟨hi,he.trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))⟩
  rw [add_mul]
  apply add_le_add_right
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  calc
    K/rate = ((K/rate)/Real.log 2)*Real.log 2 := (div_mul_cancel₀ _ h2.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (le_add_of_nonneg_right (Nat.cast_nonneg m)))
      (div_nonneg (div_nonneg hK hrate.le) h2.le)

end RiemannResearch.Analysis.PassageMeshTailMean
