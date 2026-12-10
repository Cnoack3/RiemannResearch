import RiemannResearch.Analysis.DyadicCentralWave
import RiemannResearch.Analysis.FourierL1L2Plancherel
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Angular Fourier energy of the central dyadic profiles
The identity holds for every continuous weight on the closed dyadic box.
Both the constant main term and the logarithmic correction are covered.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23 FourierTransform
open scoped Topology FourierTransform
namespace RiemannResearch.Analysis.DyadicSignedPairRemainder

def centralBoxTransform (g : ℝ → ℂ) (y : ℝ) : ℂ :=
  ∫ s in (1:ℝ)..2, g s*ZeroOrdinate.phase y s

private theorem box_transform_fourier (g : ℝ → ℂ) (y : ℝ) :
    centralBoxTransform g y = 𝓕 ((Ioc (1:ℝ) 2).indicator g) (y/(-(2*Real.pi))) := by
  unfold centralBoxTransform
  rw [Real.fourier_real_eq_integral_exp_smul,intervalIntegral.integral_of_le (by norm_num : (1:ℝ)≤2),
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro s
  by_cases hs : s ∈ Ioc (1:ℝ) 2
  · simp only [indicator_of_mem hs,smul_eq_mul]
    have he : (-2*Real.pi*s*(y/(-(2*Real.pi))):ℝ)=y*s := by field_simp [Real.pi_ne_zero] <;> ring
    rw [he]
    simp [ZeroOrdinate.phase,mul_comm]
  · simp [indicator_of_notMem hs]

private theorem box_data {g : ℝ → ℂ} (hg : ContinuousOn g (Icc (1:ℝ) 2)) :
    let f := (Ioc (1:ℝ) 2).indicator g
    Integrable f ∧ MemLp f 2 ∧
      (∫ x, ‖f x‖^2) = ∫ x in (1:ℝ)..2, ‖g x‖^2 := by
  intro f
  have hi : Integrable f := (integrable_indicator_iff measurableSet_Ioc).mpr
    (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have he : (fun x => ‖f x‖^2) = (Ioc (1:ℝ) 2).indicator (fun x => ‖g x‖^2) := by
    funext x
    by_cases hx : x ∈ Ioc (1:ℝ) 2 <;> simp [f,hx]
  refine ⟨hi,(memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr ?_,?_⟩
  · rw [he]
    exact (integrable_indicator_iff measurableSet_Ioc).mpr
      ((hg.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  · rw [he,integral_indicator measurableSet_Ioc,intervalIntegral.integral_of_le (by norm_num : (1:ℝ)≤2)]

theorem centralBoxTransform_continuous {g : ℝ → ℂ} (hg : ContinuousOn g (Icc (1:ℝ) 2)) :
    Continuous (centralBoxTransform g) := by
  have h := (box_data hg).1
  have hfour : Continuous (𝓕 ((Ioc (1:ℝ) 2).indicator g)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ h
  simpa only [funext (box_transform_fourier g),Function.comp_def,id_eq] using
    hfour.comp (continuous_id.div_const (-(2*Real.pi)))

theorem centralBox_energy_limit {ι : Type*} {l : Filter ι} {Y : ι → ℝ}
    {g : ℝ → ℂ} (hg : ContinuousOn g (Icc (1:ℝ) 2)) (hY : Tendsto Y l atTop) :
    Tendsto (fun i => ∫ y in -(Y i)..(Y i), ‖centralBoxTransform g y‖^2)
      l (𝓝 (2*Real.pi*(∫ s in (1:ℝ)..2, ‖g s‖^2))) := by
  let f := (Ioc (1:ℝ) 2).indicator g
  obtain ⟨hf,hf2,he⟩ := box_data hg
  have hF : MemLp (𝓕 f) 2 :=
    (Lp.memLp (𝓕 (hf2.toLp f) : Lp ℂ 2 (volume : Measure ℝ))).ae_eq (fourier_toLp_ae_eq_of_integrable hf hf2)
  have hsq := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  have hπ : 0 < 2*Real.pi := by positivity
  have ht : Tendsto (fun R : ℝ => R/(2*Real.pi)) atTop atTop := tendsto_id.atTop_div_const hπ
  have hn : Tendsto (fun R : ℝ => -(R/(2*Real.pi))) atTop atBot := tendsto_neg_atTop_atBot.comp ht
  have hc := intervalIntegral_tendsto_integral hsq hn ht
  have hval : (∫ ξ, ‖𝓕 f ξ‖^2) = ∫ s in (1:ℝ)..2, ‖g s‖^2 :=
    (integral_norm_sq_fourier_of_integrable hf hf2).trans he
  rw [hval] at hc
  apply ((tendsto_const_nhds (x := 2*Real.pi)).mul (hc.comp hY)).congr
  intro i
  simp only [Function.comp_apply]
  simp_rw [box_transform_fourier]
  rw [intervalIntegral.integral_comp_div (fun ξ => ‖𝓕 f ξ‖^2) (neg_ne_zero.mpr hπ.ne')]
  simp only [neg_div_neg_eq,div_neg_eq_neg_div,smul_eq_mul]
  rw [intervalIntegral.integral_symm (a := Y i/(2*Real.pi)) (b := -(Y i/(2*Real.pi)))]
  ring

private theorem continuous_box_log : ContinuousOn (fun s : ℝ => (Real.log (s/(2*Real.pi)):ℂ)) (Icc (1:ℝ) 2) := by
  apply Complex.continuous_ofReal.comp_continuousOn
  apply (continuous_id.div_const _).continuousOn.log
  intro s hs
  change s/(2*Real.pi) ≠ 0
  exact div_ne_zero (by linarith [hs.1]) (by positivity)

theorem dyadicPhaseShape_continuous : Continuous dyadicPhaseShape := by
  have he : centralBoxTransform (fun _ => (1:ℂ)) = dyadicPhaseShape := by
    funext y
    simp [centralBoxTransform,dyadicPhaseShape]
  rw [← he]
  exact centralBoxTransform_continuous continuousOn_const

theorem centralSlopeShape_continuous : Continuous centralSlopeShape :=
  centralBoxTransform_continuous continuous_box_log

theorem dyadicPhaseShape_energy {ι : Type*} {l : Filter ι} {Y : ι → ℝ} (hY : Tendsto Y l atTop) :
    Tendsto (fun i => ∫ y in -(Y i)..(Y i), ‖dyadicPhaseShape y‖^2) l (𝓝 (2*Real.pi)) := by
  simpa [dyadicPhaseShape,centralBoxTransform,show (2:ℝ)-1=1 by norm_num] using
    centralBox_energy_limit (g := fun _ => (1:ℂ)) continuousOn_const hY

theorem centralSlopeShape_energy {ι : Type*} {l : Filter ι} {Y : ι → ℝ} (hY : Tendsto Y l atTop) :
    Tendsto (fun i => ∫ y in -(Y i)..(Y i), ‖centralSlopeShape y‖^2)
      l (𝓝 (2*Real.pi*(∫ s in (1:ℝ)..2, ‖(Real.log (s/(2*Real.pi)):ℂ)‖^2))) :=
  centralBox_energy_limit continuous_box_log hY

end RiemannResearch.Analysis.DyadicSignedPairRemainder
