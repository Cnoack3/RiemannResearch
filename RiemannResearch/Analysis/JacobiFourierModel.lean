import RiemannResearch.Analysis.JacobiLagSeries
import RiemannResearch.Analysis.JacobiFixedCapture
import RiemannResearch.Analysis.FourierL1L2Plancherel
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Fourier model on the moving rational arcs

Source: JacobiFixedCapture.md, signed main term. We use L² convergence in the
spatial variable and contraction of Fourier cutoffs, so no pointwise Fourier
decay bound is needed. This module concerns the continuous model.
-/
noncomputable section
open MeasureTheory Filter FourierTransform
open scoped Topology ComplexConjugate
namespace RiemannResearch.Analysis.JacobiGap

local notation "H₂" => Lp ℂ 2 (volume : Measure ℝ)

private theorem sq_int (f : H₂) : (∫ x, ‖f x‖ ^ 2) = ‖f‖ ^ 2 := by
  have h := L2.inner_def (𝕜 := ℂ) f f
  simp only [inner_self_eq_norm_sq_to_K] at h
  norm_cast at h
  exact h.symm

private theorem dominated_two {f : ℕ → ℝ → ℂ} {g : ℝ → ℂ}
    (hf : ∀ n, MemLp (f n) 2) (hg : MemLp g 2)
    {b : ℝ → ℝ} (hb : Integrable b)
    (hbound : ∀ᶠ n in atTop, ∀ x, ‖f n x - g x‖ ^ 2 ≤ b x)
    (hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  have hi : Tendsto (fun n => ∫ x, ‖f n x - g x‖ ^ 2) atTop
      (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence b
    · exact Eventually.of_forall fun n =>
        ((memLp_two_iff_integrable_sq_norm ((hf n).sub hg).aestronglyMeasurable).mp
          ((hf n).sub hg)).aestronglyMeasurable
    · filter_upwards [hbound] with n hn
      exact ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hn x
    · exact hb
    · exact ae_of_all _ fun x => by
        simpa using ((hlim x).sub_const (g x)).norm.pow 2
  rw [integral_zero] at hi
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs := hi.sqrt
  rw [Real.sqrt_zero] at hs
  refine hs.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [← MemLp.toLp_sub, ← Real.sqrt_sq (norm_nonneg _), ← sq_int]
  congr 1
  apply integral_congr_ae
  filter_upwards [((hf n).sub hg).coeFn_toLp] with x hx
  rw [hx, Pi.sub_apply]

def spatial (X : ℕ) (t : ℝ) : ℝ → ℂ :=
  (Set.Icc (1:ℝ) (2 + 2 / X)).indicator fun u =>
    ((Real.log X / Real.log ((X:ℝ)*u) : ℝ) : ℂ) *
      Complex.exp (Complex.I * t * Real.log u)

def ideal (t : ℝ) : ℝ → ℂ :=
  (Set.Icc (1:ℝ) 2).indicator fun u => Complex.exp (Complex.I * t * Real.log u)

private def dom : ℝ → ℝ := (Set.Icc (1:ℝ) 4).indicator (fun _ => 1)

private theorem dom_mem : MemLp dom 2 :=
  (memLp_indicator_iff_restrict measurableSet_Icc).mpr (memLp_const _)

private theorem spatial_bound (X : ℕ) (t u : ℝ) : ‖spatial X t u‖ ≤ dom u := by
  by_cases hu : u ∈ Set.Icc (1:ℝ) (2 + 2 / X)
  · have hx : (X:ℝ) = 0 ∨ 1 ≤ (X:ℝ) := by exact_mod_cast Nat.eq_zero_or_pos X
    have hu4 : u ∈ Set.Icc (1:ℝ) 4 := by
      refine ⟨hu.1, hu.2.trans ?_⟩
      rcases hx with h|h
      · norm_num [h]
      · have := div_le_self (by norm_num : (0:ℝ) ≤ 2) h
        linarith
    rw [spatial, Set.indicator_of_mem hu, dom, Set.indicator_of_mem hu4]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have he : ‖Complex.exp (Complex.I * t * Real.log u)‖ = 1 := by simp [Complex.norm_exp]
    rw [he, mul_one]
    rcases hx with h|h
    · simp [h]
    have hle := Real.log_le_log (by linarith : (0:ℝ) < X)
      (le_mul_of_one_le_right (by positivity) hu.1)
    have h0 := Real.log_nonneg h
    have h1 := h0.trans hle
    rw [abs_of_nonneg (div_nonneg h0 h1)]
    rcases h1.eq_or_lt with e|e
    · simp [← e]
    exact (div_le_one e).mpr hle
  · rw [spatial, Set.indicator_of_notMem hu, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

private theorem ideal_bound (t u : ℝ) : ‖ideal t u‖ ≤ dom u := by
  by_cases hu : u ∈ Set.Icc (1:ℝ) 2
  · have h := Set.Icc_subset_Icc le_rfl (by norm_num : (2:ℝ) ≤ 4) hu
    simp [ideal, hu, dom, h, Complex.norm_exp]
  · rw [ideal, Set.indicator_of_notMem hu, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

private theorem spatial_mem (X : ℕ) (t : ℝ) : MemLp (spatial X t) 2 := by
  refine dom_mem.mono' ?_ (ae_of_all _ (spatial_bound X t))
  unfold spatial
  apply Measurable.aestronglyMeasurable
  apply Measurable.indicator _ measurableSet_Icc
  fun_prop

private theorem ideal_mem (t : ℝ) : MemLp (ideal t) 2 := by
  refine dom_mem.mono' ?_ (ae_of_all _ (ideal_bound t))
  unfold ideal
  apply Measurable.aestronglyMeasurable
  apply Measurable.indicator _ measurableSet_Icc
  fun_prop

private theorem spatial_lim (t u : ℝ) :
    Tendsto (fun X => spatial X t u) atTop (𝓝 (ideal t u)) := by
  have hN : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  by_cases hl : 1 ≤ u
  · by_cases hr : u ≤ 2
    · have hu : 0 < u := by linarith
      have hL : Tendsto (fun X : ℕ => Real.log X + Real.log u) atTop atTop := by
        refine tendsto_atTop.2 fun b => ?_
        filter_upwards [(Real.tendsto_log_atTop.comp hN).eventually
          (eventually_ge_atTop (b - Real.log u))] with X hX
        exact sub_le_iff_le_add.mp hX
      have hD : Tendsto (fun X : ℕ => Real.log X / Real.log ((X:ℝ)*u))
          atTop (𝓝 1) := by
        have h0 := hL.const_div_atTop (Real.log u)
        have hd := (tendsto_const_nhds (x := (1:ℝ))).sub h0
        rw [sub_zero] at hd
        refine hd.congr' ?_
        filter_upwards [eventually_gt_atTop (1:ℕ)] with X hX
        have hx : (1:ℝ) < X := by exact_mod_cast hX
        have hn : 0 < Real.log X + Real.log u :=
          add_pos_of_pos_of_nonneg (Real.log_pos hx) (Real.log_nonneg hl)
        change 1 - Real.log u / (Real.log X + Real.log u) = Real.log X / Real.log ((X:ℝ)*u)
        rw [Real.log_mul (by positivity) hu.ne']
        field_simp
        <;> ring
      rw [ideal, Set.indicator_of_mem (show u ∈ Set.Icc (1:ℝ) 2 from ⟨hl,hr⟩)]
      have hc := hD.ofReal.mul_const
        (Complex.exp (Complex.I * t * Real.log u))
      rw [Complex.ofReal_one,one_mul] at hc
      refine hc.congr' (Eventually.of_forall fun X => ?_)
      have huX : u ∈ Set.Icc (1:ℝ) (2 + 2/X) :=
        ⟨hl,hr.trans (le_add_of_nonneg_right (by positivity))⟩
      simp only [spatial, Set.indicator_of_mem huX]
    · have hd := (hN.const_div_atTop 2).const_add 2
      rw [add_zero] at hd
      apply tendsto_const_nhds.congr'
      filter_upwards [hd.eventually (Iio_mem_nhds (not_le.mp hr))] with X hX
      have huX : ¬ u ≤ 2 + 2 / (X:ℝ) := not_le.mpr hX
      simp [spatial, ideal, Set.mem_Icc, hr, huX]
  · apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun X => by simp [ideal, spatial, Set.mem_Icc, hl]

private def bulk (X : ℕ) (t : ℝ) : H₂ := (spatial_mem X t).toLp _
private def target (t : ℝ) : H₂ := (ideal_mem t).toLp _

private theorem bulk_lim (t : ℝ) : Tendsto (fun X => bulk X t) atTop (𝓝 (target t)) := by
  have hd := (memLp_two_iff_integrable_sq_norm dom_mem.aestronglyMeasurable).mp dom_mem
  refine dominated_two (fun X => spatial_mem X t) (ideal_mem t) (hd.const_mul 4)
    (Eventually.of_forall fun X u => ?_) (spatial_lim t)
  have h := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
    (add_le_add (spatial_bound X t u) (ideal_bound t u))) 2
  simp only [Real.norm_eq_abs, sq_abs]
  linarith

def arcBand (X q : ℕ) : Set ℝ :=
  Set.Icc (-((quarterCut X:ℝ) / (max q 1:ℕ))) ((quarterCut X:ℝ) / (max q 1:ℕ))

def multiplier (X q : ℕ) (v : ℝ) : ℂ :=
  if q ≤ quarterCut X then
    (arcBand X q).indicator (fun y => Complex.exp
      (((-4 * Real.pi * y / X : ℝ) : ℂ) * Complex.I)) v
  else 0

private theorem m_bound (X q : ℕ) (v : ℝ) : ‖multiplier X q v‖ ≤ 1 := by
  unfold multiplier
  split_ifs
  · by_cases h : v ∈ arcBand X q <;> simp [h,Complex.norm_exp]
  · simp

private theorem m_lim (q : ℕ) (v : ℝ) :
    Tendsto (fun X => multiplier X q v) atTop (𝓝 1) := by
  have hN : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hQ : Tendsto quarterCut atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    have h := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp hN
    filter_upwards [h.eventually (eventually_ge_atTop (k:ℝ))] with X hX
    exact Nat.le_floor hX
  have hw := (hN.comp hQ).atTop_div_const
    (show 0 < ((max q 1 : ℕ) : ℝ) by positivity)
  have hp := (hN.const_div_atTop (-4 * Real.pi * v))
  have hc := (hp.ofReal.mul_const
    Complex.I).cexp
  rw [Complex.ofReal_zero,zero_mul,Complex.exp_zero] at hc
  refine hc.congr' ?_
  filter_upwards [hQ.eventually (eventually_ge_atTop q),
    hw.eventually (eventually_ge_atTop |v|)] with X hq hv
  have hh : v ∈ arcBand X q := abs_le.mp hv
  simp [multiplier,hq,hh]

private theorem m_mem (X q : ℕ) (f : H₂) :
    MemLp (fun v => multiplier X q v * f v) 2 := by
  have hm : Measurable (multiplier X q) := by
    unfold multiplier
    by_cases h : q ≤ quarterCut X
    · simp only [if_pos h, arcBand]
      apply Measurable.indicator _ measurableSet_Icc
      fun_prop
    · simp [h]
  refine (Lp.memLp f).mono ?_ (ae_of_all _ fun v => ?_)
  · exact hm.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (m_bound _ _ _)

private def cut (X q : ℕ) (f : H₂) : H₂ := (m_mem X q f).toLp _

private theorem cut_le (X q : ℕ) (f : H₂) : ‖cut X q f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(m_mem X q f).coeFn_toLp] with v hv
  rw [cut, hv, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (m_bound _ _ _)

private theorem cut_lim (q : ℕ) (f : ℕ → H₂) (g : H₂) (h : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun X => cut X q (f X)) atTop (𝓝 g) := by
  have h0 : Tendsto (fun X => cut X q g) atTop (𝓝 g) := by
    have hi := (memLp_two_iff_integrable_sq_norm
      (Lp.memLp g).aestronglyMeasurable).mp (Lp.memLp g)
    have he : (Lp.memLp g).toLp g = g := by
      apply Lp.ext
      exact (Lp.memLp g).coeFn_toLp
    conv_rhs => rw [← he]
    refine dominated_two (fun X => m_mem X q g) (Lp.memLp g) (hi.const_mul 4)
      (Eventually.of_forall fun X v => ?_) (fun v => ?_)
    · have hs := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ (g v)).trans
        (add_le_add (show ‖multiplier X q v * g v‖ ≤ ‖g v‖ by
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (m_bound _ _ _)) le_rfl)) 2
      linarith
    · simpa using (m_lim q v).mul_const (g v)
  have hd : Tendsto (fun X => cut X q (f X) - cut X q g) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun X => ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp h)
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (cut X q (f X)) (cut X q g), Lp.coeFn_sub (f X) g,
      (m_mem X q (f X)).coeFn_toLp, (m_mem X q g).coeFn_toLp] with v ha hb hc hd
    rw [ha,hb, Pi.sub_apply, Pi.sub_apply, cut, cut, hc, hd, ← mul_sub, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (m_bound _ _ _)
  simpa only [sub_add_cancel,zero_add] using hd.add h0

/-- The lag multiplier is on the negative-frequency Mellin wave. -/
def modelFactor (t : ℝ) (X q : ℕ) : ℂ :=
  inner ℂ (𝓕 (bulk X 0)) (cut X q (𝓕 (bulk X t)))

private theorem target_inner (t : ℝ) :
    inner ℂ (target 0) (target t) = dyadicProfile t := by
  rw [L2.inner_def,dyadicProfile,← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [(ideal_mem 0).coeFn_toLp, (ideal_mem t).coeFn_toLp] with x hx hy
  rw [target,target,hx,hy]
  by_cases h : x ∈ Set.Icc (1:ℝ) 2 <;> simp [ideal,h,RCLike.inner_apply]

theorem modelFactor_limit (t : ℝ) (q : ℕ) :
    Tendsto (fun X => modelFactor t X q) atTop (𝓝 (dyadicProfile t)) := by
  have ht (s : ℝ) : Tendsto (fun X => 𝓕 (bulk X s)) atTop (𝓝 (𝓕 (target s))) :=
    ((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.tendsto _).comp (bulk_lim s)
  rw [← target_inner,← Lp.inner_fourier_eq]
  exact (ht 0).inner (cut_lim q _ _ (ht t))

theorem modelFactor_bound (t : ℝ) :
    ∃ K : ℝ, ∀ᶠ X in atTop, ∀ q, ‖modelFactor t X q‖ ≤ K := by
  refine ⟨‖target 0‖ * ‖target t‖ + 1, ?_⟩
  have h := (bulk_lim 0).norm.mul (bulk_lim t).norm
  filter_upwards [h.eventually (Iio_mem_nhds (lt_add_one _))] with X hX q
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (cut_le _ _ _)
    (norm_nonneg _)).trans ?_)
  rw [Lp.norm_fourier_eq,Lp.norm_fourier_eq]
  exact le_of_lt hX

private theorem spatial_L1 (X : ℕ) (t : ℝ) : Integrable (spatial X t) := by
  have hd : Integrable dom :=
    (show IntegrableOn (fun _ => (1:ℝ)) (Set.Icc (1:ℝ) 4) volume from
      continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  exact hd.mono' (spatial_mem X t).aestronglyMeasurable (ae_of_all _ (spatial_bound X t))

theorem modelFactor_integral (t : ℝ) (X q : ℕ) :
    modelFactor t X q =
      ∫ v, multiplier X q v * 𝓕 (spatial X t) v * conj (𝓕 (spatial X 0) v) := by
  rw [modelFactor, L2.inner_def]
  have ht (s : ℝ) : (fun v => (𝓕 (bulk X s)) v) =ᵐ[volume] 𝓕 (spatial X s) :=
    fourier_toLp_ae_eq_of_integrable (spatial_L1 X s) (spatial_mem X s)
  apply integral_congr_ae
  filter_upwards [(m_mem X q (𝓕 (bulk X t))).coeFn_toLp, ht 0, ht t] with v hv h0 h1
  rw [cut,hv,h0,h1,RCLike.inner_apply]

def signedModel (X : ℕ) (t : ℝ) :=
  ∑' q, (lagCoefficient q : ℂ) * modelFactor t X q

theorem capture_of_model_error {R : ℕ → ℕ → ℝ} {S : ℝ}
    (hd : HasSum (fun q => (lagCoefficient q : ℂ)) (S : ℂ))
    (he : ∀ t, Tendsto (fun X => normalizedMajor R quarterCut X t - signedModel X t)
      atTop (𝓝 0)) :
    FixedCapture R quarterCut (3 * Real.pi * S^2) :=
  capture_of_signed_model hd modelFactor_bound modelFactor_limit he


/-! ## Mellin parameters varying arbitrarily with X -/

private theorem bulk_moving (X : ℕ) (t : ℝ) :
    ‖bulk X t - target t‖ ≤ ‖bulk X 0 - target 0‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (bulk X t) (target t),
    Lp.coeFn_sub (bulk X 0) (target 0), (spatial_mem X t).coeFn_toLp,
    (ideal_mem t).coeFn_toLp, (spatial_mem X 0).coeFn_toLp,
    (ideal_mem 0).coeFn_toLp] with x hx h0 hs hi hs0 hi0
  rw [hx, h0, Pi.sub_apply, Pi.sub_apply, bulk, target, bulk, target, hs, hi, hs0, hi0]
  let z := Complex.exp (Complex.I * t * Real.log x)
  have hz : ‖z‖ = 1 := by simp [z, Complex.norm_exp]
  have he : spatial X t x = spatial X 0 x * z := by
    by_cases h : x ∈ Set.Icc (1:ℝ) (2 + 2 / X) <;> simp [spatial, h, z]
  have he' : ideal t x = ideal 0 x * z := by
    by_cases h : x ∈ Set.Icc (1:ℝ) 2 <;> simp [ideal, h, z]
  rw [he, he', ← sub_mul, norm_mul, hz, mul_one]

private theorem bulk_norm_le (X : ℕ) (t : ℝ) :
    ‖bulk X t‖ ≤ ‖bulk X 0‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(spatial_mem X t).coeFn_toLp, (spatial_mem X 0).coeFn_toLp] with x hx h0
  rw [bulk, bulk, hx, h0]
  by_cases h : x ∈ Set.Icc (1:ℝ) (2 + 2 / X) <;>
    simp [spatial, h, Complex.norm_exp]

private theorem target_norm_le (t : ℝ) : ‖target t‖ ≤ ‖target 0‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(ideal_mem t).coeFn_toLp, (ideal_mem 0).coeFn_toLp] with x hx h0
  rw [target, target, hx, h0]
  by_cases h : x ∈ Set.Icc (1:ℝ) 2 <;> simp [ideal, h, Complex.norm_exp]

private theorem star_mem (X q : ℕ) (f : H₂) :
    MemLp (fun v => conj (multiplier X q v) * f v) 2 := by
  have hm : Measurable (multiplier X q) := by
    unfold multiplier
    by_cases h : q ≤ quarterCut X
    · simp only [if_pos h, arcBand]
      apply Measurable.indicator _ measurableSet_Icc
      fun_prop
    · simp [h]
  refine (Lp.memLp f).mono ?_ (ae_of_all _ fun v => ?_)
  · have hc : Measurable (fun v => conj (multiplier X q v)) :=
      Complex.continuous_conj.measurable.comp hm
    exact hc.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (m_bound _ _ _)

private def starCut (X q : ℕ) (f : H₂) : H₂ := (star_mem X q f).toLp _

private theorem star_pair (X q : ℕ) (f g : H₂) :
    inner ℂ f (cut X q g) = inner ℂ (starCut X q f) g := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(m_mem X q g).coeFn_toLp, (star_mem X q f).coeFn_toLp] with v hg hf
  rw [cut,starCut,hg,hf,RCLike.inner_apply,RCLike.inner_apply,map_mul,starRingEnd_self_apply]
  ring

private theorem star_moving (X q : ℕ) (f : H₂) :
    ‖starCut X q f - f‖ ≤ ‖cut X q f - f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (starCut X q f) f, Lp.coeFn_sub (cut X q f) f,
    (m_mem X q f).coeFn_toLp, (star_mem X q f).coeFn_toLp] with x hx h0 hm hs
  rw [hx, h0, Pi.sub_apply, Pi.sub_apply, starCut, cut, hs, hm,
    ← sub_one_mul, ← sub_one_mul, norm_mul, norm_mul,
    show conj (multiplier X q x) - 1 = conj (multiplier X q x - 1) by simp,
    Complex.norm_conj]

private theorem signed_dist (t : ℝ) (X q : ℕ) :
    ‖modelFactor t X q - dyadicProfile t‖ ≤
      (‖𝓕 (bulk X 0) - 𝓕 (target 0)‖ + ‖cut X q (𝓕 (target 0)) - 𝓕 (target 0)‖) *
        ‖bulk X 0‖ + ‖target 0‖ * ‖bulk X 0 - target 0‖ := by
  let a := 𝓕 (bulk X 0)
  let b := 𝓕 (target 0)
  let u := 𝓕 (bulk X t)
  let v := 𝓕 (target t)
  have he : modelFactor t X q - dyadicProfile t =
      (inner ℂ (a-b) (cut X q u) + inner ℂ (starCut X q b-b) u) + inner ℂ b (u-v) := by
    rw [← target_inner, ← Lp.inner_fourier_eq, inner_sub_left, inner_sub_left,
      inner_sub_right, ← star_pair, modelFactor]
    dsimp only [a,b,u,v]
    ring
  have hu : ‖u‖ ≤ ‖bulk X 0‖ := by
    rw [show u = 𝓕 (bulk X t) from rfl, Lp.norm_fourier_eq]
    exact bulk_norm_le X t
  have hb : ‖b‖ = ‖target 0‖ := Lp.norm_fourier_eq _
  have huv : ‖u-v‖ ≤ ‖bulk X 0 - target 0‖ := by
    let F := Lp.fourierTransformₗᵢ ℝ ℂ
    change ‖F (bulk X t) - F (target t)‖ ≤ _
    rw [← F.map_sub, F.norm_map]
    exact bulk_moving X t
  rw [he, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((cut_le X q u).trans hu) (norm_nonneg _))
  · exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (star_moving X q b) hu (norm_nonneg _) (norm_nonneg _))
  · exact (norm_inner_le_norm _ _).trans
      (mul_le_mul hb.le huv (norm_nonneg _) (norm_nonneg _))

theorem modelFactor_uniform (τ : ℕ → ℝ) (q : ℕ) :
    Tendsto (fun X => modelFactor (τ X) X q - dyadicProfile (τ X)) atTop (𝓝 0) := by
  let b := 𝓕 (target 0)
  have ha : Tendsto (fun X => 𝓕 (bulk X 0)) atTop (𝓝 b) :=
    ((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.tendsto _).comp (bulk_lim 0)
  have hc : Tendsto (fun X => cut X q b) atTop (𝓝 b) :=
    cut_lim q _ b tendsto_const_nhds
  have h := ((((tendsto_iff_norm_sub_tendsto_zero.mp ha).add
    (tendsto_iff_norm_sub_tendsto_zero.mp hc)).mul (bulk_lim 0).norm).add
    ((tendsto_iff_norm_sub_tendsto_zero.mp (bulk_lim 0)).const_mul ‖target 0‖))
  rw [add_zero,zero_mul,mul_zero,add_zero] at h
  exact squeeze_zero_norm' (Eventually.of_forall fun X => signed_dist (τ X) X q) h

private theorem model_moving_bound (t : ℝ) (X q : ℕ) :
    ‖modelFactor t X q - dyadicProfile t‖ ≤
      ‖bulk X 0‖ * ‖bulk X 0‖ + ‖target 0‖ * ‖target 0‖ := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (cut_le _ _ _) (norm_nonneg _)).trans ?_)
    rw [Lp.norm_fourier_eq,Lp.norm_fourier_eq]
    exact mul_le_mul_of_nonneg_left (bulk_norm_le X t) (norm_nonneg _)
  · rw [← target_inner]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (target_norm_le t) (norm_nonneg _))

/-- Uniform in the Mellin parameter, including sequences escaping to infinity.
The convolution estimate for the arithmetic error is a separate step. -/
theorem signedModel_uniform (τ : ℕ → ℝ) :
    Tendsto (fun X => signedModel X (τ X) - (lagSeries : ℂ) * dyadicProfile (τ X))
      atTop (𝓝 0) := by
  let J := fun X q => modelFactor (τ X) X q - dyadicProfile (τ X)
  have hbound (X : ℕ) (q : ℕ) : ‖J X q‖ ≤
      ‖bulk X 0‖ * ‖bulk X 0‖ + ‖target 0‖ * ‖target 0‖ :=
    model_moving_bound (τ X) X q
  let r := ‖target 0‖ * ‖target 0‖
  have hb : ∀ᶠ X in atTop, ∀ q, ‖J X q‖ ≤ (r+1)+r := by
    have ht := (bulk_lim 0).norm.mul (bulk_lim 0).norm
    filter_upwards [ht.eventually (Iio_mem_nhds (lt_add_one r))] with X hX q
    exact (hbound X q).trans (add_le_add (le_of_lt hX) le_rfl)
  have h := signed_profile lag_hasSum hb (modelFactor_uniform τ)
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun X => ?_)
  have hs : Summable (fun q => (lagCoefficient q : ℂ) * J X q) := by
    refine Summable.of_norm_bounded
      (lag_hasSum.summable.norm.mul_right (‖bulk X 0‖ * ‖bulk X 0‖ + r)) ?_
    intro q
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hbound X q) (norm_nonneg _)
  have he := hs.hasSum.add (lag_hasSum.mul_right (dyadicProfile (τ X)))
  have he' : signedModel X (τ X) =
      (∑' q, (lagCoefficient q : ℂ) * J X q) + (lagSeries : ℂ) * dyadicProfile (τ X) := by
    rw [← he.tsum_eq]
    simp only [signedModel, J, ← mul_add, sub_add_cancel]
  dsimp only
  rw [he', add_sub_cancel_right]

run_cmd do
  for decl in [``modelFactor_integral, ``modelFactor_limit, ``modelFactor_bound,
      ``capture_of_model_error, ``modelFactor_uniform, ``signedModel_uniform] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.JacobiGap
end
