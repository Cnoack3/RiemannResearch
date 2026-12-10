import RiemannResearch.Analysis.FMZScalarTranslation
import RiemannResearch.Analysis.FMZCriticalSobolev
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! # The periodic primitive of the scalar critical Fourier derivative
Fourier synthesis followed by integration on an arc identifies an L² derivative
from critical coefficient energy. Section 4 of the FMZ Sobolev endpoint note. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Real
namespace RiemannResearch.Analysis.FMZScalarTranslation

local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
private abbrev Circle₁ := AddCircle (1:ℝ)
private abbrev H : Measure Circle₁ := AddCircle.haarAddCircle
private abbrev V : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

private theorem norm_summable {a : ℤ → ℂ}
    (hE : Summable (fun n : ℤ => ‖a n‖^2 * (1 + |(n:ℝ)|)^3)) :
    Summable (fun n => ‖a n‖) := by
  let e : ℤ ≃ (Fin 1 → ℤ) :=
    { toFun := fun n _ => n
      invFun := fun k => k 0
      left_inv := fun _ => rfl
      right_inv := fun k => funext fun i => congrArg k (Subsingleton.elim 0 i) }
  let b := fun k : Fin 1 → ℤ => a (k 0)
  have hb : Summable (FMZCriticalSobolev.energy b) := by
    apply e.summable_iff.1
    apply hE.congr
    intro n
    change ‖a n‖ ^ 2 * (1 + |(n : ℝ)|) ^ 3 =
      ‖a n‖ ^ 2 * (1 + ‖fun _ : Fin 1 => n‖) ^ (1 + 2)
    simp [pi_norm_const, Int.norm_eq_abs]
  apply ((FMZCriticalSobolev.summable_norm_of_energy hb).comp_injective e.injective).congr
  exact fun _ => rfl

private def d (a : ℤ → ℂ) (n : ℤ) : ℂ := (2 * (Real.pi:ℂ) * Complex.I * n) * a n

/-- Construct the derivative by the inverse Fourier isometry. -/
theorem exists_fourier_derivative (a : ℤ → ℂ)
    (hE : Summable (fun n : ℤ => ‖a n‖^2 * (1 + |(n:ℝ)|)^3)) :
    ∃ g : Lp ℂ 2 H, ∀ n : ℤ, fourierCoeff g n =
      (2 * (Real.pi:ℂ) * Complex.I * n) * a n := by
  have hsq : Summable (fun n => ‖d a n‖^2) := by
    apply (hE.mul_left ((2*Real.pi)^2)).of_norm_bounded
    intro n
    have hn : ‖(n:ℂ)‖ = |(n:ℝ)| := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    have h2 : ‖(2:ℂ)‖ = 2 := by norm_num
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [d, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      hn, h2, abs_of_pos Real.pi_pos, mul_one]
    have hpow : |(n:ℝ)|^2 ≤ (1 + |(n:ℝ)|)^3 := by
      nlinarith only [abs_nonneg (n:ℝ), sq_nonneg |(n:ℝ)|, pow_nonneg (abs_nonneg (n:ℝ)) 3]
    nlinarith only [mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ (2 * Real.pi)^2 * ‖a n‖^2 by positivity)]
  let b : lp (fun _ : ℤ => ℂ) 2 := ⟨d a, memℓp_gen (by simpa using hsq)⟩
  let g : Lp ℂ 2 H := fourierBasis.repr.symm b
  refine ⟨g, fun n => ?_⟩
  rw [← fourierBasis_repr]
  change (fourierBasis.repr (fourierBasis.repr.symm b)) n = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

private theorem preserving : MeasurePreserving ((↑) : ℝ → Circle₁) V H := by
  have he : (volume : Measure Circle₁) = H := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]; simp
  simpa [V, ← he] using AddCircle.measurePreserving_mk (1:ℝ) 0

private def pull : Lp ℂ 2 H →ₗᵢ[ℂ] Lp ℂ 2 V := Lp.compMeasurePreservingₗᵢ ℂ _ preserving

private theorem set_fin (x : ℝ) : V (Ioc (0 : ℝ) x) ≠ ∞ := by
  apply ne_of_lt
  apply lt_of_le_of_lt (Measure.restrict_le_self _)
  simp

private def arc (x : ℝ) : Lp ℂ 2 H →L[ℂ] ℂ :=
  (innerSL ℂ (indicatorConstLp 2 measurableSet_Ioc (set_fin x) (1:ℂ))).comp
    pull.toContinuousLinearMap

private theorem arc_apply {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (g : Lp ℂ 2 H) :
    arc x g = ∫ y in 0..x, g (y : Circle₁) := by
  change inner ℂ (indicatorConstLp 2 measurableSet_Ioc (set_fin x) (1:ℂ)) (pull g) = _
  rw [L2.inner_indicatorConstLp_one, intervalIntegral.integral_of_le hx.1]
  have hae : (pull g : ℝ → ℂ) =ᵐ[V] (fun y => g (y : Circle₁)) :=
    Lp.coeFn_compMeasurePreserving g preserving
  calc
    _ = ∫ y in Ioc (0 : ℝ) x, g (y : Circle₁) ∂V :=
      integral_congr_ae (ae_restrict_of_ae hae)
    _ = _ := by
      rw [show V = volume.restrict (Ioc (0 : ℝ) 1) from rfl,
        Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr (Ioc_subset_Ioc_right hx.2)]

private theorem arc_mode {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (n : ℤ) :
    (2 * (Real.pi:ℂ) * Complex.I * n) * arc x (fourierLp 2 n) =
      fourier n (x:Circle₁) - fourier n (0:Circle₁) := by
  let B : ℂ := 2 * (Real.pi:ℂ) * Complex.I * n
  let e (y : ℝ) := fourier n (y:Circle₁)
  have hf : Continuous e := (fourier n).continuous.comp (AddCircle.continuous_mk' 1)
  have h : (∫ y in 0..x, B * e y) = e x - e 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro y _
      simpa [B, e] using hasDerivAt_fourier (T:=1) n y
    · exact (continuous_const.mul hf).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul] at h
  have ha : (fun y : ℝ => (fourierLp (T:=1) 2 n) (y:Circle₁)) =ᵐ[V] e :=
    preserving.quasiMeasurePreserving.ae_eq_comp (coeFn_fourierLp 2 n)
  have hb : (volume.restrict (Ioc (0 : ℝ) x)) ≤ V :=
    Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hx.2)
  rw [arc_apply hx, intervalIntegral.integral_of_le hx.1,
    integral_congr_ae (ha.filter_mono (ae_mono hb))]
  rwa [intervalIntegral.integral_of_le hx.1] at h

/-- Synthesis of the continuous original function from its Fourier coefficients. -/
def scalarSeries (a : ℤ → ℂ) (x : ℝ) : ℂ := ∑' n, a n * fourier n (x:Circle₁)

private theorem primitive_eq (a : ℤ → ℂ) (ha : Summable (fun n => ‖a n‖))
    (g : Lp ℂ 2 H) (hg : ∀ n, fourierCoeff g n = d a n)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    scalarSeries a x - scalarSeries a 0 = ∫ y in 0..x, g (y:Circle₁) := by
  have hs := (arc x).hasSum (hasSum_fourier_series_L2 g)
  have hs' : HasSum (fun n : ℤ => a n * fourier n (x:Circle₁) -
      a n * fourier n (0:Circle₁)) (∫ y in 0..x, g (y:Circle₁)) := by
    rw [← arc_apply hx g]
    convert hs using 1
    funext n
    rw [map_smul, smul_eq_mul, hg n]
    dsimp only [d]
    linear_combination -(a n) * arc_mode hx n
  have hsA (y : ℝ) : Summable (fun n : ℤ => a n * fourier n (y:Circle₁)) := by
    apply ha.of_norm_bounded
    intro n
    rw [norm_mul, show ‖fourier n (y:Circle₁)‖ = 1 from Circle.norm_coe _, mul_one]
  have hz : ((0 : ℝ) : Circle₁) = 0 := by simp
  unfold scalarSeries
  rw [← Summable.tsum_sub (hsA x) (hsA 0), hz]
  exact hs'.tsum_eq

/-- The given Fourier series is the primitive on a whole period, and its
almost-everywhere classical derivative obeys the critical translation bound. -/
theorem critical_periodic_primitive (a : ℤ → ℂ)
    (hE : Summable (fun n : ℤ => ‖a n‖^2 * (1 + |(n:ℝ)|)^3)) :
    ∃ g : Lp ℂ 2 H,
      (∀ x ∈ Icc (0 : ℝ) 1, scalarSeries a x - scalarSeries a 0 = ∫ y in 0..x, g (y:Circle₁)) ∧
      (∀ᵐ x : ℝ, x ∈ Ioo (0 : ℝ) 1 → HasDerivAt (scalarSeries a) (g (x:Circle₁)) x) ∧
      (∀ t : ℝ, (∫ y : Circle₁, ‖g (y + (t:Circle₁)) - g y‖ ∂H)^2 ≤
        16 * Real.pi^3 * |t| * ∑' n : ℤ, ‖a n‖^2 * (1 + |(n:ℝ)|)^3) := by
  obtain ⟨g, hg⟩ := exists_fourier_derivative a hE
  have hprim (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) := primitive_eq a (norm_summable hE) g hg hx
  have hint : IntervalIntegrable (fun y : ℝ => g (y:Circle₁)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2
      (((Lp.memLp g).comp_measurePreserving preserving).integrable (by norm_num))
  refine ⟨g, hprim, ?_, derivative_translation_of_critical_energy a g (Lp.memLp g) hg hE⟩
  filter_upwards [hint.ae_hasDerivAt_integral] with x hdx
  intro hx
  have hd := hdx (by simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using Ioo_subset_Icc_self hx)
    0 (by simp)
  apply (hd.const_add (scalarSeries a 0)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  first
  | linear_combination hprim y (Ioo_subset_Icc_self hy)
  | linear_combination -(hprim y (Ioo_subset_Icc_self hy))

private theorem ac_ofReal {f : ℝ → ℝ} {b c : ℝ}
    (hf : AbsolutelyContinuousOnInterval f b c) :
    AbsolutelyContinuousOnInterval (fun x => (f x : ℂ)) b c := by
  simpa only [AbsolutelyContinuousOnInterval, Complex.isometry_ofReal.dist_eq] using hf

private theorem ac_congr {f g : ℝ → ℂ} {b c : ℝ} (hf : AbsolutelyContinuousOnInterval f b c)
    (he : EqOn f g (uIcc b c)) : AbsolutelyContinuousOnInterval g b c := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, Hδ⟩ := hf ε hε
  refine ⟨δ, hδ, fun E hE hlen => ?_⟩
  calc
    _ = ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2) :=
      Finset.sum_congr rfl fun i hi => by rw [he (hE.1 i hi).1, he (hE.1 i hi).2]
    _ < ε := Hδ E hE hlen

/-- Absolute continuity of the original complex Fourier series on one period. -/
theorem critical_series_absolutelyContinuous (a : ℤ → ℂ)
    (hE : Summable (fun n : ℤ => ‖a n‖^2 * (1 + |(n:ℝ)|)^3)) :
    AbsolutelyContinuousOnInterval (scalarSeries a) 0 1 := by
  obtain ⟨g, hp, _, _⟩ := critical_periodic_primitive a hE
  let h (y : ℝ) := g (y:Circle₁)
  have hint : IntervalIntegrable h volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2
      (((Lp.memLp g).comp_measurePreserving preserving).integrable (by norm_num))
  have hRe : IntervalIntegrable (fun y => (h y).re) volume 0 1 := ⟨hint.1.re, hint.2.re⟩
  have hIm : IntervalIntegrable (fun y => (h y).im) volume 0 1 := ⟨hint.1.im, hint.2.im⟩
  have hr := ac_ofReal
    (hRe.absolutelyContinuousOnInterval_intervalIntegral (c:=0) (by simp))
  have hi := ac_ofReal
    (hIm.absolutelyContinuousOnInterval_intervalIntegral (c:=0) (by simp))
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => scalarSeries a 0) 0 1 :=
    (LipschitzWith.const (scalarSeries a 0)).lipschitzOnWith.absolutelyContinuousOnInterval
  apply ac_congr (hc.add (hr.add (hi.const_smul Complex.I)))
  intro x hx
  have hxi : x ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hx
  have hsub : IntervalIntegrable h volume 0 x := hint.mono_set (by
    rw [uIcc_of_le hxi.1, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc le_rfl hxi.2)
  change scalarSeries a 0 + (
    (((∫ y in 0..x, (h y).re) : ℝ) : ℂ) +
     Complex.I * (((∫ y in 0..x, (h y).im) : ℝ) : ℂ)) = _
  have hre : (∫ y in 0..x, (h y).re) = (∫ y in 0..x, h y).re :=
    Complex.reCLM.intervalIntegral_comp_comm hsub
  have him : (∫ y in 0..x, (h y).im) = (∫ y in 0..x, h y).im :=
    Complex.imCLM.intervalIntegral_comp_comm hsub
  rw [hre, him, mul_comm Complex.I, Complex.re_add_im]
  linear_combination -(hp x hxi)

end RiemannResearch.Analysis.FMZScalarTranslation
