import RiemannResearch.Analysis.FZWeakLimits
import RiemannResearch.Analysis.ActualZeroCountNormalization
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic

/-!
# Ford–Zaharescu Theorem 4 and discrepancy normalization

Ford and Zaharescu, https://arxiv.org/abs/math/0405459, Theorem 4 and
Corollaries 5–6. The logarithmic star bound is the precise arithmetic
input in the absolutely continuous extension.
-/
noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate GeneralFrequencyFMZ
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

def starSize (α T : ℝ) := ⨆ y ∈ Icc (0 : ℝ) 1, |M α T y|

def starD (α T : ℝ) := T / (Ncount 0 T : ℝ) * starSize α T

theorem star_le {α T B : ℝ} (hb : 0 ≤ B)
    (h : ∀ y ∈ Icc (0 : ℝ) 1, |M α T y| ≤ B) : starSize α T ≤ B := by
  unfold starSize
  refine ciSup_le fun y => ?_
  by_cases hy : y ∈ Icc (0 : ℝ) 1
  · simp [hy,h y hy]
  · simp [hy,hb]

theorem le_star (α T : ℝ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    |M α T y| ≤ starSize α T := by
  let B := (Ncount 0 T : ℝ) / |T|
  have hb : 0 ≤ B := by unfold B; positivity
  have he : ∀ x, (⨆ _ : x ∈ Icc (0 : ℝ) 1, |M α T x|) ≤ B := by
    intro x
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · simpa [hx] using abs_M α T x hx
    · simp [hx,hb]
  simpa [hy,starSize] using le_ciSup (f:=fun x => ⨆ _ : x ∈ Icc (0 : ℝ) 1, |M α T x|)
    (show BddAbove _ from ⟨B,by rintro _ ⟨x,rfl⟩; exact he x⟩) y

theorem star_nonneg (α T : ℝ) : 0 ≤ starSize α T :=
  (abs_nonneg _).trans (le_star α T (left_mem_Icc.mpr zero_le_one))

theorem star_factor :
    Tendsto (fun T : ℝ => Real.log T * (T / (Ncount 0 T : ℝ)))
      atTop (𝓝 (2 * Real.pi)) := by
  have h := tendsto_count_div_mainTerm.inv₀ one_ne_zero
  convert h.const_mul (2 * Real.pi) using 1
  · ext T
    rw [inv_div]
    field_simp
  · simp

def BoundedStar (α : ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop, starSize α T ≤ B

theorem bounded_of_log {α C : ℝ} (hc : ∀ᶠ T : ℝ in atTop, starD α T ≤ C / Real.log T) :
    BoundedStar α := by
  refine ⟨|C| / Real.pi + 1,by positivity,?_⟩
  filter_upwards [hc,eventually_gt_atTop (1 : ℝ),
    star_factor.eventually_const_lt (show Real.pi < 2*Real.pi by linarith [Real.pi_pos])]
    with T ht hT hs
  rw [starD, le_div_iff₀ (Real.log_pos hT)] at ht
  have h := mul_le_mul_of_nonneg_right hs.le (star_nonneg α T)
  refine (show starSize α T ≤ |C| / Real.pi from ?_).trans (by linarith)
  rw [le_div_iff₀ Real.pi_pos]
  linarith [le_abs_self C]

theorem centered_uniform {α : ℝ} (hs : BoundedStar α)
    {G : ℝ → ℝ} (hg : Continuous G) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop,
      ∀ x ∈ Icc (0 : ℝ) 1, |centered α G T x| ≤ K := by
  obtain ⟨B,hB,hb⟩ := hs
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s:=Icc (0 : ℝ) 1) hg.continuousOn
  refine ⟨2*(B+|C|),by positivity,?_⟩
  filter_upwards [hb] with T ht
  have hd (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |M α T x - G x| ≤ B + |C| :=
    (abs_sub _ _).trans (add_le_add ((le_star α T hx).trans ht)
      ((show |G x| ≤ C from (Real.norm_eq_abs _).ge.trans (hC x hx)).trans (le_abs_self C)))
  have hi := (int_M α T).sub' (on_unit hg)
  have hu := norm_integral_le_integral_norm (μ:=unitMeasure) (fun x => M α T x - G x)
  simp only [Real.norm_eq_abs] at hu
  have hv : (∫ x, |M α T x - G x| ∂unitMeasure) ≤ B + |C| := by
    have he := integral_mono_ae hi.abs (integrable_const (μ:=unitMeasure) (B + |C|))
      (show ∀ᵐ x ∂unitMeasure, |M α T x - G x| ≤ B + |C| from by
        filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0 : ℝ)) (b:=1))]
          with x hx
        exact hd x (Ioc_subset_Icc_self hx))
    simpa [unitMeasure,Real.volume_real_Ioc] using he
  exact fun x hx => (abs_sub _ _).trans
    ((add_le_add (hd x hx) (hu.trans hv)).trans_eq (by ring))

theorem integrable_test {α : ℝ} (ha : 0 < α) {G : ℝ → ℝ}
    (h : Profile α G) (hs : BoundedStar α) {f : ℝ → ℂ} (hf : Integrable f unitMeasure) :
    Tendsto (fun T => pair (centered α G T) f) atTop (𝓝 0) := by
  obtain ⟨K,hK,hk⟩ := centered_uniform hs h.cont
  have ht : ∀ᶠ T : ℝ in atTop, (∫ x, |centered α G T x| ∂unitMeasure) ≤ K := by
    filter_upwards [hk] with T hT
    have he := integral_mono_ae (int_centered α T h.cont).abs (integrable_const (μ:=unitMeasure) K)
      (show ∀ᵐ x ∂unitMeasure, |centered α G T x| ≤ K from by
        filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0 : ℝ)) (b:=1))]
          with x hx
        exact hT x (Ioc_subset_Icc_self hx))
    simpa [unitMeasure,Real.volume_real_Ioc] using he
  apply approx_limit
  intro ε hε
  obtain ⟨g,hg⟩ := l1_approx hf (div_pos hε hK)
  refine ⟨_,continuous_test ha h le_rfl hK ht g,?_⟩
  have hi : Integrable (fun x : ℝ => g (x : C₁)) unitMeasure :=
    on_unit (g.continuous.comp (AddCircle.continuous_mk' 1))
  filter_upwards [hk] with T hT
  have hm : Measurable (centered α G T) :=
    ((meas_M α T).sub h.cont.measurable).sub measurable_const
  have h1 := int_pair hm hT hf
  have h2 := int_pair hm hT hi
  unfold pair
  rw [← integral_sub h1 h2]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae (h1.sub' h2).norm
    ((hf.sub' hi).norm.const_mul K) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0 : ℝ)) (b:=1))]
      with x hx
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hT x (Ioc_subset_Icc_self hx)) (norm_nonneg _)
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hg hK.le).trans_eq (by field_simp)


theorem field_pair {α T : ℝ} {G : ℝ → ℝ} (hg : Continuous G)
    {f : ℝ → ℂ} (hf : Integrable f unitMeasure) (hz : (∫ x, f x ∂unitMeasure) = 0) :
    pair (centered α G T) f = pair (M α T) f - pair G f := by
  have h1 := int_pair (meas_M α T) (abs_M α T) hf
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s:=Icc (0 : ℝ) 1) hg.continuousOn
  have h2 := int_pair hg.measurable (B:=C)
    (fun y hy => (Real.norm_eq_abs _).ge.trans (hC y hy)) hf
  unfold centered pair
  simp only [Complex.ofReal_sub,sub_mul]
  rw [integral_sub (h1.sub' h2) (hf.const_mul _),integral_sub h1 h2,integral_const_mul,hz,
    mul_zero,sub_zero]

theorem ac_real {α : ℝ} (ha : 0 < α) {G : ℝ → ℝ} (h : Profile α G)
    (hs : BoundedStar α) (hG : AbsolutelyContinuousOnInterval G 0 1)
    (h0 : G 0 = 0) (h1 : G 1 = 0)
    {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 1) (he : f 1 = f 0) :
    Tendsto (fun T => reading α T (fun x => (f x : ℂ))) atTop
      (𝓝 (∫ x, (↑(deriv G x * f x : ℝ) : ℂ) ∂unitMeasure)) := by
  have hi : Integrable (fun x => (↑(deriv f x : ℝ) : ℂ)) unitMeasure :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      hf.intervalIntegrable_deriv).ofReal
  have hz : (∫ x, (↑(deriv f x : ℝ) : ℂ) ∂unitMeasure) = 0 := by
    rw [integral_complex_ofReal]
    unfold unitMeasure
    rw [← intervalIntegral.integral_of_le zero_le_one,hf.integral_deriv_eq_sub,he]
    simp
  have ht := integrable_test ha h hs hi
  simp_rw [field_pair h.cont hi hz] at ht
  have hx := hG.integral_mul_deriv_eq_deriv_mul hf
  simp only [intervalIntegral.integral_of_le zero_le_one,h0,h1,zero_mul,sub_zero,zero_sub] at hx
  have hy : pair G (fun x => (↑(deriv f x : ℝ) : ℂ)) =
      -(∫ x, (↑(deriv G x * f x : ℝ) : ℂ) ∂unitMeasure) := by
    unfold pair unitMeasure
    simp_rw [← Complex.ofReal_mul,integral_complex_ofReal,hx,Complex.ofReal_neg]
  simp_rw [reading_ac α _ hf]
  rw [← tendsto_sub_nhds_zero_iff]
  convert ht.neg using 1
  · funext T
    rw [hy]
    ring
  · simp

private theorem component_ac {h : ℝ → ℂ} (hh : AbsolutelyContinuousOnInterval h 0 1)
    {p : ℂ → ℝ} (hp : ∀ a b, dist (p a) (p b) ≤ dist a b) :
    AbsolutelyContinuousOnInterval (fun x => p (h x)) 0 1 := by
  rw [absolutelyContinuousOnInterval_iff] at hh ⊢
  intro ε he
  obtain ⟨δ,hd,h⟩ := hh ε he
  refine ⟨δ,hd,fun E hE hl => ?_⟩
  exact lt_of_le_of_lt (Finset.sum_le_sum (fun _ _ => hp _ _)) (h E hE hl)

theorem ac_complex {α : ℝ} (ha : 0 < α) {G : ℝ → ℝ} (h : Profile α G)
    (hs : BoundedStar α) (hG : AbsolutelyContinuousOnInterval G 0 1)
    (h0 : G 0 = 0) (h1 : G 1 = 0)
    {f : ℝ → ℂ} (hf : AbsolutelyContinuousOnInterval f 0 1) (he : f 1 = f 0) :
    Tendsto (fun T => reading α T f) atTop
      (𝓝 (∫ x, (↑(deriv G x : ℝ) : ℂ) * f x ∂unitMeasure)) := by
  have hr := component_ac hf (p:=Complex.re) (fun a b => by
    rw [Real.dist_eq,dist_eq_norm,← Complex.sub_re]; exact Complex.abs_re_le_norm _)
  have hi := component_ac hf (p:=Complex.im) (fun a b => by
    rw [Real.dist_eq,dist_eq_norm,← Complex.sub_im]; exact Complex.abs_im_le_norm _)
  have tr := ac_real ha h hs hG h0 h1 hr (congrArg Complex.re he)
  have ti := ac_real ha h hs hG h0 h1 hi (congrArg Complex.im he)
  have mk {g : ℝ → ℝ} (hg : AbsolutelyContinuousOnInterval g 0 1) :
      Integrable (fun x => (↑(g x) : ℂ)) unitMeasure :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      hg.continuousOn.intervalIntegrable).ofReal
  have aux {g : ℝ → ℝ} (hg : AbsolutelyContinuousOnInterval g 0 1) :
      Integrable (fun x => (↑(deriv G x * g x : ℝ) : ℂ)) unitMeasure :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (hG.intervalIntegrable_deriv.mul_continuousOn hg.continuousOn)).ofReal
  convert tr.add (ti.mul_const Complex.I) using 1
  · funext T
    simp only [reading]
    have heq : (∫ x, f x ∂unitMeasure) =
        (∫ x, ((f x).re : ℂ) ∂unitMeasure) +
          (∫ x, ((f x).im : ℂ) ∂unitMeasure) * Complex.I := by
      rw [← integral_mul_const,← integral_add (mk hr) ((mk hi).mul_const _)]
      simp only [Complex.re_add_im]
    rw [heq]
    have hsum : (∑ i : Copies T, f (point α T i)) =
        (∑ i : Copies T, ((f (point α T i)).re : ℂ)) +
        (∑ i : Copies T, ((f (point α T i)).im : ℂ)) * Complex.I := by
      rw [Finset.sum_mul,← Finset.sum_add_distrib]
      simp only [Complex.re_add_im]
    rw [hsum]
    ring
  · rw [← integral_mul_const,← integral_add (aux hr) ((aux hi).mul_const _)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Complex.ofReal_mul,Complex.ofReal_mul,mul_assoc,← mul_add,Complex.re_add_im]

theorem ford_zaharescu_four {α C : ℝ} (ha : 0 < α) {G : ℝ → ℝ}
    (h : Profile α G) (hG : AbsolutelyContinuousOnInterval G 0 1)
    (h0 : G 0 = 0) (h1 : G 1 = 0)
    (hc : ∀ᶠ T : ℝ in atTop, starD α T ≤ C / Real.log T)
    {f : ℝ → ℂ} (hf : AbsolutelyContinuousOnInterval f 0 1) (he : f 1 = f 0) :
    Tendsto (fun T => reading α T f) atTop
      (𝓝 (∫ x, (↑(deriv G x : ℝ) : ℂ) * f x ∂unitMeasure)) :=
  ac_complex ha h (bounded_of_log hc) hG h0 h1 hf he

end RiemannResearch.Analysis.FZInterval
