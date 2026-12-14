import RiemannResearch.Analysis.FZAbsoluteContinuity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# The full lower discrepancy envelope

Ford–Zaharescu, Corollary 3, https://arxiv.org/abs/math/0405459 and
Ford–Soundararajan–Zaharescu, Theorem 1(i), https://arxiv.org/abs/0805.2745
motivate the lower bounds. The argument below is by testing a putative
small-moment subsequence against continuous odd functions. It does not
assume a discrepancy upper bound. The first moment includes p = 1.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate GeneralFrequencyFMZ
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
theorem tangent {p x y : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ p ≤ y ^ p + p * ((x-y) * x ^ (p-1)) := by
  rcases hx.eq_or_lt with h|h
  · subst x
    rw [Real.zero_rpow (by linarith : p ≠ 0)]
    by_cases he : p = 1
    · simp [he]
    · rw [Real.zero_rpow (by exact sub_ne_zero.mpr he)]
      simpa using Real.rpow_nonneg hy p
  have ht := one_add_mul_self_le_rpow_one_add
    (s:=y / x - 1) (by linarith [div_nonneg hy h.le]) hp
  rw [show 1 + (y / x - 1) = y / x by ring, Real.div_rpow hy h.le] at ht
  have hh := (le_div_iff₀ (Real.rpow_pos_of_pos h p)).mp ht
  rw [Real.rpow_sub_one h.ne']
  field_simp at hh ⊢
  linarith

def normTest (p d x : ℝ) := x / (|x| + d) * |x| ^ (p-1)

theorem normTest_control {p d : ℝ} (hd : 0 < d) (x : ℝ) :
    |normTest p d x| ≤ |x| ^ (p-1) := by
  unfold normTest
  rw [abs_mul,abs_div,abs_of_pos (by positivity : 0 < |x|+d),
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) (p-1))]
  exact mul_le_of_le_one_left (by positivity)
    (div_le_one_of_le₀ (by linarith) (by positivity))

theorem normTest_tangent {p d : ℝ} (hp : 1 ≤ p) (hd : 0 < d) (x y : ℝ) :
    |x| ^ p ≤ |y| ^ p + p * ((x-y) * normTest p d x) +
      p * d * |x| ^ (p-1) := by
  have h := tangent hp (abs_nonneg x) (abs_nonneg y)
  have ha : |x| * |x| ^ (p-1) ≤ x * normTest p d x + d * |x| ^ (p-1) := by
    unfold normTest
    rw [← mul_assoc,← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← mul_div_assoc,← sub_le_iff_le_add,le_div_iff₀ (by positivity : 0 < |x|+d)]
    nlinarith [sq_abs x,sq_nonneg d]
  have hb : y * normTest p d x ≤ |y| * |x| ^ (p-1) :=
    (le_abs_self _).trans (by rw [abs_mul]; exact
      mul_le_mul_of_nonneg_left (normTest_control hd x) (abs_nonneg _))
  have hc : (|x|-|y|)*|x|^(p-1) ≤ (x-y)*normTest p d x + d * |x|^(p-1) := by
    linarith
  linarith [mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ p)]

def moment (p : ℝ) (F : ℝ → ℝ) := ∫ x, |F x| ^ p ∂unitMeasure

theorem int_M_power (α T : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun x => |M α T x| ^ p) unitMeasure := by
  refine (integrable_const (((Ncount 0 T : ℝ) / |T|)^p)).mono'
    (((meas_M α T).abs.pow_const p).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0 : ℝ)) (b:=1))]
    with y hy
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ |M α T y|^p)]
  exact Real.rpow_le_rpow (abs_nonneg _) (abs_M α T y (Ioc_subset_Icc_self hy)) hp

theorem first_le (α T : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    (∫ y, |M α T y| ∂unitMeasure) ≤ 1 + moment p (M α T) := by
  have hi := int_M_power α T (show 0 ≤ p by linarith)
  have he (x : ℝ) : |M α T x| ≤ 1 + |M α T x|^p := by
    rcases le_total |M α T x| 1 with h|h
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    · have h1 := Real.rpow_le_rpow_of_exponent_le h hp
      rw [Real.rpow_one] at h1
      linarith
  have h := integral_mono (int_M α T).abs
    (show Integrable (fun y => 1 + |M α T y|^p) unitMeasure from (integrable_const _).add hi) he
  rw [integral_add (integrable_const _) hi] at h
  simpa [unitMeasure,Real.volume_real_Ioc,moment] using h

theorem odd_integral {f : ℝ → ℝ} (ho : ∀ x : ℝ, f (1-x) = -f x) :
    (∫ x, f x ∂unitMeasure) = 0 := by
  have h := intervalIntegral.integral_comp_sub_left (a:=0) (b:=1) f 1
  simp only [sub_self,sub_zero,ho,integral_neg,
    intervalIntegral.integral_of_le zero_le_one] at h
  unfold unitMeasure
  linarith


theorem linear_test {α : ℝ} (ha : 0 < α) {G : ℝ → ℝ} (h : Profile α G)
    {l : Filter ℝ} (hl : l ≤ atTop) {B : ℝ}
    (hm : ∀ᶠ T in l, (∫ x, |M α T x| ∂unitMeasure) ≤ B)
    {f : ℝ → ℝ} (hf : Continuous f) (he : f 0 = f 1)
    (hz : (∫ x, f x ∂unitMeasure) = 0) :
    Tendsto (fun T => ∫ x, (G x - M α T x) * f x ∂unitMeasure) l (𝓝 0) := by
  let K := 2 * (|B| + |∫ x, |G x| ∂unitMeasure|) + 1
  have hk : 0 < K := by unfold K; positivity
  have hc : ∀ᶠ T in l, (∫ x, |centered α G T x| ∂unitMeasure) ≤ K := by
    filter_upwards [hm] with T ht
    refine (center_mass h.cont).trans ?_
    unfold K
    linarith [le_abs_self B,le_abs_self (∫ x, |G x| ∂unitMeasure)]
  let g : ℝ → ℂ := fun x => (f x : ℂ)
  have hgc : Continuous g := Complex.continuous_ofReal.comp hf
  let p : C(C₁, ℂ) := ⟨AddCircle.liftIoc 1 0 g,
    AddCircle.liftIoc_zero_continuous (by simp [g,he]) hgc.continuousOn⟩
  have ht := continuous_test ha h hl hk hc p
  have hm' (T : ℝ) : pair (centered α G T) (fun x => p (x:C₁)) =
      -(↑(∫ x, (G x - M α T x) * f x ∂unitMeasure) : ℂ) := by
    have h0 : (∫ x, g x ∂unitMeasure) = 0 := by simp [g,integral_complex_ofReal,hz]
    have heq : pair (centered α G T) (fun x => p (x:C₁)) = pair (centered α G T) g := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0 : ℝ)) (b:=1))]
        with x hx
      simp [p,AddCircle.liftIoc_zero_coe_apply hx]
    rw [heq,field_pair h.cont (on_unit hgc) h0]
    unfold pair
    rw [← integral_sub (int_cont_pair (int_M α T) hgc)
      (int_cont_pair (on_unit h.cont) hgc),← integral_complex_ofReal,← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [g,Complex.ofReal_mul,Complex.ofReal_sub]
    ring
  simp_rw [hm'] at ht
  simpa [Function.comp_def] using (Complex.continuous_re.tendsto (-0)).comp ht.neg

theorem int_real_mul {F : ℝ → ℝ} (hi : Integrable F unitMeasure)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun x => F x * f x) unitMeasure := by
  simpa using (int_cont_pair hi (Complex.continuous_ofReal.comp hf)).re

theorem moment_step {α T p d : ℝ} (hp : 1 ≤ p) (hd : 0 < d)
    {G : ℝ → ℝ} (hg : Continuous G)
    (hf : Continuous fun x => normTest p d (G x)) :
    moment p G ≤ moment p (M α T) +
      p * (∫ x, (G x - M α T x) * normTest p d (G x) ∂unitMeasure) +
      p * d * moment (p-1) G := by
  have hi := int_M_power α T (show 0 ≤ p by linarith)
  have hj := int_real_mul ((on_unit hg).sub' (int_M α T)) hf
  have ha : Continuous fun x => |G x| ^ p := hg.abs.rpow_const (fun x => .inr (by linarith))
  have hb : Continuous fun x => |G x| ^ (p-1) :=
    hg.abs.rpow_const (fun x => .inr (by linarith))
  unfold moment
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add hi (hj.const_mul p)]
  rw [← integral_add _ ((on_unit hb).const_mul _)]
  · exact integral_mono (on_unit ha) ((hi.add (hj.const_mul _)).add
      ((on_unit hb).const_mul _)) (fun x => normTest_tangent hp hd _ _)
  · exact hi.add (hj.const_mul p)

theorem moment_lower {α : ℝ} (ha : 0 < α) {G : ℝ → ℝ} (h : Profile α G)
    (h0 : G 0 = 0) (h1 : G 1 = 0) (ho : ∀ x : ℝ, G (1-x) = -G x)
    {p : ℝ} (hp : 1 ≤ p) {b : ℝ} (hb : b < moment p G) :
    ∀ᶠ T : ℝ in atTop, b < moment p (M α T) := by
  by_contra hn
  have hx : ∃ᶠ T : ℝ in atTop, moment p (M α T) ≤ b := by
    simpa only [not_lt] using (not_eventually.mp hn)
  let l : Filter ℝ := atTop ⊓ Filter.principal {T : ℝ | moment p (M α T) ≤ b}
  have : l.NeBot := frequently_iff_neBot.mp hx
  have hl : l ≤ atTop := inf_le_left
  have ht : ∀ᶠ T in l, moment p (M α T) ≤ b := by
    exact mem_inf_of_right (mem_principal_self _)
  have hm : ∀ᶠ T in l, (∫ x, |M α T x| ∂unitMeasure) ≤ 1 + b :=
    ht.mono fun T hT => (first_le α T hp).trans (by linarith)
  have hs (d : ℝ) (hd : 0 < d) : moment p G ≤ b + p * d * moment (p-1) G := by
    let f := fun x => normTest p d (G x)
    have hf : Continuous f := (h.cont.div (h.cont.abs.add continuous_const)
      (fun x => (add_pos_of_nonneg_of_pos (abs_nonneg _) hd).ne')).mul
        (h.cont.abs.rpow_const (fun x => .inr (by linarith)))
    have hf0 : f 0 = f 1 := by simp [f,h0,h1]
    have hodd : ∀ x, f (1-x) = -f x := by
      intro x
      simp [f,ho,normTest,neg_div]
    have hv := linear_test ha h hl hm hf hf0 (odd_integral hodd)
    have hw := ((hv.const_mul p).const_add b).add_const (p * d * moment (p-1) G)
    simp only [mul_zero,add_zero] at hw
    apply ge_of_tendsto hw
    filter_upwards [ht] with T hT
    exact (moment_step (α:=α) (T:=T) hp hd h.cont hf).trans
      (by dsimp only [f]; linarith)
  have hv : Tendsto (fun d : ℝ => b + p*d * moment (p-1) G) (𝓝[>] 0) (𝓝 b) := by
    simpa using (((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0)).const_mul p).mul_const
        (moment (p-1) G)).const_add b
  apply hb.not_ge
  apply ge_of_tendsto hv
  filter_upwards [self_mem_nhdsWithin] with d hd using hs d hd

theorem star_lower {α : ℝ} (ha : 0 < α) {G : ℝ → ℝ} (h : Profile α G)
    (h0 : G 0 = 0) (h1 : G 1 = 0) (ho : ∀ x : ℝ, G (1-x) = -G x)
    {b y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hb : b < |G y|) :
    ∀ᶠ T : ℝ in atTop, b < starSize α T := by
  by_cases hb0 : b < 0
  · exact Eventually.of_forall fun T => hb0.trans_le (star_nonneg α T)
  have hb' := le_of_not_gt hb0
  by_contra hn
  have hx : ∃ᶠ T : ℝ in atTop, starSize α T ≤ b := by
    simpa only [not_lt] using (not_eventually.mp hn)
  let l : Filter ℝ := atTop ⊓ Filter.principal {T : ℝ | starSize α T ≤ b}
  have : l.NeBot := frequently_iff_neBot.mp hx
  have hl : l ≤ atTop := inf_le_left
  have ht : ∀ᶠ T in l, starSize α T ≤ b := mem_inf_of_right (mem_principal_self _)
  have hm : ∀ᶠ T in l, (∫ x, |M α T x| ∂unitMeasure) ≤ b := by
    filter_upwards [ht] with T hT
    have he := integral_mono_ae (int_M α T).abs (integrable_const (μ:=unitMeasure) b)
      (show ∀ᵐ x ∂unitMeasure, |M α T x| ≤ b from by
        filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0 : ℝ)) (b:=1))]
          with x hx
        exact (le_star α T (Ioc_subset_Icc_self hx)).trans hT)
    simpa [unitMeasure,Real.volume_real_Ioc] using he
  let f (x : ℝ) := max (G x - b) 0 - max (-G x - b) 0
  have hf : Continuous f := by have := h.cont; unfold f; fun_prop
  have hf0 : f 0 = f 1 := by simp [f,h0,h1]
  have hodd : ∀ x : ℝ, f (1-x) = -f x := by
    intro x
    simp [f,ho]
  have hv := linear_test ha h hl hm hf hf0 (odd_integral hodd)
  have hsq : Continuous fun x => f x ^ 2 := hf.pow 2
  have pos : 0 < ∫ x, f x ^ 2 ∂unitMeasure := by
    unfold unitMeasure
    rw [← intervalIntegral.integral_of_le zero_le_one]
    refine intervalIntegral.integral_pos zero_lt_one hsq.continuousOn
      (fun x _ => sq_nonneg _) ⟨y,hy,sq_pos_of_ne_zero ?_⟩
    unfold f
    rcases lt_abs.mp hb with hh|hh <;> simp only [max_def] <;> split_ifs <;> linarith
  apply pos.not_ge
  apply ge_of_tendsto hv
  filter_upwards [ht] with T hT
  refine integral_mono_ae (on_unit hsq)
    (int_real_mul ((on_unit h.cont).sub' (int_M α T)) hf) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0 : ℝ)) (b:=1))]
    with x hx
  obtain ⟨ha',hb''⟩ := abs_le.mp ((le_star α T (Ioc_subset_Icc_self hx)).trans hT)
  change f x ^ 2 ≤ (G x - M α T x) * f x
  unfold f
  simp only [max_def]
  split_ifs with h2 h3 h4
  · norm_num
  · nlinarith
  · nlinarith
  · linarith


/-- The lower envelope in the usual norm, stated with arbitrary strict
thresholds. This avoids the empty-upper-bound convention of real liminf. -/
theorem lp_lower {α : ℝ} (ha : 0 < α) {G : ℝ → ℝ} (h : Profile α G)
    (h0 : G 0 = 0) (h1 : G 1 = 0) (ho : ∀ x : ℝ, G (1-x) = -G x)
    {p : ℝ} (hp : 1 ≤ p) {b : ℝ} (hb : b < moment p G ^ (1/p : ℝ)) :
    ∀ᶠ T : ℝ in atTop, b < moment p (M α T) ^ (1/p : ℝ) := by
  have hn (F : ℝ → ℝ) : 0 ≤ moment p F := integral_nonneg fun _ => by positivity
  have hp' : 0 < p := by linarith
  by_cases hb' : b < 0
  · exact Eventually.of_forall fun _ => hb'.trans_le (Real.rpow_nonneg (hn _) _)
  have hm : b^p < moment p G := by
    have hw := Real.rpow_lt_rpow (le_of_not_gt hb') hb hp'
    rwa [← Real.rpow_mul (hn _), one_div, inv_mul_cancel₀ hp'.ne',Real.rpow_one] at hw
  filter_upwards [moment_lower ha h h0 h1 ho hp hm] with T ht
  have hx := Real.rpow_lt_rpow (Real.rpow_nonneg (le_of_not_gt hb') p) ht
    (show 0 < 1/p by positivity)
  rw [one_div]
  rwa [← Real.rpow_mul (le_of_not_gt hb'), one_div, mul_inv_cancel₀ hp'.ne',Real.rpow_one] at hx

theorem scaled_star_lower {α : ℝ} (ha : 0 < α) {G : ℝ → ℝ} (h : Profile α G)
    (h0 : G 0 = 0) (h1 : G 1 = 0) (ho : ∀ x : ℝ, G (1-x) = -G x)
    {b y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hb : b < 2 * Real.pi * |G y|) :
    ∀ᶠ T : ℝ in atTop, b < Real.log T * starD α T := by
  obtain ⟨c,hbc,hc⟩ := exists_between
    ((div_lt_iff₀' (show 0 < 2*Real.pi by positivity)).mpr hb)
  have hl := (star_factor.mul_const c).eventually_const_lt
    ((div_lt_iff₀' (show 0 < 2*Real.pi by positivity)).mp hbc)
  filter_upwards [hl,star_lower ha h h0 h1 ho hy hc,
    star_factor.eventually_const_lt (show 0 < 2*Real.pi by positivity)] with T ht hs hpos
  rw [starD,← mul_assoc]
  exact ht.trans (mul_lt_mul_of_pos_left hs hpos)

end RiemannResearch.Analysis.FZInterval
