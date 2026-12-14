import RiemannResearch.Analysis.FZActualPrimitive
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Tactic

/-!
# Weak limits of the actual discrepancy primitive

Ford–Zaharescu Theorem 4 (https://arxiv.org/abs/math/0405459). Centering
the primitive removes exactly the undetermined constant. Uniform L¹ control
on any filter suffices for continuous tests. A bounded star discrepancy in
the T normalization then allows every integrable derivative.
-/
noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate GeneralFrequencyFMZ
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩


structure Profile (α : ℝ) (G : ℝ → ℝ) : Prop where
  cont : Continuous G
  modes : ∀ n : ℤ, n ≠ 0 → rate n * pair G (wave n) = -mainMode (omega α n)

def centered (α : ℝ) (G : ℝ → ℝ) (T y : ℝ) :=
  (M α T y - G y) - ∫ x, M α T x - G x ∂unitMeasure

theorem on_unit {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    (hg : Continuous g) : Integrable g unitMeasure :=
  hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem int_cont_pair {F : ℝ → ℝ} (h : Integrable F unitMeasure)
    {f : ℝ → ℂ} (hf : Continuous f) :
    Integrable (fun x => (F x : ℂ) * f x) unitMeasure := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f:=f) (s:=Icc (0 : ℝ) 1) hf.continuousOn
  refine (h.norm.mul_const C).mono' (h.ofReal.aestronglyMeasurable.mul
    hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0 : ℝ)) (b:=1))]
    with y hy
  rw [norm_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (hC y (Ioc_subset_Icc_self hy)) (norm_nonneg _)

theorem int_centered (α T : ℝ) {G : ℝ → ℝ} (hg : Continuous G) :
    Integrable (centered α G T) unitMeasure :=
  ((int_M α T).sub (on_unit hg)).sub (integrable_const _)

theorem pair_centered (α T : ℝ) {G : ℝ → ℝ} (hg : Continuous G)
    {f : ℝ → ℂ} (hf : Continuous f) :
    pair (centered α G T) f = pair (M α T) f - pair G f -
      (↑(∫ x, M α T x - G x ∂unitMeasure) : ℂ) * ∫ x, f x ∂unitMeasure := by
  unfold centered pair
  simp only [Complex.ofReal_sub,sub_mul]
  rw [integral_sub ((int_cont_pair (int_M α T) hf).sub' (int_cont_pair (on_unit hg) hf))
    ((on_unit hf).const_mul _),integral_sub (int_cont_pair (int_M α T) hf)
    (int_cont_pair (on_unit hg) hf),integral_const_mul]

theorem wave_test {α : ℝ} (ha : 0 < α) {G : ℝ → ℝ} (h : Profile α G) (n : ℤ) :
    Tendsto (fun T => pair (centered α G T) (wave n)) atTop (𝓝 0) := by
  simp_rw [pair_centered α _ h.cont (wave_cont n),int_wave]
  by_cases hn : n = 0
  · subst n
    have hi (T : ℝ) : (∫ x, M α T x - G x ∂unitMeasure) =
        (∫ x, M α T x ∂unitMeasure) - ∫ x, G x ∂unitMeasure :=
      integral_sub (int_M α T) (on_unit h.cont)
    simp [pair,wave_zero,hi,integral_complex_ofReal]
  · simp only [if_neg hn,mul_zero,sub_zero]
    have hlim := (ordinateMode_limit (omega α n)).neg.div_const (rate n)
    have he (T : ℝ) : -ordinateMode T (omega α n) / rate n = pair (M α T) (wave n) := by
      rw [div_eq_iff (rate_ne hn),mul_comm,primitive_wave,reading_wave ha]
    have hg : -mainMode (omega α n) / rate n = pair G (wave n) := by
      rw [div_eq_iff (rate_ne hn),mul_comm,h.modes n hn]
    simp only [he,hg] at hlim
    simpa using hlim.sub_const (pair G (wave n))

theorem polynomial_test {α : ℝ} (ha : 0 < α) {G : ℝ → ℝ} (h : Profile α G)
    (p : C(C₁, ℂ)) (hp : p ∈ Submodule.span ℂ (range (fourier (T := 1)))) :
    Tendsto (fun T => pair (centered α G T) (fun x => p (x:C₁))) atTop (𝓝 0) := by
  induction hp using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨n,rfl⟩ := hf
    exact wave_test ha h n
  | zero => simp [pair]
  | add f g _ _ hf hg =>
    have aux (T : ℝ) (q : C(C₁, ℂ)) :
        Integrable (fun x => (centered α G T x : ℂ) * q (x:C₁)) unitMeasure :=
      int_cont_pair (int_centered α T h.cont) (q.continuous.comp (AddCircle.continuous_mk' 1))
    simp only [pair,ContinuousMap.add_apply,mul_add,
      integral_add (aux _ f) (aux _ g)]
    simpa [pair] using hf.add hg
  | smul a f _ hf =>
    have he (T : ℝ) : pair (centered α G T) (fun x => (a • f) (x:C₁)) =
        a * pair (centered α G T) (fun x => f (x:C₁)) := by
      unfold pair
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall (fun x => by
        simp only [ContinuousMap.smul_apply,smul_eq_mul]; ring))
    simp_rw [he]
    simpa using hf.const_mul a


theorem approx_limit {l : Filter ℝ} {f : ℝ → ℂ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ g : ℝ → ℂ, Tendsto g l (𝓝 0) ∧
      ∀ᶠ T in l, ‖f T - g T‖ ≤ ε) : Tendsto f l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g,hg,ha⟩ := h (ε/2) (half_pos hε)
  filter_upwards [ha,Metric.tendsto_nhds.mp hg (ε/2) (half_pos hε)] with T ht hb
  rw [← dist_eq_norm] at ht
  linarith [dist_triangle (f T) (g T) 0]

theorem center_mass {α T : ℝ} {G : ℝ → ℝ} (hg : Continuous G) :
    (∫ x, |centered α G T x| ∂unitMeasure) ≤
      2 * ((∫ x, |M α T x| ∂unitMeasure) + ∫ x, |G x| ∂unitMeasure) := by
  have h₁ := int_M α T
  have h₂ := on_unit hg
  have h₃ := h₁.sub' h₂
  have h4 := integral_mono h₃.abs (show Integrable
    (fun x => |M α T x| + |G x|) unitMeasure from h₁.abs.add h₂.abs)
    (show ∀ x, |M α T x - G x| ≤ |M α T x| + |G x| from fun x => abs_sub _ _)
  rw [integral_add h₁.abs h₂.abs] at h4
  have h5 := norm_integral_le_integral_norm (μ:=unitMeasure) (fun x => M α T x - G x)
  simp only [Real.norm_eq_abs] at h5
  let b := ∫ x, M α T x - G x ∂unitMeasure
  have hb : (∫ _ : ℝ, |b| ∂unitMeasure) = |b| := by simp [unitMeasure,Real.volume_real_Ioc]
  calc
    _ ≤ ∫ x, |M α T x - G x| + |b| ∂unitMeasure :=
      integral_mono (int_centered α T hg).abs (h₃.abs.add (integrable_const _))
        (fun x => abs_sub _ _)
    _ ≤ _ := by
      rw [integral_add h₃.abs (integrable_const _),hb]
      unfold b
      linarith

theorem continuous_test {α : ℝ} (ha : 0 < α) {G : ℝ → ℝ} (h : Profile α G)
    {l : Filter ℝ} (hl : l ≤ atTop) {B : ℝ} (hb : 0 < B)
    (hm : ∀ᶠ T in l, (∫ x, |centered α G T x| ∂unitMeasure) ≤ B)
    (g : C(C₁, ℂ)) :
    Tendsto (fun T => pair (centered α G T) (fun x => g (x:C₁))) l (𝓝 0) := by
  refine approx_limit fun ε he => ?_
  have hd : Dense (Submodule.span ℂ (range (fourier (T := 1))) : Set C(C₁, ℂ)) := by
    intro p
    change p ∈ (Submodule.span ℂ (range (fourier (T := 1)))).topologicalClosure
    rw [span_fourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨p,hp,hp'⟩ := hd.exists_dist_lt g (div_pos he hb)
  refine ⟨_,(polynomial_test ha h p hp).mono_left hl,?_⟩
  filter_upwards [hm] with T ht
  let F := centered α G T
  have hu := int_centered α T h.cont
  have aux (q : C(C₁, ℂ)) :
      Integrable (fun x => (centered α G T x : ℂ) * q (x:C₁)) unitMeasure :=
    int_cont_pair hu (q.continuous.comp (AddCircle.continuous_mk' 1))
  unfold pair
  rw [← integral_sub (aux g) (aux p)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hw : ∀ x : ℝ, ‖(F x : ℂ) * g (x:C₁) - (F x : ℂ) * p (x:C₁)‖ ≤
      |F x| * (ε / B) := by
    intro x
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← ContinuousMap.sub_apply]
    rw [dist_eq_norm] at hp'
    exact ((g-p).norm_coe_le_norm _).trans hp'.le
  refine (integral_mono ((aux g).sub' (aux p)).norm (hu.abs.mul_const _) hw).trans ?_
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right ht (div_pos he hb).le).trans_eq (by field_simp)

theorem l1_approx {f : ℝ → ℂ} (hf : Integrable f unitMeasure)
    {ε : ℝ} (he : 0 < ε) : ∃ p : C(C₁, ℂ),
      (∫ x, ‖f x - p (x:C₁)‖ ∂unitMeasure) ≤ ε := by
  have h : MemLp f 1 (volume.restrict (Ioc (0 : ℝ) (0+1))) := by
    simpa [unitMeasure] using memLp_one_iff_integrable.mpr hf
  have hi := memLp_one_iff_integrable.mp h.memLp_liftIoc
  obtain ⟨p,_,hp,hp',_⟩ := hi.exists_hasCompactSupport_integral_sub_le he
  refine ⟨⟨p,hp'⟩,?_⟩
  rw [← AddCircle.integral_preimage 1 0] at hp
  rw [zero_add] at hp
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hp
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0 : ℝ)) (b:=1))]
    with x hx
  rw [AddCircle.liftIoc_zero_coe_apply hx]
  rfl

end RiemannResearch.Analysis.FZInterval
