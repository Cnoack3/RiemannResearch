import RiemannResearch.Analysis.PalmDilation
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inversion of the dilation profile by finite differences

Source: user-provided argument, *Inverse Mellin coordinates after Palm
conditioning*, §2, shorter uniqueness proof. A centered second difference
is exactly a cosine test damped by another sinc square. This avoids taking
derivatives of a sequence of functions.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace RiemannResearch.Analysis.PalmDilation

theorem second_difference (y q h : ℝ) :
    (q+h)^2*sample y (q+h) + (q-h)^2*sample y (q-h) - 2*(q^2*sample y q) =
      2*h^2*(sample y h * Real.cos (2*Real.pi*y*q)) := by
  by_cases hy : y = 0
  · subst y; simp [sample]; ring
  have he (u : ℝ) :
      u^2*sample y u = (1-Real.cos (2*Real.pi*y*u))/(2*(Real.pi*y)^2) := by
    by_cases hu : u = 0
    · subst u; simp
    rw [sample, Real.sinc_of_ne_zero (by exact mul_ne_zero Real.pi_ne_zero (mul_ne_zero hy hu)),
      show 2*Real.pi*y*u = 2*(Real.pi*(y*u)) by ring, Real.cos_two_mul_eq_one_sub]
    field_simp [Real.pi_ne_zero]
    ring
  rw [he,he,he,show 2*h^2*(sample y h * Real.cos (2*Real.pi*y*q)) =
      2*(h^2*sample y h)*Real.cos (2*Real.pi*y*q) by ring, he,
    mul_add, mul_sub (2*Real.pi*y), Real.cos_add, Real.cos_sub]
  ring

def cosine (μ : Measure ℝ) (q : ℝ) := ∫ y, Real.cos (2*Real.pi*y*q) ∂μ

def difference (μ : Measure ℝ) (q h : ℝ) :=
  ((q+h)^2*profile μ (q+h) + (q-h)^2*profile μ (q-h) -
    2*(q^2*profile μ q)) / (2*h^2)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem difference_error (μ : Measure ℝ) [IsProbabilityMeasure μ] (q : ℝ) {h : ℝ} (hh : 0 < h) :
    |cosine μ q - difference μ q h| ≤ 1 - profile μ h := by
  have hi (v : ℝ) := (sample_integrable (μ := μ) v).const_mul (v^2)
  have ci : Integrable (fun y => Real.cos (2*Real.pi*y*q)) μ :=
    (integrable_const (μ := μ) (1:ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun _ => (Real.norm_eq_abs _).le.trans (Real.abs_cos_le_one _))
  let f := fun y => sample y h * Real.cos (2*Real.pi*y*q)
  have fi : Integrable f μ := by
    apply (sample_integrable h).mono'
      (Continuous.aestronglyMeasurable (by unfold f sample; fun_prop))
    filter_upwards with y
    unfold f
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sample_bounds y h).1]
    exact mul_le_of_le_one_right (sample_bounds y h).1 (Real.abs_cos_le_one _)
  have hd : difference μ q h = ∫ y, f y ∂μ := by
    have hi' : Integrable (fun y => (q+h)^2 * sample y (q+h) + (q-h)^2 * sample y (q-h)) μ :=
      (hi _).add (hi _)
    unfold difference profile
    rw [div_eq_iff (by positivity : 2*h^2 ≠ 0), mul_comm _ (2*h^2),
      ← integral_const_mul, ← integral_const_mul, ← integral_const_mul (q^2),
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hi _) (hi _), ← integral_sub hi' ((hi q).const_mul 2)]
    exact integral_congr_ae (ae_of_all _ fun y => second_difference y q h)
  rw [hd,cosine, ← integral_sub ci fi, ← Real.norm_eq_abs]
  have hb : ∀ᵐ y ∂μ, ‖Real.cos (2*Real.pi*y*q) - f y‖ ≤ 1 - sample y h := by
    filter_upwards with y
    unfold f
    rw [Real.norm_eq_abs, ← one_sub_mul, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr (sample_bounds y h).2)]
    exact mul_le_of_le_one_right (sub_nonneg.mpr (sample_bounds y h).2) (Real.abs_cos_le_one _)
  have hb' := norm_integral_le_of_norm_le ((integrable_const _).sub (sample_integrable h)) hb
  simp only [Pi.sub_apply] at hb'
  rw [integral_sub (integrable_const _) (sample_integrable _)] at hb'
  simpa [profile] using hb'

theorem continuous_profile (μ : Measure ℝ) [IsProbabilityMeasure μ] : Continuous (profile μ) := by
  apply continuous_of_dominated (bound := fun _ => (1:ℝ))
  · exact fun q => (sample_integrable q).aestronglyMeasurable
  · intro q
    exact ae_of_all _ fun y => (Real.norm_of_nonneg (sample_bounds y q).1).le.trans
      (sample_bounds y q).2
  · exact integrable_const _
  · exact ae_of_all _ fun _ => by unfold sample; fun_prop

theorem cosine_limit {P : ℝ → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ}
    (hf : ∀ q, Tendsto (fun t => profile (P t) q) atTop (𝓝 (profile Q q))) (q : ℝ) :
    Tendsto (fun t => cosine (P t) q) atTop (𝓝 (cosine Q q)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have h0 : profile Q 0 = 1 := by simp [profile,sample]
  have hc : Tendsto (profile Q) (𝓝[>] 0) (𝓝 1) := by
    rw [← h0]; exact (continuous_profile Q).continuousAt.continuousWithinAt
  obtain ⟨h, hh, hs⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ))).and
    (hc.eventually_const_lt (show 1-ε/4 < 1 by linarith))).exists
  have hd : Tendsto (fun t => difference (P t) q h) atTop (𝓝 (difference Q q h)) :=
    ((((hf (q+h)).const_mul ((q+h)^2)).add ((hf (q-h)).const_mul ((q-h)^2))).sub
      (((hf q).const_mul (q^2)).const_mul 2)).div_const _
  filter_upwards [Metric.tendsto_nhds.mp hd (ε/4) (by positivity),
    (hf h).eventually_const_lt (show 1-ε/4 < profile Q h from hs)] with t ht hu
  rw [Real.dist_eq] at ht ⊢
  have h₁ := abs_le.mp (difference_error (P t) q (show 0 < h from hh))
  have h₂ := abs_le.mp (difference_error Q q (show 0 < h from hh))
  rw [abs_lt] at ht ⊢
  constructor <;> linarith

open scoped ENNReal

/-- Reflect the scalar statistic with an independent fair sign. -/
def symmetric (Q : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  ⟨(2:ℝ≥0∞)⁻¹ • ((Q : Measure ℝ) + (Q : Measure ℝ).map (fun x => -x)), by
    constructor
    rw [Measure.smul_apply,Measure.add_apply,Measure.map_apply (by fun_prop) MeasurableSet.univ,
      preimage_univ,measure_univ,smul_eq_mul,one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)⟩

theorem symmetric_fourier (Q : ProbabilityMeasure ℝ) (t : ℝ) :
    charFun (symmetric Q : Measure ℝ) t = (cosine Q (t/(2*Real.pi)) : ℂ) := by
  let f := fun x : ℝ => Complex.exp ((t:ℂ)*x*Complex.I)
  have hc : Continuous f := by unfold f; fun_prop
  have hi (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable f μ := by
    apply (integrable_const (μ := μ) (1:ℝ)).mono' hc.aestronglyMeasurable
    filter_upwards with x
    simp [f,← Complex.ofReal_mul]
  let N := (Q : Measure ℝ).map (fun x => -x)
  have hn : Measurable (fun x : ℝ => -x) := by fun_prop
  have hi' : Integrable (fun x => f (-x)) (Q : Measure ℝ) :=
    (integrable_map_measure hc.aestronglyMeasurable hn.aemeasurable).mp (hi N)
  rw [charFun_apply_real]
  change (∫ x, f x ∂((2:ℝ≥0∞)⁻¹ • ((Q : Measure ℝ) + N))) = _
  rw [integral_smul_measure,integral_add_measure (hi _) (hi N)]
  unfold N
  rw [integral_map hn.aemeasurable hc.aestronglyMeasurable, ← integral_add (hi _) hi',
    ← integral_smul, cosine, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with x
  rw [show 2*Real.pi*x*(t/(2*Real.pi)) = t*x by field_simp [Real.pi_ne_zero],
    Complex.ofReal_cos, Complex.real_smul]
  unfold Complex.cos
  simp only [f, ENNReal.toReal_inv, ENNReal.toReal_ofNat, Complex.ofReal_inv,
    Complex.ofReal_ofNat, Complex.ofReal_neg, Complex.ofReal_mul, mul_neg, neg_mul]
  ring

theorem symmetric_abs {Q : ProbabilityMeasure ℝ} (hn : ∀ᵐ y ∂(Q : Measure ℝ), 0 ≤ y) :
    (symmetric Q).map continuous_abs.measurable.aemeasurable = Q := by
  apply Subtype.ext
  change Measure.map (fun x : ℝ => |x|) ((2:ℝ≥0∞)⁻¹ • ((Q : Measure ℝ) +
    (Q : Measure ℝ).map (fun x => -x))) = (Q : Measure ℝ)
  have he : (fun x : ℝ => |x|) =ᵐ[(Q : Measure ℝ)] id :=
    hn.mono fun _ hy => abs_of_nonneg hy
  have he' : (fun x : ℝ => |x|) ∘ (fun x => -x) =ᵐ[(Q : Measure ℝ)] id :=
    hn.mono fun _ hy => (abs_neg _).trans (abs_of_nonneg hy)
  rw [Measure.map_smul, Measure.map_add _ _ continuous_abs.measurable,
    Measure.map_map continuous_abs.measurable (by fun_prop), Measure.map_congr he,
    Measure.map_congr he', Measure.map_id, ← two_smul ℝ≥0∞, smul_smul,
    ENNReal.inv_mul_cancel (by norm_num) (by simp), one_smul]

/-- Scalar inversion. The target can have a zero atom, just like the sample. -/
theorem law_of_profile {P : ℝ → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ}
    (hp : ∀ᶠ t in atTop, ∀ᵐ y ∂(P t : Measure ℝ), 0 ≤ y) (hq : ∀ᵐ y ∂(Q : Measure ℝ), 0 ≤ y)
    (hf : ∀ q, Tendsto (fun t => profile (P t) q) atTop (𝓝 (profile Q q))) :
    Tendsto P atTop (𝓝 Q) := by
  have ht : Tendsto (fun t => symmetric (P t)) atTop (𝓝 (symmetric Q)) := by
    apply tendsto_iff_seq_tendsto.mpr
    intro t ht
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
    intro u
    simp only [Function.comp_apply, symmetric_fourier]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp ((cosine_limit hf _).comp ht)
  have ht' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht
    (continuous_abs : Continuous (fun x : ℝ => |x|))
  rw [symmetric_abs hq] at ht'
  exact ht'.congr' (hp.mono fun t h => symmetric_abs h)

theorem upper_iff {P : ℝ → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ}
    (hp : ∀ᶠ t in atTop, Valid (P t)) (hq : Valid Q)
    (hm : Tendsto (fun t => ∫ y : ℝ, y ∂(P t : Measure ℝ)) atTop
      (𝓝 (∫ y : ℝ, y ∂(Q : Measure ℝ)))) :
    Upper P Q ↔ Tendsto P atTop (𝓝 Q) := by
  constructor
  · intro h
    exact law_of_profile (hp.mono fun _ h => h.1) hq.1 (h.converges hp hq hm)
  intro h q _ ε he
  let f := BoundedContinuousFunction.mkOfBound
    (⟨fun y : ℝ => sample y q, by unfold sample; fun_prop⟩ : C(ℝ, ℝ)) 1 (by
      intro x y
      change |sample x q - sample y q| ≤ 1
      rw [abs_le]
      constructor <;> linarith [(sample_bounds x q).1, (sample_bounds x q).2,
        (sample_bounds y q).1, (sample_bounds y q).2])
  have hh : Tendsto (fun t => profile (P t) q) atTop (𝓝 (profile Q q)) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h f
  exact (hh.eventually_lt_const (lt_add_of_pos_right _ he)).mono fun _ hu => hu.le

end RiemannResearch.Analysis.PalmDilation
