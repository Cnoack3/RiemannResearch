import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import RiemannResearch.Analysis.FejerFrequencyGrid
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A dilation sum rule for the squared sinc

Source: user-provided argument, *Inverse Mellin coordinates after Palm
conditioning*, §2. We evaluate the real Mellin slice directly with the
half-line Parseval integral and keep atoms at zero throughout.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace RiemannResearch.Analysis.PalmDilation
open OrdinateCollisionCertificate MontgomeryPositiveGap

/-- Half-triangle formula in angular frequency, valid also at zero. -/
theorem triangle (x : ℝ) :
    Real.sinc (x/2)^2 = ∫ u in Ioc (0:ℝ) 1, 2*(1-u)*Real.cos (x*u) := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [mul_assoc (2:ℝ) (1-_) _]
  rw [intervalIntegral.integral_const_mul]
  by_cases hx : x = 0
  · subst x
    simpa using (show (1:ℝ) = 2 * ∫ u in (0:ℝ)..1, 1-u/1 by
      rw [half_integral_one_sub_div one_ne_zero]; norm_num)
  have ht := half_integral_weighted_cos (R := 1) one_ne_zero hx
  simp only [div_one, mul_one, one_mul] at ht
  rw [ht, show Real.cos x = 1 - 2*Real.sin (x/2)^2 by
    convert Real.cos_two_mul_eq_one_sub (x/2) using 1; ring,
    Real.sinc_of_ne_zero (div_ne_zero hx (by norm_num))]
  field_simp
  ring

def sample (y q : ℝ) := Real.sinc (Real.pi * (y*q))^2

theorem sample_bounds (y q : ℝ) : sample y q ∈ Icc (0:ℝ) 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  unfold sample
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)

def defect (y q : ℝ) := (1 - sample y q) / q^2

theorem defect_nonneg (y q : ℝ) : 0 ≤ defect y q :=
  div_nonneg (sub_nonneg.mpr (sample_bounds _ _).2) (sq_nonneg q)

private def ray (y u q : ℝ) := 4*Real.pi^2*(1-u)*(y*u)^2 * sample (y*u) q

private theorem ray_formula (y : ℝ) {q : ℝ} (hq : 0 < q) :
    defect y q = ∫ u in Ioc (0:ℝ) 1, ray y u q := by
  let x := 2*(Real.pi*(y*q))
  have ht := triangle x
  rw [show x/2 = Real.pi*(y*q) by dsimp [x]; ring] at ht
  have h0 := triangle 0
  simp only [zero_div, Real.sinc_zero, one_pow, zero_mul, Real.cos_zero, mul_one] at h0
  unfold defect sample
  rw [ht]
  conv_lhs => lhs; lhs; rw [h0]
  rw [← integral_sub,← integral_div]
  · apply integral_congr_ae
    filter_upwards with u
    have he : Real.cos (x*u) = 1 - 2*Real.sin (Real.pi*(y*u*q))^2 := by
      rw [show x*u = 2*(Real.pi*(y*u*q)) by dsimp [x]; ring,
        Real.cos_two_mul_eq_one_sub]
    rw [he,ray,sample]
    by_cases hu : y*u = 0
    · simp [hu]
    rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (mul_ne_zero hu hq.ne'))]
    have hy' := left_ne_zero_of_mul hu
    have hu' := right_ne_zero_of_mul hu
    field_simp
    ring
  · apply Continuous.integrableOn_Icc _ |>.mono_set Ioc_subset_Icc_self
    fun_prop
  · apply Continuous.integrableOn_Icc _ |>.mono_set Ioc_subset_Icc_self
    fun_prop

theorem sample_mass {y : ℝ} (hy : 0 < y) :
    (∫ q in Ioi (0:ℝ), sample y q) = y⁻¹ * (1/2) := by
  have h := integral_comp_mul_left_Ioi (fun t => Real.sinc (Real.pi*t)^2) 0 hy
  rw [mul_zero, integral_sinc_sq_pi_Ioi, smul_eq_mul] at h
  exact h

private theorem ray_integral {y u : ℝ} (hy : 0 < y) (hu : 0 < u) :
    (∫ q in Ioi (0:ℝ), ray y u q) = (2*Real.pi^2*y) * (u - u^2) := by
  unfold ray
  rw [integral_const_mul, sample_mass (mul_pos hy hu)]
  field_simp
  ring

private theorem ray_integrable {y : ℝ} (hy : 0 < y) :
    Integrable (Function.uncurry (ray y)) ((volume.restrict (Ioc (0:ℝ) 1)).prod
      (volume.restrict (Ioi 0))) := by
  have hc : Continuous (Function.uncurry (ray y)) := by
    unfold Function.uncurry ray sample
    fun_prop
  rw [integrable_prod_iff hc.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have ht : Integrable (sample (y*u)) (volume.restrict (Ioi 0)) := by
      by_contra hn
      have h := integral_undef hn
      rw [sample_mass (mul_pos hy hu.1)] at h
      exact (ne_of_gt (by have := hu.1; positivity)) h
    exact ht.const_mul (4*Real.pi^2*(1-u)*(y*u)^2)
  · have hi : IntegrableOn (fun u : ℝ => (2*Real.pi^2*y) * (u-u^2)) (Ioc (0:ℝ) 1) :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
    apply hi.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [← ray_integral hy hu.1]
    apply integral_congr_ae
    filter_upwards with q
    exact (Real.norm_of_nonneg (show 0 ≤ ray y u q by
      have := sub_nonneg.mpr hu.2
      unfold ray sample
      positivity)).symm

theorem defect_mass {y : ℝ} (hy : 0 ≤ y) :
    (∫ q in Ioi (0:ℝ), defect y q) = (Real.pi^2/3)*y := by
  rcases hy.eq_or_lt with rfl | hy
  · simp [defect, sample]
  calc
    _ = ∫ q in Ioi (0:ℝ), ∫ u in Ioc (0:ℝ) 1, ray y u q :=
      setIntegral_congr_fun measurableSet_Ioi fun q hq => ray_formula y hq
    _ = ∫ u in Ioc (0:ℝ) 1, ∫ q in Ioi (0:ℝ), ray y u q :=
      (integral_integral_swap (ray_integrable hy)).symm
    _ = ∫ u in Ioc (0:ℝ) 1, (2*Real.pi^2*y)*(u-u^2) :=
      setIntegral_congr_fun measurableSet_Ioc fun _ hu => ray_integral hy hu.1
    _ = _ := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _), integral_id, integral_pow]
      norm_num
      ring

theorem defect_integrable {y : ℝ} (hy : 0 ≤ y) :
    Integrable (defect y) (volume.restrict (Ioi 0)) := by
  rcases hy.eq_or_lt with rfl | hy
  · simp [show defect 0 = 0 by ext; simp [defect,sample]]
  by_contra hn
  have h := integral_undef hn
  rw [defect_mass hy.le] at h
  exact (ne_of_gt (by positivity)) h

def profile (μ : Measure ℝ) (q : ℝ) := ∫ y, sample y q ∂μ
def weighted (μ : Measure ℝ) (q : ℝ) := (1 - profile μ q) / q^2

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem sample_integrable (q : ℝ) : Integrable (fun y => sample y q) μ := by
  apply (integrable_const (μ := μ) (1:ℝ)).mono'
    (Continuous.aestronglyMeasurable (by unfold sample; fun_prop))
  exact ae_of_all _ fun y => (Real.norm_of_nonneg (sample_bounds y q).1).le.trans
    (sample_bounds y q).2

theorem weighted_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (q : ℝ) :
    weighted μ q = ∫ y, defect y q ∂μ := by
  simp only [defect, integral_div, integral_sub (integrable_const _) (sample_integrable _),
    integral_const, probReal_univ, smul_eq_mul, one_mul, weighted, profile]

omit [IsProbabilityMeasure μ] in
private theorem prod_integrable (hp : ∀ᵐ y ∂μ, 0 ≤ y) (hm : Integrable id μ) :
    Integrable (Function.uncurry defect) (μ.prod (volume.restrict (Ioi 0))) := by
  have hc : Measurable (Function.uncurry defect) := by
    unfold Function.uncurry defect sample
    fun_prop
  rw [integrable_prod_iff hc.aestronglyMeasurable]
  refine ⟨hp.mono (fun _ h => defect_integrable h), ?_⟩
  apply (hm.const_mul (Real.pi^2/3)).congr
  filter_upwards [hp] with y hy
  simp only [Function.uncurry_apply_pair, Real.norm_of_nonneg (defect_nonneg _ _),
    defect_mass hy, id_eq]

theorem weighted_integrable (hp : ∀ᵐ y ∂μ, 0 ≤ y) (hm : Integrable id μ) :
    Integrable (weighted μ) (volume.restrict (Ioi 0)) := by
  simp_rw [show weighted μ = fun q => ∫ y, defect y q ∂μ from funext (weighted_eq μ)]
  exact (prod_integrable hp hm).integral_prod_right

/-- Equation (5), including laws with an arbitrary atom at zero. -/
theorem sum_rule (hp : ∀ᵐ y ∂μ, 0 ≤ y) (hm : Integrable id μ) :
    (∫ q in Ioi (0:ℝ), weighted μ q) = (Real.pi^2/3) * ∫ y, y ∂μ := by
  simp_rw [weighted_eq]
  rw [← integral_integral_swap (prod_integrable hp hm), ← integral_const_mul]
  exact integral_congr_ae (hp.mono fun _ hy => defect_mass hy)

theorem profile_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (q : ℝ) : profile μ q ≤ 1 := by
  have h := integral_mono (sample_integrable (μ := μ) q) (integrable_const (1:ℝ))
    (fun y => (sample_bounds y q).2)
  simpa [profile] using h

theorem weighted_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] (q : ℝ) : 0 ≤ weighted μ q :=
  div_nonneg (sub_nonneg.mpr (profile_le_one μ q)) (sq_nonneg q)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

def excess (μ ν : Measure ℝ) (q : ℝ) := max (weighted ν q - weighted μ q) 0

theorem excess_eq (μ ν : Measure ℝ) (q : ℝ) :
    excess μ ν q = max (profile μ q - profile ν q) 0 / q^2 := by
  unfold excess weighted
  rw [← sub_div, sub_sub_sub_cancel_left]
  rcases le_total 0 (profile μ q - profile ν q) with h|h
  · rw [max_eq_left h, max_eq_left (div_nonneg h (sq_nonneg _))]
  · rw [max_eq_right h, zero_div, max_eq_right (div_nonpos_of_nonpos_of_nonneg h (sq_nonneg _))]

theorem excess_bound (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (q : ℝ) :
    ‖excess μ ν q‖ ≤ weighted ν q := by
  unfold excess
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ (weighted_nonneg μ _)) (weighted_nonneg ν _)

theorem excess_int (hp : ∀ᵐ y ∂μ, 0 ≤ y) (hm : Integrable id μ)
    (hq : ∀ᵐ y ∂ν, 0 ≤ y) (hn : Integrable id ν) :
    Integrable (excess μ ν) (volume.restrict (Ioi 0)) := by
  have hi := weighted_integrable hq hn
  have ha := hi.aestronglyMeasurable.sub (weighted_integrable hp hm).aestronglyMeasurable
  exact hi.mono' ((continuous_id.max continuous_const).comp_aestronglyMeasurable ha)
    (ae_of_all _ (excess_bound μ ν))

/-- The sign is important. The mean of the actual sample comes first. -/
theorem balance (hp : ∀ᵐ y ∂μ, 0 ≤ y) (hm : Integrable id μ)
    (hq : ∀ᵐ y ∂ν, 0 ≤ y) (hn : Integrable id ν) :
    (∫ q in Ioi (0:ℝ), |weighted μ q - weighted ν q|) =
      (Real.pi^2/3)*((∫ y, y ∂μ) - ∫ y, y ∂ν) + 2 * ∫ q in Ioi (0:ℝ), excess μ ν q := by
  have hi := weighted_integrable hp hm
  have hj := weighted_integrable hq hn
  have hij : Integrable (fun q => weighted μ q - weighted ν q) (volume.restrict (Ioi 0)) :=
    hi.sub hj
  rw [mul_sub, ← sum_rule hp hm, ← sum_rule hq hn, ← integral_sub hi hj,
    ← integral_const_mul, ← integral_add hij ((excess_int hp hm hq hn).const_mul 2)]
  apply integral_congr_ae
  filter_upwards with q
  dsimp [excess]
  rcases le_total (weighted μ q) (weighted ν q) with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_right (sub_nonpos.mpr h), abs_of_nonneg (sub_nonneg.mpr h)]; ring

/-- A scale-relative modulus valid without a moment assumption. -/
theorem sample_modulus (y : ℝ) {u : ℝ} (hu : 0 < u) (v : ℝ) :
    |sample y u - sample y v| ≤ 4*|u-v|/u := by
  let a := Real.pi*y
  have hs : |u*Real.sinc (a*u) - v*Real.sinc (a*v)| ≤ |u-v| := by
    by_cases ha : a = 0
    · simp [ha]
    have he (z : ℝ) : z * Real.sinc (a*z) = Real.sin (a*z)/a := by
      by_cases hz : z = 0
      · simp [hz]
      rw [Real.sinc_of_ne_zero (mul_ne_zero ha hz)]
      field_simp
    rw [he, he, ← sub_div, abs_div, div_le_iff₀ (abs_pos.mpr ha)]
    exact (Real.abs_sin_sub_sin_le _ _).trans_eq (by rw [← mul_sub, abs_mul, mul_comm])
  have hr : |(u-v)*Real.sinc (a*v)| ≤ |u-v| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)
  have hb : |Real.sinc (a*u)-Real.sinc (a*v)| * u ≤ 2*|u-v| := by
    conv_lhs => rhs; rw [← abs_of_pos hu]
    rw [← abs_mul]
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp hs).1, (abs_le.mp hs).2,
      (abs_le.mp hr).1, (abs_le.mp hr).2]
  have hc := (abs_add_le (Real.sinc (a*u)) (Real.sinc (a*v))).trans
    (add_le_add (Real.abs_sinc_le_one _) (Real.abs_sinc_le_one _))
  unfold sample
  rw [← mul_assoc Real.pi y u, ← mul_assoc Real.pi y v, sq_sub_sq, abs_mul,
    le_div_iff₀ hu, mul_assoc]
  exact (mul_le_mul hc hb (by positivity) (by norm_num)).trans_eq (by ring)

theorem profile_modulus (μ : Measure ℝ) [IsProbabilityMeasure μ] {u : ℝ} (hu : 0 < u) (v : ℝ) :
    |profile μ u - profile μ v| ≤ 4*|u-v|/u := by
  unfold profile
  rw [← integral_sub (sample_integrable _) (sample_integrable _), ← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le (integrable_const (μ := μ) (4*|u-v|/u))
    (f := fun y => sample y u - sample y v)
    (ae_of_all _ fun y => (Real.norm_eq_abs _).le.trans (sample_modulus y hu v))
  simpa using h

end RiemannResearch.Analysis.PalmDilation

namespace RiemannResearch.Analysis.PalmDilation

/-- Only positive rational dilations are tested. -/
def Upper (P : ℝ → ProbabilityMeasure ℝ) (Q : ProbabilityMeasure ℝ) :=
  ∀ r : ℚ, 0 < r → ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop,
    profile (P t) r ≤ profile Q r + ε

variable {P : ℝ → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ}

theorem Upper.real (h : Upper P Q) {q : ℝ} (hq : 0 < q) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in atTop, profile (P t) q ≤ profile Q q + ε := by
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show q < q + ε*q/16 by
    exact lt_add_of_pos_right _ (by positivity))
  have hb : 4*|q-r|/q ≤ ε/4 := by
    rw [abs_of_neg (sub_neg.mpr hr), div_le_iff₀ hq]
    linarith
  filter_upwards [h r (by exact_mod_cast hq.trans hr) _ (half_pos he)] with t ht
  linarith [(abs_le.mp ((profile_modulus (P t) hq r).trans hb)).2,
    (abs_le.mp ((profile_modulus Q hq r).trans hb)).1]

def Valid (Q : ProbabilityMeasure ℝ) : Prop :=
  (∀ᵐ y ∂(Q : Measure ℝ), 0 ≤ y) ∧ Integrable id (Q : Measure ℝ)

def distance (μ ν : Measure ℝ) :=
  ∫ q in Ioi (0:ℝ), |weighted μ q - weighted ν q|

theorem Upper.integrated (h : Upper P Q) (hp : ∀ᶠ t in atTop, Valid (P t)) (hq : Valid Q)
    (hm : Tendsto (fun t => ∫ y : ℝ, y ∂(P t : Measure ℝ)) atTop
      (𝓝 (∫ y : ℝ, y ∂(Q : Measure ℝ)))) :
    Tendsto (fun t => distance (P t) Q) atTop (𝓝 0) := by
  have hd : Tendsto (fun t => ∫ q in Ioi (0:ℝ), excess (P t) Q q) atTop (𝓝 0) := by
    conv_rhs => rw [← integral_zero (μ := volume.restrict (Ioi (0:ℝ))) (G := ℝ)]
    apply tendsto_integral_filter_of_dominated_convergence (weighted Q)
    · exact hp.mono fun t ht => (excess_int ht.1 ht.2 hq.1 hq.2).aestronglyMeasurable
    · exact Eventually.of_forall fun t => ae_of_all _ (excess_bound (P t) Q)
    · exact weighted_integrable hq.1 hq.2
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with q hq'
    change 0 < q at hq'
    apply tendsto_order.mpr
    constructor
    · exact fun a ha => Eventually.of_forall fun t => ha.trans_le (le_max_right _ _)
    intro a ha
    filter_upwards [h.real hq' (show 0 < a*q^2/2 by positivity)] with t ht
    rw [excess_eq, div_lt_iff₀ (by positivity : 0 < q^2)]
    exact max_lt (by linarith [show 0 < a*q^2 by positivity]) (by positivity)
  have hh := ((hm.sub (tendsto_const_nhds (x := ∫ y : ℝ, y ∂(Q : Measure ℝ)))).const_mul
    (Real.pi^2/3)).add (hd.const_mul 2)
  rw [sub_self, mul_zero, mul_zero, add_zero] at hh
  exact hh.congr' (hp.mono fun t ht => (balance ht.1 ht.2 hq.1 hq.2).symm)

/-- Integrate the modulus on a short interval starting at the specified
frequency. No differentiability of the sample means is used. -/
theorem distance_lower {A B : ProbabilityMeasure ℝ} (ha : Valid A) (hb : Valid B)
    {q δ e : ℝ} (hq : 0 < q) (hd : 0 < δ) (_he : 0 < e)
    (hs : 8 * δ / q ≤ e / 2) (hh : e ≤ |profile A q - profile B q|) :
    δ * (e/2/(q+δ)^2) ≤ distance A B := by
  have hi : IntegrableOn (fun x => |weighted A x - weighted B x|) (Ioi 0) :=
    ((weighted_integrable ha.1 ha.2).sub (weighted_integrable hb.1 hb.2)).abs
  have sub : Ioc q (q+δ) ⊆ Ioi 0 := fun _ hx => hq.trans hx.1
  calc
    _ = ∫ _x in Ioc q (q+δ), e/2/(q+δ)^2 := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]; ring
    _ ≤ ∫ x in Ioc q (q+δ), |weighted A x - weighted B x| := by
      apply setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioc])) (hi.mono_set sub)
        measurableSet_Ioc
      intro x hx
      have hx0 := hq.trans hx.1
      have hmod : 4*|q-x|/q ≤ e/4 := by
        rw [abs_of_neg (sub_neg.mpr hx.1), div_le_iff₀ hq]
        linarith [(div_le_iff₀ hq).mp hs, hx.2]
      have h1 := abs_le.mp ((profile_modulus A hq x).trans hmod)
      have h2 := abs_le.mp ((profile_modulus B hq x).trans hmod)
      have hl : e/2 ≤ |profile B x - profile A x| := by
        rcases le_abs.mp hh with h | h
        · exact le_abs.mpr (Or.inr (by linarith))
        · exact le_abs.mpr (Or.inl (by linarith))
      unfold weighted
      rw [← sub_div, sub_sub_sub_cancel_left, abs_div, abs_of_pos (pow_pos hx0 2)]
      exact div_le_div₀ (abs_nonneg _) hl (by positivity) (by nlinarith [hx.2])
    _ ≤ _ := setIntegral_mono_set hi (ae_of_all _ fun _ => abs_nonneg _) sub.eventuallyLE

theorem Upper.converges (h : Upper P Q) (hp : ∀ᶠ t in atTop, Valid (P t)) (hq : Valid Q)
    (hm : Tendsto (fun t => ∫ y : ℝ, y ∂(P t : Measure ℝ)) atTop
      (𝓝 (∫ y : ℝ, y ∂(Q : Measure ℝ)))) (q : ℝ) :
    Tendsto (fun t => profile (P t) q) atTop (𝓝 (profile Q q)) := by
  have ha (u : ℝ) (hu : 0 < u) :
      Tendsto (fun t => profile (P t) u) atTop (𝓝 (profile Q u)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    let δ := ε*u/16
    have hd : 0 < δ := by unfold δ; positivity
    have hs : 8*δ/u ≤ ε/2 := by rw [div_le_iff₀ hu]; unfold δ; exact le_of_eq (by ring)
    filter_upwards [hp, (h.integrated hp hq hm).eventually_lt_const
      (show 0 < δ*(ε/2/(u+δ)^2) by positivity)] with t ht hb
    rw [Real.dist_eq]
    exact lt_of_not_ge fun hn => hb.not_ge (distance_lower ht hq hu hd he hs hn)
  rcases lt_trichotomy q 0 with hn|hz|hp'
  · simpa only [profile, sample, mul_neg, Real.sinc_neg] using ha (-q) (neg_pos.mpr hn)
  · subst q; simp [profile, sample]
  · exact ha _ hp'

end RiemannResearch.Analysis.PalmDilation
