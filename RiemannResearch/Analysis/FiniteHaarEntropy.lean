import RiemannResearch.Analysis.FiniteHaarDistortion
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Entropy bounds for a finite phase coupling

Source: user-provided argument, starting from FiniteHaarDistortion.weighted_lower.
We use its exponential tangent on each measurable selector cell. This permits
mass zero without extended-real offsets and keeps the exact wrapped integral.
The dimension counts angles in radians. The squared cost is a sum.
-/

noncomputable section
open MeasureTheory Set Real
open scoped ENNReal
namespace RiemannResearch.Analysis.FiniteHaarDistortion

variable {Ω κ ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [Fintype κ] [Fintype ι]

/-- Exact Laplace integral on the wrapped interval, with Haar normalization. -/
def wrappedFactor (t : ℝ) := ∫ x, Real.exp (-t * x ^ 2) ∂angleLaw

theorem laplace_eq (X : Ω → κ → ℝ) (hm : Measurable X)
    (hl : μ.map X = Measure.pi (fun _ : κ => angleLaw)) (t : ℝ) :
    (∫ ω, Real.exp (-t * energy (X ω)) ∂μ) = wrappedFactor t ^ Fintype.card κ := by
  have : IsFiniteMeasure angleLaw := by
    constructor
    rw [angleLaw, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  let g (x : ℝ) := Real.exp (-t * x ^ 2)
  let F (x : κ → ℝ) := ∏ j, g (x j)
  have he (ω : Ω) : Real.exp (-t * energy (X ω)) = F (X ω) := by
    unfold energy F g
    rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [he]
  have hc : Continuous F := by unfold F g; fun_prop
  rw [← integral_map hm.aemeasurable hc.aestronglyMeasurable, hl]
  unfold F
  rw [integral_fintype_prod_eq_pow]
  rfl

def entropy (p : ι → ℝ) := -(∑ i, p i * Real.log (p i))

def mass (μ : Measure Ω) (pick : Ω → ι) (i : ι) := μ.real {ω | pick ω = i}

variable [IsProbabilityMeasure μ]

/-- Cellwise form of the exponential tangent argument in weighted_lower.
The null cell is handled before exponentiating a logarithm. -/
theorem cell_lower (Z : Ω → ℝ) (hz : Integrable Z μ)
    {s : Set Ω} (hs : MeasurableSet s) {t B : ℝ} (hB : 0 < B)
    {G : Ω → ℝ} (hi : Integrable G μ) (hn : ∀ ω, 0 ≤ G ω)
    (heq : ∀ ω ∈ s, G ω = exp (-t * Z ω))
    (hb : (∫ ω, G ω ∂μ) ≤ B) :
    μ.real s * (log (μ.real s) - log B) ≤ t * ∫ ω in s, Z ω ∂μ := by
  rcases (measureReal_nonneg (μ := μ) (s := s)).eq_or_lt with h | h
  · have h0 : μ s = 0 := by
      by_contra hn
      exact (ENNReal.toReal_pos hn (measure_ne_top μ s)).ne h
    simp [h0, Measure.real]
  let a := log (μ.real s) - log B
  have he : exp a * B = μ.real s := by
    unfold a
    rw [Real.exp_sub, Real.exp_log h, Real.exp_log hB,
      div_mul_cancel₀ _ hB.ne']
  have hu : (∫ ω in s, (a + 1) - t * Z ω ∂μ) ≤
      ∫ ω in s, exp a * G ω ∂μ := by
    refine setIntegral_mono_on ((integrable_const _).sub (hz.const_mul t).integrableOn)
      (hi.const_mul _).integrableOn hs fun ω hω => ?_
    rw [heq ω hω, ← Real.exp_add]
    linarith only [Real.add_one_le_exp (a + -t * Z ω)]
  rw [integral_sub (integrable_const _) (hz.const_mul t).integrableOn,
    setIntegral_const, smul_eq_mul, integral_const_mul, integral_const_mul] at hu
  have hb' := (setIntegral_le_integral hi
    (Filter.Eventually.of_forall hn) (s := s)).trans hb
  have hv := hu.trans (mul_le_mul_of_nonneg_left hb' (Real.exp_pos a).le)
  rw [he] at hv
  change μ.real s * a ≤ _
  linarith only [hv]

omit [IsProbabilityMeasure μ] in
theorem sum_cells (pick : Ω → ι) (hs : ∀ i, MeasurableSet {ω | pick ω = i})
    (Z : Ω → ℝ) (hz : Integrable Z μ) :
    (∑ i, ∫ ω in {ω | pick ω = i}, Z ω ∂μ) = ∫ ω, Z ω ∂μ := by
  classical
  simp_rw [← integral_indicator (hs _)]
  rw [← integral_finsetSum _ (fun i _ => hz.indicator (hs i))]
  apply integral_congr_ae
  filter_upwards with ω
  simp [Set.indicator]

theorem mass_sum (pick : Ω → ι) (hs : ∀ i, MeasurableSet {ω | pick ω = i}) :
    ∑ i, mass μ pick i = 1 := by
  simpa [mass, setIntegral_const] using
    sum_cells pick hs (fun _ => (1 : ℝ)) (integrable_const (μ := μ) _)

theorem entropy_dual (pick : Ω → ι) (hs : ∀ i, MeasurableSet {ω | pick ω = i})
    (Z : ι → Ω → ℝ) (hz : Integrable (fun ω => Z (pick ω) ω) μ)
    {t B : ℝ} (ht : 0 < t) (hB : 0 < B)
    (hi : ∀ i, Integrable (fun ω => exp (-t * Z i ω)) μ)
    (hb : ∀ i, (∫ ω, exp (-t * Z i ω) ∂μ) ≤ B) :
    (-entropy (mass μ pick) - log B) / t ≤ ∫ ω, Z (pick ω) ω ∂μ := by
  let W := fun ω => Z (pick ω) ω
  have hw (i : ι) : mass μ pick i * (log (mass μ pick i) - log B) ≤
      t * ∫ ω in {ω | pick ω = i}, W ω ∂μ := by
    refine cell_lower W hz (hs i) hB (hi i) (fun ω => (exp_pos _).le) ?_ (hb i)
    intro ω hω
    change pick ω = i at hω
    simp [W, hω]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hw i)
  simp_rw [mul_sub] at h
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mass_sum pick hs, one_mul,
    ← Finset.mul_sum, sum_cells pick hs W hz] at h
  rw [div_le_iff₀ ht, mul_comm, entropy, neg_neg]
  exact h

theorem integrable_laplace (X : Ω → κ → ℝ) (hm : Measurable X)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun ω => exp (-t * energy (X ω))) μ := by
  have hmeas : Measurable (fun ω => exp (-t * energy (X ω))) := by
    unfold energy
    fun_prop
  refine (integrable_const (μ := μ) (1 : ℝ)).mono' hmeas.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun ω => ?_
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

def tilt (m H : ℝ) := exp (1 + 2 * H / m) / (4 * π)

theorem tilt_pos (m H : ℝ) : 0 < tilt m H := by unfold tilt; positivity

theorem log_factor {t : ℝ} (ht : 0 < t) :
    log (factor t) = -(log (4 * π * t)) / 2 := by
  unfold factor
  rw [Real.log_mul (by positivity) (by positivity), Real.log_inv,
    Real.log_sqrt (by positivity), Real.log_div (by positivity) ht.ne',
    Real.log_mul (by positivity) ht.ne', Real.log_mul (by norm_num) Real.pi_pos.ne',
    Real.log_mul (by norm_num) Real.pi_pos.ne',
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  ring

theorem optimum {m : ℝ} (hm : 0 < m) (H : ℝ) :
    (-H - m * log (factor (tilt m H))) / tilt m H =
      2 * π / exp 1 * m * exp (-2 * H / m) := by
  rw [log_factor (tilt_pos m H)]
  have he : 4 * π * tilt m H = exp (1 + 2 * H / m) := by
    unfold tilt
    field_simp
  rw [he, Real.log_exp, show -2 * H / m = -(2 * H / m) by ring, Real.exp_neg]
  unfold tilt
  rw [Real.exp_add]
  field_simp
  ring

/-- Grouping cannot increase entropy. The grouped weights are fiber sums. -/
theorem grouped_entropy_le {δ : Type*} [Fintype δ] [DecidableEq δ]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (g : ι → δ) :
    entropy (fun j => ∑ i ∈ Finset.univ.filter (fun i => g i = j), p i) ≤ entropy p := by
  unfold entropy
  apply neg_le_neg
  rw [← Finset.sum_fiberwise Finset.univ g (fun i => p i * log (p i))]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rcases (hp i).eq_or_lt with h | h
  · simp [← h]
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log h (Finset.single_le_sum (f := p) (fun k _ => hp k) hi)) h.le

/-- The common tilt is globally optimal for the whole-line envelope. -/
theorem optimal_tilt {m : ℝ} (hm : 0 < m) (H : ℝ) {t : ℝ} (ht : 0 < t) :
    (-H - m * log (factor t)) / t ≤
      (-H - m * log (factor (tilt m H))) / tilt m H := by
  have hu := tilt_pos m H
  have he : 4 * π * tilt m H = exp (1 + 2 * H / m) := by
    unfold tilt
    field_simp
  rw [log_factor ht, log_factor hu, he, Real.log_exp]
  have h := Real.log_le_sub_one_of_pos (div_pos (show 0 < 4 * π * t by positivity)
    (Real.exp_pos (1 + 2 * H / m)))
  rw [Real.log_div (by positivity) (by positivity), Real.log_exp,
    ← he, mul_div_mul_left _ _ (show 4 * π ≠ 0 by positivity)] at h
  have ha : -H - m * (-(1 + 2 * H / m) / 2) = m / 2 := by field_simp; ring
  rw [ha, div_le_iff₀ ht, div_mul_eq_mul_div, mul_div_assoc]
  have hb : m * (2 * H / m) = 2 * H := by field_simp
  have hc := mul_le_mul_of_nonneg_left h hm.le
  linarith only [hc, hb]

variable (X : ι → Ω → κ → ℝ) (hm : ∀ i, Measurable (X i))
  (hl : ∀ i, μ.map (X i) = Measure.pi (fun _ : κ => angleLaw))
  (pick : Ω → ι) (hs : ∀ i, MeasurableSet {ω | pick ω = i})
  (hz : Integrable (fun ω => energy (X (pick ω) ω)) μ)

include hm hl hs hz

theorem wrapped_lower {t : ℝ} (ht : 0 < t) :
    (-entropy (mass μ pick) - Fintype.card κ * log (wrappedFactor t)) / t ≤
      ∫ ω, energy (X (pick ω) ω) ∂μ := by
  have hi := fun i => integrable_laplace (μ := μ) (X i) (hm i) ht
  have hp : 0 < wrappedFactor t ^ Fintype.card κ := by
    obtain ⟨ω, _⟩ := nonempty_of_measure_ne_zero (μ := μ) (s := Set.univ) (by simp)
    let i := pick ω
    rw [← laplace_eq (X i) (hm i) (hl i) t]
    apply (integral_pos_iff_support_of_nonneg (fun ω => (exp_pos _).le) (hi i)).mpr
    simp [Function.support, Real.exp_ne_zero]
  rw [← Real.log_pow]
  exact entropy_dual pick hs (fun i ω => energy (X i ω)) hz ht hp hi
    (fun i => (laplace_eq (X i) (hm i) (hl i) t).le)

theorem entropy_lower (hd : 0 < (Fintype.card κ : ℝ)) :
    2 * π / exp 1 * Fintype.card κ *
      exp (-2 * entropy (mass μ pick) / Fintype.card κ) ≤
      ∫ ω, energy (X (pick ω) ω) ∂μ := by
  rw [← optimum hd, ← Real.log_pow]
  have ht := tilt_pos (Fintype.card κ) (entropy (mass μ pick))
  exact entropy_dual pick hs (fun i ω => energy (X i ω)) hz ht
    (by unfold factor; positivity) (fun i => integrable_laplace (X i) (hm i) ht)
    (fun i => laplace_le (X i) (hm i) (hl i) ht)

/-- Optimizing the Laplace parameter separately on each cell retains
the whole distribution of masses, including repeated ordinates. -/
theorem label_lower (hd : 0 < (Fintype.card κ : ℝ)) :
    (∑ i, mass μ pick i * (2 * π / exp 1 * Fintype.card κ *
      exp (2 * log (mass μ pick i) / Fintype.card κ))) ≤
      ∫ ω, energy (X (pick ω) ω) ∂μ := by
  rw [← sum_cells pick hs _ hz]
  refine Finset.sum_le_sum fun i _ => ?_
  let p := mass μ pick i
  let t := tilt (Fintype.card κ) (-log p)
  have ht : 0 < t := tilt_pos _ _
  have hp : 0 < factor t ^ Fintype.card κ := by unfold factor; positivity
  have h := cell_lower (fun ω => energy (X (pick ω) ω)) hz (hs i) hp
    (integrable_laplace (μ := μ) (X i) (hm i) ht) (fun ω => (exp_pos _).le)
    (by
      intro ω hω
      change pick ω = i at hω
      rw [hω]) (laplace_le (X i) (hm i) (hl i) ht)
  have ho := optimum hd (-log p)
  rw [neg_neg, neg_mul_neg, ← Real.log_pow] at ho
  rw [← ho, ← mul_div_assoc, div_le_iff₀ ht, mul_comm _ t]
  exact h

/--
info: 'RiemannResearch.Analysis.FiniteHaarDistortion.optimal_tilt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms optimal_tilt

/--
info: 'RiemannResearch.Analysis.FiniteHaarDistortion.grouped_entropy_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms grouped_entropy_le

/--
info: 'RiemannResearch.Analysis.FiniteHaarDistortion.wrapped_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wrapped_lower

/--
info: 'RiemannResearch.Analysis.FiniteHaarDistortion.entropy_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms entropy_lower

/--
info: 'RiemannResearch.Analysis.FiniteHaarDistortion.label_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms label_lower

end RiemannResearch.Analysis.FiniteHaarDistortion
