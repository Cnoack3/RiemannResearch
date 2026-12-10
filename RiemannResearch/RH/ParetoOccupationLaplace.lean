import RiemannResearch.RH.ParetoOccupationLaw
import RiemannResearch.Probability.ContinuousProjectionDensity
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Spatial Laplace functionals of summable Pareto occupation laws

The DPP Atlas derives a multiplicative functional by conditioning on
Bernoulli-selected modes (Hough–Krishnapur–Peres–Virág, Probab. Surv. 3
(2006), Theorem 7). Here the test may vary at every spatial point. The
formula is an actual countable mixture of finite weighted Gram determinants.
-/

noncomputable section
open MeasureTheory Matrix Filter
open scoped BigOperators ENNReal NNReal ComplexConjugate
namespace RiemannResearch.RH.Pareto.OccupationLaw
open MellinFrequency PositiveOccupations
open RiemannResearch.Probability.FiniteSelection
open ProbabilityTheory.ContinuousProjectionDPP

open scoped Classical in
/-- The Laplace transform is zero when the nonnegative test has infinite integral. -/
def spatialLaplace (f : ℝ → ℝ≥0) (c : Measure ℝ) : ℂ :=
  if (∫⁻ t, (f t : ℝ≥0∞) ∂c) = ⊤ then 0 else Real.exp (-(∫⁻ t, (f t : ℝ≥0∞) ∂c).toReal)

theorem measurable_spatialLaplace {f : ℝ → ℝ≥0} (hf : Measurable f) : Measurable (spatialLaplace f) := by
  classical
  unfold spatialLaplace
  have hm := Measure.measurable_lintegral (measurable_coe_nnreal_ennreal.comp hf)
  apply Measurable.ite (hm (measurableSet_singleton ⊤)) measurable_const
  exact Complex.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp
    (Measure.measurable_lintegral (measurable_coe_nnreal_ennreal.comp hf)).ennreal_toReal.neg)

theorem spatialLaplace_atoms (f : ℝ → ℝ≥0) {n : ℕ} (x : Fin n → ℝ) :
    spatialLaplace f (atoms x) = ∏ i, (Real.exp (-(f (x i) : ℝ)) : ℂ) := by
  classical
  unfold spatialLaplace atoms
  simp only [lintegral_finsetSum_measure, lintegral_dirac]
  rw [if_neg (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.coe_ne_top)]
  simp only [ENNReal.toReal_sum (fun i _ => ENNReal.coe_ne_top),
    ENNReal.coe_toReal, ← Finset.sum_neg_distrib, Real.exp_sum, Complex.ofReal_prod]

theorem weighted_cross (s : Finset ℕ) {w : ℝ → ℂ} (hw : Measurable w)
    {r : ℝ} (hr : ∀ t, ‖w t‖ ≤ r) (i j : Fin s.card) :
    Integrable (fun t => w t * (conj (family s i t) * family s j t)) frequencyMeasure := by
  have h := integrable_cross_of_memLp (family s) (family_memLp s) i j
  apply (h.norm.const_mul r).mono' (hw.aestronglyMeasurable.mul h.aestronglyMeasurable)
  filter_upwards [] with t
  change ‖w t * (conj (family s i t) * family s j t)‖ ≤ r * ‖conj (family s i t) * family s j t‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hr t) (norm_nonneg (conj (family s i t) * family s j t))

theorem labelled_product_det (s : Finset ℕ) (w : ℝ → ℂ) (hw : Measurable w)
    {r : ℝ} (hr : ∀ t, ‖w t‖ ≤ r) :
    (∫ x, ∏ j, w (x j) ∂labelled s) = Matrix.det (fun i j : Fin s.card =>
      ∫ t, w t * (conj (family s i t) * family s j t) ∂frequencyMeasure) := by
  rw [labelled, law, integral_withDensity_eq_integral_toReal_smul₀
    (integrable_density (integrable_squaredDet (family s) (family_memLp s))).aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_nonneg (family s) _), Complex.real_smul]
  have he : (fun x : Fin s.card → ℝ => (density (family s) x : ℂ) * ∏ j, w (x j)) =
      fun x => ((∏ j, w (x j)) * (squaredDet (family s) x : ℂ)) / (s.card.factorial : ℂ) := by
    funext x
    simp only [density, Complex.ofReal_div, Complex.ofReal_natCast]
    ring
  rw [he, integral_div, integral_weighted_squaredDet (family s) w (weighted_cross s hw hr)]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast s.card.factorial_ne_zero)

/-- The finite weighted Gram determinant for a configuration test whose value
on labelled atoms is the product of its point weights. -/
theorem component_product_det (s : Finset ℕ) (F : Measure ℝ → ℂ) (hF : Measurable F)
    (w : ℝ → ℂ) (hw : Measurable w) {r : ℝ} (hr : ∀ t, ‖w t‖ ≤ r)
    (hatoms : ∀ x : Fin s.card → ℝ, F (atoms x) = ∏ j, w (x j)) :
    (∫ c, F c ∂component s) = Matrix.det (fun i j : Fin s.card =>
      ∫ t, w t * (conj (family s i t) * family s j t) ∂frequencyMeasure) := by
  rw [component, integral_map measurable_atoms.aemeasurable hF.aestronglyMeasurable]
  simp_rw [hatoms]
  exact labelled_product_det s w hw hr

theorem component_product_bound (F : Measure ℝ → ℂ) (hF : Measurable F)
    (w : ℝ → ℂ) {r : ℝ} (hwr : ∀ t, ‖w t‖ ≤ r)
    (hprod : ∀ (n : ℕ) (x : Fin n → ℝ), F (atoms x) = ∏ j, w (x j))
    (s : Finset ℕ) : ∀ᵐ c ∂component s, ‖F c‖ ≤ r^s.card := by
  apply (ae_map_iff measurable_atoms.aemeasurable (measurableSet_le hF.norm measurable_const)).mpr
  filter_upwards [] with x
  rw [hprod, norm_prod]
  simpa using (Finset.prod_le_prod (s := (Finset.univ : Finset (Fin s.card)))
    (f := fun j => ‖w (x j)‖) (g := fun _ => r) (fun _ _ => norm_nonneg _) (fun j _ => hwr (x j)))

theorem continuum_product_mixture (b : Schedule) (F : Measure ℝ → ℂ) (hF : Measurable F)
    (w : ℝ → ℂ) (hw : Measurable w) {r : ℝ} (hr : 0 ≤ r) (hwr : ∀ t, ‖w t‖ ≤ r)
    (hprod : ∀ (n : ℕ) (x : Fin n → ℝ), F (atoms x) = ∏ j, w (x j)) :
    (∫ c, F c ∂continuum b) = ∑' s : Finset ℕ, (modes b).real {s} •
      Matrix.det (fun i j : Fin s.card => ∫ t, w t *
        (conj (family s i t) * family s j t) ∂frequencyMeasure) := by
  have hb := component_product_bound F hF w hwr hprod
  have hi := test_integrable b F hF hr hb
  rw [continuum, mix_eq_sum] at hi ⊢
  rw [integral_sum_measure hi]
  apply tsum_congr
  intro s
  rw [integral_smul_measure, component_product_det s F hF w hw hwr (hprod s.card)]
  rfl

/-- Every finite-valued measurable nonnegative test is allowed, including
unbounded tests. This identifies joint spatial Laplace transforms. -/
theorem continuum_spatial_laplace (b : Schedule) {f : ℝ → ℝ≥0} (hf : Measurable f) :
    (∫ c, spatialLaplace f c ∂continuum b) = ∑' s : Finset ℕ, (modes b).real {s} •
      Matrix.det (fun i j : Fin s.card => ∫ t, (Real.exp (-(f t : ℝ)) : ℂ) *
        (conj (family s i t) * family s j t) ∂frequencyMeasure) := by
  apply continuum_product_mixture (r := 1) b (spatialLaplace f) (measurable_spatialLaplace hf)
    (fun t => (Real.exp (-(f t : ℝ)) : ℂ))
  · exact Complex.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp
      (NNReal.continuous_coe.measurable.comp hf).neg)
  · norm_num
  · intro t
    change ‖((Real.exp (-(f t : ℝ)) : ℝ) : ℂ)‖ ≤ (1:ℝ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.mpr (f t).property
  · exact fun _ x => spatialLaplace_atoms f x

open scoped Classical in
def jointWeight {ι : Type*} (s : Finset ι) (B : ι → Set ℝ) (z : ι → ℂ) (t : ℝ) : ℂ :=
  ∏ i ∈ s, if t ∈ B i then z i else 1

/-- Mixed probability generating function, for arbitrary complex arguments
and finite families of Borel sets. A point in two windows contributes both factors. -/
theorem continuum_joint_pgf {ι : Type*} (b : Schedule) (s : Finset ι)
    (B : ι → Set ℝ) (hB : ∀ i ∈ s, MeasurableSet (B i)) (z : ι → ℂ) :
    (∫ c, ∏ i ∈ s, (z i)^(count (B i) c) ∂continuum b) =
      ∑' J : Finset ℕ, (modes b).real {J} • Matrix.det (fun i j : Fin J.card =>
        ∫ t, jointWeight s B z t * (conj (family J i t) * family J j t) ∂frequencyMeasure) := by
  classical
  let r := ∏ i ∈ s, max 1 ‖z i‖
  have hm : Measurable (fun c => ∏ i ∈ s, (z i)^(count (B i) c)) :=
    s.measurable_fun_prod fun i hi => (measurable_of_countable (fun n : ℕ => (z i)^n)).comp
      (measurable_count (hB i hi))
  apply continuum_product_mixture (r := r) b _ hm (jointWeight s B z)
  · apply s.measurable_fun_prod
    intro i hi
    exact Measurable.ite (hB i hi) measurable_const measurable_const
  · exact Finset.prod_nonneg fun i _ => (norm_nonneg (z i)).trans (le_max_right _ _)
  · intro t
    unfold jointWeight
    rw [norm_prod]
    apply Finset.prod_le_prod (fun i _ => norm_nonneg _)
    intro i _
    by_cases ht : t ∈ B i
    · simp [ht]
    · simp [ht]
  · intro n x
    unfold jointWeight
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro i hi
    rw [count_atoms (hB i hi), prod_windowWeight]

end RiemannResearch.RH.Pareto.OccupationLaw
