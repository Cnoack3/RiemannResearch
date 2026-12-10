import RiemannResearch.RH.ParetoOccupationLaplace
import RiemannResearch.RH.ParetoOccupationFredholm

/-! # Spatial Fredholm series for the summable Mellin occupation law

For a bounded complex symbol g, the multiplicative functional with point
weight 1+g is the absolutely convergent series of principal minors of the
g-weighted Gram matrix. The mode labels are those of the actual Mellin family.
-/

noncomputable section
open MeasureTheory Matrix
open scoped BigOperators ENNReal NNReal ComplexConjugate
namespace RiemannResearch.RH.Pareto.OccupationLaw
open MellinFrequency RiemannResearch.Probability.FiniteSelection
open ProbabilityTheory.ContinuousProjectionDPP

def spatialEntry (g : ℝ → ℂ) (i j : ℕ) : ℂ :=
  ∫ t, g t * (conj (modeFeature i t) * modeFeature j t) ∂frequencyMeasure

def spatialMinor (g : ℝ → ℂ) (s : Finset ℕ) : ℂ :=
  (Matrix.of fun i j : s => spatialEntry g i.val j.val).det

theorem spatialMinor_norm (g : ℝ → ℂ) (hg : Measurable g) {r : ℝ}
    (hr : ∀ t, ‖g t‖ ≤ r) (s : Finset ℕ) : ‖spatialMinor g s‖ ≤ r^s.card := by
  have h : Matrix.det (fun i j : Fin s.card =>
      ∫ t, g t * (conj (family s i t) * family s j t) ∂frequencyMeasure) = spatialMinor g s :=
    Matrix.det_submatrix_equiv_self (s.orderIsoOfFin rfl).toEquiv
      (Matrix.of fun i j : s => spatialEntry g i.val j.val)
  rw [← h, ← labelled_product_det s g hg hr]
  have hb : ∀ᵐ x ∂labelled s, ‖∏ j, g (x j)‖ ≤ r^s.card := by
    filter_upwards [] with x
    rw [norm_prod]
    simpa using Finset.prod_le_prod (s := (Finset.univ : Finset (Fin s.card)))
      (f := fun j => ‖g (x j)‖) (g := fun _ => r) (fun _ _ => norm_nonneg _) (fun j _ => hr _)
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const hb

private theorem selection_sum (g : ℝ → ℂ) (hg : Measurable g) {r : ℝ}
    (hr : ∀ t, ‖g t‖ ≤ r) (J : Finset ℕ) :
    Matrix.det (fun i j : Fin J.card =>
      ∫ t, (1+g t) * (conj (family J i t) * family J j t) ∂frequencyMeasure) =
      ∑ s ∈ J.powerset, spatialMinor g s := by
  let L := spatialEntry g
  have he : (Matrix.of fun i j : Fin J.card =>
      ∫ t, (1+g t)*(conj (family J i t)*family J j t) ∂frequencyMeasure) =
      (1 : Matrix (Fin J.card) (Fin J.card) ℂ) + (1:ℂ) • Matrix.of (fun i j => L (J.orderEmbOfFin rfl i) (J.orderEmbOfFin rfl j)) := by
    ext i j
    simp only [add_mul, one_mul, one_smul, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
      integral_add (integrable_cross_of_memLp (family J) (family_memLp J) i j)
        (weighted_cross J hg hr i j), family_gram J]
    rfl
  change (Matrix.of fun i j : Fin J.card =>
    ∫ t, (1+g t)*(conj (family J i t)*family J j t) ∂frequencyMeasure).det = _
  rw [he]
  simpa [spatialMinor, L] using det_labelled_minors L (J.orderEmbOfFin rfl).toEmbedding J
    (J.map_orderEmbOfFin_univ rfl) 1

theorem spatialMinor_absolute (b : Schedule) (g : ℝ → ℂ) (hg : Measurable g)
    {r : ℝ} (hr : 0 ≤ r) (hw : ∀ t, ‖g t‖ ≤ r) :
    Summable (fun s : Finset ℕ => (∏ j ∈ s, b.weight j) * ‖spatialMinor g s‖) := by
  apply Summable.of_nonneg_of_le (fun s => mul_nonneg
    (Finset.prod_nonneg fun j _ => (b.bounds j).1) (norm_nonneg _))
    (f := fun s : Finset ℕ => ∏ j ∈ s, b.weight j * r)
  · intro s
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    exact mul_le_mul_of_nonneg_left (spatialMinor_norm g hg hw s)
      (Finset.prod_nonneg fun j _ => (b.bounds j).1)
  · exact summable_products _ (fun j => mul_nonneg (b.bounds j).1 hr) (b.summable.mul_right r)

theorem continuum_spatial_fredholm (b : Schedule) (F : Measure ℝ → ℂ) (hF : Measurable F)
    (g : ℝ → ℂ) (hg : Measurable g) {r : ℝ} (hr : 0 ≤ r) (hw : ∀ t, ‖g t‖ ≤ r)
    (hprod : ∀ (n : ℕ) (x : Fin n → ℝ), F (atoms x) = ∏ j, (1+g (x j))) :
    (∫ c, F c ∂continuum b) = ∑' s : Finset ℕ, (∏ j ∈ s, b.weight j) • spatialMinor g s := by
  have h₁ (t : ℝ) : ‖(1:ℂ)+g t‖ ≤ 1+r := (norm_add_le _ _).trans (by simpa using add_le_add_left (hw t) 1)
  have hb := component_product_bound F hF (fun t => 1+g t) h₁ hprod
  rw [integral_components b F hF (by linarith : 0 ≤ 1+r) hb]
  have hc (s : Finset ℕ) : (∫ c, F c ∂component s) = ∑ u ∈ s.powerset, spatialMinor g u := by
    rw [component_product_det s F hF (fun t => 1+g t) (measurable_const.add hg) h₁ (hprod s.card)]
    exact selection_sum g hg hw s
  simp_rw [hc]
  apply integral_subsets
  exact spatialMinor_absolute b g hg hr hw

/-- The full spatial Laplace functional, in the original Mellin basis. -/
theorem spatial_laplace_fredholm (b : Schedule) {f : ℝ → ℝ≥0} (hf : Measurable f) :
    (∫ c, spatialLaplace f c ∂continuum b) = ∑' s : Finset ℕ, (∏ j ∈ s, b.weight j) •
      spatialMinor (fun t => ((Real.exp (-(f t : ℝ))-1 : ℝ) : ℂ)) s := by
  apply continuum_spatial_fredholm (r := 1) b _ (measurable_spatialLaplace hf)
  · exact Complex.continuous_ofReal.measurable.comp
      ((Real.continuous_exp.measurable.comp (NNReal.continuous_coe.measurable.comp hf).neg).sub measurable_const)
  · norm_num
  · intro t
    change ‖Complex.ofReal (Real.exp (-(f t : ℝ))-1)‖ ≤ (1:ℝ)
    rw [Complex.norm_real,Real.norm_eq_abs]
    have he : Real.exp (-(f t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (f t).property)
    exact abs_le.mpr ⟨by linarith [Real.exp_pos (-(f t : ℝ))], by linarith⟩
  · intro n x
    rw [spatialLaplace_atoms]
    apply Finset.prod_congr rfl
    intro j _
    push_cast
    ring

end RiemannResearch.RH.Pareto.OccupationLaw
