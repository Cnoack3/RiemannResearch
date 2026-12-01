import RiemannResearch.Analysis.PrimeTorusHaarSpecialization
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FunProp

/-!
# A primal coupling for a smoothed conditional angle law

The dyadic transport construction couples the common density with Haar by the
identity. The two residual measures have the same mass. When it is positive,
their product divided by that mass has exactly the desired marginals. Its
angular cost is bounded by the residual mass times half the number of circle
coordinates. This implements the common-density step in the supplied dyadic
primal coupling argument.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace RiemannResearch.Analysis.DyadicAngularCoupling

variable {X : Type*} [MeasurableSpace X]

/-- Product coupling of equal-mass remainders. At zero mass its value is zero. -/
def residualPlan (l r : Measure X) : Measure (X × X) :=
  if l univ = 0 then 0 else (l univ)⁻¹ • l.prod r

/-- Each unit of common mass stays at its original point. -/
def plan (κ l r : Measure X) : Measure (X × X) :=
  κ.map (fun x => (x, x)) + residualPlan l r

theorem residual_fst (l r : Measure X) [IsFiniteMeasure l] [IsFiniteMeasure r]
    (hm : l univ = r univ) : (residualPlan l r).map Prod.fst = l := by
  by_cases h : l univ = 0
  · simpa [residualPlan, h] using (Measure.measure_univ_eq_zero.mp h).symm
  · rw [residualPlan, if_neg h, Measure.map_smul,
      Measure.map_fst_prod, ← hm, smul_smul, ENNReal.inv_mul_cancel h (measure_ne_top _ _),
      one_smul]

theorem residual_snd (l r : Measure X) [IsFiniteMeasure l] [IsFiniteMeasure r]
    (hm : l univ = r univ) : (residualPlan l r).map Prod.snd = r := by
  by_cases h : l univ = 0
  · simpa [residualPlan, h] using (Measure.measure_univ_eq_zero.mp (hm.symm.trans h)).symm
  · rw [residualPlan, if_neg h, Measure.map_smul,
      Measure.map_snd_prod, smul_smul, ENNReal.inv_mul_cancel h (measure_ne_top _ _),
      one_smul]

theorem residual_mass (l r : Measure X) [IsFiniteMeasure l] [IsFiniteMeasure r]
    (hm : l univ = r univ) : residualPlan l r univ = l univ := by
  have h := congrArg (fun m : Measure X => m univ) (residual_fst l r hm)
  simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using h

theorem plan_marginals (κ l r : Measure X) [IsFiniteMeasure l] [IsFiniteMeasure r]
    (hm : l univ = r univ) :
    (plan κ l r).map Prod.fst = κ + l ∧ (plan κ l r).map Prod.snd = κ + r := by
  have hd : Measurable (fun x : X => (x, x)) := measurable_id.prodMk measurable_id
  constructor
  · rw [plan, Measure.map_add _ _ measurable_fst, Measure.map_map measurable_fst hd,
      residual_fst l r hm]
    exact congrArg (fun m : Measure X => m + l) (Measure.map_id (μ := κ))
  · rw [plan, Measure.map_add _ _ measurable_snd, Measure.map_map measurable_snd hd,
      residual_snd l r hm]
    exact congrArg (fun m : Measure X => m + r) (Measure.map_id (μ := κ))

/-- Only the residual mass pays cost. This is a bound on the primal integral. -/
theorem plan_cost (κ l r : Measure X) [IsFiniteMeasure κ] [IsFiniteMeasure l]
    [IsFiniteMeasure r] (hm : l univ = r univ) (cost : X × X → ℝ) (hc : Measurable cost)
    (hdiag : ∀ x, cost (x, x) = 0) (D : ℝ) (hD : ∀ z, |cost z| ≤ D) :
    (∫ z, cost z ∂plan κ l r) ≤ D * (l univ).toReal := by
  have hp := residual_mass l r hm
  let : IsFiniteMeasure (residualPlan l r) := ⟨hp ▸ measure_lt_top l univ⟩
  have hint (μ : Measure (X × X)) [IsFiniteMeasure μ] : Integrable cost μ :=
    Integrable.of_bound hc.aestronglyMeasurable D
      (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hD z)
  have hd : Measurable (fun x : X => (x, x)) := measurable_id.prodMk measurable_id
  rw [plan, integral_add_measure (hint _) (hint _),
    integral_map hd.aemeasurable hc.aestronglyMeasurable]
  simp only [hdiag, integral_zero, zero_add]
  calc
    _ ≤ ∫ _ : X × X, D ∂residualPlan l r :=
      integral_mono (hint _) (integrable_const D) (fun z => (le_abs_self _).trans (hD z))
    _ = _ := by rw [integral_const]; simp only [measureReal_def, hp, smul_eq_mul, mul_comm]

def common (η : Measure X) (f : X → ℝ≥0∞) : Measure X :=
  η.withDensity (fun x => min (f x) 1)

def excess (η : Measure X) (f : X → ℝ≥0∞) : Measure X :=
  η.withDensity (fun x => f x - min (f x) 1)

def deficit (η : Measure X) (f : X → ℝ≥0∞) : Measure X :=
  η.withDensity (fun x => 1 - min (f x) 1)

def densityPlan (η : Measure X) (f : X → ℝ≥0∞) : Measure (X × X) :=
  plan (common η f) (excess η f) (deficit η f)

theorem density_splits (η : Measure X) {f : X → ℝ≥0∞} (hf : Measurable f) :
    common η f + excess η f = η.withDensity f ∧ common η f + deficit η f = η := by
  have hm : Measurable (fun x => min (f x) 1) := hf.min measurable_const
  constructor
  · rw [common, excess, ← withDensity_add_left hm]
    congr 1
    funext x
    exact add_tsub_cancel_of_le (min_le_left (f x) 1)
  · calc
      common η f + deficit η f =
          η.withDensity ((fun x => min (f x) 1) + fun x => 1 - min (f x) 1) :=
        (withDensity_add_left hm _).symm
      _ = η.withDensity 1 := by
        congr 1
        funext x
        exact add_tsub_cancel_of_le (min_le_right (f x) 1)
      _ = η := withDensity_one

private theorem left_finite (κ l μ : Measure X) [IsFiniteMeasure μ] (h : κ + l = μ) :
    IsFiniteMeasure κ := isFiniteMeasure_of_le μ (fun s => by
      rw [← h, Measure.add_apply]; exact le_add_of_nonneg_right zero_le)

private theorem right_finite (κ l μ : Measure X) [IsFiniteMeasure μ] (h : κ + l = μ) :
    IsFiniteMeasure l := isFiniteMeasure_of_le μ (fun s => by
      rw [← h, Measure.add_apply]; exact le_add_of_nonneg_left zero_le)

/-- The supplied density and reference probability are the marginals of the
explicit plan. The mass in the cost bound is the missing reference density. -/
theorem densityPlan_spec (η : Measure X) [IsProbabilityMeasure η]
    {f : X → ℝ≥0∞} (hf : Measurable f) [IsProbabilityMeasure (η.withDensity f)]
    (cost : X × X → ℝ) (hc : Measurable cost) (hdiag : ∀ x, cost (x, x) = 0)
    (D : ℝ) (hD : ∀ z, |cost z| ≤ D) :
    (densityPlan η f).map Prod.fst = η.withDensity f ∧
    (densityPlan η f).map Prod.snd = η ∧
    (∫ z, cost z ∂densityPlan η f) ≤ D * (deficit η f univ).toReal := by
  obtain ⟨hsrc,htar⟩ := density_splits η hf
  let := left_finite _ _ _ htar
  let := right_finite _ _ _ hsrc
  let := right_finite _ _ _ htar
  have hs := congrArg (fun μ : Measure X => μ univ) hsrc
  have ht := congrArg (fun μ : Measure X => μ univ) htar
  simp only [Measure.add_apply, measure_univ] at hs ht
  have hm := (ENNReal.add_right_inj (measure_ne_top (common η f) univ)).mp (hs.trans ht.symm)
  obtain ⟨h₁,h₂⟩ := plan_marginals (common η f) _ _ hm
  refine ⟨h₁.trans hsrc,h₂.trans htar,?_⟩
  simpa only [densityPlan, ← hm] using plan_cost (common η f) _ _ hm cost hc hdiag D hD

/-- A bound on the missing density bounds the actual residual probability. -/
theorem deficit_le (η : Measure X) [IsProbabilityMeasure η] (f : X → ℝ≥0∞)
    {δ : ℝ≥0∞} (hδ : ∀ᵐ x ∂η, 1 - min (f x) 1 ≤ δ) :
    deficit η f univ ≤ δ := by
  rw [deficit, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc
    _ ≤ ∫⁻ _ : X, δ ∂η := lintegral_mono_ae hδ
    _ = δ := by simp

open PrimeTorusHaar

variable {ι : Type*} [Fintype ι]

def angularCost (z : Torus ι × Torus ι) : ℝ := ∑ i : ι, dist (z.1 i) (z.2 i)

theorem angularCost_le_diameter (z : Torus ι × Torus ι) :
    |angularCost z| ≤ Fintype.card ι / 2 := by
  have hp : 0 ≤ angularCost z := Finset.sum_nonneg (fun i _ => dist_nonneg)
  rw [abs_of_nonneg hp, angularCost]
  calc
    _ ≤ ∑ _ : ι, (1 / 2 : ℝ) := Finset.sum_le_sum (fun i _ => by
      rw [dist_eq_norm]
      simpa using AddCircle.norm_le_half_period 1 (x := z.1 i - z.2 i) one_ne_zero)
    _ = _ := by simp [div_eq_mul_inv]

/-- Explicit conditional transport to product Haar at angular cost at most
half the number of coordinates times the density error. -/
theorem torus_density_coupling (f : Torus ι → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((haar ι).withDensity f)] {δ : ℝ≥0∞} (hδfinite : δ ≠ ⊤)
    (hδ : ∀ᵐ x ∂haar ι, 1 - min (f x) 1 ≤ δ) :
    ∃ π : Measure (Torus ι × Torus ι),
      π.map Prod.fst = (haar ι).withDensity f ∧ π.map Prod.snd = haar ι ∧
      (∫ z, angularCost z ∂π) ≤ (Fintype.card ι / 2 : ℝ) * δ.toReal := by
  obtain ⟨h₁,h₂,hcost⟩ := densityPlan_spec (haar ι) hf angularCost
    (by unfold angularCost; fun_prop) (by intro x; simp [angularCost])
    (Fintype.card ι / 2) angularCost_le_diameter
  refine ⟨densityPlan (haar ι) f,h₁,h₂,hcost.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono hδfinite (deficit_le _ _ hδ)) (by positivity)

end RiemannResearch.Analysis.DyadicAngularCoupling
