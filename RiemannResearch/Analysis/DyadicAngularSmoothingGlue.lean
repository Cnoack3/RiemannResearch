import RiemannResearch.Analysis.DyadicAngularCoupling
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Tactic.Ring

/-!
# Lift angular transport through the original smoothing coupling

A mark may contain the sampled zero, its analytic copy, and its height.
A coupling from these marks to the smoothed angles and the common-density
coupling to Haar can be glued while retaining all the marks. The triangle
inequality adds the cost of the smoothing step to the residual angular cost.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory ENNReal BigOperators

namespace RiemannResearch.Analysis.DyadicAngularCoupling

variable {S B C : Type*} [MeasurableSpace S] [MeasurableSpace B] [MeasurableSpace C]

/-- Pull a Markov kernel back along an observed coordinate while preserving its
joint law with that coordinate. -/
theorem map_observed_compProd (μ : Measure S) [SFinite μ] (y : S → B) (hy : Measurable y)
    (κ : Kernel B C) [IsMarkovKernel κ] :
    (μ ⊗ₘ κ.comap y hy).map (fun z => (y z.1, z.2)) = μ.map y ⊗ₘ κ := by
  have hp : Measurable (fun z : S × C => (y z.1, z.2)) :=
    (hy.comp measurable_fst).prodMk measurable_snd
  ext s hs
  rw [Measure.map_apply hp hs, Measure.compProd_apply (hp hs), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hy]
  rfl

/-- Glue a probability law to a joint plan along a shared observed marginal.
The first marginal keeps the complete source mark. -/
theorem glue_observed [StandardBorelSpace C] [Nonempty C] (μ : Measure S)
    [IsProbabilityMeasure μ] (y : S → B) (hy : Measurable y) (τ : Measure (B × C))
    [IsProbabilityMeasure τ] (h : μ.map y = τ.map Prod.fst) :
    ∃ Γ : Measure (S × C), IsProbabilityMeasure Γ ∧ Γ.map Prod.fst = μ ∧
      Γ.map (fun z => (y z.1, z.2)) = τ := by
  let κ := τ.condKernel
  let Γ := μ ⊗ₘ κ.comap y hy
  refine ⟨Γ, inferInstance, Measure.fst_compProd _ _, ?_⟩
  rw [map_observed_compProd, h]
  exact τ.disintegrate τ.condKernel

/-- For a normalized real density the missing mass is precisely half its
L¹ distance from the reference density one. -/
theorem deficit_half_l1 (η : Measure S) [IsProbabilityMeasure η] (f : S → ℝ)
    (hfi : Integrable f η) (hf : ∀ᵐ x ∂η, 0 ≤ f x) (hmean : (∫ x, f x ∂η) = 1) :
    (deficit η (fun x => ENNReal.ofReal (f x)) univ).toReal =
      (∫ x, |1 - f x| ∂η) / 2 := by
  let g := fun x => 1 - f x
  have hg : Integrable g η := (integrable_const (1 : ℝ)).sub hfi
  have hzero : (∫ x, g x ∂η) = 0 := by
    simp [g, integral_sub (integrable_const _) hfi, hmean]
  have hhalf : (fun x => max (g x) 0) = (fun x => (|g x| + g x) / 2) := by
    funext x
    rcases le_total (g x) 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]; ring
    · rw [max_eq_left h, abs_of_nonneg h]; ring
  have hi : Integrable (fun x => max (g x) 0) η := by
    rw [hhalf]
    exact (hg.abs.add hg).div_const 2
  have he : (fun x => 1 - min (ENNReal.ofReal (f x)) 1) =ᵐ[η]
      fun x => ENNReal.ofReal (max (g x) 0) := by
    filter_upwards [hf] with x hx
    have h : max (g x) 0 = 1 - min (f x) 1 := by
      rcases le_total (f x) 1 with h | h
      · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
      · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h), sub_self]
    rw [h, ENNReal.ofReal_sub 1 (le_min hx zero_le_one), ENNReal.ofReal_min, ENNReal.ofReal_one]
  rw [deficit, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_congr_ae he, ← integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x => le_max_right (g x) 0) hi.aestronglyMeasurable,
    hhalf, integral_div, integral_add hg.abs hg, hzero, add_zero]

open PrimeTorusHaar

variable {ι : Type*} [Fintype ι]

theorem angularCost_triangle (x y z : Torus ι) :
    angularCost (x, z) ≤ angularCost (x, y) + angularCost (y, z) := by
  unfold angularCost
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => dist_triangle _ _ _)

private theorem integrable_angular (μ : Measure S) [IsFiniteMeasure μ]
    (g : S → Torus ι × Torus ι) (hg : Measurable g) :
    Integrable (fun z => angularCost (g z)) μ := by
  have hcost : Measurable (@angularCost ι _) := by unfold angularCost; fun_prop
  exact Integrable.of_bound (hcost.comp hg).aestronglyMeasurable (Fintype.card ι / 2)
    (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using angularCost_le_diameter (g z))

/-- Glue along the intermediate angular marginal. The output preserves both
endpoint marginals and pays at most the sum of the two mean angular costs. -/
theorem glue_angular_plans (σ : Measure (S × Torus ι)) [IsProbabilityMeasure σ]
    (original : S → Torus ι) (ho : Measurable original) (τ : Measure (Torus ι × Torus ι))
    [IsProbabilityMeasure τ] (hshare : σ.map Prod.snd = τ.map Prod.fst) :
    ∃ π : Measure (S × Torus ι),
      π.map Prod.fst = σ.map Prod.fst ∧ π.map Prod.snd = τ.map Prod.snd ∧
      (∫ z, angularCost (original z.1, z.2) ∂π) ≤
        (∫ z, angularCost (original z.1, z.2) ∂σ) + ∫ z, angularCost z ∂τ := by
  obtain ⟨Γ, hprob, hfirst, htail⟩ := glue_observed σ Prod.snd measurable_snd τ hshare
  let : IsProbabilityMeasure Γ := hprob
  let A := (S × Torus ι) × Torus ι
  let tail : A → Torus ι × Torus ι := fun z => (z.1.2, z.2)
  let ends : A → S × Torus ι := fun z => (z.1.1, z.2)
  let cost : S × Torus ι → ℝ := fun z => angularCost (original z.1, z.2)
  have ht : Measurable tail := measurable_fst.snd.prodMk measurable_snd
  have he : Measurable ends := measurable_fst.fst.prodMk measurable_snd
  have hc : Measurable (@angularCost ι _) := by unfold angularCost; fun_prop
  have hm : Measurable cost := hc.comp ((ho.comp measurable_fst).prodMk measurable_snd)
  refine ⟨Γ.map ends, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst he, ← hfirst, Measure.map_map measurable_fst measurable_fst]
    rfl
  · rw [Measure.map_map measurable_snd he, ← htail, Measure.map_map measurable_snd ht]
    rfl
  · change (∫ z, cost z ∂Γ.map ends) ≤ _
    rw [integral_map he.aemeasurable hm.aestronglyMeasurable]
    have hi₁ := integrable_angular Γ (fun z : A => (original z.1.1, z.1.2))
      ((ho.comp measurable_fst.fst).prodMk measurable_fst.snd)
    have hi₂ := integrable_angular Γ tail ht
    have hi := integrable_angular Γ (fun z : A => (original z.1.1, z.2))
      ((ho.comp measurable_fst.fst).prodMk measurable_snd)
    calc
      _ ≤ ∫ z : A, cost z.1 + angularCost (tail z) ∂Γ :=
        integral_mono hi (hi₁.add hi₂) (fun z => angularCost_triangle _ _ _)
      _ = (∫ z, cost z ∂σ) + ∫ z, angularCost z ∂τ := by
        rw [integral_add hi₁ hi₂, ← hfirst, ← htail,
          integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable,
          integral_map ht.aemeasurable hc.aestronglyMeasurable]

/-- The explicit common-density swap sends smoothed original marks to Haar.
Only the unmatched angular mass pays the torus diameter. -/
theorem original_torus_coupling (σ : Measure (S × Torus ι)) [IsProbabilityMeasure σ]
    (original : S → Torus ι) (ho : Measurable original) (f : Torus ι → ℝ≥0∞)
    (hf : Measurable f) (hsm : σ.map Prod.snd = (haar ι).withDensity f) :
    ∃ π : Measure (S × Torus ι),
      π.map Prod.fst = σ.map Prod.fst ∧ π.map Prod.snd = haar ι ∧
      (∫ z, angularCost (original z.1, z.2) ∂π) ≤
        (∫ z, angularCost (original z.1, z.2) ∂σ) +
          (Fintype.card ι / 2 : ℝ) * (deficit (haar ι) f univ).toReal := by
  let : IsProbabilityMeasure ((haar ι).withDensity f) := ⟨by
    rw [← hsm, Measure.map_apply measurable_snd MeasurableSet.univ]
    simp⟩
  obtain ⟨hτ₁, hτ₂, hcost⟩ := densityPlan_spec (haar ι) hf angularCost
    (by unfold angularCost; fun_prop) (by intro x; simp [angularCost])
    (Fintype.card ι / 2) angularCost_le_diameter
  let : IsProbabilityMeasure (densityPlan (haar ι) f) := ⟨by
    have hm := congrArg (fun m : Measure (Torus ι) => m univ) hτ₂
    simpa [Measure.map_apply measurable_snd MeasurableSet.univ] using hm⟩
  obtain ⟨π, h₁, h₂, hboth⟩ :=
    glue_angular_plans σ original ho (densityPlan (haar ι) f) (hsm.trans hτ₁.symm)
  exact ⟨π, h₁, h₂.trans hτ₂, hboth.trans (add_le_add le_rfl hcost)⟩

end RiemannResearch.Analysis.DyadicAngularCoupling
