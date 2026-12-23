import RiemannResearch.Analysis.DyadicMarkedAtomSmoothing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Squared distance in a marked coupling

Extend the marked smoothing and gluing arguments to squared geodesic loss.
Since the circle has diameter 1/2, the change in squared distance is at
most the linear movement. We apply this only to the density correction.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal

namespace RiemannResearch.Analysis.DyadicAngularCoupling
open PrimeTorusHaar
variable {ι I X S : Type*} [Fintype ι] [MeasurableSpace X] [MeasurableSpace S]

def sqCost (z : Torus ι × Torus ι) : ℝ := ∑ j, dist (z.1 j) (z.2 j) ^ 2

private theorem half (a b : AddCircle (1 : ℝ)) : dist a b ≤ 1 / 2 := by
  rw [dist_eq_norm]
  simpa using AddCircle.norm_le_half_period 1 (x := a - b) one_ne_zero

theorem sqCost_le (z : Torus ι × Torus ι) :
    |sqCost z| ≤ Fintype.card ι / 2 := by
  have hp : 0 ≤ sqCost z := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [abs_of_nonneg hp]
  refine le_trans (b := angularCost z) ?_
    ((le_abs_self _).trans (angularCost_le_diameter z))
  refine Finset.sum_le_sum fun j _ => ?_
  exact pow_le_of_le_one dist_nonneg (by linarith [half (z.1 j) (z.2 j)]) (by decide)

theorem sqCost_change (x y z : Torus ι) :
    sqCost (x,z) ≤ sqCost (x,y) + angularCost (y,z) := by
  unfold sqCost angularCost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  change dist (x j) (z j) ^ 2 ≤ dist (x j) (y j) ^ 2 + dist (y j) (z j)
  have h := mul_le_mul_of_nonneg_right
    (sub_le_iff_le_add'.mpr (dist_triangle (x j) (y j) (z j)))
    (add_nonneg (dist_nonneg (x := x j) (y := z j)) (dist_nonneg (x := x j) (y := y j)))
  have h' := mul_le_mul_of_nonneg_left
    (show dist (x j) (z j) + dist (x j) (y j) ≤ 1 by linarith [half (x j) (z j), half (x j) (y j)])
    (dist_nonneg (x := y j) (y := z j))
  nlinarith only [h,h']

private theorem integrable_sqCost (μ : Measure S) [IsFiniteMeasure μ]
    (g : S → Torus ι × Torus ι) (hg : Measurable g) :
    Integrable (fun z => sqCost (g z)) μ := by
  have hcost : Measurable (@sqCost ι _) := by unfold sqCost; fun_prop
  exact Integrable.of_bound (hcost.comp hg).aestronglyMeasurable (Fintype.card ι / 2)
    (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using sqCost_le (g z))

theorem glue_sq_plans (σ : Measure (S × Torus ι)) [IsProbabilityMeasure σ]
    (original : S → Torus ι) (ho : Measurable original) (τ : Measure (Torus ι × Torus ι))
    [IsProbabilityMeasure τ] (hshare : σ.map Prod.snd = τ.map Prod.fst) :
    ∃ π : Measure (S × Torus ι),
      π.map Prod.fst = σ.map Prod.fst ∧ π.map Prod.snd = τ.map Prod.snd ∧
      (∫ z, sqCost (original z.1, z.2) ∂π) ≤
        (∫ z, sqCost (original z.1, z.2) ∂σ) + ∫ z, angularCost z ∂τ := by
  obtain ⟨Γ, hprob, hfirst, htail⟩ := glue_observed σ Prod.snd measurable_snd τ hshare
  let : IsProbabilityMeasure Γ := hprob
  let A := (S × Torus ι) × Torus ι
  let tail : A → Torus ι × Torus ι := fun z => (z.1.2, z.2)
  let ends : A → S × Torus ι := fun z => (z.1.1, z.2)
  let cost : S × Torus ι → ℝ := fun z => sqCost (original z.1, z.2)
  have ht : Measurable tail := measurable_fst.snd.prodMk measurable_snd
  have he : Measurable ends := measurable_fst.fst.prodMk measurable_snd
  have hc : Measurable (@angularCost ι _) := by unfold angularCost; fun_prop
  have hsq : Measurable (@sqCost ι _) := by unfold sqCost; fun_prop
  have hm : Measurable cost := hsq.comp ((ho.comp measurable_fst).prodMk measurable_snd)
  refine ⟨Γ.map ends, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst he, ← hfirst, Measure.map_map measurable_fst measurable_fst]
    rfl
  · rw [Measure.map_map measurable_snd he, ← htail, Measure.map_map measurable_snd ht]
    rfl
  · change (∫ z, cost z ∂Γ.map ends) ≤ _
    rw [integral_map he.aemeasurable hm.aestronglyMeasurable]
    have hi₁ := integrable_sqCost Γ (fun z : A => (original z.1.1, z.1.2))
      ((ho.comp measurable_fst.fst).prodMk measurable_fst.snd)
    have hi₂ : Integrable (fun z => angularCost (tail z)) Γ :=
      Integrable.of_bound (hc.comp ht).aestronglyMeasurable (Fintype.card ι / 2)
        (ae_of_all _ fun z => by
          simpa only [Real.norm_eq_abs] using angularCost_le_diameter (tail z))
    have hi := integrable_sqCost Γ (fun z : A => (original z.1.1, z.2))
      ((ho.comp measurable_fst.fst).prodMk measurable_snd)
    calc
      _ ≤ ∫ z : A, cost z.1 + angularCost (tail z) ∂Γ :=
        integral_mono hi (hi₁.add hi₂) (fun z => sqCost_change _ _ _)
      _ = (∫ z, cost z ∂σ) + ∫ z, angularCost z ∂τ := by
        rw [integral_add hi₁ hi₂, ← hfirst, ← htail,
          integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable,
          integral_map ht.aemeasurable hc.aestronglyMeasurable]

/-- The explicit common-density swap sends smoothed original marks to Haar.
Only the unmatched angular mass pays the torus diameter. -/
theorem original_sq_coupling (σ : Measure (S × Torus ι)) [IsProbabilityMeasure σ]
    (original : S → Torus ι) (ho : Measurable original) (f : Torus ι → ℝ≥0∞)
    (hf : Measurable f) (hsm : σ.map Prod.snd = (haar ι).withDensity f) :
    ∃ π : Measure (S × Torus ι),
      π.map Prod.fst = σ.map Prod.fst ∧ π.map Prod.snd = haar ι ∧
      (∫ z, sqCost (original z.1, z.2) ∂π) ≤
        (∫ z, sqCost (original z.1, z.2) ∂σ) +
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
    glue_sq_plans σ original ho (densityPlan (haar ι) f) (hsm.trans hτ₁.symm)
  exact ⟨π, h₁, h₂.trans hτ₂, hboth.trans (add_le_add le_rfl hcost)⟩

theorem add_noise_sq (a n : Torus ι) : sqCost (a, n + a) = ∑ j : ι, ‖n j‖ ^ 2 := by
  unfold sqCost
  apply Finset.sum_congr rfl
  intro j _
  rw [dist_comm, dist_eq_norm]
  simp

theorem markedAtom_sq (K : C(Torus ι, ℝ)) (hK : ∀ t, 0 ≤ K t)
    (x : X) (angle : X → Torus ι) (ha : Measurable angle) :
    (∫ z, sqCost (angle z.1, z.2) ∂markedAtom K x (angle x)) =
      ∫ t, K t * ∑ j : ι, ‖t j‖ ^ 2 ∂haar ι := by
  have hc : Measurable (@sqCost ι _) := by unfold sqCost; fun_prop
  have hobs : Measurable (fun z : X × Torus ι => sqCost (angle z.1, z.2)) :=
    hc.comp ((ha.comp measurable_fst).prodMk measurable_snd)
  rw [markedAtom, integral_map (φ := fun t : Torus ι => (x, t + angle x))
    (μ := noise K) (by fun_prop) hobs.aestronglyMeasurable]
  simp only [add_noise_sq]
  rw [noise, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hK _), smul_eq_mul]

theorem smoothing_sq (s : Finset I) (w : I → ℝ≥0) (mark : I → X) (angle : X → Torus ι)
    (ha : Measurable angle) (K : C(Torus ι, ℝ)) (hK : ∀ t, 0 ≤ K t)
    [IsProbabilityMeasure (noise K)] (hw : ∑ i ∈ s, w i = 1) :
    (∫ z, sqCost (angle z.1, z.2) ∂smoothingPlan s w mark angle K) =
      ∫ t, K t * ∑ j : ι, ‖t j‖ ^ 2 ∂haar ι := by
  have hc : Measurable (@sqCost ι _) := by unfold sqCost; fun_prop
  have hobs : Measurable (fun z : X × Torus ι => sqCost (angle z.1, z.2)) :=
    hc.comp ((ha.comp measurable_fst).prodMk measurable_snd)
  have hi (i : I) : Integrable (fun z => sqCost (angle z.1, z.2))
      (markedAtom K (mark i) (angle (mark i))) := by
    unfold markedAtom
    exact Integrable.of_bound hobs.aestronglyMeasurable (Fintype.card ι / 2)
      (ae_of_all _ fun z => by
        simpa only [Real.norm_eq_abs] using (sqCost_le (angle z.1, z.2)))
  rw [smoothingPlan, integral_finsetSum_measure (fun i _ => (hi i).smul_measure (by simp))]
  simp only [integral_smul_measure, markedAtom_sq K hK _ angle ha, ENNReal.coe_toReal,
    smul_eq_mul, ← Finset.sum_mul]
  have hreal : (∑ i ∈ s, (w i : ℝ)) = 1 := by exact_mod_cast hw
  rw [hreal, one_mul]

/-- A finite, normalized bin can now be sent directly to Haar while carrying its
marks. Both terms in the primal cost depend explicitly on the given kernel. -/
theorem finite_atoms_sq (s : Finset I) (w : I → ℝ≥0) (mark : I → X) (angle : X → Torus ι)
    (ha : Measurable angle) (hw : ∑ i ∈ s, w i = 1) (K : C(Torus ι, ℝ))
    (hK : ∀ t, 0 ≤ K t) (hunit : (∫ t, K t ∂haar ι) = 1) :
    ∃ π : Measure (X × Torus ι), π.map Prod.fst = atomLaw s w mark ∧ π.map Prod.snd = haar ι ∧
      (∫ z, sqCost (angle z.1, z.2) ∂π) ≤
        (∫ t, K t * ∑ j : ι, ‖t j‖ ^ 2 ∂haar ι) +
          (Fintype.card ι / 4 : ℝ) * ∫ y, |1 - mixtureDensity s w mark angle K y| ∂haar ι := by
  let := noise_probability K hK hunit
  let σ := smoothingPlan s w mark angle K
  let := smoothing_probability s w mark angle K hw
  let f := mixtureDensity s w mark angle K
  have hcont : Continuous f := mixture_continuous s w mark angle K
  have hpos : ∀ y, 0 ≤ f y := mixture_nonneg s w mark angle K hK
  have hi : Integrable f (haar ι) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs := smoothing_snd s w mark angle K hK
  have hmean : (∫ y, f y ∂haar ι) = 1 := by
    have htotal := congrArg (fun m : Measure (Torus ι) => m univ) hs
    simp only [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ, measure_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at htotal
    have he : ENNReal.ofReal (∫ y, f y ∂haar ι) = 1 :=
      (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hpos)).trans htotal.symm
    simpa [ENNReal.toReal_ofReal (integral_nonneg hpos)] using congrArg ENNReal.toReal he
  obtain ⟨π, h₁, h₂, hc⟩ := original_sq_coupling σ angle ha
    (fun y => ENNReal.ofReal (f y)) (by fun_prop) hs
  refine ⟨π, h₁.trans (smoothing_fst s w mark angle K), h₂, hc.trans_eq ?_⟩
  rw [show σ = smoothingPlan s w mark angle K from rfl,
    smoothing_sq s w mark angle ha K hK hw, deficit_half_l1 _ _ hi (ae_of_all _ hpos) hmean]
  change _ + _ * ((∫ y, |1 - f y| ∂haar ι) / 2) =
    _ + (Fintype.card ι / 4 : ℝ) * (∫ y, |1 - f y| ∂haar ι)
  ring

/--
info: 'RiemannResearch.Analysis.DyadicAngularCoupling.finite_atoms_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms finite_atoms_sq

end RiemannResearch.Analysis.DyadicAngularCoupling
