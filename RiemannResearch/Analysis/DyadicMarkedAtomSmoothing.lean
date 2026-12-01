import RiemannResearch.Analysis.DyadicAngularSmoothingGlue
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Sample a marked atom and add torus kernel noise

The output angle is the original angle plus independent noise. Its density is
the weighted sum of K(output − original), the orientation used for physical
dyadic bins. The entire original mark is retained. The mean displacement is
exactly the kernel's geodesic first moment. Gluing this explicit smoothing law
to the common-density plan gives a primal coupling to product Haar.
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
namespace RiemannResearch.Analysis.DyadicAngularCoupling
open PrimeTorusHaar

variable {ι I X : Type*} [Fintype ι] [MeasurableSpace X]

def noise (K : C(Torus ι, ℝ)) : Measure (Torus ι) :=
  (haar ι).withDensity fun t => ENNReal.ofReal (K t)

theorem noise_probability (K : C(Torus ι, ℝ)) (hK : ∀ t, 0 ≤ K t)
    (hunit : (∫ t, K t ∂haar ι) = 1) : IsProbabilityMeasure (noise K) := by
  constructor
  have hi : Integrable K (haar ι) :=
    K.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [noise, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hK), hunit, ENNReal.ofReal_one]

private theorem add_preserves_haar (a : Torus ι) :
    MeasurePreserving (fun t : Torus ι => t + a) (haar ι) (haar ι) :=
  measurePreserving_pi _ _ (fun j => measurePreserving_add_right AddCircle.haarAddCircle (a j))

theorem translated_noise (K : C(Torus ι, ℝ)) (a : Torus ι) :
    (noise K).map (fun t => t + a) =
      (haar ι).withDensity (fun y => ENNReal.ofReal (K (y - a))) := by
  let shift := fun t : Torus ι => t + a
  have hp : MeasurePreserving shift (haar ι) (haar ι) := add_preserves_haar a
  have hd : Measurable (fun y => ENNReal.ofReal (K (y - a))) := by fun_prop
  ext A hA
  rw [Measure.map_apply hp.measurable hA, noise, withDensity_apply _ (hp.measurable hA),
    withDensity_apply _ hA]
  calc
    _ = ∫⁻ y in A, ENNReal.ofReal (K (y - a)) ∂(haar ι).map shift := by
      rw [setLIntegral_map hA hd hp.measurable]
      simp [shift]
    _ = _ := by rw [hp.map_eq]

def markedAtom (K : C(Torus ι, ℝ)) (x : X) (a : Torus ι) : Measure (X × Torus ι) :=
  (noise K).map (fun t => (x, t + a))

theorem markedAtom_fst (K : C(Torus ι, ℝ)) [IsProbabilityMeasure (noise K)]
    (x : X) (a : Torus ι) : (markedAtom K x a).map Prod.fst = Measure.dirac x := by
  rw [markedAtom, Measure.map_map measurable_fst (by fun_prop)]
  change (noise K).map (fun _ => x) = _
  simp [Measure.map_const]

theorem markedAtom_snd (K : C(Torus ι, ℝ)) (x : X) (a : Torus ι) :
    (markedAtom K x a).map Prod.snd = (haar ι).withDensity
      (fun y => ENNReal.ofReal (K (y - a))) := by
  rw [markedAtom, Measure.map_map measurable_snd (by fun_prop)]
  exact translated_noise K a

def atomLaw (s : Finset I) (w : I → ℝ≥0) (mark : I → X) : Measure X :=
  ∑ i ∈ s, (w i : ℝ≥0∞) • Measure.dirac (mark i)

def smoothingPlan (s : Finset I) (w : I → ℝ≥0) (mark : I → X) (angle : X → Torus ι)
    (K : C(Torus ι, ℝ)) : Measure (X × Torus ι) :=
  ∑ i ∈ s, (w i : ℝ≥0∞) • markedAtom K (mark i) (angle (mark i))

def mixtureDensity (s : Finset I) (w : I → ℝ≥0) (mark : I → X) (angle : X → Torus ι)
    (K : C(Torus ι, ℝ)) (y : Torus ι) : ℝ :=
  ∑ i ∈ s, (w i : ℝ) * K (y - angle (mark i))

omit [Fintype ι] [MeasurableSpace X] in
theorem mixture_continuous (s : Finset I) (w : I → ℝ≥0) (mark : I → X) (angle : X → Torus ι)
    (K : C(Torus ι, ℝ)) : Continuous (mixtureDensity s w mark angle K) := by
  unfold mixtureDensity
  fun_prop

omit [Fintype ι] [MeasurableSpace X] in
theorem mixture_nonneg (s : Finset I) (w : I → ℝ≥0) (mark : I → X) (angle : X → Torus ι)
    (K : C(Torus ι, ℝ)) (hK : ∀ t, 0 ≤ K t) (y : Torus ι) :
    0 ≤ mixtureDensity s w mark angle K y :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (w i).coe_nonneg (hK _))

theorem smoothing_fst (s : Finset I) (w : I → ℝ≥0) (mark : I → X) (angle : X → Torus ι)
    (K : C(Torus ι, ℝ)) [IsProbabilityMeasure (noise K)] :
    (smoothingPlan s w mark angle K).map Prod.fst = atomLaw s w mark := by
  rw [smoothingPlan, Measure.map_finset_sum measurable_fst.aemeasurable]
  simp only [atomLaw, Measure.map_smul, markedAtom_fst]

theorem smoothing_snd (s : Finset I) (w : I → ℝ≥0) (mark : I → X) (angle : X → Torus ι)
    (K : C(Torus ι, ℝ)) (hK : ∀ t, 0 ≤ K t) :
    (smoothingPlan s w mark angle K).map Prod.snd =
      (haar ι).withDensity (fun y => ENNReal.ofReal (mixtureDensity s w mark angle K y)) := by
  let f := fun (i : I) (y : Torus ι) => ENNReal.ofReal (K (y - angle (mark i)))
  have hm (i : I) : Measurable (f i) := by unfold f; fun_prop
  have hsum (y : Torus ι) : ENNReal.ofReal (mixtureDensity s w mark angle K y) =
      ∑ i ∈ s, (w i : ℝ≥0∞) * f i y := by
    rw [mixtureDensity, ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (w i).coe_nonneg
      (hK _))]
    simp only [f, ENNReal.ofReal_mul (NNReal.zero_le_coe), ENNReal.ofReal_coe_nnreal]
  rw [smoothingPlan, Measure.map_finset_sum measurable_snd.aemeasurable]
  simp only [Measure.map_smul, markedAtom_snd]
  ext A hA
  rw [Measure.finsetSum_apply, withDensity_apply _ hA]
  simp_rw [hsum]
  rw [lintegral_finsetSum (μ := (haar ι).restrict A) s
    (f := fun i y => (w i : ℝ≥0∞) * f i y) (fun i _ => measurable_const.mul (hm i))]
  apply Finset.sum_congr rfl
  intro i _
  change ((w i : ℝ≥0∞) • (haar ι).withDensity (f i)) A =
    ∫⁻ y in A, (w i : ℝ≥0∞) * f i y ∂haar ι
  simp only [Measure.smul_apply, withDensity_apply _ hA, smul_eq_mul,
    lintegral_const_mul (w i : ℝ≥0∞) (hm i)]

theorem atomLaw_probability (s : Finset I) (w : I → ℝ≥0) (mark : I → X)
    (hw : ∑ i ∈ s, w i = 1) : IsProbabilityMeasure (atomLaw s w mark) := by
  constructor
  simp only [atomLaw, Measure.finsetSum_apply, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  exact_mod_cast hw

theorem smoothing_probability (s : Finset I) (w : I → ℝ≥0) (mark : I → X) (angle : X → Torus ι)
    (K : C(Torus ι, ℝ)) [IsProbabilityMeasure (noise K)] (hw : ∑ i ∈ s, w i = 1) :
    IsProbabilityMeasure (smoothingPlan s w mark angle K) := by
  let := atomLaw_probability s w mark hw
  constructor
  have h := congrArg (fun μ : Measure X => μ univ) (smoothing_fst s w mark angle K)
  simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using h

theorem add_noise_cost (a n : Torus ι) : angularCost (a, n + a) = ∑ j : ι, ‖n j‖ := by
  unfold angularCost
  apply Finset.sum_congr rfl
  intro j _
  rw [dist_comm, dist_eq_norm]
  simp

theorem markedAtom_moment (K : C(Torus ι, ℝ)) (hK : ∀ t, 0 ≤ K t)
    (x : X) (angle : X → Torus ι) (ha : Measurable angle) :
    (∫ z, angularCost (angle z.1, z.2) ∂markedAtom K x (angle x)) =
      ∫ t, K t * ∑ j : ι, ‖t j‖ ∂haar ι := by
  have hc : Measurable (@angularCost ι _) := by unfold angularCost; fun_prop
  have hobs : Measurable (fun z : X × Torus ι => angularCost (angle z.1, z.2)) :=
    hc.comp ((ha.comp measurable_fst).prodMk measurable_snd)
  rw [markedAtom, integral_map (φ := fun t : Torus ι => (x, t + angle x))
    (μ := noise K) (by fun_prop) hobs.aestronglyMeasurable]
  simp only [add_noise_cost]
  rw [noise, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hK _), smul_eq_mul]

theorem smoothing_moment (s : Finset I) (w : I → ℝ≥0) (mark : I → X) (angle : X → Torus ι)
    (ha : Measurable angle) (K : C(Torus ι, ℝ)) (hK : ∀ t, 0 ≤ K t)
    [IsProbabilityMeasure (noise K)] (hw : ∑ i ∈ s, w i = 1) :
    (∫ z, angularCost (angle z.1, z.2) ∂smoothingPlan s w mark angle K) =
      ∫ t, K t * ∑ j : ι, ‖t j‖ ∂haar ι := by
  have hc : Measurable (@angularCost ι _) := by unfold angularCost; fun_prop
  have hobs : Measurable (fun z : X × Torus ι => angularCost (angle z.1, z.2)) :=
    hc.comp ((ha.comp measurable_fst).prodMk measurable_snd)
  have hi (i : I) : Integrable (fun z => angularCost (angle z.1, z.2))
      (markedAtom K (mark i) (angle (mark i))) := by
    unfold markedAtom
    exact Integrable.of_bound hobs.aestronglyMeasurable (Fintype.card ι / 2)
      (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using
        angularCost_le_diameter (angle z.1, z.2))
  rw [smoothingPlan, integral_finsetSum_measure (fun i _ => (hi i).smul_measure (by simp))]
  simp only [integral_smul_measure, markedAtom_moment K hK _ angle ha, ENNReal.coe_toReal,
    smul_eq_mul, ← Finset.sum_mul]
  have hreal : (∑ i ∈ s, (w i : ℝ)) = 1 := by exact_mod_cast hw
  rw [hreal, one_mul]

/-- A finite, normalized bin can now be sent directly to Haar while carrying its
marks. Both terms in the primal cost depend explicitly on the given kernel. -/
theorem finite_atoms_to_haar (s : Finset I) (w : I → ℝ≥0) (mark : I → X) (angle : X → Torus ι)
    (ha : Measurable angle) (hw : ∑ i ∈ s, w i = 1) (K : C(Torus ι, ℝ))
    (hK : ∀ t, 0 ≤ K t) (hunit : (∫ t, K t ∂haar ι) = 1) :
    ∃ π : Measure (X × Torus ι), π.map Prod.fst = atomLaw s w mark ∧ π.map Prod.snd = haar ι ∧
      (∫ z, angularCost (angle z.1, z.2) ∂π) ≤
        (∫ t, K t * ∑ j : ι, ‖t j‖ ∂haar ι) +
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
  obtain ⟨π, h₁, h₂, hc⟩ := original_torus_coupling σ angle ha
    (fun y => ENNReal.ofReal (f y)) (by fun_prop) hs
  refine ⟨π, h₁.trans (smoothing_fst s w mark angle K), h₂, hc.trans_eq ?_⟩
  rw [show σ = smoothingPlan s w mark angle K from rfl,
    smoothing_moment s w mark angle ha K hK hw, deficit_half_l1 _ _ hi (ae_of_all _ hpos) hmean]
  change _ + _ * ((∫ y, |1 - f y| ∂haar ι) / 2) =
    _ + (Fintype.card ι / 4 : ℝ) * (∫ y, |1 - f y| ∂haar ι)
  ring

omit [Fintype ι] [MeasurableSpace X] in
/-- Uniform copy weights give the conditional empirical density of a positive
physical bin, with one term per multiplicity-labelled occurrence. -/
theorem equal_weight_mixture (s : Finset I) (mark : I → X) (angle : X → Torus ι)
    (K : C(Torus ι, ℝ)) (y : Torus ι) :
    mixtureDensity s (fun _ => (s.card : ℝ≥0)⁻¹) mark angle K y =
      (∑ i ∈ s, K (y - angle (mark i))) / (s.card : ℝ) := by
  simp [mixtureDensity, ← Finset.mul_sum, div_eq_mul_inv, mul_comm]

theorem equal_weights_sum (s : Finset I) (hs : 0 < s.card) :
    (∑ _i ∈ s, (s.card : ℝ≥0)⁻¹) = 1 := by
  rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast hs.ne')]

end RiemannResearch.Analysis.DyadicAngularCoupling
