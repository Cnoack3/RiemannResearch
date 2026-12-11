import RiemannResearch.RH.ParetoOccupationLocalGenerating
import RiemannResearch.RH.ParetoSpatialFredholm

/-! # Local spatial observables of harmonic occupation cutoffs

On a window of finite local occupation mass, the genuine finite-process
Laplace functionals converge for every nonnegative Borel test supported there.
The proof bounds each spatial minor by the probability that all its labelled
projection points fall in the window.
-/

noncomputable section
open MeasureTheory Matrix Filter Set
open scoped BigOperators ENNReal NNReal ComplexConjugate Topology

namespace RiemannResearch.RH.Pareto.OccupationLaw
open MellinFrequency MellinOccupations MellinSpectralMass PositiveOccupations
open RiemannResearch.Probability.FiniteSelection

private theorem spatialMinor_eq_labelled (s : Finset ℕ) {g : ℝ → ℂ}
    (hg : Measurable g) {r : ℝ} (hr : ∀ t, ‖g t‖ ≤ r) :
    spatialMinor g s = ∫ x, ∏ j, g (x j) ∂labelled s := by
  rw [labelled_product_det s g hg hr]
  exact (Matrix.det_submatrix_equiv_self (s.orderIsoOfFin rfl).toEquiv
    (Matrix.of fun i j : s => spatialEntry g i.val j.val)).symm

/-- Local Gram domination for any complex symbol bounded by one on the window
and zero off the window. -/
theorem spatialMinor_norm_le_window_minor {B : Set ℝ} (hB : MeasurableSet B)
    {g : ℝ → ℂ} (hg : Measurable g) (hg1 : ∀ t, ‖g t‖ ≤ 1)
    (hsupp : ∀ t ∉ B, g t = 0) (s : Finset ℕ) :
    ‖spatialMinor g s‖ ≤ ‖minor B s‖ := by
  classical
  let box : Set (Fin s.card → ℝ) := ⋂ i, (fun x => x i) ⁻¹' B
  have hm : MeasurableSet box := MeasurableSet.iInter fun i => hB.preimage (measurable_pi_apply i)
  have mem (x : Fin s.card → ℝ) : x ∈ box ↔ ∀ i, x i ∈ B := by simp [box]
  let u : ℝ → ℂ := B.indicator (fun _ => 1)
  have hu : Measurable u := measurable_const.indicator hB
  have hu1 (t : ℝ) : ‖u t‖ ≤ 1 := by by_cases ht : t ∈ B <;> simp [u,ht]
  have huMinor : spatialMinor u s = minor B s := by
    unfold spatialMinor minor
    congr 1
    ext i j
    change (∫ t, u t * (conj (modeFeature i.val t) * modeFeature j.val t) ∂frequencyMeasure) =
      ∫ t in B, conj (modeFeature i.val t) * modeFeature j.val t ∂frequencyMeasure
    rw [← integral_indicator hB]
    apply integral_congr_ae
    filter_upwards [] with t
    by_cases ht : t ∈ B <;> simp [u,ht]
  have huBox (x : Fin s.card → ℝ) :
      (∏ i, u (x i)) = box.indicator (fun _ => (1:ℂ)) x := by
    by_cases hx : x ∈ box
    · simp [u,hx,(mem x).mp hx]
    · obtain ⟨i,hi⟩ := not_forall.mp (fun h => hx ((mem x).mpr h))
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (show u (x i) = 0 by simp [u,hi])]
      simp [hx]
  have hmass : ‖minor B s‖ = (labelled s).real box := by
    rw [← huMinor,spatialMinor_eq_labelled s hu hu1]
    simp_rw [huBox]
    rw [integral_indicator_const _ hm,norm_smul]
    simp [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  rw [hmass,spatialMinor_eq_labelled s hg hg1]
  have h := norm_integral_le_of_norm_le (μ := labelled s)
    ((integrable_const (1:ℝ)).indicator hm) (f := fun x : Fin s.card → ℝ => ∏ i, g (x i)) (by
      filter_upwards [] with x
      by_cases hx : x ∈ box
      · simp only [Set.indicator_of_mem hx,norm_prod]
        exact (Finset.prod_le_prod (s := (Finset.univ : Finset (Fin s.card)))
          (fun i _ => norm_nonneg (g (x i))) (fun i _ => hg1 (x i))).trans_eq (by simp)
      · obtain ⟨i,hi⟩ := not_forall.mp (fun h => hx ((mem x).mpr h))
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (hsupp (x i) hi)]
        simp [hx])
  rw [integral_indicator_const _ hm,smul_eq_mul,mul_one] at h
  exact h

/-- Absolute convergence of the spatial principal-minor series under a local
occupation budget. This also applies to schedules of infinite global trace. -/
theorem local_spatial_absolute (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j)
    {B : Set ℝ} (hB : MeasurableSet B) (hlocal : Summable (fun j => p j * localMellinModeMass B j))
    {g : ℝ → ℂ} (hg : Measurable g) (hg1 : ∀ t, ‖g t‖ ≤ 1) (hsupp : ∀ t ∉ B, g t = 0) :
    Summable (fun s : Finset ℕ => ‖(∏ j ∈ s, p j) • spatialMinor g s‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (f := fun s : Finset ℕ => ∏ j ∈ s, p j * localMellinModeMass B j)
  · intro s
    rw [Finset.prod_mul_distrib,norm_smul,Real.norm_of_nonneg (Finset.prod_nonneg fun j _ => hp j)]
    exact mul_le_mul_of_nonneg_left ((spatialMinor_norm_le_window_minor hB hg hg1 hsupp s).trans
      (minor_norm_le_local_product B s)) (Finset.prod_nonneg fun j _ => hp j)
  · apply summable_products _ _ hlocal
    intro j
    rw [← restricted_vector_sq]
    exact mul_nonneg (hp j) (sq_nonneg _)

/-- Tested directly on the original finite-configuration laws. Simultaneous
window Laplace transforms are obtained by taking a finite sum of indicators. -/
theorem harmonic_cut_spatial_laplace_tendsto {B : Set ℝ} (hB : MeasurableSet B)
    [IsFiniteMeasure (frequencyMeasure.restrict B)] {f : ℝ → ℝ≥0} (hf : Measurable f)
    (hsupp : ∀ t ∉ B, f t = 0) :
    Tendsto (fun N => ∫ c, spatialLaplace f c ∂harmonicCut N) atTop
      (𝓝 (∑' s : Finset ℕ, (∏ j ∈ s, harmonicOccupation j) •
        spatialMinor (fun t => ((Real.exp (-(f t : ℝ))-1 : ℝ) : ℂ)) s)) := by
  let g := fun t => ((Real.exp (-(f t : ℝ))-1 : ℝ) : ℂ)
  have hg : Measurable g := Complex.continuous_ofReal.measurable.comp
    ((Real.continuous_exp.measurable.comp (NNReal.continuous_coe.measurable.comp hf).neg).sub
      measurable_const)
  have hg1 (t : ℝ) : ‖g t‖ ≤ 1 := by
    change ‖Complex.ofReal (Real.exp (-(f t : ℝ))-1)‖ ≤ (1:ℝ)
    rw [Complex.norm_real,Real.norm_eq_abs]
    have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (f t).property)
    exact abs_le.mpr ⟨by linarith [Real.exp_pos (-(f t : ℝ))],
      (sub_le_self _ zero_le_one).trans he⟩
  have hgs (t : ℝ) (ht : t ∉ B) : g t = 0 := by simp [g,hsupp t ht]
  have habs := local_spatial_absolute harmonicOccupation (fun j => (harmonicOccupation_pos j).le)
    hB (harmonic_local_mass_summable B) hg hg1 hgs
  let a := fun s : Finset ℕ => (∏ j ∈ s, harmonicOccupation j) • spatialMinor g s
  have he (N : ℕ) : (∫ c, spatialLaplace f c ∂harmonicCut N) =
      ∑ s ∈ (Finset.range N).powerset, a s := by
    let hp : ∀ j, harmonicOccupation j ∈ Icc (0 : ℝ) 1 :=
      fun j => ⟨(harmonicOccupation_pos j).le, harmonicOccupation_le_one j⟩
    let b := finiteSchedule harmonicOccupation hp N
    change (∫ c, spatialLaplace f c ∂truncation harmonicOccupation hp N) = _
    rw [truncation_eq_finite_schedule,spatial_laplace_fredholm _ hf]
    change (∑' s : Finset ℕ, (∏ j ∈ s, b.weight j) • spatialMinor g s) = _
    have hzero (s : Finset ℕ) (hs : s ∉ (Finset.range N).powerset) :
        (∏ j ∈ s, b.weight j) • spatialMinor g s = 0 := by
      have hn : ¬s ⊆ Finset.range N := fun h => hs (Finset.mem_powerset.mpr h)
      obtain ⟨j,hj,hout⟩ := Finset.not_subset.mp hn
      have hz : b.weight j = 0 := if_neg (fun h => hout (Finset.mem_range.mpr h))
      rw [Finset.prod_eq_zero hj hz,zero_smul]
    rw [(hasSum_sum_of_ne_finset_zero (s := (Finset.range N).powerset) hzero).tsum_eq]
    apply Finset.sum_congr rfl
    intro s hs
    have hw : (∏ j ∈ s, b.weight j) = ∏ j ∈ s, harmonicOccupation j := Finset.prod_congr rfl
      (fun j hj => if_pos (Finset.mem_range.mp (Finset.mem_powerset.mp hs hj)))
    rw [hw]
  simp_rw [he]
  exact habs.of_norm.hasSum.comp range_cofinal

end RiemannResearch.RH.Pareto.OccupationLaw
