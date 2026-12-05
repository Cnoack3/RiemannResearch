import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCoshMass
import RiemannResearch.Analysis.MontgomeryFejerCertificate
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# The weak limit of the unnormalized horizontal energy measures

Each positive zero is placed at its ordinate divided by the cutoff and given
its horizontal quadratic weight with analytic multiplicity. When the total
energy is finite the measures converge to an atom at zero. When it is unbounded
the constant test function one rules out a finite weak limit at cofinal heights.
Section 5 of the supplied note *The signed Mellin residual at reciprocal height*
describes these measures.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators NNReal BoundedContinuousFunction
namespace RiemannResearch.Analysis.ActualZeroOrdinate

private def quadraticWeight (ρ : ℂ) : ℝ≥0 :=
  ⟨(zeroMult ρ : ℝ) * (ρ.re - 1 / 2) ^ 2, mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)⟩

/-- Total definition of the location on the compact interval. At an included
zero of a positive cutoff its value is exactly the rescaled ordinate. -/
def energyLocation (T : ℝ) (ρ : ℂ) : unitInterval :=
  ⟨max 0 (min 1 (ρ.im / T)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem energyLocation_eq {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ cutoff T) :
    (energyLocation T ρ : ℝ) = ρ.im / T := by
  obtain ⟨_, hi, ht⟩ := mem_cutoff.mp hρ
  have hT := hi.trans_le ht
  simp [energyLocation, min_eq_right ((div_le_one hT).mpr ht),
    max_eq_right (div_nonneg hi.le hT.le)]

private theorem location_tendsto (ρ : ℂ) :
    Tendsto (fun T : ℝ => energyLocation T ρ) atTop (𝓝 0) := by
  apply tendsto_subtype_rng.mpr
  have h : Tendsto (fun T : ℝ => ρ.im / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa [energyLocation] using
    (tendsto_const_nhds (x := (0:ℝ))).max ((tendsto_const_nhds (x := (1:ℝ))).min h)

/-- A Dirac measure of the prescribed finite mass. -/
def horizontalAtom (w : ℝ≥0) (x : unitInterval) : FiniteMeasure unitInterval :=
  ⟨w • Measure.dirac x, by infer_instance⟩

/-- All positive ordinates through T, with their full horizontal energy. -/
def horizontalEnergyMeasure (T : ℝ) : FiniteMeasure unitInterval :=
  ∑ ρ ∈ cutoff T, horizontalAtom (quadraticWeight ρ) (energyLocation T ρ)

private theorem atom_integral (w : ℝ≥0) (x : unitInterval) (f : unitInterval →ᵇ ℝ) :
    (∫ y, f y ∂(horizontalAtom w x : Measure unitInterval)) = (w:ℝ) * f x := by
  change (∫ y, f y ∂(w • Measure.dirac x)) = _
  simp [integral_smul_nnreal_measure, NNReal.smul_def]

theorem horizontalEnergyMeasure_integral (T : ℝ) (f : unitInterval →ᵇ ℝ) :
    (∫ x, f x ∂(horizontalEnergyMeasure T : Measure unitInterval)) =
      ∑ ρ ∈ cutoff T, (zeroMult ρ : ℝ) * (ρ.re - 1 / 2) ^ 2 * f (energyLocation T ρ) := by
  rw [horizontalEnergyMeasure, FiniteMeasure.toMeasure_sum, integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro ρ _
    exact atom_integral (quadraticWeight ρ) (energyLocation T ρ) f
  · intro ρ _
    exact BoundedContinuousFunction.integrable _ f

private def positiveWeight (ρ : ℂ) : ℝ := by
  classical
  exact if IsNontrivialZero ρ ∧ 0 < ρ.im then (quadraticWeight ρ : ℝ) else 0

private theorem positiveWeight_nonneg (ρ : ℂ) : 0 ≤ positiveWeight ρ := by
  unfold positiveWeight
  split <;> positivity

private theorem positiveWeight_on_cutoff {T : ℝ} {ρ : ℂ} (h : ρ ∈ cutoff T) :
    positiveWeight ρ = (quadraticWeight ρ : ℝ) := by
  obtain ⟨hz, hi, _⟩ := mem_cutoff.mp h
  simp [positiveWeight, hz, hi]

private theorem sum_weight_eq_energy (T : ℝ) :
    ∑ ρ ∈ cutoff T, positiveWeight ρ = horizontalEnergy T := by
  unfold horizontalEnergy realSum
  exact Finset.sum_congr rfl fun ρ hρ => positiveWeight_on_cutoff hρ

private theorem finite_sum_weight_le {L : ℝ} (hL : IsLUB (Set.range horizontalEnergy) L)
    (s : Finset ℂ) : ∑ ρ ∈ s, positiveWeight ρ ≤ L := by
  classical
  let H := ∑ ρ ∈ s, |ρ.im|
  have hH (ρ : ℂ) (hρ : ρ ∈ s) : ρ.im ≤ H :=
    (le_abs_self _).trans (Finset.single_le_sum (fun z _ => abs_nonneg z.im) hρ)
  calc
    _ = ∑ ρ ∈ s.filter (· ∈ cutoff H), positiveWeight ρ := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro ρ hρ hn
      have hn' : ¬ (IsNontrivialZero ρ ∧ 0 < ρ.im) := fun hz =>
        hn (Finset.mem_filter.mpr ⟨hρ, mem_cutoff.mpr ⟨hz.1, hz.2, hH ρ hρ⟩⟩)
      simp [positiveWeight, hn']
    _ ≤ ∑ ρ ∈ cutoff H, positiveWeight ρ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun ρ hρ => (Finset.mem_filter.mp hρ).2) (fun ρ _ _ => positiveWeight_nonneg ρ)
    _ ≤ L := (sum_weight_eq_energy H).le.trans (hL.1 (Set.mem_range_self H))

/-- Weak convergence in Mathlib's topology on finite measures on [0,1].
The hypothesis gives precisely the finite total energy. -/
theorem horizontalEnergyMeasure_tendsto_atom {L : ℝ} (hL : IsLUB (Set.range horizontalEnergy) L) :
    Tendsto horizontalEnergyMeasure atTop (𝓝 (horizontalAtom L.toNNReal 0)) := by
  classical
  have hnon : 0 ≤ L := (horizontalEnergy_nonneg 0).trans (hL.1 (Set.mem_range_self 0))
  have hs := summable_of_sum_le positiveWeight_nonneg (finite_sum_weight_le hL)
  have hsum : ∑' ρ, positiveWeight ρ = L := by
    apply le_antisymm (hs.tsum_le_of_sum_le (finite_sum_weight_le hL)) (hL.2 ?_)
    rintro _ ⟨H, rfl⟩
    rw [← sum_weight_eq_energy]
    exact hs.sum_le_tsum (cutoff H) (fun ρ _ => positiveWeight_nonneg ρ)
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let W (T : ℝ) (ρ : ℂ) :=
    if ρ ∈ cutoff T then positiveWeight ρ * f (energyLocation T ρ) else 0
  have hpoint (ρ : ℂ) :
      Tendsto (fun T => W T ρ) atTop (𝓝 (positiveWeight ρ * f 0)) := by
    by_cases hz : IsNontrivialZero ρ ∧ 0 < ρ.im
    · apply ((f.continuous.continuousAt.tendsto.comp (location_tendsto ρ)).const_mul
        (positiveWeight ρ)).congr'
      filter_upwards [eventually_ge_atTop ρ.im] with T hT
      simp only [W, if_pos (mem_cutoff.mpr ⟨hz.1, hz.2, hT⟩), Function.comp_apply]
    · simp [W, positiveWeight, hz]
  have hbound (T : ℝ) (ρ : ℂ) : ‖W T ρ‖ ≤ positiveWeight ρ * ‖f‖ := by
    by_cases hρ : ρ ∈ cutoff T
    · simpa only [W, if_pos hρ, norm_mul, Real.norm_eq_abs, abs_of_nonneg (positiveWeight_nonneg ρ)] using
        mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm f (energyLocation T ρ))
          (positiveWeight_nonneg ρ)
    · simpa only [W, if_neg hρ, norm_zero] using mul_nonneg (positiveWeight_nonneg ρ) (norm_nonneg f)
  have ht := tendsto_tsum_of_dominated_convergence (hs.mul_right ‖f‖) hpoint
    (Filter.Eventually.of_forall hbound)
  have hexact (T : ℝ) : ∑' ρ, W T ρ =
      ∫ x, f x ∂(horizontalEnergyMeasure T : Measure unitInterval) := by
    rw [horizontalEnergyMeasure_integral, tsum_eq_sum (s := cutoff T)
      (fun ρ hn => by simp only [W, if_neg hn])]
    apply Finset.sum_congr rfl
    intro ρ hρ
    simp only [W, if_pos hρ, positiveWeight_on_cutoff hρ]
    rfl
  simpa only [hexact, tsum_mul_right, hsum, atom_integral, Real.coe_toNNReal _ hnon] using ht

/-- Unbounded horizontal energy is seen by the constant test function one.
Every cofinal family consequently fails to converge to a finite measure. -/
theorem horizontalEnergyMeasure_no_finite_limit
    (hu : ¬ BddAbove (Set.range horizontalEnergy))
    {ι : Type*} {l : Filter ι} [l.NeBot] {t : ι → ℝ} (ht : Tendsto t l atTop)
    (ν : FiniteMeasure unitInterval) :
    ¬ Tendsto (fun i => horizontalEnergyMeasure (t i)) l (𝓝 ν) := by
  intro h
  let oneTest := BoundedContinuousFunction.const unitInterval (1 : ℝ)
  let c := ∫ x, oneTest x ∂(ν : Measure unitInterval)
  have hm : ∀ T, (∫ x, oneTest x ∂(horizontalEnergyMeasure T : Measure unitInterval)) =
      horizontalEnergy T := by
    intro T
    rw [horizontalEnergyMeasure_integral]
    simp [oneTest, horizontalEnergy, realSum]
  have hc := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h oneTest).eventually_lt_const
    (show c < c + 1 by linarith)
  simp only [hm] at hc
  obtain ⟨H, hH⟩ : ∃ H, c + 1 < horizontalEnergy H := by
    by_contra! hall
    exact hu ⟨c + 1, by rintro _ ⟨H, rfl⟩; exact hall H⟩
  obtain ⟨i, hi, hi'⟩ := ((ht.eventually_ge_atTop H).and hc).exists
  have hle : horizontalEnergy H ≤ horizontalEnergy (t i) := by
    unfold horizontalEnergy realSum
    apply Finset.sum_le_sum_of_subset_of_nonneg (ActualZeroCoshMass.cutoff_subset_of_le hi)
    intro ρ _ _
    positivity
  exact (hH.trans_le hle).not_gt hi'

/-- A zero-mass limit atom is exactly the pointwise critical-line assertion. -/
theorem horizontalEnergy_atom_zero_iff_RH {L : ℝ} (hL : IsLUB (Set.range horizontalEnergy) L) :
    L = 0 ↔ RiemannHypothesis := by
  have hall : (∀ H : ℝ, ∀ ρ ∈ cutoff H, ρ.re = 1 / 2) ↔ RiemannHypothesis :=
    MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
      MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH
  rw [← hall]
  constructor
  · rintro rfl H
    exact (horizontalEnergy_eq_zero_iff H).mp
      (le_antisymm (hL.1 (Set.mem_range_self H)) (horizontalEnergy_nonneg H))
  · intro h
    apply le_antisymm (hL.2 ?_) ((horizontalEnergy_nonneg 0).trans (hL.1 (Set.mem_range_self 0)))
    rintro _ ⟨H, rfl⟩
    exact ((horizontalEnergy_eq_zero_iff H).mpr (h H)).le

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.horizontalEnergyMeasure_tendsto_atom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms horizontalEnergyMeasure_tendsto_atom
/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.horizontalEnergyMeasure_no_finite_limit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms horizontalEnergyMeasure_no_finite_limit
/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.horizontalEnergy_atom_zero_iff_RH'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms horizontalEnergy_atom_zero_iff_RH

end RiemannResearch.Analysis.ActualZeroOrdinate
