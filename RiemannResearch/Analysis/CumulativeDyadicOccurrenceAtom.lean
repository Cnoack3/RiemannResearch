/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.DyadicWassersteinPrimeCosine
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.SparsePrimeCellDyadic

/-! # A fixed occurrence in cumulative and moving samples

The cumulative mass of a fixed complex zero is its analytic multiplicity
divided by the total count when its height is included. The moving half-open
window has zero such mass as soon as its lower endpoint reaches the zero.
The positive cumulative mass at every large finite height tends to zero.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped BigOperators Topology Classical
namespace RiemannResearch.Analysis.ActualZeroOrdinate
open DyadicZeroWasserstein PrimePhasePassage.SharedArray PrimePhasePassage.SharedArray.SparseCells

def cumulativeAtomFraction (T : ℝ) (ρ : ℂ) : ℝ :=
  realSum T (fun z => if z = ρ then 1 else 0) / (Ncount 0 T : ℝ)

def dyadicAtomFraction (U : ℝ) (ρ : ℂ) : ℝ :=
  massSum U (fun z => if z = ρ then 1 else 0) / mass U

private theorem realSum_atom (T : ℝ) (ρ : ℂ) :
    realSum T (fun z => if z = ρ then 1 else 0) =
      if ρ ∈ cutoff T then (zeroMult ρ : ℝ) else 0 := by
  unfold realSum
  by_cases h : ρ ∈ cutoff T
  · rw [if_pos h,Finset.sum_eq_single ρ]
    · simp
    · intro z _ hne
      simp [hne]
    · exact fun h' => (h' h).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro z hz
    have hne : z ≠ ρ := fun he => h (he ▸ hz)
    simp [hne]

/-- Exact finite mass in both experiments, also at the moving lower edge. -/
theorem occurrence_atom_fractions {U : ℝ} (hU : 0 ≤ U) (ρ : ℂ) :
    cumulativeAtomFraction (2*U) ρ =
      (if ρ ∈ cutoff (2*U) then (zeroMult ρ : ℝ) else 0) / (Ncount 0 (2*U) : ℝ) ∧
    dyadicAtomFraction U ρ =
      ((if ρ ∈ cutoff (2*U) then (zeroMult ρ : ℝ) else 0) -
       (if ρ ∈ cutoff U then (zeroMult ρ : ℝ) else 0)) / mass U := by
  constructor <;> simp only [cumulativeAtomFraction,dyadicAtomFraction,massSum_eq_realSum_sub hU,realSum_atom]

/-- Every sufficiently large cumulative experiment includes the fixed zero
with strictly positive mass, and every sufficiently high moving window omits it. -/
theorem fixed_zero_retained_and_excluded {S : ℝ} {ρ : ℂ} (hρ : ρ ∈ cutoff S) :
    ∀ᶠ U : ℝ in atTop, cumulativeAtomFraction U ρ = (zeroMult ρ : ℝ) / (Ncount 0 U : ℝ) ∧
      0 < cumulativeAtomFraction U ρ ∧ dyadicAtomFraction U ρ = 0 := by
  filter_upwards [eventually_ge_atTop S,eventually_ge_atTop (0:ℝ),eventually_count_pos]
    with U hUS hU hN
  obtain ⟨hz,hpos,hS⟩ := mem_cutoff.mp hρ
  have hm : ρ ∈ cutoff U := mem_cutoff.mpr ⟨hz,hpos,hS.trans hUS⟩
  have hm2 : ρ ∈ cutoff (2*U) := mem_cutoff.mpr ⟨hz,hpos,(hS.trans hUS).trans (by linarith)⟩
  have he : cumulativeAtomFraction U ρ = (zeroMult ρ : ℝ) / (Ncount 0 U : ℝ) := by
    simp only [cumulativeAtomFraction,realSum_atom,if_pos hm]
  refine ⟨he,?_,?_⟩
  · rw [he]
    exact div_pos (Nat.cast_pos.mpr (multiplicity_pos hm)) (Nat.cast_pos.mpr hN)
  · rw [(occurrence_atom_fractions hU ρ).2,if_pos hm2,if_pos hm,sub_self,zero_div]

/-- Visibility of a fixed zero at finite height supplies no positive lower
bound on its limiting occurrence probability. -/
theorem fixed_cumulative_atom_tendsto_zero {S : ℝ} {ρ : ℂ} (hρ : ρ ∈ cutoff S) :
    Tendsto (fun T => cumulativeAtomFraction T ρ) atTop (𝓝 0) := by
  have hInv : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ)⁻¹) atTop (𝓝 0) := by
    have h := tendsto_height_div_count.mul tendsto_inv_atTop_zero
    simp only [zero_mul] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    field_simp [hT.ne']
  have h := hInv.const_mul (zeroMult ρ : ℝ)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [fixed_zero_retained_and_excluded hρ] with T hT
  rw [hT.1,div_eq_mul_inv]

/-- These fractions are actual singleton probabilities under the two sampling
laws on complex zero coordinates. A populated sample avoids the dummy label. -/
theorem actual_singleton_probabilities {T U : ℝ} (hT : 0 < Ncount 0 T) (hU : 0 < Ncount U (2*U)) (ρ : ℂ) :
    (sampleLaw T id : Measure ℂ).real {ρ} = cumulativeAtomFraction T ρ ∧
    (windowLaw U id : Measure ℂ).real {ρ} = dyadicAtomFraction U ρ := by
  rw [sampleLaw_event T hT id {ρ} (measurableSet_singleton ρ),
    windowLaw_event U hU id {ρ} (measurableSet_singleton ρ)]
  constructor <;> simp only [cumulativeAtomFraction,dyadicAtomFraction,realSum_eq_copies,Set.indicator,
    Set.mem_singleton_iff,id_eq,Pi.zero_apply]

theorem fixed_zero_sampling_probabilities {S : ℝ} {ρ : ℂ} (hρ : ρ ∈ cutoff S) :
    ∀ᶠ T : ℝ in atTop, (sampleLaw T id : Measure ℂ).real {ρ} =
      (zeroMult ρ : ℝ)/(Ncount 0 T:ℝ) ∧ 0 < (sampleLaw T id : Measure ℂ).real {ρ} ∧
      (windowLaw T id : Measure ℂ).real {ρ} = 0 := by
  filter_upwards [fixed_zero_retained_and_excluded hρ,eventually_count_pos,
    eventually_window_populated] with T h hT hU
  obtain ⟨hc,hd⟩ := actual_singleton_probabilities hT hU ρ
  simpa only [hc,hd] using h

theorem fixed_zero_cumulative_probability_tendsto {S : ℝ} {ρ : ℂ} (hρ : ρ ∈ cutoff S) :
    Tendsto (fun T => (sampleLaw T id : Measure ℂ).real {ρ}) atTop (𝓝 0) := by
  apply (fixed_cumulative_atom_tendsto_zero hρ).congr'
  filter_upwards [eventually_count_pos,eventually_window_populated] with T hT hU
  exact (actual_singleton_probabilities hT hU ρ).1.symm

end RiemannResearch.Analysis.ActualZeroOrdinate
