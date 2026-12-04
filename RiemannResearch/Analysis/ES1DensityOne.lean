import RiemannResearch.Analysis.GLSSZeroCounts

/-!
# Density one of simple critical-line zeros under ES1

Companion to the note "Simple zeros on the critical line under ES1".
The multiplicities in ES1 count all analytic occurrences at a common ordinate.
The proof uses the finite companion-counting argument of Goldston, Lee,
Schettler and Suriajaya, https://arxiv.org/abs/2503.15449.
-/

noncomputable section
open Filter Asymptotics Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.ES1DensityOne
open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate

/-- Every exceptional occurrence has a distinct companion at its ordinate.
Counting ordered companions bounds the finite loss in the simple-critical count. -/
theorem finite_counts (T : ℝ) :
    simpleCriticalCount T ≤ Ncount 0 T ∧
    Ncount 0 T ≤ simpleCriticalCount T + occurrenceExcess (copyOrdinate T) := by
  classical
  let bad := (Finset.univ : Finset (Copies T)) \ simpleCriticalCopies T
  have hpartition : bad.card + simpleCriticalCount T = Ncount 0 T := by
    rw [← card_copies, ← Finset.card_univ]
    exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  have hpartners := selected_count_le_occurrenceExcess (copyOrdinate T) bad
    (fun c hc => exceptional_has_companion T c (Finset.mem_sdiff.mp hc).2)
  omega

/-- The proportion of exceptions is bounded by the ordered tie excess per occurrence. -/
theorem finite_deficit (T : ℝ) (hN : 0 < Ncount 0 T) :
    0 ≤ 1 - (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ) ∧
    1 - (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ) ≤
      (occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ) := by
  obtain ⟨hupper, hlower⟩ := finite_counts T
  have hn : 0 < (Ncount 0 T : ℝ) := Nat.cast_pos.mpr hN
  have hlo : (Ncount 0 T : ℝ) ≤
      (simpleCriticalCount T : ℝ) + (occurrenceExcess (copyOrdinate T) : ℝ) := by
    exact_mod_cast hlower
  have h := div_le_div_of_nonneg_right hlo hn.le
  rw [div_self hn.ne', add_div] at h
  constructor
  · apply sub_nonneg.mpr
    apply (div_le_one hn).mpr
    exact_mod_cast hupper
  · linarith only [h]

/-- GLSS ES1 in the squared horizontal-multiplicity form. The ratio in the
conclusion counts zeros satisfying simplicity and criticality jointly. -/
theorem density_one_of_es1
    (es1 : (fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T,
        (actualOrdinateMultiplicity T τ : ℝ)^2) ~[atTop]
      (fun T => (Ncount 0 T : ℝ))) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ))
      atTop (𝓝 1) := by
  have hexcess := horizontalMultiplicity_iff_excess_ratio.mp es1
  have hb := eventually_count_pos.mono fun T hN => finite_deficit T hN
  have hzero := squeeze_zero' (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2) hexcess
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hzero

#print axioms density_one_of_es1

end RiemannResearch.Analysis.ES1DensityOne
