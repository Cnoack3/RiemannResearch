import RiemannResearch.RH.ParetoOccupationWindowLaws
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Lifting compatible window laws to labelled samples

One finite measure dominates all the finite labelled laws after padding the
tuples with zeros. Event convergence gives absolute continuity on every
window. Pulling back the Radon–Nikodym derivative then gives a probability
on a fixed standard Borel space for each window.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace RiemannResearch.RH.Pareto.OccupationLaw
open RiemannResearch.Probability.FiniteSelection RiemannResearch.Probability.EventLimit

/-- Only the first coordinate's prescribed number of entries is read. -/
abbrev WindowSample := ℕ × (ℕ → ℝ)

def sampleWindow (B : Set ℝ) (x : WindowSample) : Measure ℝ :=
  (atoms (fun i : Fin x.1 => x.2 i.val)).restrict B

theorem measurable_sampleWindow {B : Set ℝ} (hB : MeasurableSet B) :
    Measurable (sampleWindow B) := by
  apply measurable_from_prod_countable_right
  intro n
  have hm : Measurable (fun y : ℕ → ℝ => fun i : Fin n => y i.val) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply i.val
  exact (measurable_restriction hB).comp (measurable_atoms.comp hm)

private def pad {n : ℕ} (x : Fin n → ℝ) : WindowSample :=
  (n, fun k => if h : k < n then x ⟨k, h⟩ else 0)

private theorem measurable_pad {n : ℕ} : Measurable (pad (n := n)) := by
  unfold pad
  apply measurable_const.prodMk
  apply measurable_pi_lambda
  intro k
  by_cases h : k < n
  · simp only [dif_pos h]
    exact measurable_pi_apply _
  · simp only [dif_neg h]
    exact measurable_const

private theorem sampleWindow_pad (B : Set ℝ) {n : ℕ} (x : Fin n → ℝ) :
    sampleWindow B (pad x) = (atoms x).restrict B := by
  simp [sampleWindow, pad]

private def paddedLaw (J : Finset ℕ) : Measure WindowSample := (labelled J).map pad

private instance (J : Finset ℕ) : IsProbabilityMeasure (paddedLaw J) :=
  Measure.isProbabilityMeasure_map (μ := labelled J) measurable_pad.aemeasurable

/-- Mixing over every finite label set avoids any dependence on the
occupation parameters or on the window. -/
private theorem exists_reference :
    ∃ R : Measure WindowSample, IsFiniteMeasure R ∧ ∀ J, paddedLaw J ≪ R := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (Finset ℕ)
  let w := fun J => (1 / 2 : ℝ) ^ e J
  have hp (J : Finset ℕ) : 0 < w J := by unfold w; positivity
  have hs : Summable w := hasSum_geometric_two.summable.comp_injective he
  let L := fun J => ENNReal.ofReal (w J) • paddedLaw J
  refine ⟨Measure.sum L, ?_, ?_⟩
  · constructor
    simp only [Measure.sum_apply _ MeasurableSet.univ, L, Measure.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun J => (hp J).le) hs]
    exact ENNReal.ofReal_lt_top
  · intro J A hA
    have hz : L J A = 0 := (Measure.absolutelyContinuous_of_le (Measure.le_sum L J)) hA
    have hpos := (ENNReal.ofReal_pos.mpr (hp J)).ne'
    simpa only [L, Measure.smul_apply, smul_eq_mul, mul_eq_zero, hpos, false_or] using hz

variable {ι : Type*} {p : ℕ → ℝ} {hp : ∀ j, p j ∈ Icc (0 : ℝ) 1}
  {W : ι → Set ℝ} {P : ι → Measure (Measure ℝ)}

private theorem window_dominated (h : WindowLaws p hp W P)
    (hW : ∀ i, MeasurableSet (W i)) (R : Measure WindowSample)
    (hR : ∀ J, paddedLaw J ≪ R) (i : ι) : P i ≪ R.map (sampleWindow (W i)) := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hz
  have hm := measurable_sampleWindow (hW i)
  have hr := measurable_restriction (hW i)
  rw [Measure.map_apply hm hA] at hz
  have hc (J : Finset ℕ) :
      component J ((fun c : Measure ℝ => c.restrict (W i)) ⁻¹' A) = 0 := by
    have hj := hR J hz
    rw [paddedLaw, Measure.map_apply measurable_pad (hm hA)] at hj
    rw [component, Measure.map_apply measurable_atoms (hr hA)]
    have he : pad ⁻¹' (sampleWindow (W i) ⁻¹' A) =
        (atoms (n := J.card)) ⁻¹' ((fun c : Measure ℝ => c.restrict (W i)) ⁻¹' A) := by
      ext x
      simp only [mem_preimage, sampleWindow_pad]
    rw [he] at hj
    exact hj
  have hn (n : ℕ) : windowCut p hp (W i) n A = 0 := by
    rw [windowCut, Measure.map_apply hr hA, truncation, mix_eq_sum,
      Measure.sum_apply _ (hr hA)]
    simp only [Measure.smul_apply, hc, smul_zero, tsum_zero]
  have hPi := h.probability i
  apply (measureReal_eq_zero_iff (measure_ne_top (P i) A)).mp
  exact tendsto_nhds_unique (h.events i A hA) (by simp [Measure.real, hn])

private theorem lift_probability (R : Measure WindowSample) [IsFiniteMeasure R]
    (F : WindowSample → Measure ℝ) (hF : Measurable F) (ν : Measure (Measure ℝ))
    [IsProbabilityMeasure ν] (h : ν ≪ R.map F) :
    ∃ Q : Measure WindowSample, IsProbabilityMeasure Q ∧ Q.map F = ν := by
  let d := ν.rnDeriv (R.map F)
  have hd : Measurable d := Measure.measurable_rnDeriv _ _
  let Q := R.withDensity (d ∘ F)
  have hm : Q.map F = ν := by
    calc
      Q.map F = (R.map F).withDensity d := by
        apply Measure.ext
        intro A hA
        simp only [Q, Measure.map_apply hF hA, withDensity_apply _ (hF hA),
          withDensity_apply _ hA, setLIntegral_map hA hd hF, Function.comp_apply]
      _ = ν := Measure.withDensity_rnDeriv_eq _ _ h
  have hQ : IsProbabilityMeasure (Q.map F) := hm.symm ▸ inferInstanceAs (IsProbabilityMeasure ν)
  exact ⟨Q, Measure.isProbabilityMeasure_of_map F, hm⟩

/-- A common standard Borel sample space suffices for all windows. -/
theorem WindowLaws.lift (h : WindowLaws p hp W P) (hW : ∀ i, MeasurableSet (W i)) :
    ∃ Q : ι → Measure WindowSample, (∀ i, IsProbabilityMeasure (Q i)) ∧
      ∀ i, (Q i).map (sampleWindow (W i)) = P i := by
  obtain ⟨R, hfin, hR⟩ := exists_reference
  have hP := h.probability
  choose Q hQ hm using fun i => lift_probability R (sampleWindow (W i))
    (measurable_sampleWindow (hW i)) (P i) (window_dominated h hW R hR i)
  exact ⟨Q, hQ, hm⟩

end RiemannResearch.RH.Pareto.OccupationLaw
