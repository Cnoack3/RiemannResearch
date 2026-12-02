import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Ergodicity of the point shift on a unit-intensity Palm gap law

The unit-window Palm formula is Definition 19 in Arias de Reyna--Rodgers,
https://arxiv.org/html/2311.13441v2#S4.SS1. At a stationary location the
reference root is the last point at or to the left. Translating by one
crosses precisely the points counted in the unit window. Soshnikov,
https://arxiv.org/abs/math/0002099, Theorem 7, supplies ergodicity of the
unit translation of the stationary sine process. This module proves the
passage from that ordinary translation to the rooted gap shift.
-/
noncomputable section
open Set Filter Function MeasureTheory
open scoped ENNReal BigOperators

namespace RiemannResearch.Probability.PalmWindow

/-- The ordinary time-stationary model, its point enumeration, and its Palm
formula. No extremality, ergodicity, or independence of the Palm law is a field. -/
structure UnitRepresentation {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    (P : Measure Ω) (ν : Measure G) (advance : Ω → Ω) (s : G → G) where
  root : Ω → G
  measurable_root : Measurable root
  count : Ω → ℕ
  reindex : ∀ᵐ w ∂P, root (advance w) = s^[count w] (root w)
  campbell : ∀ A : Set G, MeasurableSet A → ν A =
    ∫⁻ w, ∑ j ∈ Finset.range (count w), A.indicator (fun _ => (1:ℝ≥0∞)) (s^[j+1] (root w)) ∂P

private theorem iterate_mem {G : Type*} {s : G → G} {A : Set G} (h : s ⁻¹' A = A)
    (n : ℕ) (x : G) : (s^[n]) x ∈ A ↔ x ∈ A := by
  have step (y : G) : s y ∈ A ↔ y ∈ A := Set.ext_iff.mp h y
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (step _).trans ih

theorem UnitRepresentation.ergodic {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    {P : Measure Ω} {ν : Measure G} {advance : Ω → Ω} {s : G → G}
    (R : UnitRepresentation P ν advance s) (hP : Ergodic advance P)
    (hs : MeasurePreserving s ν ν) : Ergodic s ν := by
  refine ⟨hs,⟨?_⟩⟩
  intro A hA hfix
  have hinv : advance ⁻¹' (R.root ⁻¹' A) =ᵐ[P] R.root ⁻¹' A := by
    filter_upwards [R.reindex] with w hw
    change (R.root (advance w) ∈ A) = (R.root w ∈ A)
    rw [hw]
    exact propext (iterate_mem hfix (R.count w) (R.root w))
  have zero (D : Set G) (hm : MeasurableSet D) (hD : s ⁻¹' D = D)
      (miss : ∀ᵐ w ∂P, R.root w ∉ D) : ν D = 0 := by
    rw [R.campbell D hm]
    calc
      _ = ∫⁻ _ : Ω, (0:ℝ≥0∞) ∂P := by
        apply lintegral_congr_ae
        filter_upwards [miss] with w hw
        apply Finset.sum_eq_zero
        intro j _
        exact Set.indicator_of_notMem (fun ha => hw ((iterate_mem hD (j+1) _).mp ha)) _
      _ = _ := by simp
  apply eventuallyConst_set.mpr
  rcases hP.quasiErgodic.ae_mem_or_ae_notMem₀ (R.measurable_root hA).nullMeasurableSet hinv with hall | hnone
  · left
    rw [ae_iff]
    exact zero Aᶜ hA.compl (by rw [preimage_compl,hfix]) (hall.mono fun w hw => not_not.mpr hw)
  · right
    rw [ae_iff]
    simpa using zero A hA hfix hnone
end RiemannResearch.Probability.PalmWindow
