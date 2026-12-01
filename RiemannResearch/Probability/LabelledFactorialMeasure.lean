import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Simplicity from the second factorial measure

A countable family of measurable real locations retains distinct labels at
the same point. Its second factorial measure sums their ordered joint laws.
See Arias de Reyna and Rodgers, §§2.3–2.5 and 5.1,
https://arxiv.org/abs/2311.13441, for the point-process and sine-law conventions.
-/

noncomputable section
open MeasureTheory Set

namespace RiemannResearch.Probability.LabelledFactorialMeasure

variable {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]

/-- The expected ordered pair measure with equal labels removed. -/
def factorialPairMeasure (μ : Measure Ω) (X : ι → Ω → ℝ) : Measure (ℝ × ℝ) :=
  Measure.sum fun p : {p : ι × ι // p.1 ≠ p.2} =>
    μ.map (fun ω => (X p.1.1 ω, X p.1.2 ω))

/-- All labels are distinct in location almost surely iff the whole diagonal
has zero second factorial mass. This applies to the very law being measured. -/
theorem diagonal_null_iff_ae_injective (μ : Measure Ω) (X : ι → Ω → ℝ)
    (hm : ∀ i, Measurable (X i)) :
    factorialPairMeasure μ X {p | p.1 = p.2} = 0 ↔
      ∀ᵐ ω ∂μ, Function.Injective (fun i => X i ω) := by
  classical
  let D : Set (ℝ × ℝ) := {p | p.1 = p.2}
  have hD : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
  change factorialPairMeasure μ X D = 0 ↔ _
  rw [factorialPairMeasure, Measure.sum_apply _ hD, ENNReal.tsum_eq_zero]
  have hpair (p : {p : ι × ι // p.1 ≠ p.2}) :
      μ.map (fun ω => (X p.1.1 ω, X p.1.2 ω)) D = 0 ↔
      ∀ᵐ ω ∂μ, X p.1.1 ω ≠ X p.1.2 ω := by
    rw [Measure.map_apply ((hm _).prodMk (hm _)) hD, ae_iff]
    simp only [not_not, D, Set.preimage_ofPred_eq]
  constructor
  · intro h
    have ha := ae_all_iff.mpr (fun p => (hpair p).mp (h p))
    filter_upwards [ha] with ω hω
    intro i j he
    by_contra hn
    exact hω ⟨(i, j), hn⟩ he
  · intro h p
    apply (hpair p).mpr
    filter_upwards [h] with ω hi he
    exact p.2 (hi he)

/-- Absolute continuity on the entire plane rules out tied locations. -/
theorem ae_injective_of_factorialPairMeasure_ac (μ : Measure Ω) (X : ι → Ω → ℝ)
    (hm : ∀ i, Measurable (X i))
    (hac : factorialPairMeasure μ X ≪ (volume : Measure ℝ).prod volume) :
    ∀ᵐ ω ∂μ, Function.Injective (fun i => X i ω) := by
  apply (diagonal_null_iff_ae_injective μ X hm).1
  apply hac
  rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
  have hf (x : ℝ) : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
    ext y
    simp [eq_comm]
  simp [hf]

/-- The full sine second factorial law gives simplicity almost surely. -/
theorem ae_injective_of_sine_pair_law (μ : Measure Ω) (X : ι → Ω → ℝ)
    (hm : ∀ i, Measurable (X i))
    (hsine : factorialPairMeasure μ X = ((volume : Measure ℝ).prod volume).withDensity
      (fun p => ENNReal.ofReal (1 - Real.sinc (Real.pi * (p.1 - p.2)) ^ 2))) :
    ∀ᵐ ω ∂μ, Function.Injective (fun i => X i ω) := by
  apply ae_injective_of_factorialPairMeasure_ac μ X hm
  rw [hsine]
  exact withDensity_absolutelyContinuous _ _

/-- Simplicity can be tested on the diagonals of the countably many bounded
squares. Each real label location is in some interval [-n,n]. -/
theorem ae_injective_iff_bounded_diagonals (μ : Measure Ω) (X : ι → Ω → ℝ)
    (hm : ∀ i, Measurable (X i)) :
    (∀ᵐ ω ∂μ, Function.Injective (fun i => X i ω)) ↔ ∀ n : ℕ,
      factorialPairMeasure μ X {p | p.1 = p.2 ∧ p.1 ∈ Icc (-(n : ℝ)) n} = 0 := by
  rw [← diagonal_null_iff_ae_injective μ X hm]
  constructor
  · intro h n
    exact measure_mono_null (fun _ hp => hp.1) h
  · intro h
    have he : {p : ℝ × ℝ | p.1 = p.2} =
        ⋃ n : ℕ, {p : ℝ × ℝ | p.1 = p.2 ∧ p.1 ∈ Icc (-(n : ℝ)) n} := by
      ext p
      simp only [mem_setOf_eq, mem_iUnion]
      constructor
      · intro hp
        obtain ⟨n, hn⟩ := exists_nat_ge |p.1|
        exact ⟨n, hp, abs_le.mp hn⟩
      · rintro ⟨n, hp, _⟩
        exact hp
    rw [he]
    exact measure_iUnion_null h

end RiemannResearch.Probability.LabelledFactorialMeasure
