import RiemannResearch.Probability.SineWindowExtension
import RiemannResearch.Probability.SineWindowUnion
import RiemannResearch.Probability.SineVoidNormalization
import RiemannResearch.Probability.SineLocalProbability
import RiemannResearch.Analysis.GUEHermiteOrdinaryVoid
import RiemannResearch.Analysis.SineVoidInterval

/-! # The ordinary sine process

Finite Hermite projections prove positivity of the signed sine probabilities
on every bounded window. Extend the consistent laws using the two vanishing
void tails. The pair identity and intensity follow from the single void law.
For the general determinantal existence criterion see A. Soshnikov,
*Determinantal random point fields*, Theorem 3, https://arxiv.org/abs/math/0002099.
This construction uses the Hermite approximation specifically for the sine kernel.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace RiemannResearch.Probability.OrderedPalm
open RiemannResearch.Analysis.DysonFourPoint
open RiemannResearch.Analysis.PrimeCountingWindow

namespace Janossy

private theorem tail_void {S₀ : PointSet} {P : ℕ → ProbabilityMeasure PointSet}
    (h : ∀ n, localSpec (exhaust n) S₀ (P n)) (a b : ℕ → ℝ)
    (hs : ∀ n, Ioc (a n) (b n) ⊆ (exhaust n).carrier)
    (hl : Tendsto (fun n => b n - a n) atTop atTop) :
    Tendsto (fun n => (P n : Measure PointSet) (PointSet.avoids (Ioc (a n) (b n))))
      atTop (𝓝 0) := by
  have ht := ENNReal.tendsto_ofReal (sineFredholmVoid_tendsto.comp hl)
  rw [ENNReal.ofReal_zero] at ht
  apply ht.congr'
  filter_upwards with n
  have hv := ((h n).inside (intervalWindow (a n) (b n)) (hs n)).trans
    (interval_series (a n) (b n))
  change ENNReal.ofReal (sineFredholmVoid (b n - a n)) = _
  rw [← hv, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rfl

theorem exists_single_void : ∃ μ : ProbabilityMeasure PointSet, ∀ W : Window,
    (μ : Measure PointSet).real (PointSet.avoids W.carrier) = windowSeries W.uniform W.length := by
  let S₀ :=
    (Classical.choice (nonempty_of_isProbabilityMeasure (positionLaw : Measure Config))).pointSet
  choose P h using fun n => exists_localSpec (exhaust n) S₀
  have ht (a : ℕ) : Tendsto (fun n : ℕ => (n : ℝ) - a) atTop atTop :=
    tendsto_atTop.2 fun b => by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (b + a))] with n hn
      exact le_sub_iff_add_le.mpr hn
  obtain ⟨μ,hμ⟩ := extend_windows P S₀
    (fun n => (h n).clip (h (n+1)) (exhaust_mono (Nat.le_succ _)))
    (fun a => tail_void h (fun _ => (a : ℝ)) (fun n => (n : ℝ))
      (fun n => Ioc_subset_Ioc
        ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans (Nat.cast_nonneg a)) le_rfl) (ht a))
    (fun a => tail_void h (fun n => -(n : ℝ)) (fun _ => -(a : ℝ))
      (fun n => Ioc_subset_Ioc le_rfl
        ((neg_nonpos.mpr (Nat.cast_nonneg a)).trans (Nat.cast_nonneg n)))
      (by simpa only [neg_sub_neg] using ht a))
  refine ⟨μ,fun W => ?_⟩
  obtain ⟨n,hn⟩ := exhaust_contains W
  exact (extend_avoids (hμ n) hn).trans ((h n).inside W hn)

end Janossy

/-- Existence with the exact one- and two-window laws and unit intensity. -/
theorem sineProcessExists : SineProcessExists := by
  obtain ⟨μ,hμ⟩ := Janossy.exists_single_void
  have h (W : Window) : (orderedFieldLaw μ : Measure Config).real (void W.carrier) =
      windowSeries W.uniform W.length := (orderedFieldLaw_void μ W).trans (hμ W)
  exact ⟨orderedFieldLaw μ,Janossy.voidLaw_of_single h,intensity_of_single h⟩

/-- info: 'RiemannResearch.Probability.OrderedPalm.sineProcessExists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sineProcessExists

end RiemannResearch.Probability.OrderedPalm
end

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace RiemannResearch.Probability.OrderedPalm

/-- The rational-cut decoding realizes the sine law. Uniqueness identifies
its distribution with the law obtained by bounded-window extension. -/
theorem Janossy.positionLaw_spec :
    SineVoidLaw (Janossy.positionLaw : Measure Config) ∧
    (∫⁻ z, (count z : ℝ≥0∞) ∂(Janossy.positionLaw : Measure Config)) = 1 := by
  obtain ⟨P, law, hI⟩ := sineProcessExists
  rw [Janossy.positionLaw_eq_of_single_void P law.single]
  exact ⟨law, hI⟩

/-- Use the explicit Janossy probability as the ordinary sine law. -/
def ordinarySine : ProbabilityMeasure Config := Janossy.positionLaw

theorem ordinarySine_spec :
    SineVoidLaw (ordinarySine : Measure Config) ∧
      (∫⁻ x, (count x : ℝ≥0∞) ∂(ordinarySine : Measure Config)) = 1 :=
  Janossy.positionLaw_spec

theorem ordinarySine_eq (P : ProbabilityMeasure Config)
    (hP : SineVoidLaw (P : Measure Config)) : ordinarySine = P :=
  Janossy.positionLaw_eq_of_single_void P hP.single

/-- Rooted position law at a typical sine point. -/
def sinePalmPositions : ProbabilityMeasure (ℤ → ℝ) :=
  OrderedPalm.positionLaw (ordinarySine : Measure Config) ordinarySine_spec.2

theorem sinePalmPositions_campbell
    (f : (ℤ → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f z ∂(sinePalmPositions : Measure _) =
      ∫⁻ x, ∑ j ∈ Finset.range (count x), f (rootAt x (j+1)) ∂(ordinarySine : Measure Config) :=
  lintegral_campbell _ f hf

theorem ordinarySine_ergodic :
    Ergodic advance (ordinarySine : Measure Config) := ordinarySine_spec.1.ergodic

/-- Campbell Palm positions for the fixed Janossy probability. -/
def Janossy.palmPositions : ProbabilityMeasure (ℤ → ℝ) := sinePalmPositions

end RiemannResearch.Probability.OrderedPalm
end
