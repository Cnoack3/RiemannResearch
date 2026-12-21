/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.GapLaplaceDetermination
import RiemannResearch.Analysis.ThreePrimeGapConvergence
import RiemannResearch.Analysis.DyadicSinePalmJointGapLaw

/-! # A one-sided arithmetic test for sine-Palm Gaussian discrepancy

Source: the Compact Orbit question on the two neighboring zeta gaps.
The sine process here only specifies a target. No spacing hypothesis on
zeta zeros and no identification of the limiting zeta process is used.
The lower estimates on actual finite sums remain a separate problem.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GapLaplace
open ActualInfinitePrimeTorus ActualZeroOrdinate AriasRodgersSpacing SinePalmJointGap

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

def embedPair (z : ℝ × ℝ) : Plane := gapPairVector z.1 z.2

@[fun_prop] theorem continuous_embedPair : Continuous embedPair := by
  unfold embedPair gapPairVector
  apply (PiLp.continuous_toLp 2 _).comp
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

/-- The target, in the Euclidean convention for the three-prime transform. -/
def palm (Q : ProbabilityMeasure (ℤ → ℝ)) : ProbabilityMeasure Plane :=
  (palmGapPairLaw Q).map continuous_embedPair.measurable.aemeasurable

theorem palm_positive {Q : ProbabilityMeasure (ℤ → ℝ)} (hQ : TwoSidedSinePalm Q) :
    PositivePair (palm Q) := by
  unfold PositivePair palm
  rw [ProbabilityMeasure.toMeasure_map,
    ae_map_iff continuous_embedPair.measurable.aemeasurable (by measurability)]
  unfold palmGapPairLaw
  rw [ProbabilityMeasure.toMeasure_map,
    ae_map_iff continuous_adjacentPair.measurable.aemeasurable (by measurability)]
  filter_upwards [hQ.ordered] with z hz
  change 0 < -z (-1) ∧ 0 < z 1
  rw [neg_pos, ← hz.2]
  exact ⟨hz.1 (by decide), hz.1 (by decide)⟩

theorem palm_square {Q : ProbabilityMeasure (ℤ → ℝ)} (hQ : TwoSidedSinePalm Q)
    {s : ℝ} (hs : 0 ≤ s) :
    (palm Q : Measure Plane).real {x | x 0 ≤ s ∧ x 1 ≤ s} = jointGapCDF s s := by
  rw [← pairLaw_cdf hQ hs hs, palm, ProbabilityMeasure.toMeasure_map, measureReal_def,
    Measure.map_apply continuous_embedPair.measurable (by measurability)]
  rfl

def gapTest (T : ℝ) (i j : ℕ) : ℝ :=
  ((Ncount 0 T - 2 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (Ncount 0 T - 2),
    cell i j (gapPairVector (Real.log T / (2 * Real.pi) * cutoffGap T k)
      (Real.log T / (2 * Real.pi) * cutoffGap T (k + 1)))

theorem gapTest_eq {T : ℝ} (hn : 0 < Ncount 0 T - 2) (i j : ℕ) :
    gapTest T i j = mass (unfoldedBlockLaw T 2) i j := by
  rw [mass, unfoldedBlockLaw, integral_rankLaw hn, smul_eq_mul]
  rfl

/-- An arithmetic family with just one inequality for each pair of
nonnegative integer orders. There is no double limit in this definition. -/
def LowerTests (Q : ProbabilityMeasure (ℤ → ℝ)) : Prop :=
  ∀ (i j : ℕ) (a : ℝ), a < mass (palm Q) i j → ∀ᶠ T in atTop, a < gapTest T i j

private theorem test_limit {α : Type*} {l : Filter α} {S : α → ℝ}
    (hs : Tendsto S l atTop) {ν : ProbabilityMeasure Plane}
    (hν : Tendsto (fun n => unfoldedBlockLaw (S n) 2) l (𝓝 ν)) (i j : ℕ) :
    Tendsto (fun n => gapTest (S n) i j) l (𝓝 (mass ν i j)) := by
  let f := BoundedContinuousFunction.ofNormedAddCommGroup (cell i j) (continuous_cell i j) 1
    (fun x => by rw [Real.norm_of_nonneg (cell_nonneg _ _ _)]; exact cell_le _ _ _)
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν f).congr'
  filter_upwards [hs.eventually (valid_eventually (fun _ => 2) (validFraction_fixed_limit 2))]
    with n hn
  exact (gapTest_eq hn i j).symm

theorem weak_iff_lower {Q : ProbabilityMeasure (ℤ → ℝ)} (hQ : TwoSidedSinePalm Q) :
    Tendsto (fun T => unfoldedBlockLaw T 2) atTop (𝓝 (palm Q)) ↔ LowerTests Q := by
  constructor
  · intro h i j a ha
    exact (test_limit tendsto_id h i j).eventually (lt_mem_nhds ha)
  · intro h
    apply Filter.tendsto_of_subseq_tendsto
    intro S hs
    obtain ⟨ν, φ, hφ, hν⟩ := unfoldedBlockLaw_subseq 2 S hs
    have ht := hs.comp hφ.tendsto_atTop
    have he : ν = palm Q := by
      apply eq_of_mass_le (palm_positive hQ)
      intro i j
      apply le_of_forall_lt_imp_le_of_dense
      intro a ha
      exact ge_of_tendsto (test_limit ht hν i j) ((ht.eventually (h i j a ha)).mono
        fun _ hh => hh.le)
    exact ⟨φ, he ▸ hν⟩

/-- The primes may change with height. The right hand side involves
only finite real exponential sums over consecutive actual ordinates. -/
theorem sinePalm_gaussian_iff_lower {Q : ProbabilityMeasure (ℤ → ℝ)}
    (hQ : TwoSidedSinePalm Q) (p q r : ℝ → Nat.Primes)
    (hp : ∀ᶠ T in atTop, NextPrime (p T) (q T))
    (hq : ∀ᶠ T in atTop, NextPrime (q T) (r T)) :
    Tendsto (fun T => ∫ t : Plane, Real.exp (-‖t‖ ^ 2) *
      ‖roundedThreePrimeSample T (p T) (q T) (r T) (t 0) (t 1) -
        charFun (palm Q : Measure Plane) t‖ ^ 2) atTop (𝓝 0) ↔ LowerTests Q :=
  (threePrime_gap_weak_iff_gaussian p q r hp hq (palm Q)).symm.trans (weak_iff_lower hQ)

/--
info: 'RiemannResearch.Analysis.GapLaplace.sinePalm_gaussian_iff_lower'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sinePalm_gaussian_iff_lower

end RiemannResearch.Analysis.GapLaplace
