/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SinePalmMarginal
import RiemannResearch.Analysis.SinePalmDilationModel
import RiemannResearch.Analysis.DyadicVoidComparison
import RiemannResearch.Analysis.SineMarginalContour
import RiemannResearch.Analysis.PrimeDeterminantGapModes
import RiemannResearch.Analysis.HarmonicSuccessorModes
import RiemannResearch.Analysis.FixedBandGapLaw
import RiemannResearch.Analysis.FixedBandGapModes
import RiemannResearch.Analysis.ParetoGapJoint
import RiemannResearch.Analysis.ParetoGapSurvival
import RiemannResearch.Analysis.DyadicParetoGap
import RiemannResearch.Analysis.DyadicGapMellinCriterion
import RiemannResearch.Analysis.JointMellinCharacters
import RiemannResearch.Analysis.ActualOrdinatePathLaw
import RiemannResearch.Analysis.DyadicGapCoordinates
import RiemannResearch.Analysis.InfiniteDyadicPrimePath
import RiemannResearch.Analysis.UniformLabelLimits
import RiemannResearch.Analysis.DyadicFirstGapContourTransform
import RiemannResearch.Analysis.SinePalmFirstGapContourComparison
import RiemannResearch.Analysis.SinePalmFirstGapFredholm
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.AriasRodgersDyadicJointGaps
import RiemannResearch.Analysis.SignedCoverageDensity
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic.Linarith

/-! # Dyadic Haar, Pareto, prime determinants and the reduced sine Fredholm law

Source: the proposed Haar–FMZ and Pareto comparison. The fixed-band
uniqueness theorem comes from FixedBandGapLaw. The one-sided inequalities
below concern the actual ranked labels and are explicit assumptions.
No simplicity, RH or zeta spacing conjecture is used for the equivalences.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.HarmonicGap
open ActualOrdinatePath ParetoGap
open InfiniteDyadicPrimePath (count)
open DyadicFirstGapContour
open SinePalmGapBlockSieve SinePalmFirstGapContour

/-- Every finite set of distinct offsets is probed with all integer shifts.
The inequalities are one-sided. Parseval mass one on the limit array recovers
the opposite direction. -/
def Lower (b : ℝ) (f : ℝ → ℤ → ℕ → ℤ → ℝ) (Q : ProbabilityMeasure Path) :=
  ∀ (d : ℕ) (r : Fin d → ℤ), Function.Injective r →
    ∀ k : Fin d → ℤ, ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      frequencies b r Q k - ε ≤ averages r k f T

theorem lower_iff (b : ℝ) (f : ℝ → ℤ → ℕ → ℤ → ℝ)
    (h : ∀ {d : ℕ} (r k : Fin d → ℤ),
      Tendsto (fun T => averages r k f T - frequencies b r (actualLaw T) k) atTop (𝓝 0))
    (Q : ProbabilityMeasure Path) :
    Lower b f Q ↔ FixedLower b Q := by
  constructor <;> intro hh d r hr k ε he
  · filter_upwards [hh d r hr k _ (half_pos he),
      (h r k).eventually_lt_const (half_pos he)] with T hT ht
    linarith only [hT,ht]
  · filter_upwards [hh d r hr k _ (half_pos he),
      (h r k).eventually_const_lt (neg_lt_zero.mpr (half_pos he))] with T hT ht
    linarith only [hT,ht]

/-- No conditions on moments, support or atomlessness are needed to
exchange the three arithmetic comparisons. -/
theorem exchange {α b : ℝ} (ha : 0 < α) (hb : 0 < b)
    (Q : ProbabilityMeasure Path) :
    (Lower b (centered α b) Q ↔ Lower b (primeProbe b) Q) ∧
    (Lower b (centered α b) Q ↔ Lower b (probe α b) Q) := by
  rw [lower_iff b _ (fun r k => centered_limit ha hb r k),
    lower_iff b _ (fun r k => prime_limit b r k),
    lower_iff b _ (fun r k => probe_limit ha hb r k)]
  exact ⟨Iff.rfl,Iff.rfl⟩

/-- Without any assumption on the target law, decoding the reflected Pareto
rows is equivalent to convergence of the projected ordinate gaps. -/
theorem pareto_rows_iff {E : Sites} (hE : HasTwo E) (Q : ProbabilityMeasure Path) :
    Tendsto (fun T => UniformLabels.law (count T) (rowGap E T)) atTop (𝓝 Q) ↔
      Tendsto actualLaw atTop (𝓝 Q) := by
  constructor
  · intro h
    apply tendsto_of_seq_tendsto
    intro t ht
    exact (path_laws_iff hE t ht Q).mp (h.comp ht)
  · intro h
    apply tendsto_of_seq_tendsto
    intro t ht
    exact (path_laws_iff hE t ht Q).mpr (h.comp ht)

/-- Mellin tests on a single prime recover the same limit, with rational
imaginary parts and no assumption on the target. -/
theorem pareto_rows_iff_mellin {E : Sites} (hE : HasTwo E) (p : Nat.Primes)
    (Q : ProbabilityMeasure Path) :
    Tendsto (fun T => UniformLabels.law (count T) (rowGap E T)) atTop (𝓝 Q) ↔
    ∀ n (q : Fin (n + n + 1) → ℚ),
      Tendsto (fun T => edgePrimeTest p T (blockEdge (-(n : ℤ))) (fun i => (q i : ℝ))) atTop
        (𝓝 (JointMellin.transform ((Q : Measure Path).map JointMellin.expPath)
          (blockEdge (-(n : ℤ))) (fun i => JointMellin.unitLine (q i : ℝ)))) := by
  rw [pareto_rows_iff hE]
  exact dyadic_gap_iff_edge_mellin p (fun _ => 0) (by simp) Q

variable {Q : ProbabilityMeasure Path}

/-- A marginal model hypothesis is enough for uniqueness of the array.
Joint coordinates of the target are tested in full by Lower. -/
theorem centered_iff_law {α b : ℝ} (ha : 0 < α) (hb : 0 < b)
    (hQ : DyadicVoid.PalmMarginals Q) :
    Lower b (centered α b) Q ↔ Tendsto actualLaw atTop (𝓝 Q) :=
  (lower_iff b _ (fun r k => centered_limit ha hb r k) Q).trans
    (DyadicVoid.fixed_band_iff_palm hb hQ)

theorem prime_iff_law {b : ℝ} (hb : 0 < b)
    (hQ : DyadicVoid.PalmMarginals Q) :
    Lower b (primeProbe b) Q ↔ Tendsto actualLaw atTop (𝓝 Q) :=
  (lower_iff b _ (fun r k => prime_limit b r k) Q).trans
    (DyadicVoid.fixed_band_iff_palm hb hQ)

theorem centered_iff_pareto :
    ∀ α : ℝ, 0 < α → ∀ b : ℝ, 0 < b →
      ∀ E : Sites, HasTwo E →
      ∀ Q : ProbabilityMeasure Path, DyadicVoid.PalmMarginals Q →
      (Lower b (centered α b) Q ↔
        Tendsto (fun T => UniformLabels.law (count T) (rowGap E T)) atTop (𝓝 Q)) := by
  intro α ha b hb E hE Q hQ
  exact (centered_iff_law ha hb hQ).trans (pareto_rows_iff hE Q).symm

/-- Projection to the first edge is an exact equality, including the final
label whose successor can lie beyond 2T. -/
theorem marginal_eq (T : ℝ) :
    (actualLaw T).map (continuous_apply (0:ℤ)).measurable.aemeasurable = dyadicLaw T := by
  have hl : dyadicLaw T = UniformLabels.law (Ncount T (2*T))
      (fun i => gap T (Ncount 0 T + i)) := by
    unfold dyadicLaw AriasRodgersSpacing.dyadicGapPairLaw
    exact UniformLabels.map_law _ _ continuous_snd.measurable
  rw [actualLaw,UniformLabels.map_law _ _ (continuous_apply (0:ℤ)).measurable,hl]
  congr 1

theorem first_gap_limit
    (hQ : Measure.map (fun x : Path => x 0) (Q : Measure Path) = (sineFirstGapLaw : Measure ℝ))
    (hl : Tendsto actualLaw atTop (𝓝 Q)) :
    Tendsto dyadicLaw atTop (𝓝 sineFirstGapLaw) := by
  have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hl
    (continuous_apply (0:ℤ))
  have he : Q.map (continuous_apply (0:ℤ)).measurable.aemeasurable = sineFirstGapLaw := by
    apply Subtype.ext
    exact hQ
  simpa only [he,marginal_eq] using hh

open ActualZeroCollisionCertificate PrimeCountingWindow

/-- The extra estimate implies both the reduced sine Fredholm law and
density one of simple critical zeros. There is no unit-mean assumption. -/
theorem consequences
    (hl : Tendsto dyadicLaw atTop (𝓝 sineFirstGapLaw)) :
    (∀ s : ℝ, 0 ≤ s → Tendsto (fun T => (dyadicLaw T : Measure ℝ).real (Set.Ioi s))
      atTop (𝓝 (palmTwoGapVoid 0 s))) ∧
    (∀ R : ℝ → ℝ, Tendsto R atTop atTop → ∀ ξ : ℝ,
      Tendsto (fun T => signedFredholmDifference T ξ (R T)) atTop (𝓝 0)) ∧
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  refine ⟨?_,fun R hR => (canonical_iff_signed R hR).mp hl,?_⟩
  · intro s hs
    rw [← sineFirstGapLaw_survival hs]
    have hf : (sineFirstGapLaw : Measure ℝ) (frontier (Set.Ioi s)) = 0 := by
      rw [frontier_Ioi]
      exact sineFirstGapLaw_atomless s
    have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hl hf
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
  · exact DyadicVoid.density_of_comparison (DyadicVoid.comparison_iff_first_gap.mpr hl)

theorem fredholm_of_centered {α b : ℝ} (ha : 0 < α) (hb : 0 < b)
    (hQ : DyadicVoid.PalmMarginals Q)
    (h : Lower b (centered α b) Q) :
    ∀ s : ℝ, 0 ≤ s → Tendsto (fun T => (dyadicLaw T : Measure ℝ).real (Set.Ioi s))
      atTop (𝓝 (palmTwoGapVoid 0 s)) :=
  (consequences (first_gap_limit (hQ 0) ((centered_iff_law ha hb hQ).mp h))).1

/--
info: 'RiemannResearch.Analysis.HarmonicGap.exchange'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exchange

/--
info: 'RiemannResearch.Analysis.HarmonicGap.pareto_rows_iff_mellin'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pareto_rows_iff_mellin

/--
info: 'RiemannResearch.Analysis.HarmonicGap.prime_iff_law'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prime_iff_law

/--
info: 'RiemannResearch.Analysis.HarmonicGap.centered_iff_pareto'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centered_iff_pareto

/--
info: 'RiemannResearch.Analysis.HarmonicGap.consequences'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms consequences

/--
info: 'RiemannResearch.Analysis.HarmonicGap.fredholm_of_centered'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fredholm_of_centered

end RiemannResearch.Analysis.HarmonicGap
