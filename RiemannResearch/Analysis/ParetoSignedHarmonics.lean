/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.GeometricCoefficientRecovery
import RiemannResearch.Analysis.ShortBandFredholmContour
import RiemannResearch.Analysis.ScalarSuccessorRecovery
import RiemannResearch.Analysis.SineMarginalContour
import RiemannResearch.Analysis.SinePalmMarginal
import RiemannResearch.Analysis.SinePalmFirstGapContourComparison
import RiemannResearch.Analysis.HarmonicFejerBackground
import RiemannResearch.Analysis.HarmonicSuccessorModes
import RiemannResearch.Analysis.ProjectedGapIdentifiability
import RiemannResearch.Analysis.DyadicParetoGap
import RiemannResearch.Analysis.ParetoGapJoint
import RiemannResearch.Analysis.DyadicFirstGapContourTransform
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.Analysis.InfiniteDyadicPrimePath
import RiemannResearch.Analysis.FixedBandGapModes
import RiemannResearch.Analysis.FejerFrequencyGrid
import RiemannResearch.Analysis.HarmonicSubcriticalBands
import RiemannResearch.RH.ParetoReflectedGap
import RiemannResearch.RH.ParetoPalmModes
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One-sided comparisons of finite Haar–FMZ and projected Pareto tests

Source: the ShortSigned question. The degree may grow at any speed. Each
comparison uses the actual labeled successor, with independent subtraction
in the centered case. Establishing ProductUpper is the arithmetic step.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.HarmonicGap
open ParetoGap SinePalmGapBlockSieve SinePalmFirstGapContour DyadicFirstGapContour
open RiemannResearch.RH.Pareto.ReflectedTransport (ell)
open RiemannResearch.RH.Pareto.ResidueMellin (mode)
open InfiniteDyadicPrimePath (count count_atTop)
open FejerFrequencyGrid MontgomeryPositiveGap

/-- Negative integer shifts, indexed starting at zero. -/
def signedShift (j : ℕ) : ℤ := -((j+1:ℕ) : ℤ)

def harmonicError (b : ℝ) (f : ℝ → ℤ → ℕ → ℤ → ℝ) (T : ℝ) (j : ℕ) : ℝ :=
  firstTest f T (signedShift j) - scalarMode b sineFirstGapLaw (signedShift j)

def harmonicTest (N : ℝ → ℕ) (b : ℝ) (f : ℝ → ℤ → ℕ → ℤ → ℝ) (T t : ℝ) : ℝ :=
  geomTest (harmonicError b f T) t 0 (N T)

theorem scalarMode_mem (b : ℝ) (Q : ProbabilityMeasure ℝ) (k : ℤ) :
    scalarMode b Q k ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun _ => (mode_unit _ _).1),?_⟩
  have h := integral_mono_of_nonneg (μ := (Q : Measure ℝ))
    (f := fun y => mode k (b*y)) (ae_of_all _ fun _ => (mode_unit _ _).1)
    (integrable_const (1:ℝ)) (ae_of_all _ fun _ => (mode_unit _ _).2)
  simpa only [scalarMode,integral_const,probReal_univ,one_smul] using h

theorem harmonicError_bound {α b : ℝ} (ha : 0 < α) (hb : 0 < b) :
    ∀ᶠ T : ℝ in atTop, ∀ j, |harmonicError b (centered α b) T j| ≤ 2 ∧
      |harmonicError b (probe α b) T j| ≤ 2 := by
  filter_upwards [(bins_grow ha hb).eventually_gt_atTop 0,
    count_atTop.eventually_gt_atTop 0] with T hm hc j
  have hp (k : ℤ) (i : ℕ) : probe α b T k i 0 ∈ Set.Icc (0:ℝ) 1 :=
    gridKernel_mem_unit _ hm _
  have hi (z : ℝ) : independent α T (bins α b T) z ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨mean_nonneg fun _ _ => (gridKernel_mem_unit _ hm _).1,?_⟩
    apply le_trans _ (mean_const hc 1).le
    exact mean_mono fun _ _ => (gridKernel_mem_unit _ hm _).2
  have hh (f : ℝ → ℤ → ℕ → ℤ → ℝ) (hf : ∀ k i, f T k i 0 ∈ Set.Icc (-1:ℝ) 1) :
      |harmonicError b f T j| ≤ 2 := by
    let k := signedShift j
    have hl : -1 ≤ firstTest f T k :=
      (mean_const hc (-1)).ge.trans (mean_mono fun i _ => (hf k i).1)
    have hu : firstTest f T k ≤ 1 :=
      (mean_mono (T := T) (g := fun _ => 1) (f := fun i => f T k i 0)
        fun i _ => (hf k i).2).trans (mean_const hc 1).le
    change |firstTest f T k - scalarMode b sineFirstGapLaw k| ≤ 2
    obtain ⟨hs,hs'⟩ := scalarMode_mem b sineFirstGapLaw k
    exact abs_le.mpr ⟨by linarith only [hl,hs'],by linarith only [hu,hs]⟩
  constructor
  · apply hh
    intro k i
    obtain ⟨h1,h2⟩ := hp k i
    obtain ⟨h3,h4⟩ := hi (shift α b T k i 0)
    rw [centered]
    exact ⟨by linarith only [h1,h4],by linarith only [h2,h3]⟩
  · apply hh
    exact fun k i => ⟨(by norm_num : (-1:ℝ) ≤ 0).trans (hp k i).1,(hp k i).2⟩

theorem harmonicTest_iff {N : ℝ → ℕ} (hn : Tendsto N atTop atTop) (b : ℝ)
    (f : ℝ → ℤ → ℕ → ℤ → ℝ) (hf : ∀ᶠ T in atTop, ∀ j, |harmonicError b f T j| ≤ 2) :
    ProductUpper (harmonicTest N b f) ↔ FirstNegative b f sineFirstGapLaw := by
  unfold harmonicTest
  rw [geomTest_iff (by norm_num : (0:ℝ)<2) hf hn]
  constructor
  · intro h m hm
    cases m with
    | zero => omega
    | succ j =>
      have hz := (h j).add_const (scalarMode b sineFirstGapLaw (signedShift j))
      simpa only [harmonicError,sub_add_cancel,zero_add,signedShift] using hz
  · intro h j
    simpa only [harmonicError,signedShift,sub_self] using (h (j+1) (by omega)).sub_const
      (scalarMode b sineFirstGapLaw (signedShift j))

theorem centered_product_iff {N : ℝ → ℕ} (hn : Tendsto N atTop atTop)
    {α b B : ℝ} (ha : 0 < α) (hb : 0 < b) (hB : 0 < B) :
    ProductUpper (harmonicTest N b (centered α b)) ↔ ShortSigned B :=
  (harmonicTest_iff hn _ _ ((harmonicError_bound ha hb).mono
    fun _ h j => (h j).1)).trans
    ((centered_iff_sinePalm ha hb).trans (short_iff_sinePalm hB).symm)

theorem projected_product_iff {N : ℝ → ℕ} (hn : Tendsto N atTop atTop)
    {n : ℕ} (hn' : 0 < n) {b B : ℝ} (hb : 0 < b) (hB : 0 < B) :
    ProductUpper (harmonicTest N b (projectedProbe n b)) ↔ ShortSigned B := by
  have hh : ∀ᶠ T in atTop, ∀ j, |harmonicError b (projectedProbe n b) T j| ≤ 2 := by
    rw [projectedProbe_eq]
    exact (harmonicError_bound (site_scale_pos hn') hb).mono fun _ h j => (h j).2
  exact (harmonicTest_iff hn _ _ hh).trans (projected_iff_short hn' hb hB)

/--
info: 'RiemannResearch.Analysis.HarmonicGap.harmonicError_bound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms harmonicError_bound

/--
info: 'RiemannResearch.Analysis.HarmonicGap.harmonicTest_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms harmonicTest_iff

/--
info: 'RiemannResearch.Analysis.HarmonicGap.centered_product_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centered_product_iff

/--
info: 'RiemannResearch.Analysis.HarmonicGap.projected_product_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms projected_product_iff

end RiemannResearch.Analysis.HarmonicGap
