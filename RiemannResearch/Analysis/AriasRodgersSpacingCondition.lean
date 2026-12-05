import RiemannResearch.Analysis.ActualInfiniteConsecutiveGapPatch
import RiemannResearch.Analysis.RiemannSiegelUnfolding
import RiemannResearch.Analysis.SinePalmGapBlockSieve
import RiemannResearch.Analysis.UniformLabelLimits
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Pi

/-! # Theorem 2(iv) of Arias de Reyna and Rodgers

Section 5.2 of https://arxiv.org/abs/2311.13441v2 samples a uniform label
from 1 through N. All forward positions are relative to that label. The
limit law is that of the positive points of the sine Palm process.

We express the sampling statement by bounded continuous tests. The model
law is characterized separately by its determinant series. Its marked
factorial moment formula yields that series by finite inclusion–exclusion.
The weak convergence for the actual zeta occurrences is a hypothesis.
-/

noncomputable section
open Filter Finset MeasureTheory
open scoped BigOperators Topology BoundedContinuousFunction
namespace RiemannResearch.Analysis.AriasRodgersSpacing
open ThreePrimeFirstGap RiemannSiegelUnfolding

/-- The positive labels of the paper start at 1. Label zero is never sampled. -/
def unfoldedOrdinate (n : ℕ) : ℝ := theta (ordinate (n - 1)) / Real.pi

def forwardBlock (d n : ℕ) (i : Fin (d + 1)) : ℝ :=
  unfoldedOrdinate (n + i.val + 1) - unfoldedOrdinate n

theorem forwardBlock_succ (d j : ℕ) :
    forwardBlock d (j + 1) = fun i => positions j i.val := by
  funext i
  simp only [forwardBlock, unfoldedOrdinate, theta_div_pi_eq_smoothCount, Nat.add_sub_cancel,
    positions]
  rw [show j + 1 + i.val = j + i.val + 1 by omega]

/-- Uniform sampling of the integers 1 through N with the true successors of every root. -/
def testMean (d N : ℕ) (f : (Fin (d + 1) → ℝ) →ᵇ ℝ) : ℝ :=
  (∑ n ∈ Finset.Ioc 0 N, f (forwardBlock d n)) / N

/-- The finite-dimensional weak convergence in §5.2 for a specified forward law P.
Taking P to be the ordered sine–Palm law gives Theorem 2(iv). -/
def ConditionIV (P : ProbabilityMeasure (ℕ → ℝ)) : Prop :=
  ∀ (d : ℕ) (f : (Fin (d + 1) → ℝ) →ᵇ ℝ),
    Tendsto (fun N => testMean d N f) atTop (𝓝 (∫ y, f (projectBlock d y) ∂P))

private theorem sum_positiveLabels (g : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, g n) = ∑ j ∈ range N, g (j + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le N) g, Finset.sum_range_succ (fun j => g (j + 1)) N, ih]

theorem testMean_succ (d N : ℕ) (f : (Fin (d + 1) → ℝ) →ᵇ ℝ) :
    testMean d (N + 1) f =
      ∫ v, f v ∂labelLaw N (fun j (i : Fin (d + 1)) => positions j i.val) := by
  rw [testMean, sum_positiveLabels]
  simp_rw [forwardBlock_succ]
  simpa only [UniformLabels.law, Nat.add_sub_cancel] using
    (UniformLabels.integral_law (N + 1) (Nat.zero_lt_succ N)
      (fun j (i : Fin (d + 1)) => positions j i.val) f f.continuous.measurable).symm

private theorem integral_project (P : ProbabilityMeasure (ℕ → ℝ)) (d : ℕ)
    (f : (Fin (d + 1) → ℝ) →ᵇ ℝ) :
    (∫ v, f v ∂(P.map (continuous_projectBlock d).measurable.aemeasurable)) =
      ∫ y, f (projectBlock d y) ∂P :=
  integral_map (continuous_projectBlock d).measurable.aemeasurable
    f.continuous.aestronglyMeasurable

theorem conditionIV_iff_blocks (P : ProbabilityMeasure (ℕ → ℝ)) :
    ConditionIV P ↔ ∀ d, Tendsto
      (fun N => labelLaw N (fun j (i : Fin (d + 1)) => positions j i.val)) atTop
      (𝓝 (P.map (continuous_projectBlock d).measurable.aemeasurable)) := by
  constructor
  · intro h d
    apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mpr
    intro f
    rw [integral_project]
    exact ((h d f).comp (tendsto_add_atTop_nat 1)).congr fun N => testMean_succ d N f
  · intro h d f
    apply (Filter.tendsto_add_atTop_iff_nat 1).mp
    have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mp (h d) f
    rw [integral_project] at ht
    exact ht.congr fun N => (testMean_succ d N f).symm

/-- Lower-orthant probabilities that specify the forward sine–Palm law in the repository. -/
def SinePalmForwardLaw (P : ProbabilityMeasure (ℕ → ℝ)) : Prop :=
  ∀ (d : ℕ) (x : Fin (d + 1) → ℝ) (Q : ℝ), 0 ≤ Q → (∀ i, x i ≤ Q) →
    (P : Measure (ℕ → ℝ)).real {y | ∀ i : Fin (d + 1), y i.val ≤ x i} =
      SinePalmGapBlockSieve.palmBlockSeries Q x

/-- For a specified sine–Palm forward law, §5.2 is exactly the GUE spacing hypothesis. -/
theorem gueSpacings_iff_conditionIV {P : ProbabilityMeasure (ℕ → ℝ)}
    (hPalm : SinePalmForwardLaw P) : GUESpacings P ↔ ConditionIV P := by
  exact ⟨fun h => (conditionIV_iff_blocks P).mpr h.blocks,
    fun h => ⟨hPalm, (conditionIV_iff_blocks P).mp h⟩⟩

/-- The full sequence of cumulative positions has at most one limit in §5.2. -/
theorem conditionIV_unique {P P' : ProbabilityMeasure (ℕ → ℝ)}
    (h : ConditionIV P) (h' : ConditionIV P') : P = P' := by
  have hl (L : ProbabilityMeasure (ℕ → ℝ)) (hL : ConditionIV L) :
      Tendsto (fun N => labelLaw N positions) atTop (𝓝 L) := by
    apply tendsto_of_prefix_laws
    intro d
    exact ((conditionIV_iff_blocks L).mp hL d).congr fun N =>
      (labelLaw_map N positions (projectBlock d) (continuous_projectBlock d).measurable).symm
  exact tendsto_nhds_unique (hl P h) (hl P' h')

/-- A tuple specifies how many forward points to skip before each marked point. -/
abbrev SkipTuple (d : ℕ) := Fin (d + 1) → ℕ

def skipCount {d : ℕ} (c : SkipTuple d) := ∑ i, c i

def markedIndex {d : ℕ} (c : SkipTuple d) (i : Fin (d + 1)) :=
  i.val + ∑ j ∈ Finset.Iic i, c j

/-- The first index above Q gives a finite bound on every possible skip in (0,Q]. -/
def markedPlans {d : ℕ} (Q : ℝ) (x : Fin (d + 1) → ℝ) (y : ℕ → ℝ) : Finset (SkipTuple d) := by
  classical
  let b := sInf {n : ℕ | Q < y n}
  exact (Fintype.piFinset fun _ : Fin (d + 1) => range (b + 1)).filter
    (fun c => ∀ i, y (markedIndex c i) ≤ x i)

theorem mem_markedPlans_iff {d : ℕ} {Q : ℝ} {x : Fin (d + 1) → ℝ} {y : ℕ → ℝ}
    (hy : Monotone y) (ht : Tendsto y atTop atTop) (hx : ∀ i, x i ≤ Q) (c : SkipTuple d) :
    c ∈ markedPlans Q x y ↔ ∀ i, y (markedIndex c i) ≤ x i := by
  classical
  let b := sInf {n : ℕ | Q < y n}
  have hb : Q < y b := Nat.sInf_mem ((ht.eventually_gt_atTop Q).exists)
  change c ∈ (Fintype.piFinset fun _ : Fin (d + 1) => range (b + 1)).filter _ ↔ _
  rw [mem_filter]
  refine ⟨And.right, fun h => ⟨Fintype.mem_piFinset.mpr (fun i => ?_), h⟩⟩
  have hs : c i ≤ ∑ j ∈ Finset.Iic i, c j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (c j)) (Finset.mem_Iic.mpr le_rfl)
  have hi : markedIndex c i < b := by
    by_contra! hz
    exact (not_lt_of_ge ((h i).trans (hx i))) (hb.trans_le (hy hz))
  rw [mem_range]
  unfold markedIndex at hi
  omega

private theorem skipCount_zero {d : ℕ} (c : SkipTuple d) : skipCount c = 0 ↔ c = 0 := by
  simp only [skipCount, Finset.sum_eq_zero_iff, mem_univ, true_implies]
  exact ⟨fun h => funext h, fun h i => by simp [h]⟩

private theorem zero_mem_plans {d : ℕ} (Q : ℝ) (x : Fin (d + 1) → ℝ) (y : ℕ → ℝ) :
    (0 : SkipTuple d) ∈ markedPlans Q x y ↔ ∀ i, y i.val ≤ x i := by
  classical
  let b := sInf {n : ℕ | Q < y n}
  change (0 : Fin (d + 1) → ℕ) ∈
    (Fintype.piFinset fun _ : Fin (d + 1) => range (b + 1)).filter _ ↔ _
  have hb : (0 : Fin (d + 1) → ℕ) ∈ Fintype.piFinset (fun _ => range (b + 1)) :=
    Fintype.mem_piFinset.mpr fun _ => mem_range.mpr (Nat.zero_lt_succ b)
  rw [Finset.mem_filter]
  simp only [hb, true_and, markedIndex, Pi.zero_apply, Finset.sum_const_zero, Nat.add_zero]

/-- Reduced sine factorial moments tested on ordered marked positions and r unordered
extra points before the last mark. The coefficient integral includes the factor 1/r!. -/
def MarkedSinePalmMoments (P : ProbabilityMeasure (ℕ → ℝ)) : Prop :=
  ∀ (d : ℕ) (x : Fin (d + 1) → ℝ) (Q : ℝ), 0 ≤ Q → (∀ i, x i ≤ Q) → ∀ r : ℕ,
    let coeff := fun y => ∑ c ∈ markedPlans Q x y, (((skipCount c).choose r : ℕ) : ℝ)
    Integrable coeff (P : Measure _) ∧ (∫ y, coeff y ∂P) = SinePalmGapBlockSieve.palmCoeff Q x r

/-- The model factorial formula supplies the lower-orthant identity independently of zeta zeros. -/
theorem sinePalmForwardLaw_of_markedMoments {P : ProbabilityMeasure (ℕ → ℝ)}
    (h : MarkedSinePalmMoments P) : SinePalmForwardLaw P := by
  classical
  intro d x Q hQ hx
  let A : Set (ℕ → ℝ) := {y | ∀ i : Fin (d + 1), y i.val ≤ x i}
  have hm : MeasurableSet A := by
    have he : A = ⋂ i : Fin (d + 1), {y : ℕ → ℝ | y i.val ≤ x i} := by ext y; simp [A]
    rw [he]
    exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply _) measurable_const
  have he : (fun y => ∑ c ∈ markedPlans Q x y, if skipCount c = 0 then (1 : ℝ) else 0) =
      A.indicator (fun _ => (1 : ℝ)) := by
    funext y
    simp only [skipCount_zero, Finset.sum_ite_eq', zero_mem_plans, Set.indicator_apply, A,
      Set.mem_ofPred_eq]
  have hzero : Integrable
      (fun y => ∑ c ∈ markedPlans Q x y, if skipCount c = 0 then (1 : ℝ) else 0) (P : Measure _) := by
    rw [he]
    exact (integrable_const (1 : ℝ)).indicator hm
  have hs := SinePalmGapBlockSieve.expected_consecutive_mass_eq_palmSeries (P : Measure _)
    (markedPlans Q x) (fun _ => skipCount) hQ x (fun r => (h d x Q hQ hx r).1)
    hzero (fun r => (h d x Q hQ hx r).2)
  change (∫ y, (fun w => ∑ c ∈ markedPlans Q x w, if skipCount c = 0 then (1 : ℝ) else 0) y ∂P) =
    SinePalmGapBlockSieve.palmBlockSeries Q x at hs
  rw [he] at hs
  exact (integral_indicator_one (μ := (P : Measure _)) hm).symm.trans hs

theorem gueSpacings_of_conditionIV {P : ProbabilityMeasure (ℕ → ℝ)}
    (hPalm : MarkedSinePalmMoments P) (hIV : ConditionIV P) : GUESpacings P :=
  (gueSpacings_iff_conditionIV (sinePalmForwardLaw_of_markedMoments hPalm)).mpr hIV

/-- info: 'RiemannResearch.Analysis.AriasRodgersSpacing.gueSpacings_of_conditionIV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gueSpacings_of_conditionIV

end RiemannResearch.Analysis.AriasRodgersSpacing
