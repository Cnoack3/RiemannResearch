import RiemannResearch.Analysis.ActualOrdinatePathFractions
import RiemannResearch.Analysis.ActualOrdinatePathLaw
import RiemannResearch.Analysis.ActualCenteredConsecutiveGapPatch
import RiemannResearch.Analysis.ActualInverseLogFractPairs
import RiemannResearch.Analysis.ActualPrimeChronologicalHaar
import RiemannResearch.Analysis.InfiniteDyadicPrimePath
import RiemannResearch.Analysis.UniformLabelLimits
import RiemannResearch.Analysis.UniformLabelDisplacement

/-!
# Ordinate path laws under a moving change of root

Source: the user-selected Compact Orbit statements on sampling ordinates.
The observations use the whole signed list, so moving the starting label
changes just the two endpoint blocks. This is distinct from observing a
second coordinate at a moving lag while keeping the first label fixed.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.ActualOrdinatePath
open ActualZeroOrdinate ActualInfinitePrimeTorus CompactGaugeOrbitLaw ThreePrimeFirstGap
open scoped RiemannResearch.Analysis.RatioChainHaar

local instance : MeasurableSpace PrimeTorus := borel PrimeTorus
local instance : BorelSpace PrimeTorus := ⟨rfl⟩

/-- A measurable observation of the full path can depend on the cutoff.
The displacement is measured against the number of roots in the window. -/
theorem moving_root_iff {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (b M k : ℝ → ℕ) (F : ℝ → Path → E)
    (hF : ∀ T, Measurable (F T)) (Q : ProbabilityMeasure E)
    (hM : Tendsto M atTop atTop)
    (hk : Tendsto (fun T => (k T : ℝ) / M T) atTop (𝓝 0)) :
    Tendsto (fun T => (law (b T + k T) (M T)).map (hF T).aemeasurable) atTop (𝓝 Q) ↔
      Tendsto (fun T => (law (b T) (M T)).map (hF T).aemeasurable) atTop (𝓝 Q) := by
  have h := UniformLabels.moving_shift_iff (Q := Q)
    (fun T j => F T (ordinates (b T + j))) k (hM.eventually_gt_atTop 0) hk
  simp only [map_law _ _ (hF _)]
  simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

/-- The entire real fractional path still converges to one uniform value
repeated at all signed offsets, even after discarding a moving initial block
and taking the same number of additional roots beyond the cutoff. -/
theorem prefix_fractionPath_moving_root (k : ℝ → ℕ)
    (hk : Tendsto (fun T => (k T : ℝ) / Ncount 0 T) atTop (𝓝 0)) :
    Tendsto (fun T => (law (k T) (Ncount 0 T)).map (measurable_fractionPath T).aemeasurable)
      atTop (𝓝 (diagonal ℤ unitFractionLaw)) := by
  simpa only [Nat.zero_add] using
    (moving_root_iff (fun _ => 0) (fun T => Ncount 0 T) k fractionPath
      measurable_fractionPath _ prefixCount_atTop hk).2 prefix_fractionPath_tendsto

/-- The compact prime observation of a shifted dyadic block has the same
diagonal product-Haar limit. -/
theorem dyadic_primePath_moving_root (k : ℝ → ℕ)
    (hk : Tendsto (fun T => (k T : ℝ) / InfiniteDyadicPrimePath.count T) atTop (𝓝 0)) :
    Tendsto (fun T => (law (Ncount 0 T + k T) (InfiniteDyadicPrimePath.count T)).map
      continuous_primePath.measurable.aemeasurable)
      atTop (𝓝 (diagonal ℤ primeHaar)) :=
  (moving_root_iff (fun T => Ncount 0 T) InfiniteDyadicPrimePath.count k
    (fun _ => primePath) (fun _ => continuous_primePath.measurable) _
    InfiniteDyadicPrimePath.count_atTop hk).2 dyadic_primePath_tendsto

/-- The real law of the same displaced dyadic sample cannot converge. -/
theorem dyadic_absolute_moving_root_no_limit (k : ℝ → ℕ)
    (hk : Tendsto (fun T => (k T : ℝ) / InfiniteDyadicPrimePath.count T) atTop (𝓝 0))
    (Q : ProbabilityMeasure Path) :
    ¬ Tendsto (fun T => law (Ncount 0 T + k T) (InfiniteDyadicPrimePath.count T))
      atTop (𝓝 Q) := by
  have h := UniformLabels.moving_shift_iff (Q := Q)
    (fun T j => ordinates (Ncount 0 T + j)) k
    (InfiniteDyadicPrimePath.count_atTop.eventually_gt_atTop 0) hk
  intro ht
  apply dyadic_absolute_no_limit Q
  apply h.mp
  simpa only [law, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ht

/-- A gap limit on displaced occurrence labels is equivalent to the gap
limit computed from the original absolute paths. The scale may move, in
particular at the critical unfolded scale. No proposed limit is assumed. -/
theorem moving_root_gap_law_iff (b M k : ℝ → ℕ) (c : ℝ → ℝ) (Q : ProbabilityMeasure Path)
    (hM : Tendsto M atTop atTop)
    (hk : Tendsto (fun T => (k T : ℝ) / M T) atTop (𝓝 0)) :
    Tendsto (fun T => UniformLabels.law (M T) (fun j r =>
      c T * (ordinates (b T + k T + j) (r + 1) - ordinates (b T + k T + j) r)))
      atTop (𝓝 Q) ↔
    Tendsto (fun T => ((law (b T) (M T)).map
      (continuous_anchor (c T)).measurable.aemeasurable).map
        continuous_centeredGapPatch.measurable.aemeasurable) atTop (𝓝 Q) := by
  simp only [gap_law_from_ordinates]
  have h := UniformLabels.moving_shift_iff (Q := Q) (fun T j r =>
    c T * (ordinates (b T + j) (r + 1) - ordinates (b T + j) r))
    k (hM.eventually_gt_atTop 0) hk
  simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

/--
info: 'RiemannResearch.Analysis.ActualOrdinatePath.prefix_fractionPath_moving_root'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prefix_fractionPath_moving_root

/--
info: 'RiemannResearch.Analysis.ActualOrdinatePath.dyadic_absolute_moving_root_no_limit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_absolute_moving_root_no_limit

/--
info: 'RiemannResearch.Analysis.ActualOrdinatePath.dyadic_primePath_moving_root'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_primePath_moving_root

/--
info: 'RiemannResearch.Analysis.ActualOrdinatePath.moving_root_gap_law_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms moving_root_gap_law_iff

end RiemannResearch.Analysis.ActualOrdinatePath
