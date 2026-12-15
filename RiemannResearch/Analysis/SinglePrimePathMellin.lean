import RiemannResearch.Analysis.DyadicOrdinateFourierControl
import RiemannResearch.Analysis.ActualOrdinateGapMellin
import RiemannResearch.Analysis.ActualOrdinateMovingRoot
import RiemannResearch.Analysis.UniformLabelLimits
import RiemannResearch.Analysis.ActualOrdinatePathMellin
import RiemannResearch.Analysis.ActualOrdinatePrimePathCriterion
import RiemannResearch.Analysis.ActualOrdinatePrimeTests
import RiemannResearch.Analysis.ActualOrdinatePathLaw
import RiemannResearch.Analysis.ActualThreePrimeAdjacentGaps
import RiemannResearch.Analysis.ActualInfinitePrimeTorus
import RiemannResearch.Analysis.InfiniteDyadicPrimePath
import RiemannResearch.Analysis.JointMellinCharacters
import RiemannResearch.Analysis.OrdinateLagPhase
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A countable single-prime criterion for dyadic anchored paths

Source: the Compact Orbit dyadic Mellin criterion. Use the same prime at
the root and all offsets. The root exponent is exactly the negative sum
of the other integers, including after rounding. Frequency interpolation
is performed on the actual Fourier transform before integer rounding.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.ActualOrdinatePath
open ActualInfinitePrimeTorus MontgomeryPositiveGap
open InfiniteDyadicPrimePath (count count_atTop)

/-- Integer powers of just one prime at the offsets and the balancing
power at the root. The integer exponents sum to zero exactly. -/
def singlePrimeAverage (p : Nat.Primes) (T : ℝ) {d : ℕ} (r : Fin d → ℤ) (k : Fin d → ℤ) : ℂ :=
  primeFourier (law (Ncount 0 T) (count T) : Measure Path) (Fin.cons 0 r)
    (fun i => [(p, (Fin.cons (-(∑ j, k j)) k : Fin (d + 1) → ℤ) i)])

theorem singlePrimeAverage_eq (p : Nat.Primes) (T : ℝ) {d : ℕ}
    (r : Fin d → ℤ) (k : Fin d → ℤ) :
    singlePrimeAverage p T r k =
      displacementFourier T r (fun i => (k i : ℝ) * Real.log (p : ℕ)) := by
  rw [singlePrimeAverage, primeFourier_eq, displacementFourier, fourier_anchor]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => simp [wordFrequency, Finset.sum_mul]
  | succ j => simp [wordFrequency]

/-- The single prime is fixed as height, offsets and test frequencies vary. -/
def singlePrimeTest (p : Nat.Primes) (T : ℝ) {d : ℕ} (r : Fin d → ℤ) (ξ : Fin d → ℝ) : ℂ :=
  singlePrimeAverage p T r (fun i => roundedOrder (Real.log (p : ℕ)) (unfoldingScale T * ξ i))

theorem singlePrimeTest_error (p : Nat.Primes) {T : ℝ} (ht : 0 ≤ T) (hm : 0 < count T)
    {d : ℕ} (r : Fin d → ℤ) (hr : ∀ i, (r i).natAbs ≤ Ncount 0 T ∧
      (r i).natAbs ≤ count (2 * T)) (ξ : Fin d → ℝ) :
    ‖singlePrimeTest p T r ξ - dyadicFourier T r ξ‖ ≤
      (Real.log (p : ℕ) / 2 * ∑ i, ((r i).natAbs : ℝ)) * (4 * T / (count T : ℝ)) := by
  have hp : 0 < Real.log (p : ℕ) := Real.log_pos (by exact_mod_cast p.property.one_lt)
  rw [singlePrimeTest, singlePrimeAverage_eq, dyadicFourier]
  apply (displacementFourier_bound ht hm r hr _ _).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (roundedOrder_error hp _) (Nat.cast_nonneg _)

/-- Uniform approximation at every real frequency, even a frequency
vector that depends on height. -/
theorem singlePrimeTest_tendsto_iff (p : Nat.Primes) {d : ℕ} (r : Fin d → ℤ)
    (ξ : ℝ → Fin d → ℝ) (z : ℂ) :
    Tendsto (fun T => singlePrimeTest p T r (ξ T)) atTop (𝓝 z) ↔
    Tendsto (fun T => dyadicFourier T r (ξ T)) atTop (𝓝 z) := by
  have he : Tendsto (fun T => singlePrimeTest p T r (ξ T) - dyadicFourier T r (ξ T))
      atTop (𝓝 0) := by
    have hb := dyadic_height_per_root.const_mul
      (Real.log (p : ℕ) / 2 * ∑ i, ((r i).natAbs : ℝ))
    rw [mul_zero] at hb
    apply squeeze_zero_norm' _ hb
    filter_upwards [eventually_ge_atTop (0 : ℝ), count_atTop.eventually_gt_atTop 0,
      eventually_offsets_fit r] with T ht hm hr
    exact singlePrimeTest_error p ht hm r hr (ξ T)
  constructor
  · intro h
    simpa only [sub_sub_cancel, sub_zero] using h.sub he
  · intro h
    simpa only [sub_add_cancel, zero_add] using he.add h

private theorem continuous_fourier_frequency (Q : ProbabilityMeasure Path)
    {d : ℕ} (r : Fin d → ℤ) :
    Continuous (fun ξ : Fin d → ℝ => fourier (Q : Measure Path) r ξ) := by
  unfold fourier
  apply continuous_of_dominated (bound := fun _ => (1 : ℝ))
  · intro ξ
    exact (continuous_cylinder r ξ).aestronglyMeasurable
  · intro ξ
    exact Eventually.of_forall fun x => by simp [cylinder]
  · exact integrable_const _
  · apply Eventually.of_forall
    intro x
    unfold cylinder OrdinateLagPhase.phase
    fun_prop

/-- A dense frequency check suffices for each projection, without a
moment assumption on the target law. -/
theorem dyadicFourier_of_dense (Q : ProbabilityMeasure Path) {d : ℕ} (r : Fin d → ℤ)
    (D : Set (Fin d → ℝ)) (hD : Dense D)
    (h : ∀ ξ ∈ D, Tendsto (fun T => dyadicFourier T r ξ) atTop
      (𝓝 (fourier (Q : Measure Path) r ξ))) (ξ : Fin d → ℝ) :
    Tendsto (fun T => dyadicFourier T r ξ) atTop (𝓝 (fourier (Q : Measure Path) r ξ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε / 3 := by positivity
  let φ := fun u : Fin d → ℝ => fourier (Q : Measure Path) r u
  have hc : Continuous φ := continuous_fourier_frequency Q r
  obtain ⟨δ, hδ, hδ'⟩ := (Metric.continuousAt_iff.mp (hc.continuousAt (x := ξ))) _ he
  let K := 5 * ∑ i, ((r i).natAbs : ℝ)
  have hp : 0 < K + 1 := by dsimp [K]; positivity
  obtain ⟨η, hη, hxy⟩ := (Metric.mem_closure_iff.mp (hD ξ)) _ (lt_min hδ (div_pos he hp))
  have ht : dist (φ η) (φ ξ) < ε / 3 := hδ' (by
    rw [dist_comm]
    exact hxy.trans_le (min_le_left _ _))
  have hk : K * dist ξ η < ε / 3 := by
    have hz := (lt_div_iff₀ hp).mp (hxy.trans_le (min_le_right _ _))
    nlinarith only [hz, dist_nonneg (x := ξ) (y := η)]
  filter_upwards [eventually_dyadicFourier_lipschitz r,
    (Metric.tendsto_nhds.mp (h η hη)) _ he] with T hl hT
  have hl' := (hl ξ η).trans_lt hk
  change dist (dyadicFourier T r η) (φ η) < ε / 3 at hT
  change dist (dyadicFourier T r ξ) (φ ξ) < ε
  linarith only [hl', hT, ht, dist_triangle (dyadicFourier T r ξ) (dyadicFourier T r η) (φ ξ),
    dist_triangle (dyadicFourier T r η) (φ η) (φ ξ)]

/-- One fixed prime and only rational frequencies characterize weak
convergence on the entire signed path. This is an equivalence for any
specified target, without assuming a sine-Palm evaluation. -/
theorem dyadic_unfolded_iff_single_prime_rational_mellin (p : Nat.Primes)
    (Q : ProbabilityMeasure Path) :
    Tendsto (fun T : ℝ => (law (Ncount 0 T) (count T)).map
      (continuous_anchor (unfoldingScale T)).measurable.aemeasurable) atTop (𝓝 Q) ↔
    ∀ d (r : Fin (d + 1) → ℤ) (q : Fin (d + 1) → ℚ),
      Tendsto (fun T => singlePrimeTest p T r (fun i => (q i : ℝ))) atTop
        (𝓝 (JointMellin.transform ((Q : Measure Path).map JointMellin.expPath) r
          (fun i => JointMellin.unitLine (q i : ℝ)))) := by
  rw [path_tendsto_iff_fourier]
  simp only [ProbabilityMeasure.toMeasure_map, ← dyadicFourier_eq, expPath_mellin_eq_fourier]
  constructor
  · intro h d r q
    apply (singlePrimeTest_tendsto_iff p r (fun _ i => (q i : ℝ)) _).2
    exact h d r (WithLp.toLp 2 (fun i => (q i : ℝ)))
  · intro h d r ξ
    let liftQ : (Fin (d + 1) → ℚ) → Fin (d + 1) → ℝ := fun q i => q i
    have hd : DenseRange liftQ :=
      DenseRange.piMap (f := fun _ : Fin (d + 1) => ((↑) : ℚ → ℝ)) (fun _ => Rat.denseRange_cast)
    apply dyadicFourier_of_dense Q r (Set.range liftQ) hd
    rintro _ ⟨q, rfl⟩
    exact (singlePrimeTest_tendsto_iff p r (fun _ => liftQ q) _).1 (h d r q)

/-- The same countable tests characterize two-sided gap convergence.
The sample of gap roots may be displaced forward by o(count T). -/
theorem dyadic_gap_iff_single_prime_rational_mellin (p : Nat.Primes)
    (k : ℝ → ℕ) (hk : Tendsto (fun T => (k T : ℝ) / count T) atTop (𝓝 0))
    (Q : ProbabilityMeasure Path) :
    Tendsto (fun T => UniformLabels.law (count T) (fun j r =>
      unfoldingScale T * (ordinates (Ncount 0 T + k T + j) (r + 1) -
        ordinates (Ncount 0 T + k T + j) r))) atTop (𝓝 Q) ↔
    ∀ d (r : Fin (d + 1) → ℤ) (q : Fin (d + 1) → ℚ),
      Tendsto (fun T => singlePrimeTest p T r (fun i => (q i : ℝ))) atTop
        (𝓝 (JointMellin.transform
          ((Q.map ThreePrimeFirstGap.continuous_gapPrimitive.measurable.aemeasurable :
            Measure Path).map JointMellin.expPath) r
              (fun i => JointMellin.unitLine (q i : ℝ)))) := by
  rw [moving_root_gap_law_iff (fun T => Ncount 0 T) count k unfoldingScale Q count_atTop hk,
    gap_law_iff_anchored (fun T => law (Ncount 0 T) (count T)) unfoldingScale Q]
  exact dyadic_unfolded_iff_single_prime_rational_mellin p _

/--
info: 'RiemannResearch.Analysis.ActualOrdinatePath.singlePrimeAverage_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms singlePrimeAverage_eq

/--
info: 'RiemannResearch.Analysis.ActualOrdinatePath.singlePrimeTest_error'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms singlePrimeTest_error

/--
info: 'RiemannResearch.Analysis.ActualOrdinatePath.singlePrimeTest_tendsto_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms singlePrimeTest_tendsto_iff

/--
info: 'RiemannResearch.Analysis.ActualOrdinatePath.dyadic_unfolded_iff_single_prime_rational_mellin'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_unfolded_iff_single_prime_rational_mellin

/--
info: 'RiemannResearch.Analysis.ActualOrdinatePath.dyadic_gap_iff_single_prime_rational_mellin'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_gap_iff_single_prime_rational_mellin

end RiemannResearch.Analysis.ActualOrdinatePath
