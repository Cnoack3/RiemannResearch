import RiemannResearch.Analysis.RunTightness
import RiemannResearch.Analysis.RunEdgeRate

/-!
# An arithmetic interpretation of a marked soft-edge decay rate

The least admissible exponent of the one-sided prime tail is attained.
It is the decay rate of the marked edge CDF with one occurrence as floor.
No convergence to the ordinary Tracy–Widom law is assumed in this identity.
-/

noncomputable section
open Filter Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.PrimeRuns
open ActualZeroOrdinate PrimePhasePassage PrimePhasePassage.SharedArray

/-- Defined solely by inequalities for finite prime sums. -/
def primeTailExponent : ℝ := sInf {b : ℝ | 0 ≤ b ∧ TightAbove b}

theorem least_tail_exponent :
    IsLeast {b : ℝ | 0 ≤ b ∧ TightAbove b} maximalDisplacement := by
  refine ⟨⟨maximalDisplacement_nonneg,
    (tightAbove_iff_strip maximalDisplacement_nonneg).mpr le_rfl⟩, ?_⟩
  intro b hb
  exact (tightAbove_iff_strip hb.1).mp hb.2

theorem primeTailExponent_eq : primeTailExponent = maximalDisplacement :=
  least_tail_exponent.csInf_eq

theorem primeTailExponent_zero_iff_RH :
    primeTailExponent = 0 ↔ RiemannHypothesis := by
  rw [primeTailExponent_eq, maximalDisplacement_eq_zero_iff_RH]

/-- Both row orders, arbitrary diverging row counts and every fixed level
give the same arithmetic exponent. The horizontal mark is essential. -/
theorem edge_rate_eq_prime_exponent (order : RowOrder) {n : ℝ → ℕ}
    (hn : Tendsto n atTop atTop) {u : ℝ → ℝ} (hu : Tendsto u atTop atTop) (s : ℝ) :
    Tendsto (fun T => flooredEdgeRate order (n T) T (u T * Real.log (Ncount 0 T)) s)
      atTop (𝓝 primeTailExponent) := by
  rw [primeTailExponent_eq]
  exact flooredEdgeRate_tendsto order hn hu s

/-- Whenever the event is occupied eventually, the floor disappears
exactly. Positivity suffices and the level may move. -/
theorem occupied_rate_eq_prime_exponent (order : RowOrder) {n : ℝ → ℕ}
    (hn : Tendsto n atTop atTop) {u : ℝ → ℝ} (hu : Tendsto u atTop atTop)
    {s : ℝ → ℝ} (hs : ∀ᶠ T : ℝ in atTop, s T ≤ passageEdgeThreshold (n T) 0)
    (hp : ∀ᶠ T : ℝ in atTop,
      0 < tiltedOriginCDF order (n T) T (u T * Real.log (Ncount 0 T)) (s T)) :
    Tendsto (fun T => -Real.log (tiltedOriginCDF order (n T) T
      (u T * Real.log (Ncount 0 T)) (s T)) / (u T * Real.log (Ncount 0 T)))
      atTop (𝓝 primeTailExponent) := by
  rw [primeTailExponent_eq]
  apply (flooredEdgeRate_tendsto_below_cap order hn hu hs).congr'
  filter_upwards [hn.eventually_gt_atTop 0, hs, hp] with T hnT hsT hpT
  rw [flooredEdgeRate, flooredEdgeCDF_eq_of_pos order hnT hsT hpT]

theorem edge_rate_zero_iff_RH (order : RowOrder) {n : ℝ → ℕ}
    (hn : Tendsto n atTop atTop) {u : ℝ → ℝ} (hu : Tendsto u atTop atTop) (s : ℝ) :
    Tendsto (fun T => flooredEdgeRate order (n T) T (u T * Real.log (Ncount 0 T)) s)
      atTop (𝓝 0) ↔ RiemannHypothesis := by
  have he := edge_rate_eq_prime_exponent order hn hu s
  constructor
  · intro h
    exact primeTailExponent_zero_iff_RH.mp (tendsto_nhds_unique he h)
  · intro h
    rwa [primeTailExponent_zero_iff_RH.mpr h] at he

#print axioms least_tail_exponent
#print axioms primeTailExponent_eq
#print axioms edge_rate_eq_prime_exponent
#print axioms occupied_rate_eq_prime_exponent
#print axioms edge_rate_zero_iff_RH

end RiemannResearch.Analysis.PrimeRuns
