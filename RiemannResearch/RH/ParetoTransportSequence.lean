import RiemannResearch.RH.ParetoTransportRate
import Mathlib.Analysis.Asymptotics.Lemmas

/-! # The Pareto Wasserstein distance along unbounded heights

The scale in the GUE site's absolute transport test is the reciprocal square
root of the number of positive zero occurrences through each height. We express
the test as an actual little-o comparison on sequences. The equivalence uses
the positive horizontal cost of the full zero prefix, including multiplicities.
No bulk-limit or density hypothesis is used.
-/
noncomputable section
open Filter Zeta23 Asymptotics
open scoped Topology
namespace RiemannResearch.RH.Pareto.ReflectedTransport
open RiemannResearch.Analysis

/-- The count-scaled distance tends to zero on any given divergent sequence
if and only if every actual nontrivial zero lies on the critical line. -/
theorem scaled_actualWasserstein_tendsto_iff_RH (T : ℕ → ℝ)
    (hT : Tendsto T atTop atTop) :
    Tendsto (fun j => Real.sqrt (Ncount 0 (T j) : ℝ) * actualWasserstein (T j))
      atTop (𝓝 0) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply cofinal_scaled_actualWasserstein_small_iff_RH.mp
    intro ε hε B
    have hg := (hT.eventually_ge_atTop B).and (h.eventually (gt_mem_nhds hε))
    obtain ⟨j, hj, hs⟩ := hg.exists
    exact ⟨T j, hj, hs⟩
  · intro h
    have hh (j : ℕ) : actualWasserstein (T j) = 0 := by
      simp [actualWasserstein, ActualParetoTransport.cumulativeCost_eq_zero_of_RH h]
    simpa only [hh, mul_zero] using
      (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ)))

/-- Literal sequence version of the absolute arithmetic precision target.
The comparison function is N(T_j)^(-1/2); every sequence tending to infinity
can be used, without requiring it to be monotone. -/
theorem actualWasserstein_isLittleO_iff_RH (T : ℕ → ℝ)
    (hT : Tendsto T atTop atTop) :
    ((fun j => actualWasserstein (T j)) =o[atTop]
      (fun j => (Real.sqrt (Ncount 0 (T j) : ℝ))⁻¹)) ↔ RiemannHypothesis := by
  have hn := hT.eventually ActualZeroOrdinate.eventually_count_pos
  have hgf : ∀ᶠ j in atTop, (Real.sqrt (Ncount 0 (T j) : ℝ))⁻¹ = 0 →
      actualWasserstein (T j) = 0 := by
    filter_upwards [hn] with j hj
    have hc : 0 < (Ncount 0 (T j) : ℝ) := by exact_mod_cast hj
    exact fun h => ((inv_ne_zero (Real.sqrt_pos.mpr hc).ne') h).elim
  rw [Asymptotics.isLittleO_iff_tendsto' hgf]
  simpa only [div_inv_eq_mul, mul_comm] using scaled_actualWasserstein_tendsto_iff_RH T hT

/-- Existence of one unbounded sequence reaching the little-o scale is
already equivalent to RH. -/
theorem exists_actualWasserstein_isLittleO_iff_RH :
    (∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧
      (fun j => actualWasserstein (T j)) =o[atTop]
        (fun j => (Real.sqrt (Ncount 0 (T j) : ℝ))⁻¹)) ↔ RiemannHypothesis := by
  constructor
  · rintro ⟨T, hT, h⟩
    exact (actualWasserstein_isLittleO_iff_RH T hT).mp h
  · intro h
    refine ⟨fun n => (n : ℝ), tendsto_natCast_atTop_atTop, ?_⟩
    exact (actualWasserstein_isLittleO_iff_RH _ tendsto_natCast_atTop_atTop).mpr h

end RiemannResearch.RH.Pareto.ReflectedTransport
end
