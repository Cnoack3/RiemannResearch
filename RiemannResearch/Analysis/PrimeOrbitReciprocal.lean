import RiemannResearch.Analysis.PrimeOrbitResponse
import RiemannResearch.Analysis.HilbertNuclearDiagonalBound
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import Mathlib.Tactic

/-! # The reciprocal ordinate obstruction for trace-class models

A bounded covariance cannot itself have unbounded ordinates as eigenvalues.
There is a second obstruction even if one proposes to invert the operator.
The positive reciprocals of a full occurrence spectrum cost too much trace.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators InnerProductSpace ENNReal
namespace RiemannResearch.Analysis.HilbertNuclear
open ActualZeroOrdinate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The test family may change with the height. Only its first N(T) vectors
are tested. No assumption on zeta real parts or simplicity is involved. -/
theorem no_reciprocal_prefix {D : H →L[ℂ] H} {C : ℝ} (hC : 0 ≤ C)
    (hD : traceNorm D ≤ ENNReal.ofReal C) :
    ∀ᶠ T : ℝ in atTop, ∀ v : ℕ → H, Orthonormal ℂ v →
      ¬ ∀ j < Ncount 0 T, 1 ≤ T * (⟪v j, D (v j)⟫_ℂ).re := by
  let c := 1 / (4 * Real.pi)
  have hc : 0 < c := by unfold c; positivity
  have hs : c < 1 / (2 * Real.pi) := by
    unfold c
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith [Real.pi_pos])
  filter_upwards [eventually_count_ge_log_of_lt hs, eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (C / c))] with T hn ht hl v hv hm
  let s := Finset.range (Ncount 0 T)
  have hsum : (∑ j ∈ s, (⟪v j, D (v j)⟫_ℂ).re) ≤ C :=
    (ENNReal.ofReal_le_ofReal_iff hC).mp ((finite_diagonal_le_traceNorm v hv s D).trans hD)
  have hx : (Ncount 0 T : ℝ) ≤ T * C := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum ht.le)
    rw [Finset.mul_sum]
    have h1 := Finset.sum_le_sum (s := s) (fun j hj => hm j (Finset.mem_range.mp hj))
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, s, Finset.card_range] using h1
  have hy := mul_lt_mul_of_pos_left ((div_lt_iff₀ hc).mp hl) ht
  rw [show T * (Real.log T * c) = c * T * Real.log T by ring] at hy
  exact (hn.trans hx).not_gt hy

end RiemannResearch.Analysis.HilbertNuclear

namespace RiemannResearch.Analysis.PrimeOrbitCovariance
open ActualZeroOrdinate HilbertNuclear CompactGaugeOrbitLaw

theorem haar_no_reciprocal_ordinates (h : HilbertSpace) :
    ∀ᶠ T : ℝ in atTop, ∀ v : ℕ → HilbertSpace, Orthonormal ℂ v →
      ¬ ∀ j < Ncount 0 T, 1 ≤ T * (⟪v j, haarOp h (v j)⟫_ℂ).re := by
  have hu : Summable (fun j => ‖axis h j‖^2) := by
    have he (j : Index) : ‖axis h j‖ = ‖h j‖ := lp.norm_single (by norm_num) _ _
    simpa only [he] using (SampledGauge.summable_norm_sq h)
  exact no_reciprocal_prefix (Real.sqrt_nonneg _)
    (traceNorm_cross_le _ _ hu hu (haar_expansion h))

end RiemannResearch.Analysis.PrimeOrbitCovariance
