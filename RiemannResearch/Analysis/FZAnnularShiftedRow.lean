import RiemannResearch.Analysis.FZAnnularTransfer
import RiemannResearch.Analysis.FZShiftedMollifierGain
import Mathlib.Tactic

/-!
# Express the entire replacement test on the shifted product

The signed difference removes all zeros introduced by the
multiplier. The test still requires an arithmetic estimate.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate Metric

def productRow (T c δ t h : ℝ) :=
  ∑ n ∈ horizontalGrid T δ, Real.exp (c * (|(n:ℝ)|+1)) *
    ((circleGain (riemannZeta * shiftPolynomial T) (center T t n) (1 / Real.log T + h) -
      circleGain (shiftPolynomial T) (center T t n) (1 / Real.log T + h)) / Real.log 2)

theorem annularRow_eq_productRow :
    ∀ᶠ T : ℝ in atTop, ∀ c δ t h : ℝ, 0 ≤ h → δ + 2 * (1 / Real.log T + h) < 1 / 2 →
      annularRow T c δ t h = productRow T c δ t h := by
  filter_upwards [shiftPolynomial_cancellation, eventually_gt_atTop (1:ℝ)] with T he ht
  intro c δ t h hh hδ
  have hl := Real.log_pos ht
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [he _ _ (by positivity) (grid_avoids_pole ht hδ hn)]

theorem annularExcess_eq_product {α : ℝ} (ha : 0 < α) (c : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ z : ℝ, ∀ m : ℕ, ∀ j : ℤ,
      annularExcess α c T z m j =
        max 0 (min (productRow T c (radiusCut 1 1 c T 0) (node α z j) (halfWidth α T))
          (Real.exp (thinMark c T)) - Real.exp (2 * Real.log (shiftedLevel α T z m j))) := by
  filter_upwards [annularRow_eq_productRow,
    (thinRadius_tendsto c).eventually_le_const (by norm_num : (0:ℝ) < 1 / 8),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (max 32 (16 / α)))] with T ht hδ hl
  have hL := (le_max_left _ _).trans_lt hl
  have hl' : 0 < Real.log T := by linarith
  have hq := (div_lt_iff₀ ha).mp ((le_max_right _ _).trans_lt hl)
  have hv : halfWidth α T < 1 / 32 := by
    rw [halfWidth, div_lt_iff₀ (by positivity)]
    linarith
  have hsmall : 1 / Real.log T < 1 / 32 := by rw [div_lt_iff₀ hl']; linarith
  intro z m j
  rw [annularExcess, ht _ _ _ _ (by unfold halfWidth; positivity) (by linarith)]

#print axioms annularExcess_eq_product

end RiemannResearch.Analysis.FZInterval
