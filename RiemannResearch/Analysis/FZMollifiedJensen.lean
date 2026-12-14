import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Tactic

/-!
# A Jensen estimate for actual zeta occurrences

Implements the zero-count inequality needed in RH/FZEndpointEstimates.md §2.
We use Mathlib's Jensen theorem on the product with any analytic multiplier.
The inner disk may contain zeros on its boundary or extra multiplier zeros.
-/

noncomputable section
open Set Filter Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate
open Metric MeromorphicOn

def diskCount (T : ℝ) (z : ℂ) (r : ℝ) :=
  realSum T (fun u => if dist u z ≤ r then 1 else 0)

theorem diskCount_eq (T : ℝ) (z : ℂ) (r : ℝ) :
    diskCount T z r = ∑ i : Copies T, if dist i.1.1 z ≤ r then (1 : ℝ) else 0 :=
  realSum_eq_copies _ _

theorem order_finite {z : ℂ} {r : ℝ} (hr : 0 ≤ r) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall z r)) (hz : f z ≠ 0)
    {u : ℂ} (hu : u ∈ closedBall z r) : analyticOrderAt f u ≠ ⊤ := by
  have hm := mem_closedBall_self hr (x:=z)
  exact hf.analyticOrderAt_ne_top_of_isPreconnected
    (convex_closedBall z r).isPreconnected hm hu
    (by rw [(hf z hm).analyticOrderAt_eq_zero.mpr hz]; simp)

theorem divisor_nat {z : ℂ} {r : ℝ} (hr : 0 ≤ r) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall z r)) (hz : f z ≠ 0)
    {u : ℂ} (hu : u ∈ closedBall z r) :
    divisor f (closedBall z r) u = (analyticOrderNatAt f u : ℤ) := by
  have ho := order_finite hr hf hz hu
  rw [hf.divisor_apply hu,analyticOrderNatAt]
  generalize analyticOrderAt f u = n at ho ⊢
  induction n using ENat.recTopCoe <;> simp_all

theorem product_order {z : ℂ} {r : ℝ} (hr : 0 ≤ r) {m : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ riemannZeta (closedBall z r))
    (hm : AnalyticOnNhd ℂ m (closedBall z r))
    (hz : (riemannZeta * m) z ≠ 0) {u : ℂ} (hu : u ∈ closedBall z r) :
    divisor (riemannZeta * m) (closedBall z r) u =
      (zeroMult u : ℤ) + (analyticOrderNatAt m u : ℤ) := by
  have he := (mul_ne_zero_iff.mp (show riemannZeta z * m z ≠ 0 from hz))
  rw [divisor_nat (f:=riemannZeta * m) hr (hf.mul hm) hz hu,
    analyticOrderNatAt_mul (hf u hu) (hm u hu)
    (order_finite hr hf he.1 hu) (order_finite hr hm he.2 hu), Nat.cast_add]
  rfl

theorem diskCount_le_divisor {z : ℂ} {r : ℝ} (hr : 0 ≤ r) {m : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ riemannZeta (closedBall z r))
    (hm : AnalyticOnNhd ℂ m (closedBall z r))
    (hz : (riemannZeta * m) z ≠ 0) (T : ℝ) :
    diskCount T z r ≤ ((∑ᶠ u, divisor (riemannZeta * m) (closedBall z r) u : ℤ) : ℝ) := by
  classical
  let d := divisor (riemannZeta * m) (closedBall z r)
  have hs := d.finiteSupport (isCompact_closedBall z r)
  have hd (u : ℂ) : 0 ≤ d u := (hf.mul hm).divisor_nonneg u
  change diskCount T z r ≤ ((∑ᶠ u, d u : ℤ) : ℝ)
  rw [finsum_eq_sum_of_support_toFinset_subset _ hs
    (show hs.toFinset ⊆ cutoff T ∪ hs.toFinset from Finset.subset_union_right),Int.cast_sum]
  have hh : (∑ u ∈ cutoff T, (d u : ℝ)) ≤
      ∑ u ∈ cutoff T ∪ hs.toFinset, (d u : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun u _ _ => (by exact_mod_cast hd u))
  refine le_trans ?_ hh
  unfold diskCount realSum
  refine Finset.sum_le_sum fun u _ => ?_
  dsimp only
  split
  · rename_i hu
    rw [mul_one]
    unfold d
    rw [product_order hr hf hm hz (mem_closedBall.mpr hu)]
    push_cast
    exact le_add_of_nonneg_right (by positivity)
  · rw [mul_zero]
    exact (by exact_mod_cast hd u)

/-- No zero simplicity or zero separation assumption. -/
theorem diskCount_jensen {z : ℂ} {r R M : ℝ} (hr : 0 < r) (hrR : r < R)
    (hpole : (1 : ℂ) ∉ closedBall z R)
    {m : ℂ → ℂ} (hm : AnalyticOnNhd ℂ m (closedBall z R))
    (hz : (riemannZeta * m) z ≠ 0) (hM : 1 ≤ M)
    (hb : ∀ w ∈ sphere z R, ‖(riemannZeta * m) w‖ ≤ M) (T : ℝ) :
    diskCount T z r ≤ Real.log (M / ‖(riemannZeta * m) z‖) / Real.log (R / r) := by
  have hf : AnalyticOnNhd ℂ riemannZeta (closedBall z R) := fun w hw =>
    analyticAt_riemannZeta (by rintro rfl; exact hpole hw)
  have hR := hr.trans hrR
  have hi := closedBall_subset_closedBall (x:=z) hrR.le
  refine (diskCount_le_divisor hr.le (hf.mono hi) (hm.mono hi) hz T).trans ?_
  have h := AnalyticOnNhd.sum_divisor_le (f:=riemannZeta * m) (c:=z)
    (r:=r) (R:=R) (by simpa [abs_of_pos hr])
    (by simpa [abs_of_pos hr,abs_of_pos hR]) hM
    (by rw [abs_of_pos hR]; exact hf.mul hm) hz
    (by simpa [abs_of_pos hR] using hb)
  rw [abs_of_pos hr] at h
  exact h

#print axioms diskCount_jensen

end RiemannResearch.Analysis.FZInterval
