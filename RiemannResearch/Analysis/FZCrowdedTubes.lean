import RiemannResearch.Analysis.FZLocalSeparation
import RiemannResearch.Analysis.FZCoarseTube
import RiemannResearch.Analysis.FZThinWindow
import Mathlib.Tactic

/-!
# Crowded short tubes as a necessary test for the comparison

Within a tube of scaled half-width a / 2 count an occurrence if
there is a distinct core occurrence at scaled distance at most a / 2.
An occurrence is charged once irrespective of the number of neighbors.
-/
noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate Metric

def nearCore (T δ a : ℝ) (i : Copies T) : Prop :=
  |i.1.1.re - 1 / 2| ≤ δ ∧ ∃ j : Copies T, j ≠ i ∧ |j.1.1.re - 1 / 2| ≤ δ ∧
    |j.1.1.im - i.1.1.im| ≤ a / 2 / Real.log T

open scoped Classical in
def crowdedRow (T δ a t : ℝ) :=
  ∑ i : Copies T, if |i.1.1.im - t| ≤ a / 2 / Real.log T ∧ nearCore T δ a i then (1:ℝ) else 0

theorem crowded_le_mass {T δ a t h : ℝ} (ht : 1 < T)
    (ha : 0 < a) (hw : a / Real.log T ≤ h) :
    crowdedRow T δ a t ≤ tubeMass T 0 δ t h := by
  classical
  have hl := Real.log_pos ht
  unfold crowdedRow tubeMass
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · rename_i hi
    have hd := div_le_div_of_nonneg_right (show a / 2 ≤ a by linarith) hl.le
    have hu : InTube δ t h i.1.1 := ⟨hi.2.1, hi.1.trans (hd.trans hw)⟩
    rw [if_pos hu]
    simp [tilt]
  split <;> simp [tilt]

theorem small_crowded_zero {T δ t h κ K A a : ℝ} (ht : 1 < T)
    (hk : 1 ≤ κ) (hK : 0 ≤ K) (ha : 0 < a) (ha' : 3 * a < 1)
    (hw : a / Real.log T ≤ h) (hcost : 36 * κ * circleCap κ K * a < 1)
    (hA : 1 ≤ A) (hsmall : Real.log A ≤ a / (2 * κ))
    (p : ProductControl T δ t h κ K A) (hs : 256 * (κ * (1 + Real.log A)) < Real.log T) :
    crowdedRow T δ a t = 0 := by
  classical
  have hL := Real.log_pos ht
  refine Finset.sum_eq_zero fun i _ => if_neg ?_
  rintro ⟨hi, hd, j, hj, hx, hy⟩
  have hq : a / 2 / Real.log T + a / 2 / Real.log T = a / Real.log T := by ring
  have h1 : InTube δ t (a / Real.log T) i.1.1 := ⟨hd, hi.trans
    (div_le_div_of_nonneg_right (by linarith) hL.le)⟩
  have h2 : InTube δ t (a / Real.log T) j.1.1 := ⟨hx,
    (abs_sub_le _ i.1.1.im _).trans ((add_le_add hy hi).trans_eq hq)⟩
  exact hj (small_tube_unique ht hk hK ha ha' hw hcost hA hsmall p hs j i h2 h1)

theorem crowd_cost {κ a x A : ℝ} (hk : 1 ≤ κ) (ha : 0 < a) (ha' : 3 * a < 1)
    (hA : 1 ≤ A) (he : Real.exp (2 * Real.log A) = 1 + x) (hlarge : a / (2 * κ) < Real.log A) :
    κ * (1 + Real.log A) ≤ (2 * κ * κ / a) * x := by
  have ht := Real.add_one_le_exp (2 * Real.log A)
  have hk0 := zero_lt_one.trans_le hk
  rw [div_lt_iff₀ (by positivity)] at hlarge
  have hx : a ≤ κ * x := by
    nlinarith [mul_le_mul_of_nonneg_left
      (show 2 * Real.log A ≤ x by linarith) hk0.le]
  have ht' : a * Real.log A ≤ κ * x := by
    have h0 := Real.log_nonneg hA
    have h1 : a ≤ κ := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h1 h0,
      mul_le_mul_of_nonneg_left (show Real.log A ≤ x by linarith) hk0.le]
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hx ht') hk0.le]

theorem crowded_product_bound {α κ K a : ℝ} (hα : 0 < α)
    (hk : 1 ≤ κ) (hK : 0 ≤ K) (hκ : 1 ≤ 2 * α * κ)
    (ha : 0 < a) (ha' : 3 * a < 1) (hw : 2 * α * a ≤ 1)
    (hcost : 36 * κ * circleCap κ K * a < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T δ t A x : ℝ, 4 ≤ T → 512 * κ < Real.log T →
      δ ≤ 1 / 256 → |t| ≤ T + 1 → halfWidth α T < 1 / 2 →
      1 ≤ A → Real.exp (2 * Real.log A) = 1 + x →
      ProductControl T δ t (halfWidth α T) κ K A →
      crowdedRow T δ a t ≤ C * x := by
  obtain ⟨D, hD, hd⟩ := uniform_tubeCost (show 0 ≤ K + 1 by positivity)
  have hk' := zero_lt_one.trans_le hk
  refine ⟨D * (2 * κ * κ / a), by positivity, ?_⟩
  intro T δ t A x hT hbig hδ hpos hv hA he hp
  have ht : 1 < T := by linarith
  have hl := Real.log_pos ht
  have hw' : a / Real.log T ≤ halfWidth α T := by
    unfold halfWidth
    rw [div_le_div_iff₀ hl (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hw hl.le]
  let r := κ * (1 + Real.log A)
  have hr : κ ≤ r := by unfold r; nlinarith [Real.log_nonneg hA]
  by_cases hsm : Real.log A ≤ a / (2 * κ)
  · have ha1 := hsm.trans ((div_le_one (by positivity)).mpr (by linarith))
    have hs : 256 * r < Real.log T := by unfold r; nlinarith
    have hx : 0 ≤ x := by linarith [Real.add_one_le_exp (2 * Real.log A), Real.log_nonneg hA]
    rw [small_crowded_zero ht hk hK ha ha' hw' hcost hA hsm hp hs]
    positivity
  have hh : halfWidth α T ≤ r / Real.log T := by
    unfold halfWidth
    have hα' : 0 < 2 * α := by positivity
    rw [show 1 / (2 * α * Real.log T) = (1 / (2 * α)) / Real.log T by ring]
    exact div_le_div_of_nonneg_right (((div_le_iff₀ hα').mpr (by linarith)).trans hr) hl.le
  refine (crowded_le_mass ht ha hw').trans ?_
  have hpay := crowd_cost hk ha ha' hA he (lt_of_not_ge hsm)
  have hut : tubeMass T 0 δ t (halfWidth α T) ≤ D * (r * Real.exp (0 * r)) := by
    refine hd hT le_rfl hpos hv (hk.trans hr) hh ?_
    by_cases hg : 256 * r < Real.log T
    · exact Or.inr (small_disk_test ht (by unfold halfWidth; positivity) hk hA hp hg)
    · exact Or.inl ⟨le_of_not_gt hg, by nlinarith⟩
  rw [zero_mul, Real.exp_zero, mul_one] at hut
  rw [mul_assoc D]
  exact hut.trans (mul_le_mul_of_nonneg_left hpay hD)

end RiemannResearch.Analysis.FZInterval
