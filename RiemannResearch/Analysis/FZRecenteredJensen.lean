import RiemannResearch.Analysis.FZProductControl
import RiemannResearch.Analysis.FZMollifiedJensen
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic

/-!
# A restriction on transferring a small shifted level

The error estimate at a zero constrains its horizontal position.
Recenter Jensen near the critical line. The linear lower bound there
cannot coexist with two zeros in a sufficiently small neighborhood.
All counts include analytic multiplicities.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate Metric

/-- Exact horizontal restriction from the old comparison, with no additive one. -/
theorem product_zero_mark {T δ t h κ K A : ℝ} (hk : 0 < κ) (hA : 0 < A)
    (p : ProductControl T δ t h κ K A) (hs : 256 * (κ * (1 + Real.log A)) < Real.log T)
    {u : ℂ} (hu : u ∈ cutoff T) (hw : InTube δ t h u) :
    Real.log T * |u.re - 1 / 2| ≤ κ * Real.log A := by
  obtain ⟨m, _, _, he⟩ := p hs
  have aux (v : ℂ) (hv : v ∈ cutoff T) (hy : |v.im - t| ≤ h)
      (hx : 0 ≤ v.re - 1 / 2) (hd : v.re - 1 / 2 ≤ δ) :
      Real.log T * (v.re - 1 / 2) ≤ κ * Real.log A := by
    have hb := he v hy hx (hd.trans (le_max_left _ _))
    simp only [Pi.mul_apply, (mem_cutoff.mp hv).1.1, zero_mul, zero_sub, norm_neg, norm_one] at hb
    rw [← Real.exp_log hA, ← Real.exp_add, Real.one_le_exp_iff] at hb
    have hh := (le_div_iff₀ hk).mp (show -Real.log A ≤ -(Real.log T * (v.re - 1 / 2)) / κ by
      linarith only [hb])
    linarith
  obtain ⟨hl, hr⟩ := abs_le.mp hw.1
  rcases le_total 0 (u.re - 1 / 2) with hp|hn
  · rw [abs_of_nonneg hp]
    exact aux u hu hw.2 hp hr
  have heq : (reflect u).re - 1 / 2 = -(u.re - 1 / 2) := by rw [reflect_re]; ring
  rw [abs_of_nonpos hn, ← heq]
  exact aux _ (reflect_mem hu) (by simpa [reflect_im] using hw.2)
    (by linarith) (by linarith)

/-- A lower bound just off the line and an upper bound on a unit scaled
circle exclude even a double zero in the much smaller inner disk. -/
theorem recentered_count_lt_two {T κ a M : ℝ} {w : ℂ} (ht : 1 < T)
    (hk : 0 < κ) (ha : 0 < a) (hsmall : 3 * a < 1) (hM : 1 ≤ M)
    (hcost : 36 * κ * M * a < 1)
    (hpole : (1 : ℂ) ∉ closedBall w (1 / Real.log T))
    {m : ℂ → ℂ} (hm : AnalyticOnNhd ℂ m (closedBall w (1 / Real.log T)))
    (hz : a / (4 * κ) ≤ ‖(riemannZeta * m) w‖)
    (hb : ∀ v ∈ sphere w (1 / Real.log T), ‖(riemannZeta * m) v‖ ≤ M) :
    diskCount T w (3 * a / Real.log T) < 2 := by
  have hL := Real.log_pos ht
  have hn : 0 < ‖(riemannZeta * m) w‖ := lt_of_lt_of_le (by positivity) hz
  have ht' := diskCount_jensen (r := 3 * a / Real.log T) (by positivity)
    (div_lt_div_of_pos_right hsmall hL) hpole hm (norm_pos_iff.mp hn) hM hb T
  refine ht'.trans_lt ?_
  rw [show 1 / Real.log T / (3 * a / Real.log T) = 1 / (3 * a) by field_simp]
  have hq : 1 < 1 / (3 * a) := (one_lt_div (by positivity)).mpr hsmall
  rw [div_lt_iff₀ (Real.log_pos hq), show (2:ℝ) = (↑(2:ℕ):ℝ) by norm_num, ← Real.log_pow]
  apply Real.log_lt_log (div_pos (zero_lt_one.trans_le hM) hn)
  rw [div_lt_iff₀ hn]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hz (sq_nonneg _))
  field_simp
  nlinarith [mul_lt_mul_of_pos_right hcost ha]

theorem recentered_lower {κ a A : ℝ} (hk : 1 ≤ κ) (ha : 0 < a) (ha' : a ≤ 1)
    (hA : 1 ≤ A) (hsmall : Real.log A ≤ a / (2 * κ)) {w : ℂ}
    (he : ‖w - 1‖ ≤ A * Real.exp (-a / κ)) : a / (4 * κ) ≤ ‖w‖ := by
  have hk' := zero_lt_one.trans_le hk
  have hA' := zero_lt_one.trans_le hA
  let x := a / (2 * κ)
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hb : A * Real.exp (-a / κ) ≤ Real.exp (-x) := by
    rw [← Real.exp_log hA', ← Real.exp_add, Real.exp_le_exp]
    unfold x
    rw [show -a / κ = -(a / (2 * κ)) - a / (2 * κ) by ring]
    linarith
  have hs : Real.exp (-x) ≤ 1 - x / 2 := by
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (by linarith))
    nlinarith
  have ht := norm_sub_norm_le (1:ℂ) w
  rw [norm_one, norm_sub_rev] at ht
  rw [show a / (4 * κ) = x / 2 by unfold x; ring]
  linarith

theorem recentered_disk {T t r a : ℝ} (ht : 1 < T) (hr : 1 ≤ r)
    (ha : 0 < a) (hsmall : a ≤ 1) :
    closedBall (center T t a) (1 / Real.log T) ⊆
      closedBall (center T t r) (6 * (r / Real.log T)) := by
  have hL := Real.log_pos ht
  have hd : dist (center T t a) (center T t r) ≤ r / Real.log T := by
    rw [dist_eq_norm, center, center, add_sub_add_right_eq_sub, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, add_sub_add_left_eq_sub, ← sub_div,
      abs_div, abs_of_pos hL]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hL.le
  intro v hv
  refine mem_closedBall.mpr ((dist_triangle v (center T t a) _).trans ?_)
  have hw := mem_closedBall.mp hv
  have hq := div_le_div_of_nonneg_right hr hL.le
  linarith [dist_nonneg (x := v) (y := center T t a)]

theorem maximum_on_disk {w : ℂ} {R M : ℝ} {f : ℂ → ℂ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall w R))
    (hM : ∀ v ∈ sphere w R, ‖f v‖ ≤ M) :
    ∀ v ∈ closedBall w R, ‖f v‖ ≤ M := by
  intro v hv
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_closedBall (x := w) (r := R))
  · exact ⟨hf.differentiableOn, by rw [isClosed_closedBall.closure_eq]; exact hf.continuousOn⟩
  · rw [frontier_closedBall w hR.ne']
    exact hM
  · exact subset_closure hv

#print axioms recentered_count_lt_two

end RiemannResearch.Analysis.FZInterval
