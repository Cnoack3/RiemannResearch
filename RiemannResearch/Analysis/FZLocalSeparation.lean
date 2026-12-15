import RiemannResearch.Analysis.FZRecenteredJensen
import RiemannResearch.Analysis.FZJensenTube
import Mathlib.Tactic

/-!
# One occurrence at a small shifted level

This is a necessary condition on the precise ProductControl hypothesis.
It also applies to coincident ordinates and multiple zeros.
-/
noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate Metric

def circleCap (κ K : ℝ) := Real.exp ((K + 1) * (2 * κ))

theorem local_small_disk {T δ t h κ K A a : ℝ} (ht : 1 < T) (hh : 0 ≤ h)
    (hk : 1 ≤ κ) (hK : 0 ≤ K) (ha : 0 < a) (ha' : 3 * a < 1)
    (hcost : 36 * κ * circleCap κ K * a < 1)
    (hA : 1 ≤ A) (hsmall : Real.log A ≤ a / (2 * κ))
    (p : ProductControl T δ t h κ K A) (hs : 256 * (κ * (1 + Real.log A)) < Real.log T) :
    diskCount T (center T t a) (3 * a / Real.log T) < 2 := by
  let r := κ * (1 + Real.log A)
  have hL := Real.log_pos ht
  have hk' := zero_lt_one.trans_le hk
  have hlog := Real.log_nonneg hA
  have hlog' : Real.log A ≤ 1 := hsmall.trans ((div_le_one (by positivity)).mpr (by linarith))
  have hr : κ ≤ r := by unfold r; nlinarith
  have hr' : r ≤ 2 * κ := by unfold r; nlinarith
  have h1 := hk.trans hr
  have hi := recentered_disk (t := t) ht h1 ha (by linarith)
  obtain ⟨hp, _⟩ := small_disk_test ht hh hk hA p hs
  obtain ⟨m, hm, hb, he⟩ := p hs
  have hf : AnalyticOnNhd ℂ riemannZeta (closedBall (center T t r) (6 * (r / Real.log T))) :=
    fun w hw => analyticAt_riemannZeta (by rintro rfl; exact hp hw)
  have hM : 1 ≤ circleCap κ K := Real.one_le_exp_iff.mpr (by positivity)
  refine recentered_count_lt_two ht hk' ha ha' hM hcost (fun h => hp (hi h)) (hm.mono hi)
    (recentered_lower hk ha (by linarith) hA hsmall ?_) ?_
  · have hu : (center T t a).re - 1 / 2 = a / Real.log T := by simp [center]
    have hl := he (center T t a) (by simpa [center] using hh)
      (by rw [hu]; positivity) (by
        rw [hu]
        exact le_max_of_le_right (div_le_div_of_nonneg_right (by linarith : a ≤ r) hL.le))
    rwa [hu, mul_div_cancel₀ _ hL.ne'] at hl
  intro v hv
  refine (maximum_on_disk (by positivity) (hf.mul hm) hb v (hi (sphere_subset_closedBall hv))).trans ?_
  change A * Real.exp (K * r) ≤ Real.exp ((K + 1) * (2 * κ))
  rw [← Real.exp_log (zero_lt_one.trans_le hA), ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left hr' hK]

theorem small_tube_mem {T δ t h κ K A a : ℝ} (ht : 1 < T)
    (hk : 1 ≤ κ) (ha : 0 < a) (hw : a / Real.log T ≤ h)
    (hA : 1 ≤ A) (hsmall : Real.log A ≤ a / (2 * κ))
    (p : ProductControl T δ t h κ K A) (hs : 256 * (κ * (1 + Real.log A)) < Real.log T)
    {u : ℂ} (hu : u ∈ cutoff T) (hi : InTube δ t (a / Real.log T) u) :
    dist u (center T t a) ≤ 3 * a / Real.log T := by
  have hk' := zero_lt_one.trans_le hk
  have hL := Real.log_pos ht
  have hd := product_zero_mark hk' (zero_lt_one.trans_le hA) p hs hu ⟨hi.1, hi.2.trans hw⟩
  have hx : |u.re - 1 / 2| ≤ a / Real.log T := by
    rw [le_div_iff₀ hL, mul_comm]
    rw [le_div_iff₀ (by positivity)] at hsmall
    linarith
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [center, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero]
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  have hq : |u.re - (1 / 2 + a / Real.log T)| ≤ 2 * (a / Real.log T) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [mul_div_assoc]
  linarith [hi.2]

theorem small_tube_unique {T δ t h κ K A a : ℝ} (ht : 1 < T)
    (hk : 1 ≤ κ) (hK : 0 ≤ K) (ha : 0 < a) (ha' : 3 * a < 1)
    (hw : a / Real.log T ≤ h) (hcost : 36 * κ * circleCap κ K * a < 1)
    (hA : 1 ≤ A) (hsmall : Real.log A ≤ a / (2 * κ))
    (p : ProductControl T δ t h κ K A) (hs : 256 * (κ * (1 + Real.log A)) < Real.log T)
    (i j : Copies T) (hi : InTube δ t (a / Real.log T) i.1.1)
    (hj : InTube δ t (a / Real.log T) j.1.1) : i = j := by
  classical
  have hL := Real.log_pos ht
  have hc := local_small_disk ht (le_trans (by positivity) hw) hk hK ha ha' hcost hA hsmall p hs
  have h1 := small_tube_mem ht hk ha hw hA hsmall p hs i.1.2 hi
  have h2 := small_tube_mem ht hk ha hw hA hsmall p hs j.1.2 hj
  by_contra hn
  rw [diskCount_eq] at hc
  let f (x : Copies T) := if dist x.1.1 (center T t a) ≤ 3 * a / Real.log T then (1:ℝ) else 0
  have hs' : ∑ x ∈ ({i, j} : Finset (Copies T)), f x ≤ ∑ x : Copies T, f x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => by
      unfold f; split <;> norm_num)
  have hq := lt_of_le_of_lt hs' hc
  rw [Finset.sum_pair hn] at hq
  norm_num [f, h1, h2] at hq

#print axioms small_tube_unique

end RiemannResearch.Analysis.FZInterval
