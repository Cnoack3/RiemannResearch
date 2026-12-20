import RiemannResearch.Analysis.FZDyadicEndpoint
import RiemannResearch.Analysis.FZDyadicFejer
import RiemannResearch.Analysis.OrdinateCollisionCertificate
import RiemannResearch.Analysis.FZCappedFejer
import RiemannResearch.Analysis.FZAnnularPairCuts
import Mathlib.Tactic

/-!
# A strictly positive dyadic loss below radius four

A third difference of the triangular integral compares the two sides
of r/4. Its oscillatory factor is the same sine that occurs to the
fourth power in dyadic loss. Young's inequality thus gives a lower
estimate using only radii at most one.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open MontgomeryPositiveGap MontgomeryPrimeTrace DyadicAnchoredSinePairs

private def wave (a v : ℝ) := a^2 * sincSquared a v

private theorem wave_mul (a v : ℝ) :
    wave a v * v^2 = 2 * (1 - Real.cos (a*v)) := by
  rw [show a*v = 2*(a*v/2) by ring,Real.cos_two_mul,
    show Real.cos (a*v/2)^2 = 1 - Real.sin (a*v/2)^2 by
      linarith only [Real.sin_sq_add_cos_sq (a*v/2)]]
  unfold wave sincSquared
  by_cases h : a*v/2 = 0
  · rw [h,Real.sin_zero]
    rcases mul_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right (by norm_num)) with ha|hv
    · norm_num [ha]
    · norm_num [hv]
  have ha : a ≠ 0 := by intro he; simp [he] at h
  have hv : v ≠ 0 := by intro he; simp [he] at h
  rw [Real.sinc_of_ne_zero h]
  field_simp
  <;> ring

private theorem fourth_mul (c v : ℝ) :
    lossKernel (4*c) v * v^2 = 16 * Real.sin (c*v)^4 := by
  rw [lossKernel,show 4*c*v/4 = c*v by ring]
  by_cases h : c*v = 0
  · simp [h]
  have hc := left_ne_zero_of_mul h
  have hv := right_ne_zero_of_mul h
  rw [Real.sinc_of_ne_zero h]
  field_simp
  ring

private theorem fourth_young (δ x : ℝ) :
    4*δ^3*x ≤ 3*δ^4 + x^4 := by
  linarith only [mul_nonneg (sq_nonneg (x-δ))
    (add_nonneg (sq_nonneg (x+δ)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg δ)))]

private theorem odd_wave (c h v : ℝ) :
    (wave (c+2*h) v - 2*wave (c+h) v + 2*wave (c-h) v - wave (c-2*h) v)*v^2 =
      4 * (-Real.sin (c*v)*Real.sin (h*v)) * (wave h v * v^2) := by
  simp only [sub_mul,add_mul,mul_assoc (2:ℝ) (wave (c+h) v),
    mul_assoc (2:ℝ) (wave (c-h) v),wave_mul,
    mul_assoc (2:ℝ) h v,Real.cos_add,Real.cos_sub,Real.sin_two_mul]
  ring

private theorem odd_bound (c h δ v : ℝ) (hd : 0 ≤ δ) :
    4*δ^3*(wave (c+2*h) v - 2*wave (c+h) v + 2*wave (c-h) v - wave (c-2*h) v) -
      12*δ^4*wave h v ≤ lossKernel (4*c) v := by
  by_cases hv : v = 0
  · subst v
    simp only [wave,sincSquared,mul_zero,zero_div,Real.sinc_zero,one_pow,mul_one,lossKernel_zero]
    linarith only [mul_nonneg (pow_nonneg hd 4) (sq_nonneg h)]
  apply (mul_le_mul_iff_left₀ (sq_pos_of_ne_zero hv)).mp
  rw [sub_mul,mul_assoc,odd_wave,mul_assoc (12*δ^4),fourth_mul]
  have hp : 0 ≤ wave h v * v^2 := by
    rw [wave_mul]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))
  have hb : wave h v * v^2 ≤ 4 := by
    rw [wave_mul]
    linarith only [Real.neg_one_le_cos (h*v)]
  have hs : (-Real.sin (c*v)*Real.sin (h*v))^4 ≤ Real.sin (c*v)^4 := by
    rw [mul_pow,show (-Real.sin (c*v))^4 = Real.sin (c*v)^4 by ring]
    exact mul_le_of_le_one_right (by positivity)
      (by simpa only [one_pow,← abs_pow,abs_of_nonneg (by positivity :
        0 ≤ Real.sin (h*v)^4)] using
          pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one (h*v)) 4)
  have hu := mul_le_mul_of_nonneg_right
    (fourth_young δ (-Real.sin (c*v)*Real.sin (h*v))) hp
  linarith only [hu,mul_le_mul_of_nonneg_right hs hp,
    mul_le_mul_of_nonneg_left hb (show 0 ≤ Real.sin (c*v)^4 by positivity)]

/-- The finite-height inequality holds for the indexed zeta ordinates,
including every equal-height pair. -/
theorem dyadic_third_difference {T : ℝ} (ht : 1 < T) (c h : ℝ)
    {δ : ℝ} (hd : 0 ≤ δ) :
    4*δ^3*(tentPower T (c+2*h) - 2*tentPower T (c+h) +
      2*tentPower T (c-h) - tentPower T (c-2*h)) -
      12*δ^4*tentPower T h ≤ dyadicLoss T (4*c) := by
  rw [dyadicLoss_eq]
  unfold tentPower fejerPairs pairMean
  simp only [← mul_div_assoc,← add_div,← sub_div,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine div_le_div_of_nonneg_right ?_ (mul_pos (zero_lt_one.trans ht) (scale_pos ht)).le
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact odd_bound c h δ _ hd

theorem tent_limit_closed (hRH : RiemannHypothesis) {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) :
    Tendsto (fun T => tentPower T r) atTop (𝓝 (r+r^3/3)) := by
  rcases hr.eq_or_lt with hr|hr
  · subst r
    simp [tentPower]
  exact tent_limit_le_one hRH hr hu

def interiorFloor (h : ℝ) := 4 * h^9 / (1 + h^2/3)^3

/-- A quantitative RH-only floor from a third difference contained in [0,1]. -/
theorem dyadic_interior_lower (hRH : RiemannHypothesis) {c h ε : ℝ}
    (hh : 0 < h) (hl : 2 * h ≤ c) (hu : c + 2 * h ≤ 1) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, interiorFloor h - ε ≤ dyadicLoss T (4*c) := by
  let δ := h^2/(1+h^2/3)
  have hd : 0 ≤ δ := by unfold δ; positivity
  have hw (r : ℝ) (h₁ : 0 ≤ r) (h₂ : r ≤ 1) := tent_limit_closed hRH h₁ h₂
  have h₁ := hw (c+2*h) (by linarith) hu
  have h₂ := hw (c+h) (by linarith) (by linarith)
  have h₃ := hw (c-h) (by linarith) (by linarith)
  have h₄ := hw (c-2*h) (by linarith) (by linarith)
  have h₅ := hw h hh.le (by linarith)
  have hD := (((h₁.sub (h₂.const_mul 2)).add (h₃.const_mul 2)).sub h₄)
  have hD' : Tendsto (fun T => tentPower T (c+2*h) - 2*tentPower T (c+h) +
      2*tentPower T (c-h) - tentPower T (c-2*h)) atTop (𝓝 (4*h^3)) := by
    convert hD using 2
    ring
  have hv := (hD'.const_mul (4*δ^3)).sub (h₅.const_mul (12*δ^4))
  have hfloor : 4*δ^3*(4*h^3) - 12*δ^4*(h+h^3/3) = interiorFloor h := by
    unfold δ interiorFloor
    field_simp
    ring
  rw [hfloor] at hv
  filter_upwards [hv.eventually_const_le (sub_lt_self _ he),eventually_gt_atTop (1:ℝ)]
    with T hf ht
  exact hf.trans (dyadic_third_difference ht c h hd)

theorem dyadic_strictly_positive (hRH : RiemannHypothesis) {r : ℝ}
    (hr : 0 < r) (hr' : r < 4) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ T : ℝ in atTop, a ≤ dyadicLoss T r := by
  let h := min r (4-r)/8
  have hh : 0 < h := div_pos (lt_min hr (sub_pos.mpr hr')) (by norm_num)
  have hl : 2*h ≤ r/4 := by unfold h; linarith [min_le_left r (4-r)]
  have hu : r/4+2*h ≤ 1 := by unfold h; linarith [min_le_right r (4-r)]
  have hf : 0 < interiorFloor h := by unfold interiorFloor; positivity
  refine ⟨interiorFloor h/2,half_pos hf,?_⟩
  have h' := dyadic_interior_lower hRH hh hl hu (half_pos hf)
  rw [show 4*(r/4) = r by ring,show interiorFloor h - interiorFloor h/2 =
    interiorFloor h/2 by ring] at h'
  exact h'

/-- The numerical floor at two improves the chord on the entire first interval. -/
theorem dyadic_first_interval (hRH : RiemannHypothesis) {r ε : ℝ}
    (hr : 1 ≤ r) (hr' : r ≤ 2) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop,
      (2-r)^2*(r+4)/6 + (r-1)*(27/1882384) - ε ≤ dyadicLoss T r := by
  have h := dyadic_interior_lower (c:=1/2) hRH (by norm_num : (0:ℝ) < 1/4)
    (by norm_num) (by norm_num) (half_pos he)
  rw [show interiorFloor (1/4) = 27/1882384 by norm_num [interiorFloor],
    show (4:ℝ)*(1/2) = 2 by norm_num] at h
  filter_upwards [h,chord_lower hRH hr hr' (half_pos he)] with T hl hc
  linarith only [hc,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hr),
    mul_nonneg (sub_nonneg.mpr hr') he.le]

/-- info: 'RiemannResearch.Analysis.AnnularPairs.dyadic_first_interval' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_first_interval

/-- info: 'RiemannResearch.Analysis.AnnularPairs.dyadic_interior_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_interior_lower

/-- info: 'RiemannResearch.Analysis.AnnularPairs.dyadic_strictly_positive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_strictly_positive

end RiemannResearch.Analysis.AnnularPairs
