import RiemannResearch.Analysis.SingletonOverlap
import RiemannResearch.Analysis.SingletonProfile

/-! # One mean spacing, one restricted-support test

The analytic input is the single case of Montgomery's weighted formula
(1.5) in Carneiro et al., https://arxiv.org/abs/1406.5462. The formula
for arbitrary positive gaps and simplicity are not hypotheses.
-/
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.SingletonOverlap

open ActualZeroOrdinate ActualZeroWindowVariance OrdinateWindowVariance
open ActualZeroCollisionCertificate OrdinateCollisionCertificate
open MontgomeryPositiveGap MicroscopicCountTail ZeroDPPCorrelation PrimeCountingWindow

def ProfileLimit : Prop := Tendsto (reading test) atTop (𝓝 cost)

/-- Long gaps may be completely discarded before estimating the sum. -/
noncomputable def nearTest (x : ℝ) : ℝ := if |x| < 1 then test x else 0

theorem near_majorizes (x : ℝ) : max (1 - |x|) 0 ≤ nearTest x := by
  unfold nearTest
  split
  · exact triangle_majorized x
  · rename_i h
    exact max_le (sub_nonpos.mpr (le_of_not_gt h)) le_rfl

theorem near_le (x : ℝ) : nearTest x ≤ test x := by
  unfold nearTest
  split
  · exact le_rfl
  · exact (le_max_right _ _).trans (triangle_majorized x)

theorem near_upper {C : ℝ} (h : ReadingUpper test C) : ReadingUpper nearTest C := by
  intro B hB
  filter_upwards [h B hB, eventually_gt_atTop (1:ℝ)] with T hu ht
  have h0 := zero_lt_one.trans ht
  have hL : 0 < unfoldingScale T := div_pos (Real.log_pos ht) (by positivity)
  apply le_trans _ hu
  unfold reading
  apply div_le_div_of_nonneg_right _ (mul_pos h0 hL).le
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_left (near_le _) (by positivity)

/-- The original decimal needs only the local weighted upper estimate at
1.5935. Even the optimized value of the cost is unnecessary here. -/
theorem singleton_4065_of_local (h : ReadingUpper nearTest (3187 / 2000)) :
    4065 / 10000 ≤ liminf probability atTop := by
  exact le_trans (by norm_num) (singleton_liminf_of_upper near_majorizes h)

theorem singleton_exact_of_local (h : ReadingUpper nearTest cost) :
    2931844637388587077 / 4926796875000000000 ≤ liminf probability atTop := by
  apply le_trans _ (singleton_liminf_of_upper near_majorizes h)
  rw [cost_exact]
  norm_num

theorem singleton_exact_bound (h : ProfileLimit) :
    2931844637388587077 / 4926796875000000000 ≤ liminf probability atTop :=
  singleton_exact_of_local (near_upper (reading_upper_of_limit h))

theorem singleton_59508 (h : ProfileLimit) :
    595081289 / 1000000000 < liminf probability atTop := by
  exact lt_of_lt_of_le (by norm_num) (singleton_exact_bound h)

theorem singleton_4065 (h : ProfileLimit) :
    4065 / 10000 < liminf probability atTop := by
  exact lt_trans (by norm_num) (singleton_59508 h)

end RiemannResearch.Analysis.SingletonOverlap
