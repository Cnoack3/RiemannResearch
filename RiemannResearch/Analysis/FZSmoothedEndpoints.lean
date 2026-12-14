import RiemannResearch.Analysis.FZEndpointBudget
import Mathlib.Tactic

/-!
# Two weighted endpoint estimates suffice for all absolutely continuous tests

The target is Ford–Zaharescu, https://arxiv.org/abs/math/0405459, Theorem 4.
This file keeps the complex smoothed count and the real sharp count separate.
See FZEndpointEstimates.md for a proposed analytic source of the two bounds.
-/
noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

/-- The real part of a smoothed, analytically continued step can be used for S. -/
def smoothSum (T : ℝ) (S : Copies T → ℝ) (y : ℝ) :=
  (∑ i, S i) - (Ncount 0 T : ℝ) * y

def softWeight (α c T z : ℝ) (i : Copies T) :=
  Real.exp (c * Real.log T * |i.1.1.re - 1/2|) /
    (1 + Real.log T * |Int.fract (point α T i - z + 1/2) - 1/2|)^2

def LocalMass (α c H : ℝ) : Prop :=
  ∀ᶠ T : ℝ in atTop, ∀ z ∈ Icc (0 : ℝ) 1, (∑ i, softWeight α c T z i) ≤ H*T

def SmoothMajorant (α c D K : ℝ) : Prop :=
  ∀ᶠ T : ℝ in atTop, ∀ y ∈ Icc (0 : ℝ) 1, ∃ S : Copies T → ℝ,
    |smoothSum T S y| ≤ D*T ∧ ∀ i : Copies T,
    |(if point α T i < y then (1 : ℝ) else 0) - S i| ≤
      K * (softWeight α c T 0 i + softWeight α c T y i)

/-- Exact signed remainder, keeping each occurrence before any absolute values. -/
theorem smooth_decomposition (α T y : ℝ) (S : Copies T → ℝ) :
    M α T y = (smoothSum T S y +
      ∑ i : Copies T, ((if point α T i < y then (1 : ℝ) else 0) - S i)) / T := by
  rw [M,smoothSum,starCount,Finset.sum_sub_distrib]
  ring

theorem log_of_bounded {α : ℝ} (h : BoundedStar α) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, starD α T ≤ C / Real.log T := by
  obtain ⟨B,hB,hb⟩ := h
  refine ⟨(2 * Real.pi + 1) * B,by positivity,?_⟩
  filter_upwards [hb,eventually_gt_atTop (1 : ℝ),
    star_factor.eventually_lt_const (show 2 * Real.pi < 2 * Real.pi + 1 by linarith)]
    with T ht hT hs
  rw [le_div_iff₀ (Real.log_pos hT),mul_comm,starD,← mul_assoc]
  exact mul_le_mul hs.le ht (star_nonneg α T) (by positivity)

theorem bounded_of_endpoints {α c H D K : ℝ} (hk : 0 ≤ K)
    (hm : LocalMass α c H) (hs : SmoothMajorant α c D K) : BoundedStar α := by
  let B := |D + K*(H+H)| + 1
  have hb : 0 < B := by unfold B; positivity
  refine ⟨B,hb,?_⟩
  filter_upwards [hm,hs,eventually_gt_atTop (0 : ℝ)] with T ht hS hT
  apply star_le hb.le
  intro y hy
  obtain ⟨S,hu,he⟩ := hS y hy
  have h : |starCount α T y - ∑ i, S i| ≤ K * (H*T + H*T) := by
    unfold starCount
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => he i)).trans ?_)
    rw [← Finset.mul_sum,Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add (ht 0 (left_mem_Icc.mpr zero_le_one))
      (ht y hy)) hk
  rw [M,abs_div,abs_of_pos hT,div_le_iff₀ hT]
  have hu' := abs_sub_le (starCount α T y) (∑ i, S i) ((Ncount 0 T : ℝ)*y)
  unfold smoothSum at hu
  have hr : D + K*(H+H) ≤ B := by
    unfold B
    linarith [le_abs_self (D + K*(H+H))]
  linarith [mul_le_mul_of_nonneg_right hr hT.le]

theorem hlawka_of_endpoints {α c H D K : ℝ} (hk : 0 ≤ K)
    (hm : LocalMass α c H) (hs : SmoothMajorant α c D K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, starD α T ≤ C / Real.log T :=
  log_of_bounded (bounded_of_endpoints hk hm hs)

theorem ac_of_endpoints {α c H D K : ℝ} (hα : 0 < α) (hk : 0 ≤ K)
    (hm : LocalMass α c H) (hs : SmoothMajorant α c D K)
    {G : ℝ → ℝ} (h : Profile α G)
    (hG : AbsolutelyContinuousOnInterval G 0 1) (h0 : G 0 = 0) (h1 : G 1 = 0)
    {f : ℝ → ℂ} (hf : AbsolutelyContinuousOnInterval f 0 1) (he : f 1 = f 0) :
    Tendsto (fun T => reading α T f) atTop
      (𝓝 (∫ x, (↑(deriv G x : ℝ) : ℂ) * f x ∂unitMeasure)) :=
  ac_complex hα h (bounded_of_endpoints hk hm hs) hG h0 h1 hf he

#print axioms hlawka_of_endpoints
#print axioms ac_of_endpoints

end RiemannResearch.Analysis.FZInterval
