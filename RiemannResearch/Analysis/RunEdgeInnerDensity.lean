import RiemannResearch.Analysis.ActualGuthMaynardFixedStrip
import RiemannResearch.Analysis.ActualZeroTailLayerCake
import RiemannResearch.Analysis.ActualZeroTailReflection
import RiemannResearch.Analysis.FiniteStrictTail
import RiemannResearch.Analysis.ReflectedPassageMellinDetector
import RiemannResearch.Analysis.ReflectedPassageTilt
import RiemannResearch.Analysis.RunEdgeExceptionalPartition
import RiemannResearch.Analysis.RunEdgeWeightedDensity
import RiemannResearch.Analysis.RunEdgeQuadraticWindow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Truncated moments and a fixed-strip refinement

Guth and Maynard, New large value estimates for Dirichlet polynomials,
Theorem 1.2, https://doi.org/10.4007/annals.2026.203.2.6, supplies the
external hypothesis of the last two estimates. The finite layer-cake
identity is unconditional and keeps the subtracted endpoint mass.
-/

noncomputable section
open Filter Set Zeta23 MeasureTheory
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate

theorem inner_geometric_identity {T u b : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/2) :
    (∑ i : Copies T, if copyDisplacement T i ≤ u then
      Real.exp (b * copyDisplacement T i) else 0) =
      (Ncount 0 T : ℝ) - Real.exp (b*u)*strictTail T u +
        ∫ t in (0:ℝ)..u, strictTail T t * (b * Real.exp (b*t)) := by
  let f : ℝ → ℝ := fun t => Real.exp (b*t)
  have hsum : (∑ i : Copies T, if copyDisplacement T i ≤ u then
      Real.exp (b * copyDisplacement T i) else 0) =
      (Ncount 0 T : ℝ) - strictTail T 0 +
      badWeightedSum T 0 f - badWeightedSum T u f := by
    rw [← edge_copy_sum_one, strictTail_eq_realSum, badWeightedSum_eq_realSum,
      badWeightedSum_eq_realSum, realSum_eq_copies, realSum_eq_copies, realSum_eq_copies,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold copyDisplacement
    by_cases h : 0 < |i.1.1.re-1/2|
    · rw [if_pos h, if_pos h,sub_self,zero_add]
      rcases le_or_gt |i.1.1.re-1/2| u with hi | hi
      · rw [if_pos hi,if_neg (not_lt.mpr hi),sub_zero]
      · rw [if_neg hi.not_ge,if_pos hi,sub_self]
    · have hz := le_antisymm (not_lt.mp h) (abs_nonneg _)
      rw [hz]
      simp [hu,not_lt.mpr hu]
  have hi (a c : ℝ) : IntervalIntegrable
      (fun t => strictTail T t * (b * Real.exp (b*t))) volume a c :=
    FiniteStrictTail.intervalIntegrable_tail_mul _ _ _ (by fun_prop) _ _
  rw [hsum]
  unfold f
  rw [badExp_layerCake T 0 b (by norm_num), badExp_layerCake T u b hu',
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 u) (hi u (1/2)),
    mul_zero, Real.exp_zero]
  ring

theorem inner_le_of_weighted_tail {T u b K : ℝ} (hn : 0 < rows T)
    (hu : u ∈ Icc (0 : ℝ) (1 / 2)) (hb : 0 ≤ b)
    (hK : ∀ t ∈ Icc (0 : ℝ) u, strictTail T t * Real.exp (b * t) ≤ K) :
    edgePartition .decreasing (rows T) T b - exceptionalPartition T u b ≤
      (Ncount 0 T : ℝ) - Real.exp (b*u)*strictTail T u + b*u*K := by
  have hi : IntervalIntegrable
      (fun t => strictTail T t * (b * Real.exp (b*t))) volume 0 u :=
    FiniteStrictTail.intervalIntegrable_tail_mul _ _ _ (by fun_prop) _ _
  have hint : (∫ t in (0:ℝ)..u, strictTail T t * (b * Real.exp (b*t))) ≤
      ∫ _ in (0:ℝ)..u, b*K := by
    apply intervalIntegral.integral_mono_on hu.1 hi intervalIntegrable_const
    intro t ht
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hK t ht) hb
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  rw [edgePartition_split T u b, add_sub_cancel_left]
  have hle : (∫ t in (0:ℝ)..u, strictTail T t * (b * Real.exp (b*t))) ≤ b*u*K :=
    hint.trans_eq (by ring)
  refine le_trans ?_ ((le_of_eq (inner_geometric_identity (T := T) (b := b) hu.1 hu.2)).trans
    (add_le_add le_rfl hle))
  apply Finset.sum_le_sum
  intro i _
  unfold copyDisplacement
  split
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (passageDisplacement_le .decreasing hn _) hb)
  · exact le_rfl

/-- A count-only sufficient test for the outer weight. The endpoint
contribution is retained separately from the length of the outer strip. -/
theorem exceptionalPartition_le_of_weighted_tail {T u b K : ℝ} (hn : 0 < rows T)
    (hu : u ≤ 1 / 2) (hb : 0 ≤ b)
    (hK : ∀ t ∈ Icc u (1 / 2), strictTail T t * Real.exp (b * t) ≤ K) :
    exceptionalPartition T u b ≤ K * (1 + b * (1 / 2 - u)) := by
  have hi : IntervalIntegrable
      (fun t => strictTail T t * (b * Real.exp (b*t))) volume u (1/2) :=
    FiniteStrictTail.intervalIntegrable_tail_mul _ _ _ (by fun_prop) _ _
  have hint : (∫ t in u..(1/2), strictTail T t * (b * Real.exp (b*t))) ≤
      ∫ _ in u..(1/2), b*K := by
    apply intervalIntegral.integral_mono_on hu hi intervalIntegrable_const
    intro t ht
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hK t ht) hb
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  calc
    _ ≤ badWeightedSum T u (fun t => Real.exp (b*t)) := by
      rw [badWeightedSum_eq_realSum,realSum_eq_copies,exceptionalPartition]
      apply Finset.sum_le_sum
      intro i _
      split
      · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (passageDisplacement_le .decreasing hn _) hb)
      · exact le_rfl
    _ ≤ _ := by
      rw [badExp_layerCake T u b hu]
      linarith only [hK u ⟨le_rfl,hu⟩,hint]

/-- The weighted density has its largest exponent at the right endpoint
when the slope is at least four. -/
theorem guthMaynard_inner_slope {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) :
    guthMaynardExponent (1/2+t) - guthMaynardExponent (1/2+u) ≤ 4*(u-t) := by
  rw [guthMaynardExponent_difference (x := 1/2+t) (y := 1/2+u) (by linarith) (by linarith)]
  have hd : 30 ≤ (3+5*(1/2+t))*(3+5*(1/2+u)) := by
    nlinarith only [ht,htu,mul_nonneg ht (ht.trans htu)]
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0:ℝ)<30) hd)).mpr
  linarith only [mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr htu)]

/-- Conditional on the fixed-abscissa Guth–Maynard provider. The power
allowance is fixed before choosing the moving width and tilt. -/
theorem eventually_inner_of_guthMaynard (hG : GuthMaynardDensityHypothesis)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ u ∈ Icc (0 : ℝ) (1 / 2),
      ∀ b : ℝ, 4 * Real.log (Ncount 0 T) ≤ b →
        edgePartition .decreasing (rows T) T b - exceptionalPartition T u b ≤
          (Ncount 0 T : ℝ) - Real.exp (b*u)*strictTail T u +
            b*u*(C*Real.exp ((guthMaynardExponent (1/2+u)+ε)*Real.log (Ncount 0 T)+b*u)) := by
  obtain ⟨D,hD,h⟩ := uniform_guthMaynard_count hG hε
  refine ⟨2*D,by positivity,?_⟩
  filter_upwards [h,eventually_edge_log_count,eventually_gt_atTop (0:ℝ),
    cubic_schedule_limits.rows_atTop.eventually_gt_atTop 0] with T hT hc ht0 hn u hu b hb
  let y := Real.log (Ncount 0 T)
  have hy : 0 < y := Real.log_pos hc.1
  have hb0 : 0 ≤ b := (show 0 ≤ 4*y by positivity).trans hb
  apply inner_le_of_weighted_tail hn hu hb0
  intro t ht
  have hσ : 1/2+t ∈ Icc (1/2:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2,hu.2]⟩
  have hg : 0 ≤ guthMaynardExponent (1/2+t)+ε := by
    unfold guthMaynardExponent
    exact add_nonneg (div_nonneg (by linarith [hσ.2]) (by linarith [hσ.1])) hε.le
  have hx : Real.log T * (guthMaynardExponent (1/2+t)+ε) + b*t ≤
      (guthMaynardExponent (1/2+u)+ε)*y + b*u := by
    change 4*y ≤ b at hb
    have hly : Real.log T ≤ y := hc.2.1
    linarith only [mul_le_mul_of_nonneg_right hly hg,
      mul_le_mul_of_nonneg_right (guthMaynard_inner_slope ht.1 ht.2) hy.le,
      mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr ht.2)]
  calc
    _ ≤ 2*(D*T^(guthMaynardExponent (1/2+t)+ε))*Real.exp (b*t) :=
      mul_le_mul_of_nonneg_right ((strictTail_le_twice_inclusive T t ht.1).trans
        (mul_le_mul_of_nonneg_left (hT _ hσ) (by norm_num))) (Real.exp_pos _).le
    _ = 2*D*Real.exp (Real.log T*(guthMaynardExponent (1/2+t)+ε)+b*t) := by
      rw [Real.rpow_def_of_pos ht0,Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) (by positivity)

/-- A strict exponent gap suffices. Uniformization occurred before this
specialization, with no conversion of a fixed epsilon into a moving one. -/
theorem inner_quadratic_of_guthMaynard (hG : GuthMaynardDensityHypothesis)
    {u k : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 2)) (hk : 4 ≤ k)
    (hgap : guthMaynardExponent (1/2+u) + k*u < 2) :
    Tendsto (fun T : ℝ =>
      (edgePartition .decreasing (rows T) T (k*Real.log (Ncount 0 T)) -
        exceptionalPartition T u (k*Real.log (Ncount 0 T))) / (Ncount 0 T : ℝ)^2)
      atTop (𝓝 0) := by
  let y := fun T : ℝ => Real.log (Ncount 0 T)
  let c := (2 - (guthMaynardExponent (1/2+u)+k*u))/2
  have hc : 0 < c := by unfold c; linarith
  obtain ⟨C,hC,h⟩ := eventually_inner_of_guthMaynard hG hc
  have hy : Tendsto y atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [eventually_edge_log_count, Real.tendsto_log_atTop.eventually_ge_atTop a]
      with T ht hL
    exact hL.trans ht.2.1
  have hl : Tendsto (fun T => y T * Real.exp (-c*y T)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_one] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc).comp hy
  have h0 : Tendsto (fun T => Real.exp (-y T)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (show Tendsto (fun T => -y T) atTop atBot from
      tendsto_atBot.2 fun a => by
        filter_upwards [hy.eventually_ge_atTop (-a)] with T ht
        change -y T ≤ a
        linarith)
  have hlim := h0.add (hl.const_mul (k*u*C))
  rw [mul_zero,add_zero] at hlim
  apply squeeze_zero' _ _ hlim
  · filter_upwards with T
    exact div_nonneg (sub_nonneg.mpr (exceptionalPartition_le_edgePartition _ _ _)) (sq_nonneg _)
  filter_upwards [eventually_edge_log_count,h] with T ht hT
  have hn := zero_lt_one.trans ht.1
  have hb := mul_le_mul_of_nonneg_right hk (Real.log_pos ht.1).le
  have hupper := hT u hu _ hb
  have hp := mul_nonneg (Real.exp_pos (k*y T*u)).le (strictTail_nonneg T u)
  apply (div_le_div_of_nonneg_right (hupper.trans (add_le_add (sub_le_self _ hp) le_rfl))
    (sq_nonneg _)).trans_eq
  have he : (Ncount 0 T : ℝ)^2 = Real.exp (2*y T) := by
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.exp_nat_mul]
    exact congrArg (fun x : ℝ => x^2) (Real.exp_log hn).symm
  have hx : (guthMaynardExponent (1/2+u)+c)*y T+k*y T*u-2*y T = -c*y T := by
    unfold c
    ring
  change ((Ncount 0 T : ℝ) + k*y T*u*(C*Real.exp
    ((guthMaynardExponent (1/2+u)+c)*y T+k*y T*u))) / _ =
    Real.exp (-y T) + k*u*C*(y T*Real.exp (-c*y T))
  rw [he, add_div, show (Ncount 0 T : ℝ) = Real.exp (y T) from (Real.exp_log hn).symm,
    ← Real.exp_sub, show y T - 2*y T = -y T by ring, ← hx, Real.exp_sub]
  ring

#print axioms inner_quadratic_of_guthMaynard
#print axioms exceptionalPartition_le_of_weighted_tail
#print axioms inner_geometric_identity
#print axioms inner_le_of_weighted_tail
#print axioms eventually_inner_of_guthMaynard

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
