import RiemannResearch.Analysis.RunEdgeWeightedDensity
import RiemannResearch.Analysis.RunEdgeCoshContraction
import RiemannResearch.Analysis.RunEdgeExceptionalPartition
import RiemannResearch.Analysis.SharedPrimeArrayBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic partition budget and localization of the remaining weight

The full partition is subquadratic uniformly through a moving slope
strictly above four. At higher slopes the same estimate applies inside
a narrower strip determined by the curved Ingham exponent.
-/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate

/-- Sharp endpoint form of the moment comparison. All widths and tilts
share one height threshold. -/
theorem eventually_edgePartition_chord :
    ∀ᶠ T : ℝ in atTop, ∀ u ∈ Icc (0 : ℝ) (1 / 2), ∀ b : ℝ, 0 ≤ b →
      let y := Real.log (Ncount 0 T)
      edgePartition .decreasing (rows T) T b - exceptionalPartition T u b ≤
        Real.exp ((1-edgeRate u)*y +
          max (edgeSlope u*y*u) (b*edgeCoshCap (rows T) u) + 4*Real.log (Real.log T)) := by
  filter_upwards [eventually_ingham_edge_moment,
    cubic_schedule_limits.rows_atTop.eventually_gt_atTop 0]
    with T hT hn u hu b hb
  let y := Real.log (Ncount 0 T)
  let q := edgeSlope u*y
  let v := max (q*u) (b*edgeCoshCap (rows T) u)
  have hv : q*u ≤ v := le_max_left _ _
  have hB : b*edgeCoshCap (rows T) u ≤ v := le_max_right _ _
  rw [edgePartition_split T u b, add_sub_cancel_left]
  calc
    _ ≤ ∑ i : Copies T, Real.exp (v-q*u) * Real.exp (q*copyDisplacement T i) := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs with hi
      · rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h0 := abs_nonneg (i.1.1.re-1/2)
        unfold copyDisplacement
        rcases hu.1.eq_or_lt with h | h
        · have hd := passageDisplacement_le .decreasing hn i.1.1
          have hi0 := le_antisymm (hi.trans h.ge) h0
          rw [hi0] at hd ⊢
          linarith only [mul_le_mul_of_nonneg_left hd hb,hv]
        apply le_of_mul_le_mul_right _ h
        have hd := passageDisplacement_chord hn i.1.1 hi
        linarith only [mul_le_mul_of_nonneg_left hd hb, mul_le_mul_of_nonneg_right hB h0,
          mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hi)]
      · positivity
    _ ≤ Real.exp (v-q*u) *
        Real.exp ((1+edgeSlope u*u-edgeRate u)*y + 4*Real.log (Real.log T)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hT u hu) (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add]
      change Real.exp _ = Real.exp ((1-edgeRate u)*y + v + 4*Real.log (Real.log T))
      congr 1
      unfold q
      ring

/-- Inner strip, with an arbitrary moving boundary and arbitrary nonnegative tilt.
The exponential slope in the upper bound is the larger of the tangent slope
and the contracted tilt. -/
theorem eventually_edgePartition_inner :
    ∀ᶠ T : ℝ in atTop, ∀ u ∈ Icc (0 : ℝ) (1 / 2), ∀ b : ℝ, 0 ≤ b →
      let H := lastLog (rows T)
      let y := Real.log (Ncount 0 T)
      edgePartition .decreasing (rows T) T b - exceptionalPartition T u b ≤
        Real.exp ((1-edgeRate u)*y + max (edgeSlope u*y) (b*H/(H+1))*u +
          4*Real.log (Real.log T)) := by
  filter_upwards [eventually_edgePartition_chord,
    cubic_schedule_limits.rows_atTop.eventually_gt_atTop 0] with T ht hn u hu b hb
  let H := lastLog (rows T)
  let q := edgeSlope u*Real.log (Ncount 0 T)
  apply (ht u hu b hb).trans
  apply Real.exp_le_exp.mpr
  refine add_le_add (add_le_add le_rfl ?_) le_rfl
  apply max_le
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hu.1
  · calc
      b * edgeCoshCap (rows T) u ≤ b * (u*H/(H+1)) :=
        mul_le_mul_of_nonneg_left (edgeCoshCap_le hn hu.1 hu.2) hb
      _ = b*H/(H+1)*u := by ring
      _ ≤ max q (b*H/(H+1))*u := mul_le_mul_of_nonneg_right (le_max_right _ _) hu.1

/-- On the cubic schedule the contraction absorbs all logarithmic losses. -/
theorem eventually_edge_absorption :
    ∀ᶠ T : ℝ in atTop,
      16*Real.log (Real.log T)*(lastLog (rows T)+1) ≤ Real.log (Ncount 0 T) := by
  filter_upwards [eventually_edge_log_count, cubic_schedule_limits.rows_atTop.eventually_ge_atTop 3,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_gt_atTop 0,
    (loglog_power_over_log 2).eventually_lt_const (by norm_num : (0:ℝ)<1/32)]
    with T hc hn hx hL hsmall
  let n := rows T
  let X := Real.log (Real.log T)
  have hX : 1 ≤ X := hx
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hn3 : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < n := by change 3 ≤ n at hn; omega
  have hm : 0 < 3*n^3 := by positivity
  have hpow : (n:ℝ)^5 ≤ X := calc
    _ ≤ (X^(1/5:ℝ))^5 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le
      (Real.rpow_nonneg hX0 (1/5:ℝ))) _
    _ = X := by rw [← Real.rpow_natCast,← Real.rpow_mul hX0]; norm_num
  have hlast : lastLog n ≤ X := calc
    _ ≤ (dimension n (n^3) : ℝ) :=
      logCell_le_dimension (m := n^3) (⟨n-1,by omega⟩ : Fin n)
        (r := 3*n^3-1) (by omega)
    _ = 3*(n:ℝ)^4 := by simp only [dimension,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]; ring
    _ ≤ (n:ℝ)^5 := by
      linarith only [mul_le_mul_of_nonneg_right hn3 (show 0 ≤ (n:ℝ)^4 by positivity)]
    _ ≤ _ := hpow
  have hsm : X^2 < 1/32 * Real.log T := (div_lt_iff₀ hL).mp hsmall
  apply le_trans _ hc.2.1
  change 16*X*(lastLog n+1) ≤ _
  linarith only [hsm, mul_le_mul_of_nonneg_left hlast hX0, mul_le_mul_of_nonneg_left hX hX0]

/-- Uniform allowance under the curved frontier. The boundary equality
is included and the slack is explicit. -/
theorem eventually_edgePartition_localized :
    ∀ᶠ T : ℝ in atTop, ∀ u ∈ Icc (0 : ℝ) (1 / 2), ∀ b : ℝ, 0 ≤ b →
      let H := lastLog (rows T)
      let y := Real.log (Ncount 0 T)
      b*H*u ≤ ((1+edgeRate u)*(H+1)-1/2)*y →
      edgePartition .decreasing (rows T) T b - exceptionalPartition T u b ≤
        (Ncount 0 T : ℝ)^2 * Real.exp (-(y / (4*(H+1)))) := by
  filter_upwards [eventually_edgePartition_inner, eventually_edge_log_count,
    eventually_edge_absorption] with T hinner hc ha u hu b hb
  let H := lastLog (rows T)
  let y := Real.log (Ncount 0 T)
  let X := Real.log (Real.log T)
  have hH : 0 < H := lastLog_pos _
  have hy : 0 < y := Real.log_pos hc.1
  have hN := zero_lt_one.trans hc.1
  have hh : 0 < H+1 := by positivity
  have hsave : 4*X ≤ y/(4*(H+1)) := by
    apply (le_div_iff₀ (by positivity : 0 < 4*(H+1))).mpr
    change 16*X*(H+1) ≤ y at ha
    linarith only [ha]
  have hhalf : y/(2*(H+1)) ≤ y/2 :=
    div_le_div_of_nonneg_left hy.le (by norm_num) (by linarith)
  intro _ _ hcap
  have hv : max (edgeSlope u*y) (b*H/(H+1))*u ≤
      (1+edgeRate u)*y - y/(2*(H+1)) := by
    rcases le_total (b*H/(H+1)) (edgeSlope u*y) with h | h
    · rw [max_eq_left h]
      linarith only [mul_le_mul_of_nonneg_right (edgeSlope_intercept_le hu) hy.le,hhalf]
    · rw [max_eq_right h, div_mul_eq_mul_div]
      change b*H*u ≤ ((1+edgeRate u)*(H+1)-1/2)*y at hcap
      rw [show y / (2*(H+1)) = (y/2)/(H+1) by field_simp, le_sub_iff_add_le, ← add_div]
      apply (div_le_iff₀ hh).mpr
      linarith only [hcap]
  apply (hinner u hu b hb).trans
  have he : (Ncount 0 T : ℝ)^2 = Real.exp (2*y) := by
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hN]
  rw [he, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change (1-edgeRate u)*y + max (edgeSlope u*y) (b*H/(H+1))*u + 4*X ≤
    2*y + -(y/(4*(H+1)))
  have hd : y/(2*(H+1)) = 2*(y/(4*(H+1))) := by field_simp; norm_num
  linarith only [hv,hsave,hd]

theorem exceptionalPartition_le_edgePartition (T u b : ℝ) :
    exceptionalPartition T u b ≤ edgePartition .decreasing (rows T) T b := by
  unfold exceptionalPartition edgePartition
  apply Finset.sum_le_sum
  intro i _
  split
  · exact le_rfl
  · exact (Real.exp_pos _).le

theorem exceptionalPartition_half (T b : ℝ) :
    exceptionalPartition T (1/2) b = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  exact if_neg (not_lt.mpr (displacement_lt_half i.1.2).le)

/-- In particular the *whole* partition beats the quadratic threshold at
every tilt through the moving endpoint, including slope four. -/
theorem eventually_edgePartition_quadratic_window :
    ∀ᶠ T : ℝ in atTop, ∀ b : ℝ, 0 ≤ b →
      let H := lastLog (rows T)
      let y := Real.log (Ncount 0 T)
      b ≤ (4 + 3/H)*y →
      edgePartition .decreasing (rows T) T b ≤
        (Ncount 0 T : ℝ)^2 * Real.exp (-(y / (4*(H+1)))) := by
  filter_upwards [eventually_edgePartition_localized] with T h b hb
  let H := lastLog (rows T)
  let y := Real.log (Ncount 0 T)
  have hH : 0 < H := lastLog_pos _
  intro _ _ hcap
  have hp : b*H*(1/2) ≤ ((1+edgeRate (1/2))*(H+1)-1/2)*y := by
    change b ≤ (4 + 3/H)*y at hcap
    rw [show edgeRate (1/2) = 1 by norm_num [edgeRate]]
    calc
      _ ≤ (4+3/H)*y*H*(1/2) := by gcongr
      _ = _ := by field_simp; ring
  have hz := h (1/2) (by constructor <;> norm_num) b hb hp
  rw [exceptionalPartition_half, sub_zero] at hz
  exact hz

theorem eventually_exceptionalPartition_quadratic {ε : ℝ} (hε : 1 / 4 ≤ ε) :
    ∀ᶠ T : ℝ in atTop, ∀ δ : ℝ,
      exceptionalPartition T δ (Real.log (Ncount 0 T) / ε) ≤ (Ncount 0 T : ℝ)^2 := by
  filter_upwards [eventually_edgePartition_quadratic_window, eventually_edge_log_count]
    with T h hc δ
  let y := Real.log (Ncount 0 T)
  let H := lastLog (rows T)
  have hH : 0 < H := lastLog_pos _
  have hy : 0 < y := Real.log_pos hc.1
  have he : 0 < ε := by linarith
  have hb : y/ε ≤ (4+3/H)*y := by
    calc
      y/ε ≤ 4*y := (div_le_iff₀ he).mpr (by
        linarith only [mul_le_mul_of_nonneg_left hε hy.le])
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hy.le
  apply (exceptionalPartition_le_edgePartition _ _ _).trans
  apply (h _ (div_nonneg hy.le he.le) hb).trans
  exact mul_le_of_le_one_right (sq_nonneg _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

#print axioms eventually_edgePartition_chord
#print axioms eventually_edgePartition_inner
#print axioms eventually_edgePartition_localized
#print axioms eventually_edgePartition_quadratic_window
#print axioms eventually_exceptionalPartition_quadratic

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
