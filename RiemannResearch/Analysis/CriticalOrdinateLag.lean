import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.ActualPrimeGapBlockCounts
import RiemannResearch.Analysis.ActualPrimeChronologicalJointLaw
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.DyadicZeroWassersteinLaws
import RiemannResearch.Analysis.OrdinateLagPhase
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Concentration of long spans of consecutive zero occurrences

The critical scale here is the lag in the ordered list with multiplicities.
We use the uniform cumulative Riemann–von Mangoldt remainder proved in
`DyadicZeroWassersteinLaws` and the exact boundary exchange in
`OrdinateLagPhase.lag_gap_sum_identity`. Bounding the count from above
bounds every span from below. The boundary terms then control the average
positive deviation with the same leading constant.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualZeroOrdinate
open ActualInfinitePrimeTorus DyadicZeroWasserstein

private theorem main_increment {T x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ T) :
    2 * Real.pi * (countMain y - countMain x) ≤ (y - x) * Real.log T := by
  let F := fun t => 2 * Real.pi * countMain t - t * Real.log T
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt F (2 * Real.pi * DyadicZeroWasserstein.slope t - 1 * Real.log T) t :=
    ((countMain_deriv ht).const_mul (2 * Real.pi)).sub ((hasDerivAt_id' t).mul_const _)
  have ha : AntitoneOn F (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · exact ((continuous_const.mul countMain_continuous).sub
        (continuous_id'.mul continuous_const)).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      exact (hd t ht.1).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht' : 0 < t := ht.1
      have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      have hlog := Real.log_le_log (show 0 < t / (2 * Real.pi) by positivity)
        ((div_le_self ht'.le hpi).trans ht.2.le)
      rw [(hd t ht').deriv, DyadicZeroWasserstein.slope, mul_div_cancel₀ _ (by positivity),
        one_mul]
      exact sub_nonpos.mpr hlog
  have h := ha ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩ hxy
  dsimp only [F] at h
  linarith only [h]

/-- All valid spans simultaneously, including blocks containing coincident
ordinates. Moving the left endpoint back by at most one avoids losing ties. -/
theorem eventually_all_span_lower :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ j d : ℕ, j + d < Ncount 0 T →
      2 * Real.pi * d ≤
        (cutoffOrdinate T (j + d) - cutoffOrdinate T j + C) * Real.log T := by
  obtain ⟨K, hK, h⟩ := eventually_uniform_countError
  refine ⟨1 + 4 * Real.pi * K, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with T he hT j d hjd
  have hj : j < Ncount 0 T := by omega
  let x := max 0 (cutoffOrdinate T j - 1)
  let y := cutoffOrdinate T (j + d)
  have hx : 0 ≤ x := le_max_left _ _
  have hxj : x < cutoffOrdinate T j :=
    max_lt (cutoffOrdinate_bounds hj).1 (sub_lt_self _ one_pos)
  have hxy : x ≤ y := hxj.le.trans (cutoffOrdinate_monotone T (Nat.le_add_right j d))
  have hy : y ≤ T := cutoffOrdinate_le _ _
  have hnx : Ncount 0 x ≤ j := by
    have h' := mt (cutoffOrdinate_le_iff_lt_Ncount (b := x) hj).mpr hxj.not_ge
    rwa [min_eq_right (hxy.trans hy), not_lt] at h'
  have hny : j + d < Ncount 0 y := by
    have h' := (cutoffOrdinate_le_iff_lt_Ncount (b := y) hjd).mp le_rfl
    rwa [min_eq_right hy] at h'
  have hd : (d : ℝ) ≤ (Ncount 0 y : ℝ) - (Ncount 0 x : ℝ) := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show d + Ncount 0 x ≤ Ncount 0 y by omega)
  have hx' := (abs_le.mp (he x ⟨hx, hxy.trans hy⟩)).1
  have hy' := (abs_le.mp (he y ⟨hx.trans hxy, hy⟩)).2
  unfold countError at hx' hy'
  have hd' : (d : ℝ) ≤ (countMain y - countMain x) + 2 * K * Real.log T := by
    linarith only [hd, hx', hy']
  have hsub := mul_le_mul_of_nonneg_right
    (show cutoffOrdinate T j - 1 ≤ x from le_max_right _ _) (Real.log_pos hT).le
  change 2 * Real.pi * d ≤ (y - cutoffOrdinate T j + _) * Real.log T
  linarith only [mul_le_mul_of_nonneg_left hd' (show 0 ≤ 2 * Real.pi by positivity),
    main_increment hx hxy hy, hsub]

/-- The fraction of omitted terminal anchors tends to zero for any lag
negligible compared to the number of occurrences. -/
theorem validFraction_of_negligible_lag (d : ℝ → ℕ)
    (hd : Tendsto (fun T => (d T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun T => validFraction T (d T)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hd
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_count_pos,
    hd.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with T hn hlt
  have hn' : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hn
  have hle : d T ≤ Ncount 0 T := by
    have hh := (div_lt_one hn').mp hlt
    exact_mod_cast hh.le
  dsimp only [validFraction]
  rw [Nat.cast_sub hle, sub_div, div_self hn'.ne']

theorem validFraction_of_log_sq_lag {d : ℝ → ℕ} {c : ℝ}
    (hd : Tendsto (fun T => (d T : ℝ) / (Real.log T) ^ 2) atTop (𝓝 c)) :
    Tendsto (fun T => validFraction T (d T)) atTop (𝓝 1) := by
  have hl : Tendsto (fun T : ℝ => Real.log T / T) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h := (((hd.mul hl).mul_const (2 * Real.pi)).div tendsto_count_div_mainTerm one_ne_zero)
  simp only [mul_zero, zero_mul, zero_div] at h
  apply validFraction_of_negligible_lag
  apply h.congr'
  filter_upwards [eventually_count_pos, eventually_gt_atTop (1 : ℝ)] with T hn ht
  have ht' : 0 < T := zero_lt_one.trans ht
  have hl' := Real.log_pos ht
  have hn' : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hn
  dsimp only [Pi.div_apply]
  field_simp

/-- Mean absolute concentration with a variable physical scale. The sum is
over genuine starts and its denominator is the full count, as in the phase
tests. The product hypothesis sets the limiting rescaled span. -/
theorem scaled_span_mean_abs_tendsto {d : ℝ → ℕ} {w : ℝ → ℝ} {c : ℝ}
    (hv : Tendsto (fun T => validFraction T (d T)) atTop (𝓝 1))
    (hw : Tendsto w atTop (𝓝 0)) (hw' : ∀ᶠ T in atTop, 0 ≤ w T)
    (hd : Tendsto (fun T => (d T : ℝ) * w T / Real.log T) atTop (𝓝 c)) :
    Tendsto (fun T => (∑ j ∈ Finset.range (Ncount 0 T - d T),
        |w T * (cutoffOrdinate T (j + d T) - cutoffOrdinate T j) - 2 * Real.pi * c|) /
      (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hlow⟩ := eventually_all_span_lower
  let s (T : ℝ) := 2 * Real.pi * ((d T : ℝ) * w T / Real.log T)
  let b := 2 * Real.pi * c
  have hs : Tendsto s atTop (𝓝 b) := hd.const_mul _
  have htop : Tendsto (fun T => w T * ((d T : ℝ) * T) / (Ncount 0 T : ℝ))
      atTop (𝓝 b) := by
    have hh := hs.div tendsto_count_div_mainTerm one_ne_zero
    rw [div_one] at hh
    apply hh.congr'
    filter_upwards [eventually_count_pos, eventually_gt_atTop (1 : ℝ)] with T hn ht
    have ht' : 0 < T := zero_lt_one.trans ht
    have hl' := Real.log_pos ht
    have hn' : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hn
    dsimp only [Pi.div_apply, s]
    field_simp
  let e (T : ℝ) := 2 * (w T * C) + |s T - b| - s T
  have he : Tendsto e atTop (𝓝 (-b)) := by
    simpa only [zero_mul, mul_zero, sub_self, abs_zero, add_zero, zero_sub] using
      ((((hw.mul_const C).const_mul 2).add (hs.sub_const b).abs).sub hs)
  have hbound := htop.add (hv.mul he)
  rw [one_mul, add_neg_cancel] at hbound
  apply squeeze_zero' _ _ hbound
  · exact Eventually.of_forall fun T => by positivity
  filter_upwards [hlow, hw', eventually_count_pos, eventually_gt_atTop (1 : ℝ)]
    with T hlo hwT hn ht
  let J := Ncount 0 T - d T
  let X := fun j => cutoffOrdinate T (j + d T) - cutoffOrdinate T j
  have hsum : (∑ j ∈ Finset.range J, X j) ≤ (d T : ℝ) * T := by
    apply (OrdinateLagPhase.lag_gap_sum_le _ (cutoffOrdinate_monotone T) J (d T)).trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact (sub_le_self _ (cutoffOrdinate_bounds (T := T) hn).1.le).trans (cutoffOrdinate_le T _)
  have hpoint (j : ℕ) (hj : j ∈ Finset.range J) :
      |w T * X j - b| ≤ w T * X j + e T := by
    have hj' : j < Ncount 0 T - d T := Finset.mem_range.mp hj
    have hscale : s T ≤ w T * (X j + C) := by
      have h := (div_le_iff₀ (Real.log_pos ht)).mpr (hlo j (d T) (by omega))
      calc
        s T = w T * (2 * Real.pi * (d T : ℝ) / Real.log T) := by dsimp [s]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h hwT
    have hfirst : |w T * X j - s T| ≤ w T * X j - s T + 2 * (w T * C) :=
      abs_le.mpr (by constructor <;> linarith only [hscale, mul_nonneg hwT hC])
    apply (abs_sub_le (w T * X j) (s T) b).trans
    dsimp only [e]
    linarith only [hfirst]
  change (∑ j ∈ Finset.range J, |w T * X j - b|) / (Ncount 0 T : ℝ) ≤ _
  apply (div_le_div_of_nonneg_right (Finset.sum_le_sum hpoint)
    (Nat.cast_nonneg (Ncount 0 T) : (0 : ℝ) ≤ _)).trans
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, add_div]
  exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hwT)
    (Nat.cast_nonneg _)) (le_of_eq (by dsimp only [validFraction, J]; ring))

/-- At lag d ~ c log² T, the span divided by log T converges in mean
absolute error to 2πc. This also covers c = 0. -/
theorem critical_span_mean_abs_tendsto {d : ℝ → ℕ} {c : ℝ}
    (hd : Tendsto (fun T => (d T : ℝ) / (Real.log T) ^ 2) atTop (𝓝 c)) :
    Tendsto (fun T => (∑ j ∈ Finset.range (Ncount 0 T - d T),
        |(Real.log T)⁻¹ * (cutoffOrdinate T (j + d T) - cutoffOrdinate T j) -
          2 * Real.pi * c|) / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  refine scaled_span_mean_abs_tendsto (validFraction_of_log_sq_lag hd)
    (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop) ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact (inv_pos.mpr (Real.log_pos hT)).le
  · apply hd.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    have hl := Real.log_pos hT
    field_simp

/-- info:
'RiemannResearch.Analysis.ActualZeroOrdinate.scaled_span_mean_abs_tendsto'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scaled_span_mean_abs_tendsto

end RiemannResearch.Analysis.ActualZeroOrdinate
