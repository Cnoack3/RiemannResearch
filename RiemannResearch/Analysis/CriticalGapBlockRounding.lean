import RiemannResearch.Analysis.CriticalOrdinateLag
import RiemannResearch.Analysis.InverseLogAnchoredGapTests
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.ActualPrimeChronologicalJointLaw
import RiemannResearch.Analysis.ActualPrimeGapBlocks
import RiemannResearch.Analysis.ActualThreePrimeAdjacentGaps
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.OrdinateLagPhase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A sharp block length for inverse-log harmonic rounding

Source for the fixed-length comparison and the rounding convention:
`InverseLogAnchoredGapTests`. We allow arbitrary height-dependent frequencies
and numbers of genuine consecutive gaps. The coherent frequencies used for
the converse are chosen strictly inside the zero rounding cell.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.InverseLogAnchoredGapTests
open ActualZeroOrdinate ActualInfinitePrimeTorus

/-- All dimensions up to D(T), simultaneously at every real frequency vector.
Both transforms have the same denominator N(T). -/
def UniformBlockRounding (D : ℝ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ d : ℕ, d ≤ D T → ∀ ξ : Fin d → ℝ,
    ‖roundedRatioBlock T ξ -
      gapBlockTransform T (fun r => Real.log T / (2 * Real.pi) * ξ r)‖ < ε

theorem uniformBlockRounding_of_subcritical {D : ℝ → ℕ}
    (hD : Tendsto (fun T => (D T : ℝ) / (Real.log T) ^ 2) atTop (𝓝 0)) :
    UniformBlockRounding D := by
  have hb := (hD.div tendsto_count_div_mainTerm one_ne_zero).mul_const Real.pi
  simp only [zero_div, zero_mul] at hb
  intro ε hε
  filter_upwards [hb.eventually_lt_const hε, eventually_count_pos, eventually_gt_atTop (1 : ℝ)]
    with T h hn ht d hd ξ
  have ht' : 0 < T := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  have hn' : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hn
  apply lt_of_le_of_lt (roundedRatioBlock_error ht ξ)
  refine lt_of_le_of_lt ?_ h
  calc
    _ ≤ ((D T : ℝ) * ((Real.log T)⁻¹ / 2)) * (T / (Ncount 0 T : ℝ)) := by gcongr
    _ = _ := by dsimp only [Pi.div_apply]; field_simp

/-- Arbitrarily many zero exponents may be inserted, provided discarded
starts have vanishing proportion. The scale concerns total harmonic order. -/
theorem moving_ratioBlock_tendsto_one {d : ℝ → ℕ}
    (hd : Tendsto (fun T => (d T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 0))
    (k : (T : ℝ) → Fin (d T) → ℤ)
    (hk : Tendsto (fun T => (∑ r, |(k T r : ℝ)|) / (Real.log T) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun T => ratioBlock T (k T)) atTop (𝓝 1) := by
  have hb := (hk.div tendsto_count_div_mainTerm one_ne_zero).mul_const (2 * Real.pi)
  simp only [zero_div, zero_mul] at hb
  have he : Tendsto (fun T => ratioBlock T (k T) - (validFraction T (d T) : ℂ))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hb
    filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_count_pos] with T hT hN
    have hpos : 0 < T := zero_lt_one.trans hT
    have hlog := Real.log_pos hT
    have hn : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hN
    apply (ratioBlock_subcritical_bound hT (k T)).trans_eq
    dsimp only [Pi.div_apply]
    field_simp
  have hv := (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp
    (validFraction_of_negligible_lag d hd)
  simpa only [Function.comp_apply, Complex.ofReal_one, sub_add_cancel, zero_add] using he.add hv

theorem sum_consecutive_cutoffGap (T : ℝ) (j d : ℕ) :
    (∑ r : Fin d, cutoffGap T (j + r.val)) =
      cutoffOrdinate T (j + d) - cutoffOrdinate T j := by
  rw [Fin.sum_univ_eq_sum_range (fun r => cutoffGap T (j + r))]
  simpa only [cutoffGap, Nat.add_assoc, Nat.add_zero] using
    (Finset.sum_range_sub (fun r => cutoffOrdinate T (j + r)) d)

/-- Coherent physical frequencies telescope exactly, even with ties. -/
theorem constant_gapBlockTransform (T u : ℝ) (d : ℕ) :
    gapBlockTransform T (fun _ : Fin d => u) =
      (∑ j ∈ Finset.range (Ncount 0 T - d),
        OrdinateLagPhase.phase u (cutoffOrdinate T (j + d) - cutoffOrdinate T j)) /
        (Ncount 0 T : ℂ) := by
  unfold gapBlockTransform
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum, sum_consecutive_cutoffGap]
  simp only [OrdinateLagPhase.phase, one_mul]

/-- A whole block at common physical frequency a/log T has an explicit limit
at every finite critical lag. No hypothesis on individual gap laws is used. -/
theorem critical_constant_transform {d : ℝ → ℕ} {c : ℝ}
    (hd : Tendsto (fun T => (d T : ℝ) / (Real.log T) ^ 2) atTop (𝓝 c)) (a : ℝ) :
    Tendsto (fun T => gapBlockTransform T (fun _ : Fin (d T) => a * (Real.log T)⁻¹))
      atTop (𝓝 (OrdinateLagPhase.phase a (2 * Real.pi * c))) := by
  let z := OrdinateLagPhase.phase a (2 * Real.pi * c)
  have hv := (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp (validFraction_of_log_sq_lag hd)
  have hz : Tendsto (fun T => (validFraction T (d T) : ℂ) * z) atTop (𝓝 z) := by
    simpa only [Function.comp_apply, Complex.ofReal_one, one_mul] using hv.mul_const z
  have hb := (critical_span_mean_abs_tendsto hd).const_mul |a|
  rw [mul_zero] at hb
  have he : Tendsto (fun T => gapBlockTransform T (fun _ : Fin (d T) => a * (Real.log T)⁻¹)
        - (validFraction T (d T) : ℂ) * z) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hb
    refine Eventually.of_forall fun T => ?_
    let J := Ncount 0 T - d T
    have hid : (validFraction T (d T) : ℂ) * z =
        (∑ _j ∈ Finset.range J, z) / (Ncount 0 T : ℂ) := by
      simp only [validFraction, J, Complex.ofReal_div, Complex.ofReal_natCast,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_mul_eq_mul_div]
    rw [constant_gapBlockTransform, hid, ← sub_div, ← Finset.sum_sub_distrib, norm_div,
      Complex.norm_natCast, ← mul_div_assoc, Finset.mul_sum]
    refine div_le_div_of_nonneg_right ((_root_.norm_sum_le _ _).trans ?_) (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro j _
    rw [show ∀ t, OrdinateLagPhase.phase (a * (Real.log T)⁻¹) t =
          OrdinateLagPhase.phase a ((Real.log T)⁻¹ * t) from
        fun t => by simp only [OrdinateLagPhase.phase, mul_assoc]]
    exact OrdinateLagPhase.phase_norm_sub_le a _ _
  simpa only [sub_add_cancel, zero_add] using he.add hz

/-- At fixed integer power the limit is the rotation by 2πkc. -/
theorem critical_constant_ratioBlock {d : ℝ → ℕ} {c : ℝ}
    (hd : Tendsto (fun T => (d T : ℝ) / (Real.log T) ^ 2) atTop (𝓝 c)) (k : ℤ) :
    Tendsto (fun T => ratioBlock T (fun _ : Fin (d T) => k)) atTop
      (𝓝 (OrdinateLagPhase.phase k (2 * Real.pi * c))) := by
  simp_rw [ratioBlock_eq_gapBlockTransform]
  exact critical_constant_transform hd k

/-- A target order in [−1/2, 1/2) is always rounded to zero.
The unrounded transform still records the whole span. -/
theorem critical_rounding_defect {d : ℝ → ℕ} {c a : ℝ}
    (hd : Tendsto (fun T => (d T : ℝ) / (Real.log T) ^ 2) atTop (𝓝 c))
    (ha : -(1 / 2) ≤ a) (ha' : a < 1 / 2) :
    Tendsto (fun T =>
      roundedRatioBlock T (fun _ : Fin (d T) => 2 * Real.pi * a / (Real.log T) ^ 2) -
      gapBlockTransform T (fun _ : Fin (d T) =>
        Real.log T / (2 * Real.pi) * (2 * Real.pi * a / (Real.log T) ^ 2)))
      atTop (𝓝 (1 - OrdinateLagPhase.phase a (2 * Real.pi * c))) := by
  have hz : Tendsto (fun T => ratioBlock T (fun _ : Fin (d T) => (0 : ℤ)))
      atTop (𝓝 1) := by
    simpa [OrdinateLagPhase.phase] using critical_constant_ratioBlock hd 0
  apply (hz.sub (critical_constant_transform hd a)).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
  have hl := Real.log_pos ht
  have hu : Real.log T / (2 * Real.pi) * (2 * Real.pi * a / (Real.log T) ^ 2) =
      a * (Real.log T)⁻¹ := by field_simp
  have hr : roundedOrder (Real.log T)⁻¹ (a * (Real.log T)⁻¹) = 0 := by
    rw [roundedOrder, mul_div_cancel_right₀ _ (by positivity), Int.floor_eq_zero_iff]
    constructor <;> linarith
  simp only [roundedRatioBlock, hu, hr]

theorem tendsto_floor_log_sq_lag {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun T : ℝ => (⌊c * (Real.log T) ^ 2⌋₊ : ℝ) / (Real.log T) ^ 2)
      atTop (𝓝 c) := by
  have hi : Tendsto (fun T : ℝ => 1 / (Real.log T) ^ 2) atTop (𝓝 0) := by
    simpa only [one_div, inv_pow, Function.comp_apply, zero_pow (by decide : 2 ≠ 0)] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).pow 2
  have hlo := (tendsto_const_nhds (x := c)).sub hi
  rw [sub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
    have hl := sq_pos_of_pos (Real.log_pos ht)
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hl]
    exact (Nat.lt_floor_add_one _).le
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
    exact (div_le_iff₀ (sq_pos_of_pos (Real.log_pos ht))).mpr (Nat.floor_le (by positivity))

private theorem quarter_defect_pos {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) :
    0 < ‖1 - OrdinateLagPhase.phase (1 / 4) (2 * Real.pi * c)‖ := by
  have hp : 0 < (1 / 4 : ℝ) * (2 * Real.pi * c) := by positivity
  have hlt : (1 / 4 : ℝ) * (2 * Real.pi * c) < Real.pi := by
    nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hc' Real.pi_pos.le]
  have hsin := Real.sin_pos_of_pos_of_lt_pi hp hlt
  refine norm_pos_iff.mpr (sub_ne_zero.mpr ?_)
  intro h
  apply_fun Complex.im at h
  rw [OrdinateLagPhase.phase, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im,
    Complex.one_im] at h
  exact hsin.ne h

/-- The exact threshold for uniform recovery on a growing range of lengths.
Necessity uses just one frequency per dimension, with ideal order 1/4. -/
theorem uniformBlockRounding_iff (D : ℝ → ℕ) :
    UniformBlockRounding D ↔
      Tendsto (fun T => (D T : ℝ) / (Real.log T) ^ 2) atTop (𝓝 0) := by
  refine ⟨fun h => tendsto_order.mpr ⟨?_, ?_⟩, uniformBlockRounding_of_subcritical⟩
  · intro x hx
    exact Eventually.of_forall fun T =>
      hx.trans_le (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  intro ε hε
  let c := min ε 1
  have hc : 0 < c := lt_min hε one_pos
  let d (T : ℝ) := ⌊c * (Real.log T) ^ 2⌋₊
  have hd : Tendsto (fun T => (d T : ℝ) / (Real.log T) ^ 2) atTop (𝓝 c) :=
    tendsto_floor_log_sq_lag hc.le
  let b := ‖1 - OrdinateLagPhase.phase (1 / 4) (2 * Real.pi * c)‖
  have hb : 0 < b := quarter_defect_pos hc (min_le_right _ _)
  have he := (critical_rounding_defect hd (a := 1 / 4) (by norm_num) (by norm_num)).norm
  filter_upwards [h (b / 2) (by positivity), he.eventually_const_lt (half_lt_self hb),
    eventually_gt_atTop (1 : ℝ)] with T hu hl ht
  by_contra! hbad
  have hs := sq_pos_of_pos (Real.log_pos ht)
  have hsmall : d T ≤ D T := by
    have hcast : (d T : ℝ) ≤ D T :=
      (Nat.floor_le (mul_nonneg hc.le hs.le)).trans
        ((mul_le_mul_of_nonneg_right (min_le_left ε 1) hs.le).trans
          ((le_div_iff₀ hs).mp hbad))
    exact_mod_cast hcast
  exact (not_lt_of_ge hl.le) (hu (d T) hsmall
    (fun _ => 2 * Real.pi * (1 / 4) / (Real.log T) ^ 2))

/-- info:
'RiemannResearch.Analysis.InverseLogAnchoredGapTests.critical_constant_ratioBlock'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms critical_constant_ratioBlock

/-- info:
'RiemannResearch.Analysis.InverseLogAnchoredGapTests.uniformBlockRounding_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniformBlockRounding_iff

end RiemannResearch.Analysis.InverseLogAnchoredGapTests
