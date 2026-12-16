import RiemannResearch.Analysis.FiniteWienerStack
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Brownian passage under the parabolic Airy scaling

For a block of k rows in rank r units, the physical duration is
k/r + 2z/r^(1/3). The centering is linear in both k and z. Thus the
two-block comparison is exact before passing to any limit. Rationalizing
the square root gives the exact signed displacement of a single block.
For the intended one-point asymptotic input see Dauvergne, Ortmann and
Virág, *The directed landscape*, arXiv:1812.00309, Theorem 2.1.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped NNReal Topology
open RiemannResearch.Analysis.PrimePhasePassage.FiniteStack
namespace RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian

def sixth (d : ℝ) := d ^ (1/6 : ℝ)
def scale (r : ℕ) := sixth r
def ratio (r k : ℕ) : ℝ := (k : ℝ) / r
def offset (r : ℕ) (z : ℝ) := z / (scale r)^2
def duration (r k : ℕ) (z : ℝ) := ratio r k + 2 * offset r z
def chi (k : ℕ) (ω : Stack) := scale k * block 0 k 0 1 ω - 2 * scale k ^ 4

def centered (r i k : ℕ) (a z : ℝ) (ω : Stack) :=
  scale r * block i k a (a + duration r k z) ω -
    2 * ratio r k * scale r ^ 4 - 2 * z * scale r ^ 2

def slope (r k : ℕ) (z : ℝ) :=
  Real.sqrt (duration r k z) / sixth (ratio r k)

def correction (r k : ℕ) (z : ℝ) :=
  2 * z^2 / (Real.sqrt (ratio r k) * Real.sqrt (duration r k z) + ratio r k + offset r z)

theorem scale_pos {r : ℕ} (hr : 0 < r) : 0 < scale r := by
  unfold scale sixth
  positivity

theorem sixth_cube {d : ℝ} (hd : 0 ≤ d) : sixth d ^ 3 = Real.sqrt d := by
  unfold sixth
  rw [← Real.rpow_mul_natCast hd, Real.sqrt_eq_rpow]
  norm_num

theorem chi_meas (k : ℕ) : Measurable (chi k) :=
  (measurable_const.mul (block_meas _ _ _ _)).sub measurable_const

theorem centered_meas (r i k : ℕ) (a z : ℝ) : Measurable (centered r i k a z) :=
  ((measurable_const.mul (block_meas _ _ _ _)).sub measurable_const).sub measurable_const

private theorem rationalize {d t z : ℝ} (hd : 0 < d) (ht : 0 < t)
    (hc : 0 < d + 2 * (z / t ^ 2)) :
    2 * t^4 * (Real.sqrt d * Real.sqrt (d+2*(z/t ^ 2)) - d - z/t ^ 2) =
      -(2*z^2 / (Real.sqrt d * Real.sqrt (d+2*(z/t ^ 2)) + d + z/t ^ 2)) := by
  let U := Real.sqrt d * Real.sqrt (d+2*(z/t ^ 2))
  have hu : 0 < U := by unfold U; positivity
  have hs : U^2 = d*(d+2*(z/t ^ 2)) := by
    unfold U
    rw [mul_pow,Real.sq_sqrt hd.le,Real.sq_sqrt hc.le]
  have den : 0 < U + d + z/t ^ 2 := by linarith
  rw [← neg_div, eq_div_iff den.ne']
  calc
    _ = 2*t^4 * (U^2 - (d + z/t ^ 2)^2) := by unfold U; ring
    _ = _ := by rw [hs]; field_simp; ring

theorem centered_scaling {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    (i : ℕ) {a z : ℝ} (ha : 0 ≤ a) (hc : 0 < duration r k z) (ω : Stack) :
    centered r i k a z ω = slope r k z *
      chi k (normalize i a.toNNReal (duration r k z).toNNReal ω) - correction r k z := by
  have hd : 0 < ratio r k := by unfold ratio; positivity
  have hq : 0 < sixth (ratio r k) := by unfold sixth; positivity
  have ht := scale_pos hr
  have hs : scale k = scale r * sixth (ratio r k) := by
    unfold scale ratio sixth
    rw [Real.div_rpow (by positivity) (by positivity), mul_div_cancel₀ _
      (by positivity : (r : ℝ) ^ (1/6 : ℝ) ≠ 0)]
  have hb := block_scaling i hk a.toNNReal (duration r k z).toNNReal ω
  rw [Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hc.le] at hb
  have hh : 2 * scale r ^ 4 * (Real.sqrt (ratio r k) * Real.sqrt (duration r k z) -
      ratio r k - offset r z) = -correction r k z := rationalize hd ht hc
  unfold centered slope chi
  rw [hb, hs, sub_eq_add_neg _ (correction _ _ _), ← hh, ← sixth_cube hd.le]
  unfold offset
  field_simp
  ring

/-- The primary block is independent of the duration chosen for its continuation. -/
def first (r : ℕ) (ω : Stack) (x : ℝ) := centered r 0 r 0 x ω + x^2
def lastBlock (r l : ℕ) (x : ℝ) := centered r r l (1 + 2 * offset r x) (-x)
def whole (r l : ℕ) := centered r 0 (r+l) 0 0

theorem first_meas (r : ℕ) (x : ℝ) : Measurable (fun ω => first r ω x) :=
  (centered_meas _ _ _ _ _).add measurable_const

theorem ratio_self {r : ℕ} (hr : 0 < r) : ratio r r = 1 :=
  div_self (by positivity)

theorem ratio_add {r : ℕ} (hr : 0 < r) (l : ℕ) : ratio r (r+l) = 1 + ratio r l := by
  simp only [ratio, Nat.cast_add, add_div, div_self (by positivity : (r : ℝ) ≠ 0)]

theorem finite_comparison {r l : ℕ} (hr : 0 < r) (hl : 0 < l) {x : ℝ}
    (ha : 0 ≤ 1 + 2 * offset r x) (hb : 2 * offset r x ≤ ratio r l) (ω : Stack) :
    first r ω x - x^2 + lastBlock r l x ω ≤ whole r l ω := by
  have h := (block_composition ω 0 hr hl (show 0 ≤ 1 + ratio r l by linarith)).2
    (mem_image_of_mem _ (show 1 + 2*offset r x ∈ Icc 0 (1 + ratio r l) from
      ⟨ha, by linarith⟩))
  have ht := mul_le_mul_of_nonneg_left h (scale_pos hr).le
  have he : 1 + 2 * offset r x + duration r l (-x) = 1 + ratio r l := by
    unfold duration offset
    ring
  have hy : 0 + duration r (r+l) 0 = 1 + ratio r l := by
    simp [duration,ratio_add hr,offset]
  have hf : 0 + duration r r x = 1 + 2 * offset r x := by simp [duration,ratio_self hr]
  unfold first lastBlock whole centered
  rw [he,hy,hf,ratio_self hr,ratio_add hr]
  simp only [zero_add] at ht
  linarith only [ht]

theorem centered_cdf {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    (i : ℕ) {a z : ℝ} (ha : 0 ≤ a) (hc : 0 < duration r k z) (y : ℝ) :
    law.real {ω | centered r i k a z ω ≤ y} =
      law.real {ω | chi k ω ≤ (y + correction r k z) / slope r k z} := by
  let f := normalize i a.toNNReal (duration r k z).toNNReal
  let E := {ω | chi k ω ≤ (y + correction r k z) / slope r k z}
  have hm : MeasurableSet E := measurableSet_le (chi_meas k) measurable_const
  have hpos : 0 < slope r k z := by unfold slope sixth ratio; positivity
  have he : {ω | centered r i k a z ω ≤ y} = f ⁻¹' E := by
    ext ω
    change centered r i k a z ω ≤ y ↔ chi k (f ω) ≤ _
    rw [centered_scaling hr hk i ha hc, sub_le_iff_le_add, le_div_iff₀ hpos, mul_comm]
  rw [he]
  unfold f
  rw [← map_measureReal_apply (normalize_meas _ _ _) hm,
    normalize_law _ _ _ (Real.toNNReal_pos.mpr hc).ne']

theorem offset_limit (z : ℝ) : Tendsto (fun r => offset r z) atTop (𝓝 0) := by
  have ht : Tendsto scale atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/6)).comp tendsto_natCast_atTop_atTop
  have ht2 : Tendsto (fun r => scale r ^ 2) atTop atTop := by
    refine tendsto_atTop.2 fun x => ?_
    filter_upwards [ht.eventually (eventually_ge_atTop x),
      ht.eventually (eventually_ge_atTop 1)] with r hx h1
    exact hx.trans (by nlinarith)
  exact (tendsto_const_nhds (x := z)).div_atTop ht2

variable {k : ℕ → ℕ} {d : ℝ}

theorem duration_limit (h : Tendsto (fun r => ratio r (k r)) atTop (𝓝 d)) (z : ℝ) :
    Tendsto (fun r => duration r (k r) z) atTop (𝓝 d) := by
  simpa only [duration, mul_zero, add_zero] using h.add ((offset_limit z).const_mul 2)

theorem slope_limit (h : Tendsto (fun r => ratio r (k r)) atTop (𝓝 d)) (hd : 0 < d) (z : ℝ) :
    Tendsto (fun r => slope r (k r) z) atTop (𝓝 (d^(1/3 : ℝ))) := by
  have hq : Tendsto (fun r => sixth (ratio r (k r))) atTop (𝓝 (sixth d)) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1/6)).continuousAt.tendsto.comp h
  have he : Real.sqrt d / sixth d = d^(1/3 : ℝ) := by
    rw [sixth,Real.sqrt_eq_rpow,← Real.rpow_sub hd]
    norm_num
  rw [← he]
  exact (duration_limit h z).sqrt.div hq (by unfold sixth; positivity)

theorem correction_limit (h : Tendsto (fun r => ratio r (k r)) atTop (𝓝 d))
    (hd : 0 < d) (z : ℝ) :
    Tendsto (fun r => correction r (k r) z) atTop (𝓝 (z^2 / d)) := by
  have he : 2 * z^2 / (Real.sqrt d * Real.sqrt d + d + 0) = z^2 / d := by
    rw [Real.mul_self_sqrt hd.le]
    field_simp
    ring
  rw [← he]
  exact tendsto_const_nhds.div
    (((h.sqrt.mul (duration_limit h z).sqrt).add h).add (offset_limit z)) (by positivity)

def extra (τ : ℝ) (r : ℕ) : ℕ := ⌊τ * r⌋₊

theorem extra_top {τ : ℝ} (hτ : 0 < τ) : Tendsto (extra τ) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hτ)

theorem extra_ratio {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun r => ratio r (extra τ r)) atTop (𝓝 τ) := by
  have hl : Tendsto (fun r : ℕ => τ - 1 / (r : ℝ)) atTop (𝓝 τ) := by
    simpa using (tendsto_const_nhds (x := τ)).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr
    have h : 0 < (r : ℝ) := by positivity
    rw [ratio, le_div_iff₀ h, sub_mul, div_mul_cancel₀ _ h.ne']
    unfold extra
    linarith only [Nat.lt_floor_add_one (τ * r)]
  · filter_upwards [eventually_gt_atTop 0] with r hr
    exact (div_le_iff₀ (by positivity : 0 < (r : ℝ))).mpr
      (Nat.floor_le (by positivity : (0:ℝ) ≤ τ * r))

theorem eventually_comparison {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ r : ℕ in atTop, ∀ ω : Stack, ∀ x ∈ Icc (0 : ℝ) 1,
      first r ω x - x^2 + lastBlock r (extra τ r) x ω ≤ whole r (extra τ r) ω := by
  have hu : Tendsto (fun r => 2 * offset r 1) atTop (𝓝 0) := by
    simpa using (offset_limit 1).const_mul 2
  filter_upwards [eventually_gt_atTop 0, (extra_top hτ).eventually (eventually_gt_atTop 0),
    hu.eventually (gt_mem_nhds (show 0 < τ / 2 by linarith)),
    (extra_ratio hτ).eventually (lt_mem_nhds (show τ / 2 < τ by linarith))]
    with r hr hl hu' hd ω x hx
  have hx' : 0 ≤ offset r x := div_nonneg hx.1 (sq_nonneg _)
  refine finite_comparison hr hl (by linarith) ?_ ω
  exact le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hx.2
    (sq_nonneg (scale r))) (by norm_num : (0 : ℝ) ≤ 2)) (hu'.le.trans hd.le)

/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.centered_cdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms centered_cdf
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.slope_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms slope_limit
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.correction_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms correction_limit
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.extra_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extra_ratio
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.eventually_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_comparison
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.centered_scaling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms centered_scaling
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.finite_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_comparison
end RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian
