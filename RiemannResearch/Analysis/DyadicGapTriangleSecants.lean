import RiemannResearch.Analysis.DyadicGapVarianceDuality
import RiemannResearch.Analysis.ActualFirstGapMarginal
import RiemannResearch.Analysis.MontgomeryGapMesh
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recovering closed factorial gap counts from triangles

Source: the user - provided convex secant argument. A closed box uses the right
slope and includes tied * distinct * occurrence labels. The sine triangle is
defined by integrating its cumulative second factorial intensity.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.DyadicGapVarianceDuality
open ActualZeroOrdinate DyadicPrimeGapZeroMode MontgomeryPositiveGap

private def radialMean (T : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∑ i ∈ ranks T, ∑ j ∈ (ranks T).erase i,
    f |scale T * (cutoffOrdinate (2 * T) j - cutoffOrdinate (2 * T) i)|) /
      ((ranks T).card : ℝ)

private theorem radial_mono (T : ℝ) {f g : ℝ → ℝ} (hle : ∀ d, f d ≤ g d) :
    radialMean T f ≤ radialMean T g :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hle _) (Nat.cast_nonneg _)

private theorem radial_sub (T : ℝ) (f g : ℝ → ℝ) :
    radialMean T (fun d => f d - g d) = radialMean T f - radialMean T g := by
  simp only [radialMean, Finset.sum_sub_distrib, sub_div]

private theorem radial_mul (T a : ℝ) (f : ℝ → ℝ) :
    radialMean T (fun d => a * f d) = a * radialMean T f := by
  simp only [radialMean, ← Finset.mul_sum, mul_div_assoc]

private theorem radial_box (T r : ℝ) :
    radialMean T (fun d => if d ≤ r then 1 else 0) = actualIntervalMean T (-r) r := by
  simp only [radialMean, actualIntervalMean, weight, abs_le]

theorem triangle_zero (T : ℝ) : triangle T 0 = 0 := by
  have hz (d : ℝ) : tent 0 |d| = 0 := max_eq_right (by linarith [abs_nonneg d])
  simp only [triangle, hz, Finset.sum_const_zero,zero_div]

theorem triangle_mono (T : ℝ) : Monotone (triangle T) := by
  intro a b hab
  exact radial_mono T (fun d => max_le_max_right 0 (sub_le_sub_right hab d))

theorem closedCount_nonneg (T r : ℝ) : 0 ≤ actualIntervalMean T (-r) r := by
  unfold actualIntervalMean weight
  exact div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    split <;> norm_num) (Nat.cast_nonneg _)

theorem closedCount_mono (T : ℝ) {a b : ℝ} (hab : a ≤ b) :
    actualIntervalMean T (-a) a ≤ actualIntervalMean T (-b) b := by
  rw [← radial_box, ← radial_box]
  apply radial_mono
  intro d
  split_ifs <;> norm_num <;> linarith

private theorem tent_secants (r d : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    tent r d - tent (r - h) d ≤ h * (if d ≤ r then (1 : ℝ) else 0) ∧
    h * (if d ≤ r then (1 : ℝ) else 0) ≤ tent (r + h) d - tent r d := by
  unfold tent
  by_cases hd : d ≤ r
  · simp only [if_pos hd, mul_one, max_eq_left (sub_nonneg.mpr hd),
      max_eq_left (show 0 ≤ r + h - d by linarith)]
    constructor <;> linarith [le_max_left (r - h - d) 0]
  · simp only [if_neg hd, mul_zero, max_eq_right (show r - d ≤ 0 by linarith),
      max_eq_right (show r - h - d ≤ 0 by linarith), sub_zero, le_refl, true_and]
    exact le_max_right _ _

/-- Atoms at either endpoint are included. No separation or nonempty-block
hypothesis is needed, and the forward bound is valid at zero. -/
theorem triangle_secants (T r : ℝ) {h : ℝ} (hh : 0 < h) :
    (triangle T r - triangle T (r - h)) / h ≤ actualIntervalMean T (-r) r ∧
    actualIntervalMean T (-r) r ≤ (triangle T (r + h) - triangle T r) / h := by
  have lo := radial_mono T (fun d => (tent_secants r d hh.le).1)
  have hi := radial_mono T (fun d => (tent_secants r d hh.le).2)
  rw [radial_sub, radial_mul, radial_box] at lo
  rw [radial_sub, radial_mul, radial_box] at hi
  have ht (u : ℝ) : radialMean T (tent u) = triangle T u := rfl
  simp only [ht] at lo hi
  exact ⟨(div_le_iff₀ hh).mpr (by simpa only [mul_comm h] using lo),
    (le_div_iff₀ hh).mpr (by simpa only [mul_comm h] using hi)⟩

/-- Layer cake for the sine target. Its right slope is twice the positive gap mass. -/
def sineTriangle (r : ℝ) : ℝ := ∫ u in (0 : ℝ)..r, 2 * sineGapMass u

private theorem cont_mass : Continuous sineGapMass := by
  have hc : Continuous (fun u : ℝ => 1 - Real.sinc (Real.pi * u) ^ 2) := by fun_prop
  exact intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0

theorem continuous_sineTriangle : Continuous sineTriangle :=
  intervalIntegral.continuous_primitive
    (fun a b => (continuous_const.mul cont_mass).intervalIntegrable a b) 0

theorem sineTriangle_hasDerivAt (r : ℝ) :
    HasDerivAt sineTriangle (2 * sineGapMass r) r :=
  ((show Continuous (fun u : ℝ => 2 * sineGapMass u) from
    continuous_const.mul cont_mass).integral_hasStrictDerivAt 0 r).hasDerivAt

theorem sineTriangle_slope_hasDerivAt (r : ℝ) :
    HasDerivAt (fun t => 2 * sineGapMass t) (2 * (1 - Real.sinc (Real.pi * r) ^ 2)) r := by
  have hc : Continuous (fun u : ℝ => 1 - Real.sinc (Real.pi * u) ^ 2) := by fun_prop
  exact ((hc.integral_hasStrictDerivAt 0 r).hasDerivAt).const_mul 2

/-- The primitive in the definition is the usual triangle-weighted sine
factorial density. The factor two counts both orientations. -/
theorem sineTriangle_eq_weighted (r : ℝ) :
    sineTriangle r =
      2 * ∫ u in (0 : ℝ)..r, (r - u) * (1 - Real.sinc (Real.pi * u) ^ 2) := by
  have hc : Continuous (fun u : ℝ => 1 - Real.sinc (Real.pi * u) ^ 2) := by fun_prop
  have hu (x : ℝ) : HasDerivAt (fun y => r - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub r
  have hv (x : ℝ) : HasDerivAt sineGapMass (1 - Real.sinc (Real.pi * x) ^ 2) x :=
    (hc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := r)
    (fun x _ => hu x) (fun x _ => hv x) intervalIntegrable_const (hc.intervalIntegrable 0 r)
  have hz : sineGapMass 0 = 0 := by simp [sineGapMass]
  simp only [sub_self,zero_mul,hz,mul_zero,sub_zero,neg_one_mul,
    intervalIntegral.integral_neg,zero_sub,neg_neg] at he
  rw [sineTriangle,intervalIntegral.integral_const_mul,he]

private theorem affine_integral (a b c : ℝ) :
    (∫ u in a..b, c + 2 * u) = c * (b - a) + (b ^ 2 - a ^ 2) := by
  have hc : Continuous (fun u : ℝ => 2 * u) := by fun_prop
  rw [intervalIntegral.integral_add (f := fun _ : ℝ => c) intervalIntegrable_const
    (hc.intervalIntegrable a b),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]
  ring

/-- Integrating the Lipschitz bound on the slope gives the factor one in the
secant error. -/
theorem sineTriangle_increment {a b : ℝ} (hab : a ≤ b) :
    2 * sineGapMass b * (b - a) - (b - a) ^ 2 ≤ sineTriangle b - sineTriangle a ∧
    sineTriangle b - sineTriangle a ≤ 2 * sineGapMass a * (b - a) + (b - a) ^ 2 := by
  have hc : Continuous (fun u : ℝ => 2 * sineGapMass u) := continuous_const.mul cont_mass
  have split := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a b)
  change sineTriangle a + _ = sineTriangle b at split
  have aff (c : ℝ) : Continuous (fun u : ℝ => c + 2 * u) := by fun_prop
  have lo := intervalIntegral.integral_mono_on (μ := volume) hab
    ((aff (2 * sineGapMass b - 2 * b)).intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    (fun u hu => show 2 * sineGapMass b - 2 * b + 2 * u ≤ 2 * sineGapMass u by
      linarith [(sineGapMass_increment_bounds hu.2).2])
  have hi := intervalIntegral.integral_mono_on (μ := volume) hab
    (hc.intervalIntegrable _ _) ((aff (2 * sineGapMass a - 2 * a)).intervalIntegrable _ _)
    (fun u hu => show 2 * sineGapMass u ≤ 2 * sineGapMass a - 2 * a + 2 * u by
      linarith [(sineGapMass_increment_bounds hu.1).2])
  rw [affine_integral] at lo hi
  constructor <;> nlinarith only [split, lo, hi]

/-- A downward error on the backward increment and an upward error on the
forward increment are the only two errors that matter. Additive constants
in the triangle comparison cancel. -/
theorem closedCount_error_of_increments {T r h e : ℝ} (hh : 0 < h)
    (hl : (sineTriangle r - sineTriangle (r - h)) -
      (triangle T r - triangle T (r - h)) ≤ e)
    (hr : (triangle T (r + h) - triangle T r) -
      (sineTriangle (r + h) - sineTriangle r) ≤ e) :
    |actualIntervalMean T (-r) r - 2 * sineGapMass r| ≤ h + e / h := by
  obtain ⟨a,b⟩ := triangle_secants T r hh
  have ha := (div_le_iff₀ hh).mp a
  have hb := (le_div_iff₀ hh).mp b
  have sl := (sineTriangle_increment (show r - h ≤ r by linarith)).1
  have sr := (sineTriangle_increment (show r ≤ r + h by linarith)).2
  rw [abs_le]
  constructor <;> apply (mul_le_mul_iff_of_pos_right hh).mp <;>
    nlinarith only [ha,hb,sl,sr,hl,hr,div_mul_cancel₀ e hh.ne']

/-- Only the three displayed widths enter the estimate. -/
theorem closedCount_error {T r h ε : ℝ} (hh : 0 < h)
    (hl : |triangle T (r - h) - sineTriangle (r - h)| ≤ ε)
    (hc : |triangle T r - sineTriangle r| ≤ ε)
    (hr : |triangle T (r + h) - sineTriangle (r + h)| ≤ ε) :
    |actualIntervalMean T (-r) r - 2 * sineGapMass r| ≤ h + 2 * ε / h := by
  rw [abs_le] at hl hc hr
  exact closedCount_error_of_increments hh (by linarith [hl.2,hc.1]) (by linarith [hr.2,hc.1])

theorem closedCount_sqrt_error {T r ε : ℝ} (he : 0 < ε)
    (hl : |triangle T (r - Real.sqrt (2 * ε)) - sineTriangle (r - Real.sqrt (2 * ε))| ≤ ε)
    (hc : |triangle T r - sineTriangle r| ≤ ε)
    (hr : |triangle T (r + Real.sqrt (2 * ε)) - sineTriangle (r + Real.sqrt (2 * ε))| ≤ ε) :
    |actualIntervalMean T (-r) r - 2 * sineGapMass r| ≤ 2 * Real.sqrt (2 * ε) := by
  have hh : 0 < Real.sqrt (2 * ε) := Real.sqrt_pos.2 (by positivity)
  apply (closedCount_error hh hl hc hr).trans
  have hdiv : 2 * ε / Real.sqrt (2 * ε) = Real.sqrt (2 * ε) := (div_eq_iff hh.ne').mpr
    (by nlinarith [Real.sq_sqrt (show 0 ≤ 2 * ε by positivity)])
  rw [hdiv]
  linarith

/-- The cubic upper bound for the positive sine gap mass integrates to π²h⁴/18. -/
theorem sineTriangle_le_quartic {h : ℝ} (hh : 0 ≤ h) :
    sineTriangle h ≤ Real.pi ^ 2 * h ^ 4 / 18 := by
  have hc : Continuous (fun u : ℝ => 2 * sineGapMass u) := continuous_const.mul cont_mass
  have hp : Continuous (fun u : ℝ => (2 * Real.pi ^ 2 / 9) * u ^ 3) := by fun_prop
  calc
    _ ≤ ∫ u in (0 : ℝ)..h, (2 * Real.pi ^ 2 / 9) * u ^ 3 := by
      apply intervalIntegral.integral_mono_on hh (hc.intervalIntegrable _ _) (hp.intervalIntegrable _ _)
      intro u hu
      linarith [sineGapMass_le_cubic hu.1]
    _ = _ := by rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring

theorem equalHeight_le_triangle (T : ℝ) {h : ℝ} (hh : 0 < h) :
    actualIntervalMean T 0 0 ≤ triangle T h / h := by
  simpa only [neg_zero, zero_add, triangle_zero, sub_zero] using (triangle_secants T 0 hh).2

theorem equalHeight_error {T h ε : ℝ} (hh : 0 < h)
    (he : triangle T h ≤ sineTriangle h + ε) :
    actualIntervalMean T 0 0 ≤ ε / h + Real.pi ^ 2 * h ^ 3 / 18 := by
  apply (equalHeight_le_triangle T hh).trans
  apply (div_le_iff₀ hh).mpr
  nlinarith only [he,sineTriangle_le_quartic hh.le,div_mul_cancel₀ ε hh.ne']

/-- At h=(6ε/π²)^(1/4) the quartic budget is ε/3. The conclusion is
(4/3)(π²/6)^(1/4) ε^(3/4), expressed using nested real square roots. -/
theorem equalHeight_optimized {T ε : ℝ} (he : 0 < ε)
    (hc : let h := Real.sqrt (Real.sqrt (6 * ε / Real.pi ^ 2))
          triangle T h ≤ sineTriangle h + ε) :
    actualIntervalMean T 0 0 ≤ (2 * Real.pi ^ 2 / 9) * Real.sqrt (Real.sqrt (6 * ε / Real.pi ^ 2)) ^ 3 := by
  let h := Real.sqrt (Real.sqrt (6 * ε / Real.pi ^ 2))
  have hv : 0 < 6 * ε / Real.pi ^ 2 := by positivity
  have hh : 0 < h := Real.sqrt_pos.2 (Real.sqrt_pos.2 hv)
  have hs : h ^ 2 = Real.sqrt (6 * ε / Real.pi ^ 2) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have h4 : h ^ 4 = 6 * ε / Real.pi ^ 2 := by
    rw [show h ^ 4=(h ^ 2) ^ 2 by ring, hs, Real.sq_sqrt hv.le]
  have hmass := (eq_div_iff (pow_ne_zero 2 Real.pi_ne_zero)).mp h4
  apply (equalHeight_error hh hc).trans
  change ε / h + Real.pi ^ 2 * h ^ 3 / 18 ≤ (2 * Real.pi ^ 2 / 9) * h ^ 3
  apply (mul_le_mul_iff_of_pos_right hh).mp
  nlinarith only [hmass,div_mul_cancel₀ ε hh.ne']

/-- Exact finite characterization of a small collision mass. The witnessing
width can depend on the height and can be arbitrarily small. -/
theorem equalHeight_lt_iff {T η : ℝ} :
    actualIntervalMean T 0 0 < η ↔ ∃ h : ℝ, 0 < h ∧ triangle T h < η * h := by
  constructor
  · intro ha
    obtain ⟨h, he, hp⟩ := ((triangle_right_increment T 0).and self_mem_nhdsWithin).exists
    have hh : 0 < h := hp
    simp only [triangle_zero, neg_zero, zero_add, sub_zero] at he
    exact ⟨h,hh, he.trans_lt (by simpa only [mul_comm h] using mul_lt_mul_of_pos_right ha hh)⟩
  · rintro ⟨h,hh,ha⟩
    exact (equalHeight_le_triangle T hh).trans_lt ((div_lt_iff₀ hh).mpr ha)

/-- The exact amount by which sine repulsion lowers the one-sided triangular pair mass. -/
theorem sineTriangle_half_deficit (u : ℝ) :
    u^2 / 2 - sineTriangle u / 2 =
      ∫ t in (0 : ℝ)..u, (u - t) * Real.sinc (Real.pi * t)^2 := by
  have ha : Continuous (fun t : ℝ => u-t) := by fun_prop
  have hb : Continuous (fun t : ℝ => (u-t) * Real.sinc (Real.pi*t)^2) := by fun_prop
  have affine : (∫ t in (0 : ℝ)..u, u - t) = u^2/2 := by
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ => u) (g := fun t : ℝ => t)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id]
    simp [smul_eq_mul]
    ring
  rw [sineTriangle_eq_weighted]
  simp_rw [mul_sub, mul_one]
  rw [intervalIntegral.integral_sub (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _), affine]
  ring

/-- At every positive width the one-sided sine-DPP triangle is strictly below u²/2. -/
theorem sineTriangle_half_lt_poisson {u : ℝ} (hu : 0 < u) :
    sineTriangle u / 2 < u^2 / 2 := by
  apply sub_pos.mp
  rw [sineTriangle_half_deficit]
  apply intervalIntegral.integral_pos hu (by fun_prop)
  · intro t ht
    exact mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg _)
  · exact ⟨0, ⟨le_rfl, hu.le⟩, by simpa using hu⟩

end RiemannResearch.Analysis.DyadicGapVarianceDuality
