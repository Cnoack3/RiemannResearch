import RiemannResearch.Analysis.TaperedPrimeRectangle
import RiemannResearch.Analysis.TaperedRectangleTail
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCountUpper
import RiemannResearch.Analysis.LandauPrimeCountingWindow
import RiemannResearch.Analysis.MontgomeryFejerCertificate
import RiemannResearch.Analysis.PrimeContourGaussianOccurrence
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One fixed frequency recovers the inclusive count under RH

For the signed tapered rectangle with only the upward edge truncated at four,
the signed tail is a known exponential multiple of the zero-frequency tail.
This gives a uniform finite-height estimate and a rounding rule on any right
interval with unchanged cutoff. Every occurrence at the initial height counts.
No simplicity, spacing or pair-correlation assumption enters.
-/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate MontgomeryFormFactor

/-- The area below the inclusive counting staircase, expressed by its finite ramps. -/
def taperArea (T : ℝ) : ℝ := realSum T (fun z => T - z.im)

theorem taperedMass_eq_area_of_RH (h : RiemannHypothesis) (T u : ℝ) :
    taperedMass T u = taperArea T := by
  have hall := (cofinal_fejer_critical_line_iff.symm.trans
    cofinal_fejer_critical_line_iff_RH).mpr h
  unfold taperedMass taperArea realSum
  refine Finset.sum_congr rfl fun z hz => ?_
  simp only [hall T z hz, sub_self, mul_zero, Real.exp_zero, mul_one]

/-- The exact signed law. The same error coefficient works for every frequency. -/
theorem taperedRectangle_exact_of_RH (h : RiemannHypothesis) {T u : ℝ}
    (hT : 1 ≤ T) (hu : 0 ≤ u) :
    taperedRectangle T u = taperArea T - taperDecay u * taperedTail T 0 := by
  have he := tapered_rectangle_identity hT hu
  rw [taperedMass_eq_area_of_RH h, taperedTail_factor] at he
  exact eq_sub_of_add_eq he

theorem taperedRectangle_error_of_RH (h : RiemannHypothesis) {T u : ℝ}
    (hT : 1 ≤ T) (hu : 0 ≤ u) :
    |taperedRectangle T u - taperArea T| ≤ taperDecay u * ((T-1)/(4*Real.pi)) := by
  have he := tapered_rectangle_identity hT hu
  rw [taperedMass_eq_area_of_RH h] at he
  rw [show taperedRectangle T u - taperArea T = -taperedTail T u by linarith, abs_neg]
  exact taperedTail_decay_bound hT u

/-- Two raw observations remove the Euler tail, with no infinite series in the reading. -/
theorem taperedRectangle_two_of_RH (h : RiemannHypothesis) {T u : ℝ}
    (hT : 1 ≤ T) (hu : 0 < u) :
    (taperedRectangle T u - taperDecay u * taperedRectangle T 0) / (1 - taperDecay u) =
      taperArea T := by
  have hd : taperDecay u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [taperedRectangle_exact_of_RH h hT hu.le, taperedRectangle_exact_of_RH h hT le_rfl,
    show taperDecay 0 = 1 by simp [taperDecay], div_eq_iff (sub_pos.mpr hd).ne']
  ring

theorem taperArea_bounds (T : ℝ) :
    0 ≤ taperArea T ∧ taperArea T ≤ (Ncount 0 T : ℝ) * (T-1) := by
  constructor
  · exact realSum_nonneg _ _ fun z hz => sub_nonneg.mpr (mem_cutoff.mp hz).2.2
  · calc
      _ ≤ realSum T (fun _ => 1 * (T-1)) := by
        apply realSum_mono
        intro z hz
        obtain ⟨hzero,hp,_⟩ := mem_cutoff.mp hz
        linarith only [one_lt_im_of_positive_zero hzero hp]
      _ = _ := by rw [realSum_mul_const T (fun _ => 1), realSum_one]

/-- Uniform, two-sided replacement of the one-sided cubic test. -/
theorem taperedRectangle_uniform_of_RH (h : RiemannHypothesis) {T u : ℝ}
    (hT : 1 ≤ T) (hu : 0 ≤ u) :
    |taperedRectangle T u| ≤ (T-1) * ((Ncount 0 T : ℝ) + taperDecay u / (4*Real.pi)) := by
  have ha := taperArea_bounds T
  calc
    _ ≤ |taperedRectangle T u - taperArea T| + |taperArea T| := by
      simpa only [sub_add_cancel] using
        abs_add_le (taperedRectangle T u - taperArea T) (taperArea T)
    _ ≤ taperDecay u * ((T-1)/(4*Real.pi)) + (Ncount 0 T : ℝ) * (T-1) := by
      rw [abs_of_nonneg ha.1]
      exact add_le_add (taperedRectangle_error_of_RH h hT hu) ha.2
    _ = _ := by ring

/-- One threshold in height works for the entire half-line of frequencies. -/
theorem eventually_taperedRectangle_uniform_of_RH (h : RiemannHypothesis) :
    ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, 0 ≤ u → |taperedRectangle T u| ≤ T^3 := by
  obtain ⟨C,_,hcount⟩ := exists_count_le_height_log
  have hlim := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    Real.tendsto_log_atTop).const_mul (C+1)
  simp only [Function.comp_apply, mul_zero, pow_one] at hlim
  filter_upwards [eventually_ge_atTop (9 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hlim.eventually_lt_const zero_lt_one] with T hT hL hsmall
  have hp : 0 < T := by linarith
  change (C+1) * (Real.log T * Real.exp (-(Real.log T))) < 1 at hsmall
  rw [Real.exp_neg, Real.exp_log hp, ← mul_assoc, ← div_eq_mul_inv, div_lt_iff₀ hp,
    one_mul] at hsmall
  intro u hu
  have hq : taperDecay u / (4*Real.pi) ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0 < 4*Real.pi)]
    linarith only [Real.pi_gt_three, taperDecay_le_one hu]
  have hb : (Ncount 0 T : ℝ) + taperDecay u / (4*Real.pi) ≤ T^2 := by
    linarith only [hcount T hT, mul_lt_mul_of_pos_right hsmall hp,
      one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ T) hL, hq]
  apply (taperedRectangle_uniform_of_RH h (by linarith) hu).trans
  calc
    _ ≤ (T-1) * T^2 := mul_le_mul_of_nonneg_left hb (by linarith)
    _ ≤ T^3 := by nlinarith [sq_nonneg T]

theorem taperArea_increment {T S : ℝ} (hgap : cutoff S = cutoff T) :
    taperArea S - taperArea T = (Ncount 0 T : ℝ) * (S-T) := by
  rw [← realSum_one T, ← realSum_mul_const]
  unfold taperArea realSum
  rw [hgap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

/-- The signed correction is Lipschitz in height. A small step costs no extra
factor in the exact-arithmetic slope error. -/
theorem taperedRectangle_slope_of_RH (h : RiemannHypothesis) {T S u : ℝ}
    (hT : 1 ≤ T) (hu : 0 ≤ u) (hTS : T < S) (hgap : cutoff S = cutoff T) :
    |(taperedRectangle S u - taperedRectangle T u) / (S-T) - (Ncount 0 T : ℝ)| ≤
      taperDecay u / (4*Real.pi) := by
  have hp := sub_pos.mpr hTS
  have hg (y : ℝ) (hy : 1 ≤ y) :
      taperedRectangle y u + taperedTail y u = taperArea y :=
    (tapered_rectangle_identity hy hu).trans (taperedMass_eq_area_of_RH h y u)
  have he : taperedRectangle S u - taperedRectangle T u - (Ncount 0 T : ℝ) * (S-T) =
      -(taperedTail S u - taperedTail T u) := by
    linarith only [hg S (hT.trans hTS.le), hg T hT, taperArea_increment hgap]
  rw [div_sub' hp.ne', mul_comm (S-T) (Ncount 0 T : ℝ), he, abs_div, abs_neg,
    abs_of_pos hp, div_le_iff₀ hp]
  exact (taperedTail_increment hTS.le u).trans_eq (by ring)

/-- Uniform over all nonnegative choices of the single frequency. It must
be held fixed across the two endpoints of each difference quotient. -/
theorem taperedRectangle_round_of_RH (h : RiemannHypothesis) {T : ℝ} (hT : 1 ≤ T) :
    ∃ b : ℝ, T < b ∧ ∀ S ∈ Ioo T b, ∀ u : ℝ, 0 ≤ u →
      round ((taperedRectangle S u - taperedRectangle T u) / (S-T)) = (Ncount 0 T : ℤ) := by
  obtain ⟨b,hb,hgap⟩ := exists_right_gap T
  refine ⟨b,hb,?_⟩
  intro S hS u hu
  have hs := taperedRectangle_slope_of_RH h hT hu hS.1 (hgap S hS).1
  have hlt : taperDecay u / (4*Real.pi) < 1/2 := by
    rw [div_lt_iff₀ (by positivity : 0 < 4*Real.pi)]
    linarith only [Real.pi_gt_three, taperDecay_le_one hu]
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (hs.trans_lt hlt)
  rw [round_eq_iff, mem_Ico, Int.cast_natCast]
  constructor <;> linarith

#print axioms taperedRectangle_exact_of_RH
#print axioms taperedRectangle_two_of_RH
#print axioms eventually_taperedRectangle_uniform_of_RH
#print axioms taperedRectangle_round_of_RH

end RiemannResearch.Analysis.PrimeCountingWindow
