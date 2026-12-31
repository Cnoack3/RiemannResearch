import RiemannResearch.Analysis.MellinSampleFormula
import RiemannResearch.Analysis.MellinSampleFolding
import RiemannResearch.Analysis.MellinSampleGaussian
import RiemannResearch.Analysis.MellinSampleMass
import RiemannResearch.Analysis.MellinSampleNormalization
import RiemannResearch.Analysis.MellinSamplePositive
import RiemannResearch.RH.WeilExplicitFormula.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Reduction of the signed sampling estimate to an archimedean integral

Source: *Mellin sampling at zeta ordinates*, p. 5. The real part of the
complex translated test includes both Gaussian packets after folding.
-/
noncomputable section
open Filter MeasureTheory Complex Zeta23 ArithmeticFunction
open scoped Topology
namespace RiemannResearch.Analysis.MellinSampleGaussian
open ThreePrimeFirstGap AriasRodgersHeight

def pairedSeries (R : ℝ) (y : Reading) :=
    (∑' j, weight R (ordinate j) * sample (ordinate j) y) +
    (∑' j, weight R (-ordinate j) * sample (ordinate j) y)

theorem pos_packet_summable {R : ℝ} (hR : 0 < R) (y : Reading) :
    Summable (fun j => weight R (ordinate j) * sample (ordinate j) y) := by
  apply (MellinSamplePositive.weight_sum R hR).of_norm_bounded
  intro j
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < weight R (ordinate j) from Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)


theorem neg_packet_summable {R : ℝ} (hR : 0 < R) (y : Reading) :
    Summable (fun j => weight R (-ordinate j) * sample (ordinate j) y) := by
  apply (MellinSamplePositive.weight_sum R hR).of_norm_bounded
  intro j
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_pos (show 0 < weight R (-ordinate j) from Real.exp_pos _)]
  apply (mul_le_of_le_one_right (Real.exp_pos _).le
    (Real.abs_cos_le_one (ordinate j * phase y))).trans
  change weight R _ ≤ weight R _
  rw [weight, weight, Real.exp_le_exp]
  apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ 2 * R)
  nlinarith [mul_pos hR (MellinSamplePositive.label_positive j)]

theorem paired_formula (rh : RiemannHypothesis) {R : ℝ} (hR : 0 < R) (y : Reading) :
    prefactor R * pairedSeries R y = (EF.literatureRHS (packet R (phase y))).re := by
  have hc : Tendsto (fun T : ℝ => Ncount 0 T) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (ordinate n)] with T h
    exact ((ordinate_le_iff_count n T).mp h).le
  have hs := ((pos_packet_summable hR y).hasSum.tendsto_sum_nat.add
    (neg_packet_summable hR y).hasSum.tendsto_sum_nat).comp hc
  have hz := folded_zeros rh _ (packet_smooth hR (phase y))
  rw [packet_weil hR] at hz
  have ht := Complex.continuous_re.continuousAt.tendsto.comp hz
  apply tendsto_nhds_unique (hs.const_mul (prefactor R))
  refine ht.congr fun T => ?_
  simp only [Function.comp_apply, Complex.re_sum, Complex.add_re]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Complex.ofReal_neg, packet_transform_real hR, packet_transform_real hR,
    neg_mul, Real.cos_neg, mul_add]
  rfl

def gammaPacket (R : ℝ) (y : Reading) : ℝ :=
  ((1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, paperFT (packet R (phase y)) t *
    (EF.gammaBracket t : ℂ)).re

def polePacket (R : ℝ) (y : Reading) :=
  (paperFT (packet R (phase y)) (I/2) + paperFT (packet R (phase y)) (-I/2)).re

def primePacket (R : ℝ) (y : Reading) :=
  (∑' n : ℕ, ((vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
    (packet R (phase y) (Real.log n) + packet R (phase y) (-Real.log n))).re

theorem paired_formula_exact (rh : RiemannHypothesis) {R : ℝ} (hR : 0 < R) (y : Reading) :
    prefactor R * pairedSeries R y = polePacket R y - primePacket R y + gammaPacket R y := by
  rw [paired_formula rh hR, EF.literatureRHS, Complex.add_re, Complex.sub_re]
  rfl

theorem prefactor_sqrt {R : ℝ} (hR : 0 < R) : 1 ≤ prefactor R * Real.sqrt R := by
  rw [prefactor, ← Real.sqrt_mul (by positivity), div_mul_eq_mul_div,
    show Real.pi * R / (R/2) = 2 * Real.pi by field_simp]
  have hp : 0 ≤ 2 * Real.pi := by positivity
  nlinarith [Real.sq_sqrt hp, Real.sqrt_nonneg (2 * Real.pi), Real.pi_gt_three]

theorem archimedean_remainder (rh : RiemannHypothesis) {R : ℝ} (hR : 1 ≤ R) (y : Reading) :
    |prefactor R * pairedSeries R y - gammaPacket R y| ≤
      2 * (prefactor R * (poleConstant * Real.exp (-R / 2))) +
      2 * ∑' n, primeTerm R y n := by
  rw [paired_formula_exact rh (show 0 < R by linarith), add_sub_cancel_right]
  apply (abs_sub _ _).trans
  exact add_le_add ((Complex.abs_re_le_norm _).trans (packet_pole_pair hR y))
    ((Complex.abs_re_le_norm _).trans (prime_series_le hR y))

end RiemannResearch.Analysis.MellinSampleGaussian
