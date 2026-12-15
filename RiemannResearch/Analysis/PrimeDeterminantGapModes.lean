/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.HarmonicSuccessorModes
import RiemannResearch.Analysis.PrimeOnlySineKernel
import RiemannResearch.Analysis.PrimeOnlyMovingDeterminants
import RiemannResearch.Analysis.DyadicParetoGap
import RiemannResearch.Analysis.FixedBandGapModes
import RiemannResearch.Analysis.ParetoGapJoint
import RiemannResearch.Analysis.DyadicGapCoordinates
import RiemannResearch.Analysis.InfiniteDyadicPrimePath
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.RH.ParetoPalmModes
import RiemannResearch.RH.ParetoResidueBandRows
import RiemannResearch.RH.MertensPrimeDiscrepancy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Prime determinant samples at actual consecutive ranks

Source: the proposed Pareto–Mellin identification. This is a comparison
of test functions on the same labels. The arithmetic distribution of the
labels remains a separate question.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.HarmonicGap
open MontgomeryPrimeTrace ParetoGap ActualOrdinatePath
open RiemannResearch.RH RiemannResearch.RH.Pareto.ResidueMellin
open InfiniteDyadicPrimePath (count_atTop)

/-- Retain the actual diagonal of the two-point matrix at finite height. -/
def determinantMode (T h : ℝ) :=
  (primeReciprocalLogSum T / Real.log T) ^ 2 -
    (Matrix.det (fun i j : Fin 2 => primeOnlyKernel T (![0,h] i - ![0,h] j))).re

theorem determinantMode_eq (T h : ℝ) :
    determinantMode T h = ‖primeOnlyKernel T h‖^2 := by
  rw [determinantMode,primeOnly_two_point_exact,Complex.ofReal_re,sub_sub_cancel]

def primeProbe (b T : ℝ) (k : ℤ) (j : ℕ) (r : ℤ) :=
  determinantMode T (b * realGap T j r - k)

theorem prime_uniform : ∀ᶠ T : ℝ in atTop, ∀ h : ℝ, ‖primeOnlyKernel T h‖ ≤ 2 := by
  have hz := (Complex.continuous_re.tendsto _).comp (primeOnlyKernel_tendsto 0)
  simp only [Function.comp_def,mul_zero,Real.sinc_zero,Complex.ofReal_re] at hz
  filter_upwards [hz.eventually_lt_const (show (1:ℝ)<2 by norm_num),
    eventually_gt_atTop (1:ℝ)] with T hT ht h
  apply (primeOnlyKernel_modulus ht h).trans
  simpa only [primeOnlyKernel_zero,Complex.ofReal_re] using hT.le

theorem determinant_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ h : ℝ,
      |determinantMode T h - Real.sinc (Real.pi*h)^2| ≤
        C * (1 + |h|) / Real.log T := by
  obtain ⟨C,hc,h⟩ := exists_primeOnlyKernel_sine_bound
  refine ⟨3*C,by positivity,?_⟩
  filter_upwards [prime_uniform,eventually_gt_atTop (1:ℝ)] with T ht hp x
  let y := Real.sinc (Real.pi*x)
  have he := (abs_norm_sub_norm_le (primeOnlyKernel T x) (y:ℂ)).trans (h T hp x)
  rw [Complex.norm_real,Real.norm_eq_abs] at he
  rw [determinantMode_eq]
  change |‖primeOnlyKernel T x‖^2 - y^2| ≤ _
  rw [← sq_abs y,sq_sub_sq,abs_mul]
  have ha := Real.abs_sinc_le_one (Real.pi*x)
  have hx : abs (‖primeOnlyKernel T x‖ + |y|) ≤ 3 := by
    rw [abs_of_nonneg (by positivity)]
    change |y| ≤ 1 at ha
    linarith only [ha,ht x]
  exact (mul_le_mul hx he (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring)

/-- Only the first moments of the actual gaps are needed, for arbitrary fixed
signed offsets. The shifts in the Mellin rows can be positive or negative. -/
theorem prime_mean_error (b : ℝ) (k r : ℤ) :
    Tendsto (fun T => mean T fun j => |primeProbe b T k j r - exactMode b T k j r|)
      atTop (𝓝 0) := by
  obtain ⟨C,hc,h⟩ := determinant_bound
  have hb := ((((mean_gap r).const_mul |b|).const_add (1 + |(k:ℝ)|)).const_mul C).div_atTop
    Real.tendsto_log_atTop
  apply squeeze_zero' (Eventually.of_forall fun _ => mean_nonneg fun _ _ => abs_nonneg _) _ hb
  filter_upwards [h,eventually_gt_atTop (1:ℝ),count_atTop.eventually_gt_atTop 0]
    with T hT ht hN
  have hl := Real.log_pos ht
  calc
    _ ≤ mean T (fun j => (C / Real.log T) *
        ((1 + |(k:ℝ)|) + |b| * realGap T j r)) := by
      apply mean_mono
      intro j _
      apply (hT (b * realGap T j r - k)).trans
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hl.le
      apply mul_le_mul_of_nonneg_left _ hc.le
      have hn : 0 ≤ realGap T j r :=
        mul_nonneg (positive_scale ht).le (edgeGap_nonneg _ _ _)
      have ha := abs_sub (b * realGap T j r) (k:ℝ)
      rw [abs_mul,abs_of_nonneg hn] at ha
      linarith only [ha]
    _ = _ := by
      rw [mean_mul,mean_add,mean_const hN,mean_mul,div_mul_eq_mul_div]

theorem prime_limit (b : ℝ) {d : ℕ} (r k : Fin d → ℤ) :
    Tendsto (fun T => averages r k (primeProbe b) T - frequencies b r (actualLaw T) k)
      atTop (𝓝 0) := by
  refine averages_error b _ (by norm_num : (1:ℝ) ≤ 4) ?_ (prime_mean_error b) r k
  filter_upwards [prime_uniform] with T hT k j r
  rw [primeProbe,determinantMode_eq,abs_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (hT _) 2).trans_eq (by norm_num)

/-- The shifted Pareto Gram energies are the same target coefficients. -/
theorem mode_integral (b : ℝ) {d : ℕ} (r k : Fin d → ℤ) (Q : ProbabilityMeasure Path) :
    frequencies b r Q k = ∫ x : Path,
      ∏ i, ‖inner ℂ (bandRow (k i)) (bandRow (b * x (r i)))‖^2 ∂Q := by
  simp only [frequencies,mode_gram]

/--
info: 'RiemannResearch.Analysis.HarmonicGap.determinantMode_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms determinantMode_eq

/--
info: 'RiemannResearch.Analysis.HarmonicGap.determinant_bound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms determinant_bound

/--
info: 'RiemannResearch.Analysis.HarmonicGap.prime_limit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prime_limit

/--
info: 'RiemannResearch.Analysis.HarmonicGap.mode_integral'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mode_integral

end RiemannResearch.Analysis.HarmonicGap
