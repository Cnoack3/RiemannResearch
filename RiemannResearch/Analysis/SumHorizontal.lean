/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ZeroPairTrace
import RiemannResearch.Analysis.ZeroSumVertical

/-! # The inclusive horizontal contour as a sum over actual zeros

At an actual root ρ = β + iγ take the difference between its inclusive
step at γ and the Cauchy distribution function of width 2 − β about γ.
This function has jump one before weighting by the analytic multiplicity.
The sum over all nontrivial complex roots is absolutely convergent when the
two endpoint values are subtracted *within* each summand. The jump part has
finite support and the Cauchy part is summable by the logarithmic derivative
of ξ on the right edge. This order of subtraction avoids any choice of a
summation prescription for the individual endpoint series.

The resulting horizontal increment has an additional archimedean correction,
the right-edge archimedean integral minus the smooth counting increment.
The identity is valid at both zero ordinates and regular heights. Neither the
real parts nor the multiplicities of the roots are specialized.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open ActualZeroOrdinate ActualZeroDiscrepancy MontgomeryPositiveGap PrimeCountingWindow ZeroOrdinate

/-- The atomic mass in the interval (a,b] carried by one complex root. -/
def zeroWindowAtom (ρ : zetaZeroConfig.carrier) (a b : ℝ) : ℝ :=
  if a < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ b then (zeroMult (ρ : ℂ) : ℝ) else 0

/-- The atomic window over the whole zero set has finite support and counts with multiplicity. -/
theorem zeroWindowAtom_hasSum (a b : ℝ) :
    HasSum (fun ρ => zeroWindowAtom ρ a b) (Ncount a b : ℝ) := by
  classical
  let W := (zerosIn_finite a b).toFinset
  let S : Finset zetaZeroConfig.carrier := W.subtype (· ∈ zetaZeroConfig.carrier)
  have hW (ρ : ℂ) : ρ ∈ W ↔ IsNontrivialZero ρ ∧ a < ρ.im ∧ ρ.im ≤ b := by
    simp [W, zerosIn]
  have hS (ρ : zetaZeroConfig.carrier) : ρ ∈ S ↔ a < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ b := by
    have hρ : IsNontrivialZero (ρ : ℂ) := ρ.property
    have hm : ρ ∈ S ↔ (ρ : ℂ) ∈ W := Finset.mem_subtype (p := (· ∈ zetaZeroConfig.carrier))
    exact hm.trans ((hW ρ).trans (and_iff_right hρ))
  have hout (ρ : zetaZeroConfig.carrier) (hρ : ρ ∉ S) : zeroWindowAtom ρ a b = 0 := by
    rw [zeroWindowAtom, if_neg (mt (hS ρ).mpr hρ)]
  have hf : W.filter (· ∈ zetaZeroConfig.carrier) = W :=
    Finset.filter_true_of_mem fun ρ hρ => ((hW ρ).mp hρ).1
  have he : (∑ ρ ∈ S, zeroWindowAtom ρ a b) = (Ncount a b : ℝ) := by
    calc
      _ = ∑ ρ ∈ S, (zeroMult ↑ρ : ℝ) := Finset.sum_congr rfl fun ρ hρ =>
        if_pos ((hS ρ).mp hρ)
      _ = ∑ ρ ∈ W, (zeroMult ρ : ℝ) := by
        have hs := Finset.sum_subtype_eq_sum_filter (s := W)
          (p := (· ∈ zetaZeroConfig.carrier)) (fun ρ : ℂ => (zeroMult ρ : ℝ))
        rw [hf] at hs
        exact hs
      _ = (Ncount a b : ℝ) := by
        rw [Ncount, finsum_mem_eq_finite_toFinset_sum _ (zerosIn_finite a b), Nat.cast_sum]
  rw [← he]
  exact hasSum_sum_of_ne_finset_zero hout

/-- The difference of a step and its Cauchy smoothing, with the right value at the jump. -/
def zeroSawtooth (ρ : zetaZeroConfig.carrier) (t : ℝ) : ℝ :=
  (zeroMult (ρ : ℂ) : ℝ) * ((if (ρ : ℂ).im ≤ t then 1 else 0) - (1 / 2 : ℝ) -
    Real.arctan ((t - (ρ : ℂ).im) / (2 - (ρ : ℂ).re)) / Real.pi)

theorem zeroSawtooth_at_ordinate (ρ : zetaZeroConfig.carrier) :
    zeroSawtooth ρ (ρ : ℂ).im = (zeroMult (ρ : ℂ) : ℝ) / 2 := by
  simp only [zeroSawtooth, le_refl, ↓reduceIte, sub_self, zero_div, Real.arctan_zero, sub_zero]
  ring

/-- The arctangent varies continuously as the window crosses the root. All the jump
mass therefore comes from the inclusive step. -/
theorem zeroSawtooth_sub (ρ : zetaZeroConfig.carrier) {a b : ℝ} (hab : a ≤ b) :
    zeroSawtooth ρ b - zeroSawtooth ρ a = zeroWindowAtom ρ a b - rightPoissonAngle ρ a b := by
  unfold zeroSawtooth zeroWindowAtom rightPoissonAngle
  by_cases ha : (ρ : ℂ).im ≤ a
  · simp only [ha, ha.trans hab, not_lt.mpr ha, false_and, ↓reduceIte]
    ring
  by_cases hb : (ρ : ℂ).im ≤ b
  · simp only [ha, hb, lt_of_not_ge ha, and_self, ↓reduceIte]
    ring
  · simp only [ha, hb, and_false, ↓reduceIte]
    ring

/-- Pair the two evaluations at each root before summing. -/
theorem zeroSawtooth_sub_hasSum {a b : ℝ} (hab : a ≤ b) :
    HasSum (fun ρ => zeroSawtooth ρ b - zeroSawtooth ρ a)
      ((Ncount a b : ℝ) - ∑' ρ, rightPoissonAngle ρ a b) := by
  simp_rw [zeroSawtooth_sub _ hab]
  exact (zeroWindowAtom_hasSum a b).sub (rightPoissonAngle_hasSum a b).summable.hasSum

/-- The series of paired differences converges absolutely for every pair of real endpoints. -/
theorem zeroSawtooth_sub_abs_summable (a b : ℝ) :
    Summable (fun ρ => |zeroSawtooth ρ b - zeroSawtooth ρ a|) := by
  rcases le_total a b with hab | hba
  · exact (zeroSawtooth_sub_hasSum hab).summable.abs
  · have h := (zeroSawtooth_sub_hasSum hba).summable.abs
    simpa only [abs_sub_comm] using h

/-- Inclusive horizontal increment at arbitrary ordered heights, including singular endpoints. -/
theorem inclusiveHorizontalArgument_sub_eq_zeroSawtooth {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    inclusiveHorizontalArgument b - inclusiveHorizontalArgument a =
      (∑' ρ, (zeroSawtooth ρ b - zeroSawtooth ρ a)) +
      ((∫ t in a..b, rightArchDensity t) - (smoothCount b - smoothCount a)) := by
  have hc := discrepancy_sub_eq_horizontal_add_right ha (ha.trans hab)
  rw [discrepancy_sub (zero_le_one.trans ha) hab, ← smoothCount_sub] at hc
  rw [(zeroSawtooth_sub_hasSum hab).tsum_eq]
  linarith only [hc, rightPoissonAngle_tsum_sub_arch a b]

/-- The outer sum visits each occurrence below T. The inner sum visits all actual
complex roots, including those outside the positive sampling cutoff. -/
def sampledZeroSawtooth (T q : ℝ) : ℝ :=
  (∑ i : Copies T, ∑' ρ, (zeroSawtooth ρ (zeroPairTip T q (copyOrdinate T i)) -
    zeroSawtooth ρ (copyOrdinate T i))) / unfoldedCutoff T

theorem sampledZeroSawtooth_eq_pairs_sub_poisson {T q : ℝ} (hT : 1 < T) (hq : 0 ≤ q) :
    sampledZeroSawtooth T q = positiveGapMass T q - sampledRightPoisson T q := by
  let a := copyOrdinate T
  let b := fun i : Copies T => zeroPairTip T q (a i)
  change (∑ i : Copies T, ∑' ρ, (zeroSawtooth ρ (b i) - zeroSawtooth ρ (a i))) /
      unfoldedCutoff T =
    (∑ i : Copies T, ∑ j : Copies T, zeroPairStep T q (a i) (a j)) / unfoldedCutoff T -
      (∑ i : Copies T, ∑' ρ, rightPoissonAngle ρ (a i) (b i)) / unfoldedCutoff T
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hx : 0 ≤ a i := (mem_cutoff.mp i.1.property).2.1.le
  have hxT : a i ≤ T := (mem_cutoff.mp i.1.property).2.2
  have hwidth : 0 ≤ q / unfoldingScale T :=
    div_nonneg hq (div_nonneg (Real.log_pos hT).le (by positivity))
  have hab : a i ≤ b i := le_min hxT (le_add_of_nonneg_right hwidth)
  rw [(zeroSawtooth_sub_hasSum hab).tsum_eq]
  exact congrArg (fun v : ℝ => v - ∑' ρ, rightPoissonAngle ρ (a i) (b i))
    (zeroPairStep_sum_eq_count hT hq hx hxT).symm

/-- The horizontal sum retains the difference of the two smooth densities exactly. -/
theorem sampledHorizontalArgument_eq_zeroSawtooth {T q : ℝ} (hT : 1 < T) (hq : 0 ≤ q) :
    sampledHorizontalArgument T q = sampledZeroSawtooth T q +
      (sampledRightArch T q - sampledHeightIncrement smoothCount T q) := by
  rw [sampledHorizontalArgument_eq_zeroPairs hT hq,
    sampledZeroSawtooth_eq_pairs_sub_poisson hT hq, ← sampledRightPoisson_sub_arch]
  ring

end RiemannResearch.Analysis.MontgomeryPrimeTrace
