import RiemannResearch.RH.BurnolModelKernel
import RiemannResearch.Analysis.PrimeWindowFredholmCriterion
import RiemannResearch.Analysis.DyadicPrimeGapHorizontalLimit
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # The unit-delay Fredholm series and the dyadic zero-mode target

The coefficients below are computed directly from the boundary kernel of the delay
by one time unit. The Gram minors are real even though their entries are complex.
This identifies the ordinary sine window series. The arithmetic diagonal on right
zeros has its separate determinant in `BurnolDiagonalDPP`. The signed horizontal
increment for the actual zero ordinates remains an explicit limit obligation.

The interpretation as a bulk gap probability is classical. See Fahs and Krasovsky,
https://arxiv.org/abs/2003.08136, and Arias de Reyna and Rodgers, §5.1,
https://arxiv.org/abs/2311.13441. -/

noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.UnitDelayFredholm
open RiemannResearch.RH.Burnol.Volterra.NymanRange.Model
open PrimeCountingWindow DyadicPrimeGapZeroMode

/-- Complex boundary Gram determinant at one tuple of unfolded real points. -/
def minor {k : ℕ} (x : Fin k → ℝ) : ℂ :=
  Matrix.det (fun i j => delayGram (boundaryPoint (x i)) (boundaryPoint (x j)))

theorem minor_eq_real_sine {k : ℕ} (x : Fin k → ℝ) :
    minor x = ((stationarySineGram x).det : ℂ) := by
  rw [minor, delay_boundary_det]
  exact (RingHom.map_det Complex.ofRealHom (stationarySineGram x)).symm

/-- The coefficient of order k for the ordinary window (0,q], including 1/k!. -/
def coefficient (q : ℝ) (k : ℕ) : ℝ :=
  (∫ x in univ.pi (fun _ : Fin k => Ioc 0 q), (minor x).re) / k.factorial

theorem coefficient_eq_sine (q : ℝ) (k : ℕ) :
    coefficient q k = sineWindowCoefficient q k := by
  simp only [coefficient, sineWindowCoefficient, minor_eq_real_sine, Complex.ofReal_re]

/-- The full unit-delay gap series converges absolutely on every bounded window
and sums to the ordinary sine Fredholm void of the same width. -/
theorem gap_hasSum {q : ℝ} (hq : 0 ≤ q) :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k * coefficient q k) (sineFredholmVoid q) := by
  simp_rw [coefficient_eq_sine]
  apply Summable.hasSum
  apply (NormedSpace.expSeries_div_hasSum_exp q).summable.of_norm_bounded
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (sineWindowCoefficient_bounds hq k).1]
  exact (sineWindowCoefficient_bounds hq k).2

/-- The anchored second factorial density read directly from two delay rows. -/
def pair (u : ℝ) : ℝ := (minor ![0, u]).re

theorem pair_eq_sine (u : ℝ) : pair u = DyadicAnchoredSinePairs.sineDensity u := by
  rw [pair, minor_eq_real_sine, Complex.ofReal_re, Matrix.det_fin_two]
  simp [stationarySineGram, DyadicAnchoredSinePairs.sineDensity, pow_two]

/-- Replacing the model target by its actual delay determinant leaves exactly
the signed horizontal limit to establish for the zeta ordinates. -/
theorem zeroMode_delay_iff_horizontal (p q : ℝ → ℕ) {l r : ℝ} (hlr : l ≤ r) :
    Tendsto (fun T => phaseMoment (p T) (q T) 0 0 T l r) atTop
      (𝓝 ((∫ u in l..r, pair u : ℝ) : ℂ)) ↔
    Tendsto (fun T => horizontalMean T l r) atTop
      (𝓝 (selfWeight l r - ∫ u in l..r, Real.sinc (Real.pi * u) ^ 2)) := by
  simpa only [pair_eq_sine] using zeroMode_sine_iff_horizontal_argument p q hlr

/-- info: 'RiemannResearch.Analysis.UnitDelayFredholm.gap_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gap_hasSum

/-- info: 'RiemannResearch.Analysis.UnitDelayFredholm.zeroMode_delay_iff_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zeroMode_delay_iff_horizontal

end RiemannResearch.Analysis.UnitDelayFredholm
