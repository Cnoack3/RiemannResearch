import RiemannResearch.Analysis.PrimeWindowFredholmCriterion

/-!
# The third factorial moment of the signed contour window

This module isolates the connected order-three arithmetic comparison and
bounds removal of a uniformly small right-edge increment. All occurrence
multiplicities are retained in the imported window count. No arithmetic
third-moment limit is assumed proved.

Source: the user-provided continuation of the signed-contour void argument.
For the classical determinant cycle interpretation, see Rudnick and Sarnak,
The n-level correlations of zeros of the zeta function (1994):
https://www.math.tau.ac.il/~rudnick/papers/RudnickSarnakCRAS1994.pdf.
The reference supports the interpretation; the proofs below are polynomial
identities, continuity of finite algebraic expressions, and absolute bounds.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimeCountingWindow
open MontgomeryPositiveGap

/-- Third factorial cumulant of the clipped, occurrence-counted window. -/
def primeWindowThirdFactorialCumulant (T q : ℝ) : ℝ :=
  let h := q / unfoldingScale T
  6 * windowBinomialMoment T h 3 -
    6 * windowBinomialMoment T h 1 * windowBinomialMoment T h 2 +
    2 * windowBinomialMoment T h 1 ^ 3

/-- Model third factorial cumulant, expressed using the existing sine coefficients. -/
def sineWindowThirdFactorialCumulant (q : ℝ) : ℝ :=
  6 * sineWindowCoefficient q 3 -
    6 * sineWindowCoefficient q 1 * sineWindowCoefficient q 2 +
    2 * sineWindowCoefficient q 1 ^ 3

/-- Once the first two orders converge, the order-three comparison is exactly
the connected third factorial-cumulant comparison. The latter remains an input. -/
theorem windowBinomialMoment_three_iff_thirdFactorialCumulant {q : ℝ}
    (h1 : Tendsto (fun T : ℝ => windowBinomialMoment T (q / unfoldingScale T) 1)
      atTop (𝓝 (sineWindowCoefficient q 1)))
    (h2 : Tendsto (fun T : ℝ => windowBinomialMoment T (q / unfoldingScale T) 2)
      atTop (𝓝 (sineWindowCoefficient q 2))) :
    Tendsto (fun T : ℝ => windowBinomialMoment T (q / unfoldingScale T) 3)
      atTop (𝓝 (sineWindowCoefficient q 3)) ↔
    Tendsto (fun T : ℝ => primeWindowThirdFactorialCumulant T q)
      atTop (𝓝 (sineWindowThirdFactorialCumulant q)) := by
  let b : ℕ → ℝ → ℝ := fun k T => windowBinomialMoment T (q / unfoldingScale T) k
  let a : ℕ → ℝ := sineWindowCoefficient q
  change Tendsto (b 3) atTop (𝓝 (a 3)) ↔
    Tendsto (fun T => 6 * b 3 T - 6 * b 1 T * b 2 T + 2 * b 1 T ^ 3)
      atTop (𝓝 (6 * a 3 - 6 * a 1 * a 2 + 2 * a 1 ^ 3))
  have hb1 : Tendsto (b 1) atTop (𝓝 (a 1)) := h1
  have hb2 : Tendsto (b 2) atTop (𝓝 (a 2)) := h2
  have hp := (hb1.const_mul 6).mul hb2
  have hc := (hb1.pow 3).const_mul 2
  constructor
  · intro hb3
    exact ((hb3.const_mul 6).sub hp).add hc
  · intro H
    have h := ((H.add hp).sub hc).div_const 6
    convert h using 1
    · funext T
      ring
    · congr 1
      ring

/-- Removing the three pair determinants leaves the sine three-cycle term. -/
theorem stationarySineGram_third_connected (x : Fin 3 → ℝ) :
    let M := stationarySineGram x
    M.det - (1 - M 0 1 ^ 2) - (1 - M 1 2 ^ 2) -
      (1 - M 0 2 ^ 2) + 2 = 2 * M 0 1 * M 1 2 * M 0 2 := by
  dsimp only
  rw [stationarySineGram_det_three]
  ring

/-- A uniformly small signed contour edge costs only a quadratic count bound. -/
theorem abs_fallingCubic_sub_edge_le {c r ρ : ℝ} (hc : 0 ≤ c) (hr : |r| ≤ ρ) :
    |c * (c - 1) * (c - 2) - (c - r) * (c - r - 1) * (c - r - 2)| ≤
      ρ * (3 * c^2 + 6 * c + 2) + ρ^2 * (3 + 3 * c) + ρ^3 := by
  have hρ : 0 ≤ ρ := (abs_nonneg r).trans hr
  have hP : |3 * c^2 - 6 * c + 2| ≤ 3 * c^2 + 6 * c + 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg c]
  have hQ : |3 - 3 * c| ≤ 3 + 3 * c := by
    rw [abs_le]
    constructor <;> linarith
  have hr2 : |r|^2 ≤ ρ^2 := pow_le_pow_left₀ (abs_nonneg r) hr 2
  have hr3 : |r|^3 ≤ ρ^3 := pow_le_pow_left₀ (abs_nonneg r) hr 3
  rw [fallingCubic_sub_edge]
  calc
    |r * (3 * c^2 - 6 * c + 2) + r^2 * (3 - 3 * c) + r^3| ≤
        |r * (3 * c^2 - 6 * c + 2)| + |r^2 * (3 - 3 * c)| + |r^3| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = |r| * |3 * c^2 - 6 * c + 2| + |r|^2 * |3 - 3 * c| + |r|^3 := by
      simp only [abs_mul, abs_pow]
    _ ≤ _ := add_le_add
      (add_le_add (mul_le_mul hr hP (abs_nonneg _) hρ)
        (mul_le_mul hr2 hQ (abs_nonneg _) (sq_nonneg ρ))) hr3

/--
info:
'RiemannResearch.Analysis.PrimeCountingWindow.consecutiveSurvival_derivative_modulus'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms consecutiveSurvival_derivative_modulus

/--
info:
'RiemannResearch.Analysis.PrimeCountingWindow.consecutiveSurvival_of_rational_sineWindowMoments'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms consecutiveSurvival_of_rational_sineWindowMoments

/--
info:
'RiemannResearch.Analysis.PrimeCountingWindow.windowBinomialMoment_three_iff_thirdFactorialCumulant'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms windowBinomialMoment_three_iff_thirdFactorialCumulant

/--
info:
'RiemannResearch.Analysis.PrimeCountingWindow.abs_fallingCubic_sub_edge_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_fallingCubic_sub_edge_le

end RiemannResearch.Analysis.PrimeCountingWindow
