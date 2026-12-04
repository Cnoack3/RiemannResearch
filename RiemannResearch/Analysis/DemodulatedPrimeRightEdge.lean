import RiemannResearch.Analysis.MidpointMellinKernel
import RiemannResearch.Analysis.PrimeContourGaussianOccurrence
import RiemannResearch.Analysis.MontgomeryPrimeCrossIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The demodulated arithmetic right edge

The midpoint identity is applied to the entire right vertical von Mangoldt
series. Every prime power, including a resonant prime at its original
frequency, is retained. The comparison is with the signed unmodulated
right line on the whole interval. Source for the arithmetic normalization:
`ActualRationalLandauRightLine`; the midpoint estimate is proved in
`MidpointMellinKernel` by integration on the symmetric half-cell.
-/

noncomputable section
open Filter
open scoped BigOperators ArithmeticFunction Topology

namespace RiemannResearch.Analysis.ZeroOrdinate
open OrdinateLagPhase MontgomeryPrimeCrossIntegral

/-- The positive coefficient outside the signed right-line prime series. -/
def rightEdgeScale (u : ℝ) : ℝ := Real.exp (3 * u / 2) / (2 * Real.pi)

theorem rightEdgeScale_pos (u : ℝ) : 0 < rightEdgeScale u :=
  div_pos (Real.exp_pos _) (by positivity)

/-- Cellwise midpoint rotation of the actual upward zeta contour line. -/
def demodulatedRightLine (e : ℕ → ℝ) (m : ℕ) (u : ℝ) : ℂ :=
  ∑ j ∈ Finset.range m, OrdinateLagPhase.phase u (-((e j + e (j + 1)) / 2)) *
    rightLandauLine (e j) (e (j + 1)) u

/-- The finite oscillatory kernel is bounded by the absolute interval length. -/
theorem norm_finitePhaseKernel_le_abs_length (a b w : ℝ) :
    ‖finitePhaseKernel a b w‖ ≤ |b - a| := by
  rw [← integral_phase_eq_finitePhaseKernel]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (f := fun t : ℝ => Complex.exp (((w : ℂ) * Complex.I) * t)) (C := 1)
    (fun t _ => by simp [Complex.norm_exp])
  simpa only [one_mul, mul_one] using h

theorem summable_mangoldtKernel (a b : ℝ) (w : ℕ → ℝ) :
    Summable (fun n : ℕ => (mangoldtSquareCoeff n : ℂ) * finitePhaseKernel a b (w n)) := by
  apply (summable_mangoldtSquareCoeff.mul_right |b - a|).of_norm_bounded
  intro n
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mangoldtSquareCoeff_nonneg _)]
  exact mul_le_mul_of_nonneg_left (norm_finitePhaseKernel_le_abs_length a b _)
    (mangoldtSquareCoeff_nonneg n)

private def cellTerm (e : ℕ → ℝ) (u : ℝ) (j n : ℕ) : ℂ :=
  OrdinateLagPhase.phase u (-((e j + e (j + 1)) / 2)) *
    ((mangoldtSquareCoeff n : ℂ) * finitePhaseKernel (e j) (e (j + 1)) (u - Real.log n))

private theorem cellTerm_summable (e : ℕ → ℝ) (u : ℝ) (j : ℕ) : Summable (cellTerm e u j) :=
  (summable_mangoldtKernel (e j) (e (j + 1)) (fun n => u - Real.log n)).mul_left _

private theorem weighted_demodulated_eq (e : ℕ → ℝ) (m : ℕ) (u : ℝ) (n : ℕ) :
    (mangoldtSquareCoeff n : ℂ) * demodulatedKernel e m u (Real.log n) =
      ∑ j ∈ Finset.range m, cellTerm e u j n := by
  rw [demodulatedKernel, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by unfold cellTerm; ring

theorem summable_demodulatedPrimeTerm (e : ℕ → ℝ) (m : ℕ) (u : ℝ) :
    Summable (fun n : ℕ => (mangoldtSquareCoeff n : ℂ) * demodulatedKernel e m u (Real.log n)) := by
  simp_rw [weighted_demodulated_eq]
  exact summable_sum fun j _ => cellTerm_summable e u j

/-- Exact signed arithmetic series after removing the cell midpoint carrier. -/
theorem demodulatedRightLine_eq_primeSeries (e : ℕ → ℝ) (m : ℕ) (u : ℝ) :
    demodulatedRightLine e m u = -(rightEdgeScale u : ℂ) *
      ∑' n : ℕ, (mangoldtSquareCoeff n : ℂ) * demodulatedKernel e m u (Real.log n) := by
  simp_rw [weighted_demodulated_eq]
  rw [Summable.tsum_finsetSum (fun j _ => cellTerm_summable e u j), Finset.mul_sum,
    demodulatedRightLine]
  apply Finset.sum_congr rfl
  intro j _
  rw [rightLandauLine_eq_kernel_tsum]
  simp only [cellTerm, tsum_mul_left, rightEdgeScale]
  ring

/-- With zero carrier the partition reproduces the one unmodulated endpoint integral exactly. -/
theorem demodulatedRightLine_zero (e : ℕ → ℝ) (m : ℕ) :
    demodulatedRightLine e m 0 = rightLandauLine (e 0) (e m) 0 := by
  have hk (v : ℝ) : demodulatedKernel e m 0 v = finitePhaseKernel (e 0) (e m) (-v) := by
    rw [demodulatedKernel]
    simp only [OrdinateLagPhase.phase, zero_mul, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_mul, zero_sub]
    exact finitePhaseKernel_partition e m (-v)
  rw [demodulatedRightLine_eq_primeSeries, rightLandauLine_eq_kernel_tsum]
  simp only [rightEdgeScale, hk, zero_sub]

/-- Subtraction retains the exact signed correction to the two unmodulated endpoints. -/
theorem demodulatedRightLine_sub_eq (e : ℕ → ℝ) (m : ℕ) (u : ℝ) :
    demodulatedRightLine e m u -
        (Real.exp (3 * u / 2) : ℂ) * rightLandauLine (e 0) (e m) 0 =
      -(rightEdgeScale u : ℂ) * ∑' n : ℕ, (mangoldtSquareCoeff n : ℂ) *
        (demodulatedKernel e m u (Real.log n) - finitePhaseKernel (e 0) (e m) (-Real.log n)) := by
  have h₁ := summable_demodulatedPrimeTerm e m u
  have h₂ := summable_mangoldtKernel (e 0) (e m) (fun n => -Real.log n)
  simp_rw [mul_sub]
  rw [h₁.tsum_sub h₂, demodulatedRightLine_eq_primeSeries, rightLandauLine_eq_kernel_tsum]
  simp only [mul_zero, zero_div, Real.exp_zero, zero_sub, rightEdgeScale,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_one]
  ring

/-- Exact classical coefficient of the originally resonant term at one prime. -/
theorem rightEdgeScale_mul_prime_coeff {p : ℕ} (hp : p.Prime) :
    rightEdgeScale (Real.log p) * mangoldtSquareCoeff p =
      Real.log p / (2 * Real.pi * Real.sqrt p) := by
  simpa [rightEdgeScale, ActualZeroOrdinate.rationalLandauMain,
    ArithmeticFunction.vonMangoldt_apply_prime hp] using
    (ActualZeroOrdinate.rationalLandauMain_eq_vonMangoldt_div_sqrt
      (n := p) (m := 1) le_rfl hp.one_lt)

/-- The original resonant prime contributes the signed midpoint quadrature of its
own oscillatory carrier after demodulation. -/
theorem demodulated_prime_resonance (e : ℕ → ℝ) (m : ℕ) {p : ℕ} (hp : p.Prime) :
    -(rightEdgeScale (Real.log p) : ℂ) *
        ((mangoldtSquareCoeff p : ℂ) * demodulatedKernel e m (Real.log p) (Real.log p)) =
      -((Real.log p / (2 * Real.pi * Real.sqrt p) : ℝ) : ℂ) *
        ∑ j ∈ Finset.range m, OrdinateLagPhase.phase (Real.log p) (-((e j + e (j + 1)) / 2)) *
          ((e (j + 1) - e j : ℝ) : ℂ) := by
  have hc := congrArg (fun r : ℝ => (r : ℂ)) (rightEdgeScale_mul_prime_coeff hp)
  simp only [Complex.ofReal_mul] at hc
  rw [← hc]
  simp only [demodulatedKernel, sub_self, finitePhaseKernel_zero]
  ring

private theorem log_nat_nonneg (n : ℕ) : 0 ≤ Real.log n := by
  cases n with
  | zero => simp
  | succ n =>
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ n + 1 by omega))

/-- Absolute convergence of the single logarithmic moment required for the midpoint error. -/
theorem mangoldtSquareCoeff_mul_log_le (n : ℕ) :
    mangoldtSquareCoeff n * Real.log n ≤ 2 * mangoldtThreeHalves n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [mangoldtThreeHalves]
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hs := Real.sqrt_pos.mpr hn₀
  have hlog := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hn₀.le] at hlog
  have hp : (n : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt n * n := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hn₀,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hr : Real.sqrt n / (n : ℝ) ^ 2 = 1 / (Real.sqrt n * n) := by
    apply (div_eq_div_iff (pow_ne_zero _ hn₀.ne') (mul_ne_zero hs.ne' hn₀.ne')).2
    calc
      _ = (Real.sqrt n) ^ 2 * n := by ring
      _ = _ := by rw [Real.sq_sqrt hn₀.le]; ring
  calc
    _ ≤ mangoldtSquareCoeff n * (2 * Real.sqrt n) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlog]) (mangoldtSquareCoeff_nonneg n)
    _ = 2 * (Λ n : ℝ) * (Real.sqrt n / (n : ℝ) ^ 2) := by unfold mangoldtSquareCoeff; ring
    _ = _ := by rw [hr, mangoldtThreeHalves, hp]; ring

/-- Absolute convergence of the actual logarithmically weighted prime series. -/
theorem summable_mangoldtSquareCoeff_mul_log :
    Summable (fun n : ℕ => mangoldtSquareCoeff n * Real.log n) :=
  Summable.of_nonneg_of_le
    (fun n => mul_nonneg (mangoldtSquareCoeff_nonneg n) (log_nat_nonneg n))
    mangoldtSquareCoeff_mul_log_le (summable_mangoldtThreeHalves.mul_left 2)

/-- Each coefficient of the absolute midpoint moment. -/
def midpointPrimeMoment (u : ℝ) (n : ℕ) : ℝ :=
  mangoldtSquareCoeff n * |u * (u - 2 * Real.log n)|

theorem midpointPrimeMoment_le (u : ℝ) (n : ℕ) :
    midpointPrimeMoment u n ≤ mangoldtSquareCoeff n * |u| ^ 2 +
      (2 * |u|) * (mangoldtSquareCoeff n * Real.log n) := by
  have htri : |u - 2 * Real.log n| ≤ |u| + 2 * Real.log n := by
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (log_nat_nonneg n),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using (norm_sub_le u (2 * Real.log n))
  calc
    _ = (mangoldtSquareCoeff n * |u|) * |u - 2 * Real.log n| := by
      rw [midpointPrimeMoment, abs_mul, mul_assoc]
    _ ≤ (mangoldtSquareCoeff n * |u|) * (|u| + 2 * Real.log n) :=
      mul_le_mul_of_nonneg_left htri (mul_nonneg (mangoldtSquareCoeff_nonneg n) (abs_nonneg _))
    _ = _ := by ring

theorem summable_midpointPrimeMoment (u : ℝ) : Summable (midpointPrimeMoment u) :=
  Summable.of_nonneg_of_le
    (fun n => mul_nonneg (mangoldtSquareCoeff_nonneg n) (abs_nonneg _)) (midpointPrimeMoment_le u)
    ((summable_mangoldtSquareCoeff.mul_right (|u| ^ 2)).add
      (summable_mangoldtSquareCoeff_mul_log.mul_left (2 * |u|)))

/-- Uniform height-and-mesh bound for the complete arithmetic series. -/
theorem norm_demodulatedRightLine_sub_le (e : ℕ → ℝ) (m : ℕ) {h : ℝ}
    (hmesh : ∀ j < m, 0 ≤ e (j + 1) - e j ∧ e (j + 1) - e j ≤ 2 * h) (u : ℝ) :
    ‖demodulatedRightLine e m u - (Real.exp (3 * u / 2) : ℂ) * rightLandauLine (e 0) (e m) 0‖ ≤
      rightEdgeScale u * (∑' n : ℕ, midpointPrimeMoment u n) * (h ^ 2 * (e m - e 0) / 6) := by
  let f (n : ℕ) := (mangoldtSquareCoeff n : ℂ) * (demodulatedKernel e m u (Real.log n) -
    finitePhaseKernel (e 0) (e m) (-Real.log n))
  let K := h ^ 2 * (e m - e 0) / 6
  have hmaj (n : ℕ) : ‖f n‖ ≤ midpointPrimeMoment u n * K := by
    dsimp only [f]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mangoldtSquareCoeff_nonneg _)]
    calc
      _ ≤ mangoldtSquareCoeff n * (|u * (u - 2 * Real.log n)| / 6 * h ^ 2 * (e m - e 0)) :=
        mul_le_mul_of_nonneg_left (norm_demodulatedKernel_sub_le e m hmesh u _)
          (mangoldtSquareCoeff_nonneg _)
      _ = _ := by unfold midpointPrimeMoment; dsimp [K]; ring
  have hg := (summable_midpointPrimeMoment u).mul_right K
  have hns := Summable.of_nonneg_of_le (fun n => norm_nonneg (f n)) hmaj hg
  have hs : ‖∑' n, f n‖ ≤ (∑' n, midpointPrimeMoment u n) * K := by
    refine (norm_tsum_le_tsum_norm hns).trans ?_
    simpa only [tsum_mul_right] using hns.tsum_le_tsum hmaj hg
  rw [demodulatedRightLine_sub_eq, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (rightEdgeScale_pos u), mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (rightEdgeScale_pos u).le

end RiemannResearch.Analysis.ZeroOrdinate

namespace RiemannResearch.Analysis.ActualZeroOrdinate
open ZeroOrdinate OrdinateLagPhase

/-- Exact identification of the arithmetic component inside the four-sided rectangles. -/
theorem sum_demodulated_primeRectangle_eq (e : ℕ → ℝ) (m : ℕ) (u : ℝ) :
    (∑ j ∈ Finset.range m, OrdinateLagPhase.phase u (-((e j + e (j + 1)) / 2)) *
      primeRectangleAmplitude (e j) (e (j + 1)) u) =
    demodulatedRightLine e m u -
      (∑ j ∈ Finset.range m, OrdinateLagPhase.phase u (-((e j + e (j + 1)) / 2)) *
        leftLandauLine (e j) (e (j + 1)) u) +
      ∑ j ∈ Finset.range m, OrdinateLagPhase.phase u (-((e j + e (j + 1)) / 2)) *
        horizontalLandauCorrection (e j) (e (j + 1)) u := by
  have hr (a b : ℝ) : primeRectangleAmplitude a b u =
      rightLandauLine a b u - leftLandauLine a b u + horizontalLandauCorrection a b u := by
    rw [rightLandauLine_eq_kernel_tsum, primeRectangleAmplitude]
  simp only [hr, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    demodulatedRightLine]

end RiemannResearch.Analysis.ActualZeroOrdinate
