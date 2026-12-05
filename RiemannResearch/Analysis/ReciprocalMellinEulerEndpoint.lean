import RiemannResearch.Analysis.ReciprocalMellinSides
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Linear and quadratic Euler endpoints of the reciprocal Mellin rectangle

The paired endpoint sine phases are kept exact. The Dirichlet series for
their cosine coefficient comes from Mathlib's Euler product for zeta
(see also NIST DLMF 25.2.11). The endpoint calculation uses the signed
series in `ReciprocalMellinSides` and the fixed lower contour height.
The quadratic sine coefficients retain both endpoints with a cubic error.
-/

noncomputable section
open Filter
open scoped ArithmeticFunction BigOperators Topology
namespace RiemannResearch.Analysis.ReciprocalMellinSides
open ZeroOrdinate

private theorem half_le_log_nat {n : ℕ} (hn : 2 ≤ n) : 1 / 2 ≤ Real.log n := by
  have h₂ := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ n by exact_mod_cast hn)
  norm_num at h₂
  linarith

private theorem abs_log_coeff_le (n : ℕ) :
    |mangoldtSquareCoeff n / Real.log n| ≤ 2 * mangoldtSquareCoeff n := by
  by_cases hn : 2 ≤ n
  · have hl := half_le_log_nat hn
    have hp : 0 < Real.log n := by linarith
    rw [abs_of_nonneg (div_nonneg (mangoldtSquareCoeff_nonneg _) hp.le), div_le_iff₀ hp]
    nlinarith only [mul_nonneg (mangoldtSquareCoeff_nonneg n)
      (show 0 ≤ 2 * Real.log n - 1 by linarith)]
  · have hn' : n ≤ 1 := by omega
    interval_cases n <;> simp

/-- The cosine coefficient of the leading upper endpoint at height `T`. -/
def endpointCosineTerm (T : ℝ) (n : ℕ) : ℝ :=
  mangoldtSquareCoeff n / Real.log n * Real.cos (T * Real.log n)

private theorem log_series_term (T : ℝ) (n : ℕ) :
    LSeries.term (fun k : ℕ => (Λ k : ℂ) / (Real.log k : ℂ)) (2 + (T : ℂ) * Complex.I) n =
      ((mangoldtSquareCoeff n / Real.log n : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (T : ℂ) * (Real.log n : ℂ)) := by
  have h : LSeries.term (fun k : ℕ => (Λ k : ℂ) / (Real.log k : ℂ))
        (2 + (T : ℂ) * Complex.I) n =
      LSeries.term (fun k : ℕ => (Λ k : ℂ)) (2 + (T : ℂ) * Complex.I) n / (Real.log n : ℂ) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
      simp only [div_eq_mul_inv]
      ring
  rw [h, vonMangoldt_term_two_line, Complex.ofReal_div]
  simp only [div_eq_mul_inv]
  ring

/-- The absolutely convergent von Mangoldt cosine series reads the real
logarithm of the modulus, without a complex logarithm branch choice. -/
theorem endpointCosine_hasSum (T : ℝ) :
    HasSum (endpointCosineTerm T) (Real.log ‖riemannZeta (2 + (T : ℂ) * Complex.I)‖) := by
  let f : ℕ → ℂ := fun k => (Λ k : ℂ) / (Real.log k : ℂ)
  let s : ℂ := 2 + (T : ℂ) * Complex.I
  have hre (x : ℝ) : (-Complex.I * (T : ℂ) * (x : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  have him (x : ℝ) : (-Complex.I * (T : ℂ) * (x : ℂ)).im = -(T * x) := by
    simp [Complex.mul_re, Complex.mul_im]
  have hsum : Summable (LSeries.term f s) := by
    apply (summable_mangoldtSquareCoeff.mul_left 2).of_norm_bounded
    intro n
    dsimp [f, s]
    rw [log_series_term, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
      hre, Real.exp_zero, mul_one]
    exact abs_log_coeff_le n
  have hterm (n : ℕ) : (LSeries.term f s n).re = endpointCosineTerm T n := by
    dsimp [f, s]
    rw [log_series_term, Complex.re_ofReal_mul, Complex.exp_re, hre, him,
      Real.exp_zero, one_mul, Real.cos_neg]
    rfl
  have h := Complex.reCLM.hasSum hsum.hasSum
  change HasSum (fun n => (LSeries.term f s n).re) (LSeries f s).re at h
  simp only [hterm] at h
  have hs : 1 < s.re := by simp [s]
  rw [← riemannZeta_eq_exp_LSeries hs, Complex.norm_exp, Real.log_exp]
  exact h

/-- Numerator of the real kernel between the two heights. -/
def endpointSineDifference (A T v L : ℝ) : ℝ :=
  Real.sin ((v - L) * T) - Real.sin ((v - L) * A)

/-- The exact remainder after subtracting the linear tilt coefficient. -/
def endpointTiltRemainder (v L : ℝ) : ℝ :=
  (Real.exp (3 * v / 2) - 1) / (v - L) + (3 / 2) * v / L

private theorem endpointTiltRemainder_bound {v L : ℝ}
    (hv : |v| ≤ 1 / 4) (hL : 1 / 2 ≤ L) :
    |endpointTiltRemainder v L| ≤ 21 * v ^ 2 := by
  have hd : 1 / 4 ≤ L - v := by linarith [le_abs_self v]
  have hp : 0 < L := by linarith
  have hq : 0 < L - v := by linarith
  have hprod : 1 / 8 ≤ L * (L - v) := by
    calc
      (1 / 8 : ℝ) = (1 / 2) * (1 / 4) := by norm_num
      _ ≤ _ := mul_le_mul hL hd (by norm_num) hp.le
  have hnorm : ‖3 * v / 2‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_div, abs_mul]
    norm_num
    linarith
  have hexp := Real.norm_exp_sub_one_sub_id_le hnorm
  simp only [Real.norm_eq_abs, sq_abs] at hexp
  have hneg : v - L ≠ 0 := by linarith
  have heq : endpointTiltRemainder v L =
      (Real.exp (3 * v / 2) - 1 - 3 * v / 2) / (v - L) + (3 / 2) * v ^ 2 / (L * (v - L)) := by
    unfold endpointTiltRemainder
    field_simp [hp.ne', hneg]
    ring
  have h₁ : |(Real.exp (3 * v / 2) - 1 - 3 * v / 2) / (v - L)| ≤ 9 * v ^ 2 := by
    rw [abs_div, abs_of_neg (show v - L < 0 by linarith), neg_sub, div_le_iff₀ hq]
    nlinarith only [hexp, mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hd)]
  have h₂ : |(3 / 2) * v ^ 2 / (L * (v - L))| ≤ 12 * v ^ 2 := by
    rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (3 / 2 : ℝ) * v ^ 2), abs_mul,
      abs_of_pos hp, abs_of_neg (show v - L < 0 by linarith), neg_sub, div_le_iff₀ (mul_pos hp hq)]
    nlinarith only [mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hprod)]
  rw [heq]
  exact (abs_add_le _ _).trans (by linarith only [h₁, h₂])

private theorem endpointSineDifference_sub (A T v L : ℝ) :
    endpointSineDifference A T v L - endpointSineDifference A T (-v) L =
      2 * (Real.sin (v * T) * Real.cos (T * L) - Real.sin (v * A) * Real.cos (A * L)) := by
  have hs (t : ℝ) :
      Real.sin ((v - L) * t) - Real.sin ((-v - L) * t) =
        2 * Real.sin (v * t) * Real.cos (t * L) := by
    rw [sub_mul, sub_mul, neg_mul, Real.sin_sub, Real.sin_sub, Real.sin_neg, Real.cos_neg,
      mul_comm t L]
    ring
  unfold endpointSineDifference
  linear_combination hs T - hs A

/-- Exact paired calculation, retaining the lower endpoint and both signed
frequency denominators. -/
theorem evenEulerTerm_endpoint_identity (A T v : ℝ) (n : ℕ)
    (hp : v - Real.log n ≠ 0) (hm : -v - Real.log n ≠ 0) :
    evenEulerTerm A T v n + 3 * v *
        (Real.sin (v * T) * endpointCosineTerm T n - Real.sin (v * A) * endpointCosineTerm A n) =
      mangoldtSquareCoeff n *
        (endpointTiltRemainder v (Real.log n) * endpointSineDifference A T v (Real.log n) +
         endpointTiltRemainder (-v) (Real.log n) *
           endpointSineDifference A T (-v) (Real.log n)) := by
  have hk (w : ℝ) (hw : w - Real.log n ≠ 0) : cosineTerm A T w n =
      mangoldtSquareCoeff n * (endpointSineDifference A T w (Real.log n) / (w - Real.log n)) := by
    rw [cosineTerm, finitePhaseKernel_re_eq]
    simp only [cosinePrimitive, if_neg hw, endpointSineDifference, sub_div]
  unfold evenEulerTerm endpointCosineTerm endpointTiltRemainder
  rw [hk v hp, hk (-v) hm]
  linear_combination -(3 / 2 * v * mangoldtSquareCoeff n / Real.log n) *
    endpointSineDifference_sub A T v (Real.log n)

private theorem abs_endpointSineDifference_le_two (A T v L : ℝ) :
    |endpointSineDifference A T v L| ≤ 2 := by
  unfold endpointSineDifference
  apply abs_le.mpr
  constructor <;> linarith [Real.neg_one_le_sin ((v - L) * T), Real.sin_le_one ((v - L) * T),
    Real.neg_one_le_sin ((v - L) * A), Real.sin_le_one ((v - L) * A)]

private theorem evenEulerTerm_endpoint_bound (A T : ℝ) {v : ℝ} (hv : |v| ≤ 1 / 4) (n : ℕ) :
    |evenEulerTerm A T v n + 3 * v *
        (Real.sin (v * T) * endpointCosineTerm T n - Real.sin (v * A) * endpointCosineTerm A n)| ≤
      (84 * v ^ 2) * mangoldtSquareCoeff n := by
  by_cases hn : 2 ≤ n
  · have hl := half_le_log_nat hn
    have hv' := abs_le.mp hv
    have hprod (w : ℝ) (hw : |w| ≤ 1 / 4) :
        |endpointTiltRemainder w (Real.log n) * endpointSineDifference A T w (Real.log n)| ≤
          42 * w ^ 2 := by
      rw [abs_mul]
      calc
        _ ≤ (21 * w ^ 2) * 2 := mul_le_mul (endpointTiltRemainder_bound hw hl)
          (abs_endpointSineDifference_le_two _ _ _ _) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    rw [evenEulerTerm_endpoint_identity A T v n (by linarith) (by linarith),
      abs_mul, abs_of_nonneg (mangoldtSquareCoeff_nonneg _), mul_comm (84 * v ^ 2)]
    apply mul_le_mul_of_nonneg_left _ (mangoldtSquareCoeff_nonneg _)
    apply (abs_add_le _ _).trans
    have ht := hprod v hv
    have hb := hprod (-v) (by simpa using hv)
    nlinarith only [ht, hb]
  · have hn' : n ≤ 1 := by omega
    interval_cases n <;> simp [evenEulerTerm, cosineTerm, endpointCosineTerm]

/-- Uniform error with *both* endpoint readings explicit. The error
constant is independent of the endpoint heights. -/
theorem rightDefect_paired_endpoint_bound (A T : ℝ) {v : ℝ} (hv : |v| ≤ 1 / 4) :
    |rightDefect A T v - 3 * v / (4 * Real.pi) *
      (Real.sin (v * T) * Real.log ‖riemannZeta (2 + (T : ℂ) * Complex.I)‖ -
       Real.sin (v * A) * Real.log ‖riemannZeta (2 + (A : ℂ) * Complex.I)‖)| ≤
      (84 / (4 * Real.pi)) * (∑' n, mangoldtSquareCoeff n) * v ^ 2 := by
  let z (t : ℝ) := Real.log ‖riemannZeta (2 + (t : ℂ) * Complex.I)‖
  let m := Real.sin (v * T) * z T - Real.sin (v * A) * z A
  let s := ∑' n, evenEulerTerm A T v n
  let c := ∑' n, mangoldtSquareCoeff n
  have h := (evenEulerTerm_summable A T v).hasSum.add
    ((((endpointCosine_hasSum T).mul_left (Real.sin (v * T))).sub
      ((endpointCosine_hasSum A).mul_left (Real.sin (v * A)))).mul_left (3 * v))
  have hc := summable_mangoldtSquareCoeff.hasSum.mul_left (84 * v ^ 2)
  have hab : |s + 3 * v * m| ≤ (84 * v ^ 2) * c := by
    apply abs_le.mpr
    constructor
    · exact hasSum_le (fun n => (abs_le.mp (evenEulerTerm_endpoint_bound A T hv n)).1) hc.neg h
    · exact hasSum_le (fun n => (abs_le.mp (evenEulerTerm_endpoint_bound A T hv n)).2) h hc
  rw [rightDefect_eq_euler]
  change |(-s) / (4 * Real.pi) - 3 * v / (4 * Real.pi) * m| ≤ (84 / (4 * Real.pi)) * c * v ^ 2
  rw [show (-s) / (4 * Real.pi) - 3 * v / (4 * Real.pi) * m =
      -(s + 3 * v * m) / (4 * Real.pi) by ring,
    abs_div, abs_neg, abs_of_pos (by positivity : 0 < 4 * Real.pi)]
  exact (div_le_div_of_nonneg_right hab (by positivity : 0 ≤ 4 * Real.pi)).trans_eq (by ring)

/-- Coefficient of `1/T` in the reciprocal upper-endpoint reading. -/
def eulerEndpointCoefficient (T : ℝ) : ℝ :=
  3 * Real.sin 1 / (4 * Real.pi) * Real.log ‖riemannZeta (2 + (T : ℂ) * Complex.I)‖

/-- An error constant for a fixed lower endpoint. -/
def eulerEndpointErrorConstant (A : ℝ) : ℝ :=
  (84 / (4 * Real.pi)) * (∑' n, mangoldtSquareCoeff n) +
    (3 / (4 * Real.pi)) * |A| * |Real.log ‖riemannZeta (2 + (A : ℂ) * Complex.I)‖|

/-- Explicit reciprocal Euler-edge expansion, valid without regularity
or assumptions about the zeta zeros. -/
theorem rightDefect_reciprocal_bound (A : ℝ) {T : ℝ} (hT : 4 ≤ T) :
    |rightDefect A T T⁻¹ - T⁻¹ * eulerEndpointCoefficient T| ≤
      eulerEndpointErrorConstant A * (T⁻¹) ^ 2 := by
  have ht : 0 < T := by linarith
  have hi := inv_pos.mpr ht
  have hv : |T⁻¹| ≤ 1 / 4 := by
    rw [abs_of_pos hi, ← one_div, div_le_div_iff₀ ht (by norm_num : (0 : ℝ) < 4)]
    linarith
  have h := rightDefect_paired_endpoint_bound A T hv
  rw [inv_mul_cancel₀ ht.ne'] at h
  let z (t : ℝ) := Real.log ‖riemannZeta (2 + (t : ℂ) * Complex.I)‖
  let k := 3 / (4 * Real.pi)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hb : |k * T⁻¹ * Real.sin (T⁻¹ * A) * z A| ≤ (k * |A| * |z A|) * (T⁻¹) ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hk, abs_of_pos hi]
    calc
      _ ≤ k * T⁻¹ * |T⁻¹ * A| * |z A| := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (mul_nonneg hk hi.le)) (abs_nonneg _)
      _ = _ := by rw [abs_mul, abs_of_pos hi]; ring
  let p := 3 * T⁻¹ / (4 * Real.pi) * (Real.sin 1 * z T - Real.sin (T⁻¹ * A) * z A)
  have he : rightDefect A T T⁻¹ - T⁻¹ * eulerEndpointCoefficient T =
      (rightDefect A T T⁻¹ - p) - k * T⁻¹ * Real.sin (T⁻¹ * A) * z A := by
    dsimp [p, k, z, eulerEndpointCoefficient]
    ring
  rw [he]
  calc
    _ ≤ |rightDefect A T T⁻¹ - p| + |k * T⁻¹ * Real.sin (T⁻¹ * A) * z A| := abs_sub _ _
    _ ≤ (84 / (4 * Real.pi)) * (∑' n, mangoldtSquareCoeff n) * (T⁻¹) ^ 2 +
        (k * |A| * |z A|) * (T⁻¹) ^ 2 := add_le_add h hb
    _ = _ := by dsimp [eulerEndpointErrorConstant, k, z]; ring

theorem rightDefect_reciprocal_isBigO (A : ℝ) :
    Asymptotics.IsBigO atTop
      (fun T : ℝ => rightDefect A T T⁻¹ - T⁻¹ * eulerEndpointCoefficient T)
      (fun T : ℝ => (T⁻¹) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound (eulerEndpointErrorConstant A) ?_
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with T hT
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg T⁻¹)]
  exact rightDefect_reciprocal_bound A hT

/-- Quadratic coefficient of the tilted frequency denominator. -/
def endpointQuadraticCoeff (L : ℝ) : ℝ := (9 / 8) / L + (3 / 2) / L ^ 2

private theorem endpointQuadraticCoeff_bounds {L : ℝ} (hL : 1 / 2 ≤ L) :
    0 ≤ endpointQuadraticCoeff L ∧ endpointQuadraticCoeff L ≤ 33 / 4 := by
  have hp : 0 < L := by linarith
  have hsq := sq_pos_of_pos hp
  have h₁ : (9 / 8) / L ≤ 9 / 4 := (div_le_iff₀ hp).mpr (by linarith)
  have h₂ : (3 / 2) / L ^ 2 ≤ 6 := (div_le_iff₀ hsq).mpr (by nlinarith [sq_nonneg (L - 1 / 2)])
  unfold endpointQuadraticCoeff
  exact ⟨by positivity, by linarith⟩

private theorem exp_tilt_cubic {v : ℝ} (hv : |v| ≤ 1 / 4) :
    |Real.exp (3 * v / 2) - 1 - (3 / 2) * v - (9 / 8) * v ^ 2| ≤ (3 / 4) * |v| ^ 3 := by
  have hx : |3 * v / 2| ≤ 1 := by rw [abs_div, abs_mul]; norm_num; linarith
  have h := Real.exp_bound (n := 3) hx (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_div, abs_mul] at h
  convert h using 1
  · congr 1 <;> ring
  · ring

private theorem endpointTiltRemainder_cubic {v L : ℝ} (hv : |v| ≤ 1 / 4) (hL : 1 / 2 ≤ L) :
    |endpointTiltRemainder v L + endpointQuadraticCoeff L * v ^ 2| ≤ 36 * |v| ^ 3 := by
  have hd : 1 / 4 ≤ L - v := by linarith [le_abs_self v]
  have hp : 0 < L := by linarith
  have hq : 0 < L - v := by linarith
  have hz : v - L ≠ 0 := by linarith
  have heq : endpointTiltRemainder v L + endpointQuadraticCoeff L * v ^ 2 =
      (Real.exp (3 * v / 2) - 1 - (3 / 2) * v - (9 / 8) * v ^ 2 +
        endpointQuadraticCoeff L * v ^ 3) / (v - L) := by
    unfold endpointTiltRemainder endpointQuadraticCoeff
    field_simp [hp.ne', hz] <;> ring
  rw [heq, abs_div, abs_of_neg (show v - L < 0 by linarith), neg_sub, div_le_iff₀ hq]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_pow, abs_of_nonneg (endpointQuadraticCoeff_bounds hL).1]
  have hmul := mul_le_mul_of_nonneg_right (endpointQuadraticCoeff_bounds hL).2
    (pow_nonneg (abs_nonneg v) 3)
  nlinarith only [exp_tilt_cubic hv, hmul,
    mul_nonneg (pow_nonneg (abs_nonneg v) 3) (sub_nonneg.mpr hd)]

private theorem endpointSineDifference_add (A T v L : ℝ) :
    endpointSineDifference A T v L + endpointSineDifference A T (-v) L =
      2 * (Real.cos (v * A) * Real.sin (A * L) - Real.cos (v * T) * Real.sin (T * L)) := by
  have hs (t : ℝ) :
      Real.sin ((v - L) * t) + Real.sin ((-v - L) * t) =
        -2 * Real.cos (v * t) * Real.sin (t * L) := by
    rw [sub_mul, sub_mul, neg_mul, Real.sin_sub, Real.sin_sub, Real.sin_neg, Real.cos_neg,
      mul_comm t L]
    ring
  unfold endpointSineDifference
  linear_combination hs T - hs A

/-- Absolutely summable upper- and lower-endpoint sine coefficients at
quadratic order, including all prime powers. -/
def quadraticSineTerm (t : ℝ) (n : ℕ) : ℝ :=
  mangoldtSquareCoeff n * endpointQuadraticCoeff (Real.log n) * Real.sin (t * Real.log n)

theorem summable_quadraticSineTerm (t : ℝ) : Summable (quadraticSineTerm t) := by
  apply (summable_mangoldtSquareCoeff.mul_left (33 / 4)).of_norm_bounded
  intro n
  by_cases hn : 2 ≤ n
  · have hq := endpointQuadraticCoeff_bounds (half_le_log_nat hn)
    rw [quadraticSineTerm, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (mangoldtSquareCoeff_nonneg n), abs_of_nonneg hq.1]
    calc
      _ ≤ (mangoldtSquareCoeff n * (33 / 4)) * 1 := mul_le_mul
        (mul_le_mul_of_nonneg_left hq.2 (mangoldtSquareCoeff_nonneg _))
        (Real.abs_sin_le_one _) (abs_nonneg _)
        (mul_nonneg (mangoldtSquareCoeff_nonneg _) (by norm_num))
      _ = _ := by ring
  · have hn' : n ≤ 1 := by omega
    interval_cases n <;> simp [quadraticSineTerm]

/-- Prime-side approximation through quadratic order with both endpoint
phases intact. -/
def quadraticEulerReading (A T v : ℝ) : ℝ :=
  3 * v / (4 * Real.pi) *
    (Real.sin (v * T) * Real.log ‖riemannZeta (2 + (T : ℂ) * Complex.I)‖ -
     Real.sin (v * A) * Real.log ‖riemannZeta (2 + (A : ℂ) * Complex.I)‖) +
  v ^ 2 / (2 * Real.pi) *
    (Real.cos (v * A) * (∑' n, quadraticSineTerm A n) -
     Real.cos (v * T) * (∑' n, quadraticSineTerm T n))

private theorem evenEulerTerm_cubic_bound (A T : ℝ) {v : ℝ} (hv : |v| ≤ 1 / 4) (n : ℕ) :
    |evenEulerTerm A T v n + 3 * v *
       (Real.sin (v * T) * endpointCosineTerm T n - Real.sin (v * A) * endpointCosineTerm A n) +
     2 * v ^ 2 * (Real.cos (v * A) * quadraticSineTerm A n -
       Real.cos (v * T) * quadraticSineTerm T n)| ≤
      (144 * |v| ^ 3) * mangoldtSquareCoeff n := by
  by_cases hn : 2 ≤ n
  · have hl := half_le_log_nat hn
    have hv' := abs_le.mp hv
    let L := Real.log n
    let q := endpointQuadraticCoeff L
    have hidentity := evenEulerTerm_endpoint_identity A T v n
      (by linarith [hv'.2]) (by linarith [hv'.1])
    rw [hidentity]
    have hcorr : 2 * v ^ 2 * (Real.cos (v * A) * quadraticSineTerm A n -
        Real.cos (v * T) * quadraticSineTerm T n) =
        mangoldtSquareCoeff n * q * v ^ 2 *
          (endpointSineDifference A T v L + endpointSineDifference A T (-v) L) := by
      rw [endpointSineDifference_add]
      dsimp [quadraticSineTerm, q, L]
      ring
    rw [hcorr]
    let term (w : ℝ) := (endpointTiltRemainder w L + q * w ^ 2) * endpointSineDifference A T w L
    have heq : mangoldtSquareCoeff n *
        (endpointTiltRemainder v L * endpointSineDifference A T v L +
         endpointTiltRemainder (-v) L * endpointSineDifference A T (-v) L) +
        mangoldtSquareCoeff n * q * v ^ 2 *
          (endpointSineDifference A T v L + endpointSineDifference A T (-v) L) =
        mangoldtSquareCoeff n * (term v + term (-v)) := by dsimp [term]; ring
    rw [heq, abs_mul, abs_of_nonneg (mangoldtSquareCoeff_nonneg n), mul_comm (144 * |v| ^ 3)]
    apply mul_le_mul_of_nonneg_left _ (mangoldtSquareCoeff_nonneg _)
    have hterm (w : ℝ) (hw : |w| ≤ 1 / 4) : |term w| ≤ (36 * |w| ^ 3) * 2 := by
      dsimp [term]
      rw [abs_mul]
      exact mul_le_mul (endpointTiltRemainder_cubic hw hl)
        (abs_endpointSineDifference_le_two _ _ _ _)
        (abs_nonneg _) (by positivity)
    have hm := hterm (-v) (by simpa using hv)
    rw [abs_neg] at hm
    exact (abs_add_le _ _).trans (by linarith only [hterm v hv, hm])
  · have hn' : n ≤ 1 := by omega
    interval_cases n <;> simp [evenEulerTerm, cosineTerm, endpointCosineTerm, quadraticSineTerm]

/-- A cubic error uniform in both heights. At `v=1/T` this puts the Euler
error strictly below the scale of a persistent horizontal mark. -/
theorem rightDefect_quadraticEulerReading_bound (A T : ℝ) {v : ℝ} (hv : |v| ≤ 1 / 4) :
    |rightDefect A T v - quadraticEulerReading A T v| ≤
      (144 / (4 * Real.pi)) * (∑' n, mangoldtSquareCoeff n) * |v| ^ 3 := by
  let z (t : ℝ) := Real.log ‖riemannZeta (2 + (t : ℂ) * Complex.I)‖
  let m := Real.sin (v * T) * z T - Real.sin (v * A) * z A
  let b := Real.cos (v * A) * (∑' n, quadraticSineTerm A n) -
    Real.cos (v * T) * (∑' n, quadraticSineTerm T n)
  let s := ∑' n, evenEulerTerm A T v n
  let c := ∑' n, mangoldtSquareCoeff n
  have hm := (evenEulerTerm_summable A T v).hasSum.add
    ((((endpointCosine_hasSum T).mul_left (Real.sin (v * T))).sub
      ((endpointCosine_hasSum A).mul_left (Real.sin (v * A)))).mul_left (3 * v))
  have h := hm.add ((((summable_quadraticSineTerm A).hasSum.mul_left (Real.cos (v * A))).sub
    ((summable_quadraticSineTerm T).hasSum.mul_left (Real.cos (v * T)))).mul_left (2 * v ^ 2))
  have hc := summable_mangoldtSquareCoeff.hasSum.mul_left (144 * |v| ^ 3)
  have hab : |s + 3 * v * m + 2 * v ^ 2 * b| ≤ (144 * |v| ^ 3) * c := by
    apply abs_le.mpr
    constructor
    · exact hasSum_le (fun n => (abs_le.mp (evenEulerTerm_cubic_bound A T hv n)).1) hc.neg h
    · exact hasSum_le (fun n => (abs_le.mp (evenEulerTerm_cubic_bound A T hv n)).2) h hc
  rw [rightDefect_eq_euler]
  change |(-s) / (4 * Real.pi) - (3 * v / (4 * Real.pi) * m + v ^ 2 / (2 * Real.pi) * b)| ≤ _
  have hfrac : (-s) / (4 * Real.pi) - (3 * v / (4 * Real.pi) * m +
      v ^ 2 / (2 * Real.pi) * b) = -(s + 3 * v * m + 2 * v ^ 2 * b) / (4 * Real.pi) := by
    field_simp [Real.pi_ne_zero] <;> ring
  rw [hfrac, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 4 * Real.pi)]
  exact (div_le_div_of_nonneg_right hab (by positivity : 0 ≤ 4 * Real.pi)).trans_eq (by ring)

/-- At reciprocal frequency the remaining Euler error is little-o of the
quadratic scale, along all heights. -/
theorem rightDefect_quadratic_reciprocal_isLittleO (A : ℝ) :
    Asymptotics.IsLittleO atTop
      (fun T : ℝ => rightDefect A T T⁻¹ - quadraticEulerReading A T T⁻¹)
      (fun T : ℝ => (T⁻¹) ^ 2) := by
  let c := (144 / (4 * Real.pi)) * (∑' n, mangoldtSquareCoeff n)
  have hc : Tendsto (fun T : ℝ => c * T⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0)).const_mul c
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop (4 : ℝ), hc.eventually_lt_const hε] with T hT hsmall
  have ht : 0 < T := by linarith
  have hi := inv_pos.mpr ht
  have hv : |T⁻¹| ≤ 1 / 4 := by
    rw [abs_of_pos hi, ← one_div, div_le_div_iff₀ ht (by norm_num : (0 : ℝ) < 4)]
    linarith
  have h := rightDefect_quadraticEulerReading_bound A T hv
  rw [abs_of_pos hi] at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg T⁻¹)]
  calc
    _ ≤ c * (T⁻¹) ^ 3 := h
    _ = (c * T⁻¹) * (T⁻¹) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall.le (sq_nonneg _)

#print axioms rightDefect_quadraticEulerReading_bound
#print axioms rightDefect_quadratic_reciprocal_isLittleO

#print axioms rightDefect_reciprocal_bound
#print axioms rightDefect_reciprocal_isBigO

end RiemannResearch.Analysis.ReciprocalMellinSides
