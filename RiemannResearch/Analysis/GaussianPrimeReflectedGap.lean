import RiemannResearch.Analysis.GaussianPrimeCancellation
import RiemannResearch.Analysis.GaussianPrimeDeficit
import RiemannResearch.Analysis.HurwitzEulerMaclaurin
import RiemannResearch.Analysis.HurwitzBernoulliCells
import Mathlib.Tactic.LinearCombination
import Lean.Util.CollectAxioms

/-!
# Uniform Gaussian decay on complete blocks of prime readings

We sharpen the Euler–Maclaurin calculation in PrimeContourGaussianOccurrence.
The product is kept exact until the arithmetic–geometric mean inequality.
Reflection gives a lower bound for every positive zero without RH.
The transfer to Gaussian prime readings uses RH.
Source: user-provided cell-mean refinement. Retaining the signed fourth
integral also gives a stronger unconditional triple-product estimate.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- The exact remainder at a positive zero, without a restriction on height. -/
theorem zero_remainder_product {s : ℂ} (hz : IsNontrivialZero s) (ht : 0 < s.im) :
    s * (s - 1) * HurwitzEulerMaclaurin.remainderIntegral 1 s = 1 := by
  have hσ := hz.2.1
  have hs : s - 1 ≠ 0 := sub_ne_zero.mpr (fun he => by simp [he] at ht)
  have hsp : s + 1 ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
    linarith
  let R := HurwitzEulerMaclaurin.remainderIntegral 1 s
  have hEM := HurwitzEulerMaclaurin.hurwitzZeta_eq_eulerMaclaurinValue
    (q := 1) (by norm_num) le_rfl (show -1 < s.re by linarith) ht.ne'
  rw [show ((1:ℝ) : UnitAddCircle) = 0 from AddCircle.coe_period 1,
    HurwitzZeta.hurwitzZeta_zero, hz.1] at hEM
  have hzero : (1 / 2 + 1/(s-1)) - (s*(s+1)/2)*R = 0 := by
    simpa [HurwitzEulerMaclaurin.eulerMaclaurinValue, R] using hEM.symm
  have he : (s+1)/(2*(s-1)) = (s*(s+1)/2)*R := calc
    _ = 1 / 2 + 1/(s-1) := by field_simp [hs]; ring
    _ = _ := sub_eq_zero.mp hzero
  have hh := (div_eq_iff (mul_ne_zero (by norm_num) hs)).mp he
  have hprod : (s+1)*(1-s*(s-1)*R) = 0 := by linear_combination hh
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hsp)).symm

theorem height_sq_lower {s : ℂ} (hz : IsNontrivialZero s) (ht : 0 < s.im) :
    6 * (s.re + 1) ≤ s.im ^ 2 + (s.re - 1 / 2) ^ 2 + 1 / 4 := by
  have hs := hz.2.1
  have h := HurwitzEulerMaclaurin.norm_remainderIntegral_six (q := 1) (s := s)
    (by norm_num) (by linarith)
  rw [Real.one_rpow] at h
  have h1 := congrArg norm (zero_remainder_product hz ht)
  rw [norm_one, norm_mul, norm_mul] at h1
  have hp : 6 * (s.re + 1) ≤ ‖s‖ * ‖s - 1‖ := by
    have hc := mul_le_mul_of_nonneg_left h (mul_nonneg (norm_nonneg s) (norm_nonneg (s - 1)))
    rw [h1, ← mul_div_assoc, mul_one] at hc
    simpa only [one_mul] using (le_div_iff₀ (by positivity : 0 < 6 * (s.re + 1))).mp hc
  apply hp.trans
  have hs2 := Complex.sq_norm s
  have hs12 := Complex.sq_norm (s - 1)
  rw [Complex.normSq_apply] at hs2 hs12
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at hs12
  nlinarith only [hs2, hs12, sq_nonneg (‖s‖ - ‖s - 1‖)]

/-- Reflection chooses the better real part. The linear gains in the
displacement are retained even before imposing RH. -/
theorem reflected_height_sq_lower {s : ℂ} (hz : IsNontrivialZero s) (ht : 0 < s.im) :
    35 / 4 + 6 * |s.re - 1 / 2| - (s.re - 1 / 2) ^ 2 ≤ s.im ^ 2 := by
  rcases le_total (1 / 2 : ℝ) s.re with hr | hr
  · rw [abs_of_nonneg (sub_nonneg.mpr hr)]
    linarith [height_sq_lower hz ht]
  · have h := height_sq_lower (zetaSeam.reflect_zero s hz) (by rwa [reflect_im])
    rw [reflect_re, reflect_im] at h
    rw [abs_of_nonpos (sub_nonpos.mpr hr)]
    linarith

theorem ordinate_sq_floor (z : PositiveZero) : 35 / 4 ≤ z.1.im ^ 2 := by
  have hz := positive_zero_in_strip z.2.1 z.2.2
  apply le_trans _ (reflected_height_sq_lower hz z.2.2)
  have hd : |z.1.re - 1 / 2| ≤ 6 :=
    abs_le.mpr ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
  nlinarith only [mul_le_mul_of_nonneg_left hd (abs_nonneg (z.1.re - 1 / 2)),
    sq_abs (z.1.re - 1 / 2)]

/-- The factors s+2 and s+3 in the signed correction cancel at a zero. -/
theorem zero_fourth_product {s : ℂ} (hz : IsNontrivialZero s) (ht : 0 < s.im) :
    s * (s-1) * (s+1) * HurwitzEulerMaclaurin.fourthIntegral 1 s = 2 := by
  have hs := hz.2.1
  have h := HurwitzEulerMaclaurin.signed_correction (q := 1) (by norm_num)
    (s := s) (by linarith)
  rw [Complex.ofReal_one, Complex.one_cpow] at h
  have h₁ : s + 1 ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    simp at this
    linarith
  have h₂ : s + 2 ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    simp at this
    linarith
  have h₃ : s + 3 ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    simp at this
    linarith
  have hr := zero_remainder_product hz ht
  field_simp [h₁] at h
  apply mul_left_cancel₀ (mul_ne_zero h₂ h₃)
  linear_combination -s*(s-1)*h + 12*(s+1)*hr

theorem triple_norm_lower {s : ℂ} (hz : IsNontrivialZero s) (ht : 0 < s.im) :
    60 * (s.re+3) ≤ ‖s‖ * ‖s-1‖ * ‖s+1‖ := by
  have hs := hz.2.1
  have h := HurwitzEulerMaclaurin.norm_fourthIntegral_le (q := 1) (by norm_num)
    (s := s) (by linarith)
  rw [Real.one_rpow] at h
  have h1 := congrArg norm (zero_fourth_product hz ht)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat] at h1
  have hc := mul_le_mul_of_nonneg_left h
    (mul_nonneg (mul_nonneg (norm_nonneg s) (norm_nonneg (s-1))) (norm_nonneg (s+1)))
  rw [h1, ← mul_div_assoc, mul_one] at hc
  linarith [(le_div_iff₀ (by positivity : 0 < 30 * (s.re + 3))).mp hc]

private theorem right_height {s : ℂ} (hz : IsNontrivialZero s) (ht : 0 < s.im)
    (hr : 1 / 2 ≤ s.re) : 34 < s.im ^ 2 := by
  by_contra! ha
  have hs := hz.2.2
  have h₀ := Complex.sq_norm s
  have h₁ := Complex.sq_norm (s-1)
  have h₂ := Complex.sq_norm (s+1)
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im, sub_zero, add_zero] at h₀ h₁ h₂
  have hp : ‖s‖ * ‖s-1‖ ≤ 69/2 := by
    nlinarith [sq_nonneg (‖s‖ - ‖s-1‖)]
  have hu : ‖s+1‖ ≤ 152/25 + (s.re-1 / 2) := by
    nlinarith [norm_nonneg (s+1)]
  have hc := (triple_norm_lower hz ht).trans
    (mul_le_mul hp hu (norm_nonneg _) (by norm_num))
  linarith

/-- Unconditional. No zero table or critical-line hypothesis. -/
theorem ordinate_sq_oscillation (z : PositiveZero) : 34 < z.1.im ^ 2 := by
  have hz := positive_zero_in_strip z.2.1 z.2.2
  rcases le_total (1 / 2 : ℝ) z.1.re with hr | hr
  · exact right_height hz z.2.2 hr
  · have h := right_height (zetaSeam.reflect_zero z.1 hz) (by rw [reflect_im]; exact z.2.2)
      (by rw [reflect_re]; linarith)
    rwa [reflect_im] at h

end RiemannResearch.Analysis.ActualZeroOrdinate

namespace RiemannResearch.Analysis.GaussianPrimePowerTest
open ActualZeroOrdinate PrimeRuns
open MontgomeryFormFactor PrimePhasePassage PrimePhasePassage.SharedArray

/-- Simultaneously valid up to the oscillatory rate, subject to the
scale condition in primeReading_gap. -/
theorem primeReading_rate (hRH : RiemannHypothesis) {k m : ℕ}
    {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 17 / 2) (hk : 2 ≤ k)
    (hs : 10 * r ≤ (k:ℝ)^2) (hm : 0 < m) :
    |primeReading k m - 1 / 2| ≤ cancellationCost r *
      Real.exp (-r * ((m:ℝ) * (k:ℝ)^2)) := by
  refine primeReading_gap hRH hr ?_ hk hs hm
  intro z
  linarith [ordinate_sq_oscillation z]

/-- Undoing the normalization costs exactly w/16. -/
theorem finite_primes_rate (hRH : RiemannHypothesis) {k m : ℕ}
    {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 17 / 2) (hk : 2 ≤ k) (hs : 10 * r ≤ (k:ℝ)^2) (hm : 0 < m) :
    let x := (m : ℝ) * (k : ℝ) ^ 4
    let w := (m : ℝ) * (k : ℝ) ^ 2
    |finiteGaussianPrimes k m - (Real.exp (x + w / 4) - Real.exp (x / 2 + w / 16) / 2)| ≤
      cancellationCost r * Real.exp (x / 2 - (r - 1 / 16) * w) := by
  intro x w
  let B := Real.exp (x / 2 + w / 16)
  have hp : 0 < B := Real.exp_pos _
  have he := primeReading_rate hRH hr hu hk hs hm
  change |(Real.exp (x + w / 4) - finiteGaussianPrimes k m) / B - 1 / 2| ≤
    cancellationCost r * Real.exp (-r * w) at he
  have hr := mul_le_mul_of_nonneg_right he (abs_nonneg B)
  rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hp.ne'] at hr
  rw [show finiteGaussianPrimes k m - (Real.exp (x + w / 4) - Real.exp (x / 2 + w / 16) / 2) =
    -((Real.exp (x + w / 4) - finiteGaussianPrimes k m) - 1 / 2 * B) by unfold B; ring, abs_neg]
  refine hr.trans (le_of_eq ?_)
  rw [abs_of_pos hp, mul_assoc]
  unfold B
  rw [← Real.exp_add, show -r * w + (x / 2 + w / 16) = x / 2 - (r - 1 / 16) * w by ring]

/-- Arithmetic progressions can start anywhere. The estimate is independent of
the length, even if it grows faster than any fixed function of k. -/
theorem block_total_rate (hRH : RiemannHypothesis) {k M d : ℕ}
    {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 17 / 2) (hk : 2 ≤ k) (hs : 10 * r ≤ (k:ℝ)^2)
    (hM : 0 < M) (hd : 0 < d) (L : ℕ) :
    let q := Real.exp (-r * ((d : ℝ) * (k : ℝ) ^ 2))
    (1 - q) * (∑ j ∈ Finset.range L, |primeReading k (d * (M + j)) - 1 / 2|) ≤
      cancellationCost r * q ^ M * (1 - q ^ L) := by
  intro q
  have hq : q ≤ 1 := Real.exp_le_one_iff.mpr (by
    have hp := mul_nonneg hr
      (mul_nonneg (Nat.cast_nonneg d) (sq_nonneg (k : ℝ)))
    linarith)
  have hsum : (∑ j ∈ Finset.range L, |primeReading k (d * (M + j)) - 1 / 2|) ≤
      ∑ j ∈ Finset.range L, cancellationCost r * q ^ M * q ^ j := by
    apply Finset.sum_le_sum
    intro j _
    refine (primeReading_rate hRH hr hu hk hs (Nat.mul_pos hd (Nat.add_pos_left hM j))).trans_eq ?_
    rw [mul_assoc, ← pow_add]
    unfold q
    rw [← Real.exp_nat_mul]
    push_cast
    congr 2
    ring
  refine (mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hq)).trans_eq ?_
  rw [← Finset.mul_sum]
  have hg := geom_sum_mul q L
  linear_combination -cancellationCost r * q ^ M * hg

/-- A simultaneous estimate, with no upper bound on the power m. -/
theorem primeReading_23 (hRH : RiemannHypothesis) {k m : ℕ}
    (hk : 4 ≤ k) (hm : 0 < m) :
    |primeReading k m - 1 / 2| ≤ cancellationCost (23 / 16) *
      Real.exp (-(23 / 16) * ((m : ℝ) * (k : ℝ) ^ 2)) := by
  exact primeReading_rate hRH (k := k) (r := 23 / 16) (by norm_num) (by norm_num) (by omega)
    (by
      have h : (4 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith) hm

/-- In the unnormalized finite prime sum this saves 11w/8 in the exponent. -/
theorem finite_primes_23 (hRH : RiemannHypothesis) {k m : ℕ}
    (hk : 4 ≤ k) (hm : 0 < m) :
    let x := (m : ℝ) * (k : ℝ) ^ 4
    let w := (m : ℝ) * (k : ℝ) ^ 2
    |finiteGaussianPrimes k m - (Real.exp (x + w / 4) - Real.exp (x / 2 + w / 16) / 2)| ≤
      cancellationCost (23 / 16) * Real.exp (x / 2 - 11 * w / 8) := by
  intro x w
  rw [show x / 2 - 11 * w / 8 = x / 2 - (23 / 16 - 1 / 16) * w by ring]
  exact finite_primes_rate hRH (k := k) (r := 23 / 16) (by norm_num) (by norm_num) (by omega)
    (by
      have h : (4 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith) hm

theorem block_total_23 (hRH : RiemannHypothesis) {k M d : ℕ}
    (hk : 4 ≤ k) (hM : 0 < M) (hd : 0 < d) (L : ℕ) :
    let q := Real.exp (-(23 / 16) * ((d : ℝ) * (k : ℝ) ^ 2))
    (1 - q) * (∑ j ∈ Finset.range L, |primeReading k (d * (M + j)) - 1 / 2|) ≤
      cancellationCost (23 / 16) * q ^ M * (1 - q ^ L) := by
  exact block_total_rate hRH (k := k) (r := 23 / 16) (by norm_num) (by norm_num) (by omega)
    (by
      have h : (4 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith) hM hd L

/-- A simultaneous estimate, with no upper bound on the power m. -/
theorem primeReading_35 (hRH : RiemannHypothesis) {k m : ℕ}
    (hk : 5 ≤ k) (hm : 0 < m) :
    |primeReading k m - 1 / 2| ≤ cancellationCost (35 / 16) *
      Real.exp (-(35 / 16) * ((m : ℝ) * (k : ℝ) ^ 2)) := by
  exact primeReading_rate hRH (k := k) (r := 35 / 16) (by norm_num) (by norm_num) (by omega)
    (by
      have h : (5 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith) hm

/-- In the unnormalized finite prime sum this saves 17w/8 in the exponent. -/
theorem finite_primes_35 (hRH : RiemannHypothesis) {k m : ℕ}
    (hk : 5 ≤ k) (hm : 0 < m) :
    let x := (m : ℝ) * (k : ℝ) ^ 4
    let w := (m : ℝ) * (k : ℝ) ^ 2
    |finiteGaussianPrimes k m - (Real.exp (x + w / 4) - Real.exp (x / 2 + w / 16) / 2)| ≤
      cancellationCost (35 / 16) * Real.exp (x / 2 - 17 * w / 8) := by
  intro x w
  rw [show x / 2 - 17 * w / 8 = x / 2 - (35 / 16 - 1 / 16) * w by ring]
  exact finite_primes_rate hRH (k := k) (r := 35 / 16) (by norm_num) (by norm_num) (by omega)
    (by
      have h : (5 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith) hm

theorem block_total_35 (hRH : RiemannHypothesis) {k M d : ℕ}
    (hk : 5 ≤ k) (hM : 0 < M) (hd : 0 < d) (L : ℕ) :
    let q := Real.exp (-(35 / 16) * ((d : ℝ) * (k : ℝ) ^ 2))
    (1 - q) * (∑ j ∈ Finset.range L, |primeReading k (d * (M + j)) - 1 / 2|) ≤
      cancellationCost (35 / 16) * q ^ M * (1 - q ^ L) := by
  exact block_total_rate hRH (k := k) (r := 35 / 16) (by norm_num) (by norm_num) (by omega)
    (by
      have h : (5 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith) hM hd L

/-- A simultaneous estimate, with no upper bound on the power m. -/
theorem primeReading_oscillation (hRH : RiemannHypothesis) {k m : ℕ}
    (hk : 10 ≤ k) (hm : 0 < m) :
    |primeReading k m - 1 / 2| ≤ cancellationCost (17 / 2) *
      Real.exp (-(17 / 2) * ((m : ℝ) * (k : ℝ) ^ 2)) := by
  exact primeReading_rate hRH (k := k) (r := 17 / 2) (by norm_num) (by norm_num) (by omega)
    (by
      have h : (10 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith) hm

/-- In the unnormalized finite prime sum this saves 135w/16 in the exponent. -/
theorem finite_primes_oscillation (hRH : RiemannHypothesis) {k m : ℕ}
    (hk : 10 ≤ k) (hm : 0 < m) :
    let x := (m : ℝ) * (k : ℝ) ^ 4
    let w := (m : ℝ) * (k : ℝ) ^ 2
    |finiteGaussianPrimes k m - (Real.exp (x + w / 4) - Real.exp (x / 2 + w / 16) / 2)| ≤
      cancellationCost (17 / 2) * Real.exp (x / 2 - 135 * w / 16) := by
  intro x w
  rw [show x / 2 - 135 * w / 16 = x / 2 - (17 / 2 - 1 / 16) * w by ring]
  exact finite_primes_rate hRH (k := k) (r := 17 / 2) (by norm_num) (by norm_num) (by omega)
    (by
      have h : (10 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith) hm

theorem block_total_oscillation (hRH : RiemannHypothesis) {k M d : ℕ}
    (hk : 10 ≤ k) (hM : 0 < M) (hd : 0 < d) (L : ℕ) :
    let q := Real.exp (-(17 / 2) * ((d : ℝ) * (k : ℝ) ^ 2))
    (1 - q) * (∑ j ∈ Finset.range L, |primeReading k (d * (M + j)) - 1 / 2|) ≤
      cancellationCost (17 / 2) * q ^ M * (1 - q ^ L) := by
  exact block_total_rate hRH (k := k) (r := 17 / 2) (by norm_num) (by norm_num) (by omega)
    (by
      have h : (10 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith) hM hd L

theorem centered_oscillation (hRH : RiemannHypothesis) {a : ℝ} (ha : a < 17 / 2) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m →
      |primeReading k m - 1 / 2| < Real.exp (-a * ((m : ℝ) * (k : ℝ) ^ 2)) := by
  have ht : Tendsto (fun k : ℕ => (k : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hp := sub_pos.mpr ha
  have hlim := Real.tendsto_exp_atTop.comp (ht.const_mul_atTop hp)
  filter_upwards [eventually_ge_atTop 10, hlim.eventually_gt_atTop (cancellationCost (17 / 2))]
    with k hk he m hm
  refine (primeReading_oscillation hRH hk hm).trans_lt ?_
  refine (mul_lt_mul_of_pos_right he (Real.exp_pos _)).trans_le ?_
  change Real.exp ((17 / 2 - a) * (k : ℝ) ^ 2) * _ ≤ _
  rw [← Real.exp_add, Real.exp_le_exp]
  have h₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  linarith only [mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (sq_nonneg (k : ℝ)) h₁) hp.le]

theorem centered_23 (hRH : RiemannHypothesis) {a : ℝ} (ha : a < 23 / 16) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m →
      |primeReading k m - 1 / 2| < Real.exp (-a * ((m : ℝ) * (k : ℝ) ^ 2)) := by
  exact centered_oscillation hRH (by linarith)

/-- Every fixed positive rate below 17 / 2, including 35/16, works on
an arbitrary prescribed positive stride. -/
theorem prescribed_stride_rate_iff_rh (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) (A : ℝ)
    {a : ℝ} (ha : 0 < a) (hu : a < 17 / 2) :
    (∃ᶠ k : ℕ in atTop, ∀ j : ℕ, 0 < j → j ≤ sparseWidth 1 A k →
      |primeReading k (d k * j) - 1 / 2| <
        Real.exp (-a * (((d k * j : ℕ) : ℝ) * (k : ℝ) ^ 2))) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply (cofinal_sparse_deficit_iff_RH A).mp
    have ht : Tendsto (fun k : ℕ => (k : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
    apply (h.and_eventually ((ht.const_mul_atTop ha).eventually_ge_atTop 1)).mono
    rintro k ⟨hw,hk⟩
    refine ⟨d k, hd k, ?_⟩
    intro j hj hj'
    have hn : (1 : ℝ) ≤ (↑(d k * j) : ℝ) := by exact_mod_cast Nat.mul_pos (hd k) hj
    have hx : Real.exp (-a * (((d k * j : ℕ) : ℝ) * (k : ℝ) ^ 2)) ≤ 1 / 2 := by
      rw [neg_mul, Real.exp_neg, inv_eq_one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      have hp := mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (sq_nonneg (k : ℝ)) hn) ha.le
      change 1 ≤ a * (k : ℝ)^2 at hk
      linarith [Real.add_one_le_exp (a * (((d k * j : ℕ) : ℝ) * (k : ℝ) ^ 2))]
    linarith [(abs_lt.mp (hw j hj hj')).2]
  · intro h
    apply Eventually.frequently
    filter_upwards [centered_oscillation h hu] with k hk j hj _
    exact hk (d k * j) (Nat.mul_pos (hd k) hj)

/-- A prescribed positive stride at each scale suffices. Even a cofinal
sequence of complete blocks forces RH. -/
theorem prescribed_stride_iff_rh (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) (A : ℝ) :
    (∃ᶠ k : ℕ in atTop, ∀ j : ℕ, 0 < j → j ≤ sparseWidth 1 A k →
      |primeReading k (d k * j) - 1 / 2| <
        Real.exp (-((d k * j : ℕ) : ℝ) * (k : ℝ) ^ 2)) ↔ RiemannHypothesis := by
  simpa only [neg_mul, one_mul] using
    prescribed_stride_rate_iff_rh d hd A (a := 1) (by norm_num) (by norm_num)

open Lean in
run_cmd do
  for decl in [``RiemannResearch.Analysis.HurwitzEulerMaclaurin.convex_cell_mean,
               ``RiemannResearch.Analysis.HurwitzEulerMaclaurin.norm_remainderIntegral_six,
               ``RiemannResearch.Analysis.HurwitzEulerMaclaurin.signed_correction,
               ``ordinate_sq_floor, ``ordinate_sq_oscillation,
               ``zero_fourth_product, ``triple_norm_lower,
               ``primeReading_35, ``finite_primes_35, ``block_total_35,
               ``primeReading_oscillation, ``finite_primes_oscillation,
               ``block_total_oscillation, ``centered_oscillation,
               ``prescribed_stride_rate_iff_rh,
               ``finite_primes_23,
               ``block_total_23,
               ``centered_23,
               ``prescribed_stride_iff_rh] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end RiemannResearch.Analysis.GaussianPrimePowerTest
