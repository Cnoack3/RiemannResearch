import RiemannResearch.Analysis.GaussianPrimeCancellation
import RiemannResearch.Analysis.GaussianPrimeDeficit
import RiemannResearch.Analysis.HurwitzEulerMaclaurin
import Mathlib.Tactic.LinearCombination
import Lean.Util.CollectAxioms

/-!
# Uniform Gaussian decay on complete blocks of prime readings

We sharpen the Euler–Maclaurin calculation in PrimeContourGaussianOccurrence.
The product is kept exact until the arithmetic–geometric mean inequality.
Reflection gives a lower bound for every positive zero without RH.
The transfer to Gaussian prime readings uses RH.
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
  have hzero : (1/2 + 1/(s-1)) - (s*(s+1)/2)*R = 0 := by
    simpa [HurwitzEulerMaclaurin.eulerMaclaurinValue, R] using hEM.symm
  have he : (s+1)/(2*(s-1)) = (s*(s+1)/2)*R := calc
    _ = 1/2 + 1/(s-1) := by field_simp [hs]; ring
    _ = _ := sub_eq_zero.mp hzero
  have hh := (div_eq_iff (mul_ne_zero (by norm_num) hs)).mp he
  have hprod : (s+1)*(1-s*(s-1)*R) = 0 := by linear_combination hh
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hsp)).symm

theorem height_sq_lower {s : ℂ} (hz : IsNontrivialZero s) (ht : 0 < s.im) :
    4 * (s.re + 1) ≤ s.im ^ 2 + (s.re - 1 / 2) ^ 2 + 1 / 4 := by
  have hs := hz.2.1
  have h := HurwitzEulerMaclaurin.norm_remainderIntegral_le (q := 1) (s := s)
    (by norm_num) (by linarith)
  rw [Real.one_rpow] at h
  have h1 := congrArg norm (zero_remainder_product hz ht)
  rw [norm_one, norm_mul, norm_mul] at h1
  have hp : 4 * (s.re + 1) ≤ ‖s‖ * ‖s - 1‖ := by
    have hc := mul_le_mul_of_nonneg_left h (mul_nonneg (norm_nonneg s) (norm_nonneg (s - 1)))
    rw [h1, ← mul_div_assoc, mul_one] at hc
    simpa only [one_mul] using (le_div_iff₀ (by positivity : 0 < 4 * (s.re + 1))).mp hc
  apply hp.trans
  have hs2 := Complex.sq_norm s
  have hs12 := Complex.sq_norm (s - 1)
  rw [Complex.normSq_apply] at hs2 hs12
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at hs12
  nlinarith only [hs2, hs12, sq_nonneg (‖s‖ - ‖s - 1‖)]

/-- Reflection chooses the better real part. The linear gains in the
displacement are retained even before imposing RH. -/
theorem reflected_height_sq_lower {s : ℂ} (hz : IsNontrivialZero s) (ht : 0 < s.im) :
    23 / 4 + 4 * |s.re - 1 / 2| - (s.re - 1 / 2) ^ 2 ≤ s.im ^ 2 := by
  rcases le_total (1 / 2 : ℝ) s.re with hr | hr
  · rw [abs_of_nonneg (sub_nonneg.mpr hr)]
    linarith [height_sq_lower hz ht]
  · have h := height_sq_lower (zetaSeam.reflect_zero s hz) (by rwa [reflect_im])
    rw [reflect_re, reflect_im] at h
    rw [abs_of_nonpos (sub_nonpos.mpr hr)]
    linarith

theorem ordinate_sq_floor (z : PositiveZero) : 23 / 4 ≤ z.1.im ^ 2 := by
  have hz := positive_zero_in_strip z.2.1 z.2.2
  apply le_trans _ (reflected_height_sq_lower hz z.2.2)
  have hd : |z.1.re - 1 / 2| ≤ 4 :=
    abs_le.mpr ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
  nlinarith only [mul_le_mul_of_nonneg_left hd (abs_nonneg (z.1.re - 1 / 2)),
    sq_abs (z.1.re - 1 / 2)]

end RiemannResearch.Analysis.ActualZeroOrdinate

namespace RiemannResearch.Analysis.GaussianPrimePowerTest
open ActualZeroOrdinate PrimeRuns
open MontgomeryFormFactor PrimePhasePassage PrimePhasePassage.SharedArray

/-- A simultaneous estimate, with no upper bound on the power m. -/
theorem primeReading_23 (hRH : RiemannHypothesis) {k m : ℕ}
    (hk : 4 ≤ k) (hm : 0 < m) :
    |primeReading k m - 1 / 2| ≤ cancellationCost (23 / 16) *
      Real.exp (-(23 / 16) * ((m : ℝ) * (k : ℝ) ^ 2)) := by
  refine primeReading_gap hRH (by norm_num) ?_ (by omega) ?_ hm
  · intro z
    linarith [ordinate_sq_floor z]
  · have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith

/-- In the unnormalized finite prime sum this saves 11w/8 in the exponent. -/
theorem finite_primes_23 (hRH : RiemannHypothesis) {k m : ℕ}
    (hk : 4 ≤ k) (hm : 0 < m) :
    let x := (m : ℝ) * (k : ℝ) ^ 4
    let w := (m : ℝ) * (k : ℝ) ^ 2
    |finiteGaussianPrimes k m - (Real.exp (x + w / 4) - Real.exp (x / 2 + w / 16) / 2)| ≤
      cancellationCost (23 / 16) * Real.exp (x / 2 - 11 * w / 8) := by
  intro x w
  let B := Real.exp (x / 2 + w / 16)
  have hp : 0 < B := Real.exp_pos _
  have he := primeReading_23 hRH hk hm
  change |(Real.exp (x + w / 4) - finiteGaussianPrimes k m) / B - 1 / 2| ≤
    cancellationCost (23 / 16) * Real.exp (-(23 / 16) * w) at he
  have hr := mul_le_mul_of_nonneg_right he (abs_nonneg B)
  rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hp.ne'] at hr
  rw [show finiteGaussianPrimes k m - (Real.exp (x + w / 4) - Real.exp (x / 2 + w / 16) / 2) =
    -((Real.exp (x + w / 4) - finiteGaussianPrimes k m) - 1 / 2 * B) by unfold B; ring, abs_neg]
  refine hr.trans (le_of_eq ?_)
  rw [abs_of_pos hp, mul_assoc]
  unfold B
  rw [← Real.exp_add, show -(23 / 16) * w + (x / 2 + w / 16) = x / 2 - 11 * w / 8 by ring]

/-- Arithmetic progressions can start anywhere. The estimate is independent of
the length, even if it grows faster than any fixed function of k. -/
theorem block_total_23 (hRH : RiemannHypothesis) {k M d : ℕ}
    (hk : 4 ≤ k) (hM : 0 < M) (hd : 0 < d) (L : ℕ) :
    let q := Real.exp (-(23 / 16) * ((d : ℝ) * (k : ℝ) ^ 2))
    (1 - q) * (∑ j ∈ Finset.range L, |primeReading k (d * (M + j)) - 1 / 2|) ≤
      cancellationCost (23 / 16) * q ^ M * (1 - q ^ L) := by
  intro q
  have hq : q ≤ 1 := Real.exp_le_one_iff.mpr (by
    have hp := mul_nonneg (by norm_num : (0 : ℝ) ≤ 23 / 16)
      (mul_nonneg (Nat.cast_nonneg d) (sq_nonneg (k : ℝ)))
    linarith)
  have hs : (∑ j ∈ Finset.range L, |primeReading k (d * (M + j)) - 1 / 2|) ≤
      ∑ j ∈ Finset.range L, cancellationCost (23 / 16) * q ^ M * q ^ j := by
    apply Finset.sum_le_sum
    intro j _
    refine (primeReading_23 hRH hk (Nat.mul_pos hd (Nat.add_pos_left hM j))).trans_eq ?_
    rw [mul_assoc, ← pow_add]
    unfold q
    rw [← Real.exp_nat_mul]
    push_cast
    congr 2
    ring
  refine (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hq)).trans_eq ?_
  rw [← Finset.mul_sum]
  have hg := geom_sum_mul q L
  linear_combination -cancellationCost (23 / 16) * q ^ M * hg

theorem centered_23 (hRH : RiemannHypothesis) {a : ℝ} (ha : a < 23 / 16) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m →
      |primeReading k m - 1 / 2| < Real.exp (-a * ((m : ℝ) * (k : ℝ) ^ 2)) := by
  have ht : Tendsto (fun k : ℕ => (k : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hp := sub_pos.mpr ha
  have hlim := Real.tendsto_exp_atTop.comp (ht.const_mul_atTop hp)
  filter_upwards [eventually_ge_atTop 4, hlim.eventually_gt_atTop (cancellationCost (23 / 16))]
    with k hk he m hm
  refine (primeReading_23 hRH hk hm).trans_lt ?_
  refine (mul_lt_mul_of_pos_right he (Real.exp_pos _)).trans_le ?_
  change Real.exp ((23 / 16 - a) * (k : ℝ) ^ 2) * _ ≤ _
  rw [← Real.exp_add, Real.exp_le_exp]
  have h₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  linarith only [mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (sq_nonneg (k : ℝ)) h₁) hp.le]

/-- A prescribed positive stride at each scale suffices. Even a cofinal
sequence of complete blocks forces RH. -/
theorem prescribed_stride_iff_rh (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) (A : ℝ) :
    (∃ᶠ k : ℕ in atTop, ∀ j : ℕ, 0 < j → j ≤ sparseWidth 1 A k →
      |primeReading k (d k * j) - 1 / 2| <
        Real.exp (-((d k * j : ℕ) : ℝ) * (k : ℝ) ^ 2)) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply (cofinal_sparse_deficit_iff_RH A).mp
    apply (h.and_eventually (eventually_ge_atTop 1)).mono
    rintro k ⟨hw,hk⟩
    refine ⟨d k, hd k, ?_⟩
    intro j hj hj'
    have hn : (1 : ℝ) ≤ (↑(d k * j) : ℝ) := by exact_mod_cast Nat.mul_pos (hd k) hj
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hx : Real.exp (-((d k * j : ℕ) : ℝ) * (k : ℝ) ^ 2) ≤ 1 / 2 := by
      rw [neg_mul, Real.exp_neg, inv_eq_one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      have hp := le_mul_of_one_le_left (sq_nonneg (k : ℝ)) hn
      nlinarith [Real.add_one_le_exp (((d k * j : ℕ) : ℝ) * (k : ℝ) ^ 2)]
    linarith [(abs_lt.mp (hw j hj hj')).2]
  · intro h
    apply Eventually.frequently
    filter_upwards [centered_23 h (by norm_num : (1 : ℝ) < 23 / 16)] with k hk j hj _
    simpa only [neg_mul, one_mul] using hk (d k * j) (Nat.mul_pos (hd k) hj)

open Lean in
run_cmd do
  for decl in [``ordinate_sq_floor,
               ``finite_primes_23,
               ``block_total_23,
               ``centered_23,
               ``prescribed_stride_iff_rh] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end RiemannResearch.Analysis.GaussianPrimePowerTest
