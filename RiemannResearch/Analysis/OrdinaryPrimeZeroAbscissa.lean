/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.NineFinitePrimeLogarithmicMargin
import RiemannResearch.Analysis.IntegerPrimeMomentCriterion
import RiemannResearch.Analysis.XiEvenGridZeroWindow
import RiemannResearch.RH.RationalZeroFreeDisks
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The supremum of the real parts of zeta zeros from ordinary prime moments

Use the radius of the real prime coefficients with cutoff 9^k, capped at
the disk tangent to the critical line. As its integer center moves right,
the left endpoint of this disk increases to the supremum of the real parts
of the nontrivial zeros. The radius characterization comes from the
Cauchy–Hadamard argument in IntegerPrimeMomentCriterion and the ordinary-prime
comparison in NineFinitePrimeLogarithmicMargin. The supremum need not be attained.

At arbitrarily large centers σ it suffices to bound all orders at the single
radius σ − 1/2 − 1/σ. The final criterion expresses this bound as a rate of
convergence of normalized prime sums to 1. The classical zero-free region
gives geometric convergence at every fixed center. Deriving the prescribed rate
directly from the signed prime sums on a cofinal set of centers remains open here.

Bombieri and Lagarias give a related arithmetic all-orders test using Li
coefficients in [Complements to Li's Criterion](https://doi.org/10.1006/jnth.1999.2392).
For explicit bounds on zeros near the right edge of the strip see Mossinghoff,
Trudgian and Yang, [Explicit zero-free regions](https://doi.org/10.1007/s40993-023-00498-y).
-/

noncomputable section
open Metric Filter Zeta23
open scoped NNReal ENNReal Topology
namespace RiemannResearch.Analysis.OrdinaryPrimeZeroAbscissa

open IntegerPrimeDisks IntegerPrimeMomentCriterion FactorialPrimeMoments
open NineFinitePrimeLogarithmicMargin

/-- The inverse prime coefficient growth, capped at the tangent radius.
The cap also covers the case of zero root growth. -/
def cappedRadius (n : ℕ) : ℝ≥0 :=
  (min (tangentRadius n : ℝ≥0∞) (primeGrowth (n+2))⁻¹).toNNReal

/-- Leftmost real point of the disk determined by the prime coefficients. -/
def leftEndpoint (n : ℕ) : ℝ := center n - (cappedRadius n : ℝ)

private theorem coe_cappedRadius (n : ℕ) :
    (cappedRadius n : ℝ≥0∞) = min (tangentRadius n : ℝ≥0∞) (primeGrowth (n+2))⁻¹ :=
  ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))

private theorem prime_radius_iff (n : ℕ) (r : ℝ≥0) (hr : r ≤ tangentRadius n) :
    (r : ℝ≥0∞) ≤ (primeGrowth (n+2))⁻¹ ↔
      ∀ z : ℂ, IsNontrivialZero z → z ∉ ball (center n : ℂ) (r : ℝ) := by
  have hrc : (r : ℝ) ≤ center n := by
    have h : (r : ℝ) ≤ center n - 1 / 2 := hr
    linarith only [h]
  calc
    _ ↔ primeGrowth (n+2) ≤ (r : ℝ≥0∞)⁻¹ := by
      constructor <;> intro he <;> simpa only [inv_inv] using ENNReal.inv_le_inv.mpr he
    _ ↔ rootGrowth (center n : ℂ) ≤ (r : ℝ≥0∞)⁻¹ := prime_growth_iff_actual n r hr
    _ ↔ _ := by
      rw [rootGrowth_eq, ENNReal.inv_le_inv]
      exact (disk_zero_free_iff_prime_radius n r hrc).symm

theorem le_cappedRadius_iff (n : ℕ) (r : ℝ≥0) :
    r ≤ cappedRadius n ↔ r ≤ tangentRadius n ∧
      ∀ z : ℂ, IsNontrivialZero z → z ∉ ball (center n : ℂ) (r : ℝ) := by
  rw [← ENNReal.coe_le_coe, coe_cappedRadius, le_min_iff, ENNReal.coe_le_coe]
  exact and_congr_right fun hr => prime_radius_iff n r hr

private theorem radius_spec (n : ℕ) : cappedRadius n ≤ tangentRadius n ∧
    ∀ z : ℂ, IsNontrivialZero z → z ∉ ball (center n : ℂ) (cappedRadius n : ℝ) :=
  (le_cappedRadius_iff n (cappedRadius n)).1 le_rfl

private theorem center_ge_two (n : ℕ) : 2 ≤ center n := by
  unfold center
  linarith only [Nat.cast_nonneg (α := ℝ) n]

theorem half_le_leftEndpoint (n : ℕ) : 1 / 2 ≤ leftEndpoint n := by
  have h : (cappedRadius n : ℝ) ≤ center n - 1 / 2 := (radius_spec n).1
  unfold leftEndpoint
  linarith only [h]

theorem leftEndpoint_le_iff (n : ℕ) {b : ℝ} (hb : 1 / 2 ≤ b) (hc : b ≤ center n) :
    leftEndpoint n ≤ b ↔
      ∀ z : ℂ, IsNontrivialZero z → center n - b ≤ dist z (center n : ℂ) := by
  let r : ℝ≥0 := ⟨center n - b, sub_nonneg.mpr hc⟩
  have hr : r ≤ tangentRadius n := by
    change center n - b ≤ center n - 1 / 2
    linarith only [hb]
  have he : leftEndpoint n ≤ b ↔ r ≤ cappedRadius n := by
    change center n - (cappedRadius n : ℝ) ≤ b ↔ center n - b ≤ (cappedRadius n : ℝ)
    constructor <;> intro h <;> linarith only [h]
  rw [he, le_cappedRadius_iff, and_iff_right hr]
  simp only [mem_ball, not_lt, r]
  rfl

private def realParts : Set ℝ := Complex.re '' {z : ℂ | IsNontrivialZero z}

/-- Supremum over every nontrivial zero, with no largest zero assumed. -/
def zeroAbscissa : ℝ := sSup realParts

private theorem realParts_bdd : BddAbove realParts := by
  refine ⟨1, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hz.2.2.le

private theorem half_mem : (1 / 2 : ℝ) ∈ realParts := by
  obtain ⟨z, hc, _, _, hline, _⟩ := XiFirstOrdinateCertificate.unique_first_ordinate
  have hz : z ∈ ActualZeroOrdinate.cutoff 15 := by simp [hc]
  exact ⟨z, (ActualZeroOrdinate.mem_cutoff.mp hz).1, hline⟩

theorem zero_re_le_abscissa {z : ℂ} (hz : IsNontrivialZero z) : z.re ≤ zeroAbscissa :=
  le_csSup realParts_bdd ⟨z, hz, rfl⟩

theorem zeroAbscissa_bounds : 1 / 2 ≤ zeroAbscissa ∧ zeroAbscissa ≤ 1 := by
  refine ⟨le_csSup realParts_bdd half_mem, csSup_le ⟨_, half_mem⟩ ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hz.2.2.le

theorem leftEndpoint_le_zeroAbscissa (n : ℕ) : leftEndpoint n ≤ zeroAbscissa := by
  have h := zeroAbscissa_bounds
  apply (leftEndpoint_le_iff n h.1 (by linarith only [h.2, center_ge_two n])).2
  intro z hz
  have h := Complex.abs_re_le_norm (z - (center n : ℂ))
  simp only [Complex.sub_re, Complex.ofReal_re] at h
  rw [dist_eq_norm]
  linarith only [(abs_le.mp h).1, zero_re_le_abscissa hz]

theorem monotone_leftEndpoint : Monotone leftEndpoint := by
  intro n m hnm
  have hc : center n ≤ center m := by
    unfold center
    exact_mod_cast Nat.add_le_add_right hnm 2
  have hm := (leftEndpoint_le_zeroAbscissa m).trans zeroAbscissa_bounds.2
  apply (leftEndpoint_le_iff n (half_le_leftEndpoint m) (by linarith [center_ge_two n])).2
  intro z hz
  have hdist := (leftEndpoint_le_iff m (half_le_leftEndpoint m)
    (by linarith [center_ge_two m])).1 le_rfl z hz
  have hshift : dist (center n : ℂ) (center m : ℂ) = center m - center n := by
    calc
      _ = |center n - center m| := by
        rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      _ = center m - center n := by
        rw [abs_of_nonpos (sub_nonpos.mpr hc)]
        ring
  have htriangle := dist_triangle z (center n : ℂ) (center m : ℂ)
  rw [hshift] at htriangle
  linarith only [hdist, htriangle]

/-- The exact loss in the left endpoint for a single zero of ordinate γ. -/
theorem center_sub_dist_eq (n : ℕ) {z : ℂ} (hz : IsNontrivialZero z) :
    center n - dist z (center n : ℂ) = z.re -
      z.im^2 / (dist z (center n : ℂ) + (center n - z.re)) := by
  have hpos : 0 < dist z (center n : ℂ) + (center n - z.re) := by
    linarith only [(dist_nonneg : 0 ≤ dist z (center n : ℂ)), center_ge_two n, hz.2.2]
  field_simp [hpos.ne']
  nlinarith only [real_center_dist_sq n z]

/-- A zero forces an explicit one-sided error of order γ²/σ at integer center σ. -/
theorem re_sub_ordinate_error_le (n : ℕ) {z : ℂ} (hz : IsNontrivialZero z) :
    z.re - z.im^2 / (2 * (center n - z.re)) ≤ leftEndpoint n := by
  have hc : 0 < center n - z.re := by linarith only [center_ge_two n, hz.2.2]
  have hd : center n - z.re ≤ dist z (center n : ℂ) := by
    have h := Complex.abs_re_le_norm (z - (center n : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at h
    rw [dist_eq_norm]
    linarith only [(abs_le.mp h).1]
  have hden : 0 < 2 * (center n - z.re) := by positivity
  have hdiv := div_le_div_of_nonneg_left (sq_nonneg z.im) hden
    (by linarith only [hd] : 2 * (center n - z.re) ≤ dist z (center n : ℂ) + (center n - z.re))
  have hrad : (cappedRadius n : ℝ) ≤ dist z (center n : ℂ) := le_of_not_gt
    (fun h => (radius_spec n).2 z hz (mem_ball.mpr h))
  unfold leftEndpoint
  linarith only [hdiv, hrad, center_sub_dist_eq n hz]

theorem isLUB_leftEndpoint : IsLUB (Set.range leftEndpoint) zeroAbscissa := by
  constructor
  · rintro _ ⟨n, rfl⟩
    exact leftEndpoint_le_zeroAbscissa n
  · intro b hb
    apply csSup_le (show realParts.Nonempty from ⟨_, half_mem⟩)
    rintro _ ⟨z, hz, rfl⟩
    have hzero : IsNontrivialZero z := hz
    by_contra! he
    have hgap : 0 < z.re - b := sub_pos.mpr he
    obtain ⟨n, hn⟩ := exists_nat_gt (z.im^2 / (2 * (z.re - b)))
    have hgt : z.im^2 / (2 * (z.re - b)) < center n - z.re := by
      unfold center
      linarith only [hn, hzero.2.2]
    have hmul := (div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hgap)).mp hgt
    have hc : 0 < center n - z.re := by linarith only [center_ge_two n, hzero.2.2]
    have herr : z.im^2 / (2 * (center n - z.re)) < z.re - b := by
      apply (div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hc)).mpr
      nlinarith only [hmul]
    have hu : leftEndpoint n ≤ b := hb (Set.mem_range_self n)
    linarith only [hu, re_sub_ordinate_error_le n hzero, herr]

/-- The capped left endpoints computed from ordinary primes recover the
supremum over all nontrivial zeros. -/
theorem tendsto_leftEndpoint : Tendsto leftEndpoint atTop (𝓝 zeroAbscissa) :=
  tendsto_atTop_isLUB monotone_leftEndpoint isLUB_leftEndpoint

theorem zeroAbscissa_eq_half_iff_RH : zeroAbscissa = 1 / 2 ↔ RiemannHypothesis := by
  have h : RiemannHypothesis ↔ ∀ z : ℂ, IsNontrivialZero z → z.re ≤ 1 / 2 := by
    simpa only [show (1 - (1 / 2) : ℝ) = 1 / 2 by norm_num] using
      RiemannResearch.RH.RationalZeroFreeDisks.riemannHypothesis_iff_half_disks.trans
        (RiemannResearch.RH.RationalZeroFreeDisks.rationalDiskBound_iff
          (by norm_num : (0 : ℝ) ≤ 1 / 2))
  constructor
  · intro he
    exact h.mpr fun z hz => (zero_re_le_abscissa hz).trans he.le
  · intro hrh
    apply le_antisymm _ zeroAbscissa_bounds.1
    apply csSup_le (show realParts.Nonempty from ⟨_, half_mem⟩)
    rintro _ ⟨z, hz, rfl⟩
    exact h.mp hrh z hz

theorem tendsto_half_iff_RH : Tendsto leftEndpoint atTop (𝓝 (1 / 2 : ℝ)) ↔ RiemannHypothesis := by
  constructor
  · exact fun h => zeroAbscissa_eq_half_iff_RH.mp (tendsto_nhds_unique tendsto_leftEndpoint h)
  · intro h
    simpa only [zeroAbscissa_eq_half_iff_RH.mpr h] using tendsto_leftEndpoint

/-- The finite window at height 1007/50 pins down the same global prime observable
at every integer center from 2 through 406. -/
theorem leftEndpoint_eq_half_through_406 (n : ℕ) (hs : n + 2 ≤ 406) :
    leftEndpoint n = 1 / 2 := by
  have hg : rootGrowth (center n : ℂ) ≤ (tangentRadius n : ℝ≥0∞)⁻¹ := by
    apply FiniteHeightPrimeMomentBounds.factorial_growth_of_height_square n
      (H := 1007 / 50) (by norm_num)
    · intro z hz hγ
      exact (XiEvenGridZeroWindow.simple_critical_through_1007_div_50 ⟨z, hz⟩ hγ).2.le
    · have hn : (n : ℝ) + 2 ≤ 406 := by exact_mod_cast hs
      exact hn.trans (by norm_num)
  have hsafe := (diskSafe_iff_factorial_prime_growth n).2 hg
  have he : cappedRadius n = tangentRadius n :=
    le_antisymm (radius_spec n).1 ((le_cappedRadius_iff n _).2 ⟨le_rfl, hsafe⟩)
  unfold leftEndpoint
  rw [he]
  change center n - (center n - 1 / 2) = 1 / 2
  ring

/-- One prescribed rational radius at a center σ. -/
def diagonalRadius (n : ℕ) : ℝ := center n - 1 / 2 - 1 / center n

private theorem diagonal_bounds (n : ℕ) : 0 < diagonalRadius n ∧ diagonalRadius n < radius n := by
  have hc := center_ge_two n
  have hp : 0 < center n := by linarith only [hc]
  have hrec : 1 / center n ≤ 1 := (div_le_iff₀ hp).2 (by linarith only [hc])
  have hpos : 0 < 1 / center n := one_div_pos.mpr hp
  unfold diagonalRadius radius
  constructor <;> linarith only [hc, hrec, hpos]

/-- Boundedness of the signed finite ordinary-prime coefficients at just one
radius. The bound may depend on the center and holds for every derivative order. -/
def boundedDiagonal (n : ℕ) : Prop :=
  ∃ B : ℕ, ∀ k : ℕ,
    |PurePrimeFactorialHeads.pureCoefficient (n + 2) k (9 ^ k)| * diagonalRadius n ^ k ≤ (B : ℝ)

private theorem endpoint_le_of_boundedDiagonal {n : ℕ} (h : boundedDiagonal n) :
    leftEndpoint n ≤ 1 / 2 + 1 / center n := by
  let r : ℝ≥0 := ⟨diagonalRadius n, (diagonal_bounds n).1.le⟩
  have hr : r ≤ tangentRadius n := (diagonal_bounds n).2.le
  have hg : primeGrowth (n + 2) ≤ (r : ℝ≥0∞)⁻¹ := by
    apply (FiniteFactorialGrowth.growth_iff_rational_bounds _ r).2
    obtain ⟨B, hB⟩ := h
    intro q hq hqr
    refine ⟨B, fun k => ?_⟩
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hqr.le k) (abs_nonneg _)).trans (hB k)
  have hgr : (r : ℝ≥0∞) ≤ (primeGrowth (n + 2))⁻¹ := by
    simpa only [inv_inv] using ENNReal.inv_le_inv.mpr hg
  have hrad := (le_cappedRadius_iff n r).2 ⟨hr, (prime_radius_iff n r hr).mp hgr⟩
  change center n - 1 / 2 - 1 / center n ≤ (cappedRadius n : ℝ) at hrad
  unfold leftEndpoint
  linarith only [hrad]

private theorem boundedDiagonal_of_RH (h : RiemannHypothesis) (n : ℕ) : boundedDiagonal n := by
  have hleft := (leftEndpoint_le_zeroAbscissa n).trans (zeroAbscissa_eq_half_iff_RH.mpr h).le
  have hdist := (leftEndpoint_le_iff n le_rfl (by linarith only [center_ge_two n])).1 hleft
  have hr : (tangentRadius n : ℝ≥0∞) ≤ (primeGrowth (n + 2))⁻¹ := by
    apply (prime_radius_iff n _ le_rfl).2
    intro z hz
    exact fun hb => (not_lt.mpr (hdist z hz)) (mem_ball.mp hb)
  have hg : primeGrowth (n + 2) ≤ (tangentRadius n : ℝ≥0∞)⁻¹ := by
    simpa only [inv_inv] using ENNReal.inv_le_inv.mpr hr
  obtain ⟨q, hq, hqr⟩ := exists_rat_btwn (diagonal_bounds n).2
  obtain ⟨B, hB⟩ := (FiniteFactorialGrowth.growth_iff_rational_bounds _ (tangentRadius n)).1 hg
    q ((diagonal_bounds n).1.trans hq) hqr
  refine ⟨B, fun k => ?_⟩
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (diagonal_bounds n).1.le hq.le k)
    (abs_nonneg _)).trans (hB k)

/-- Global RH needs all orders at only the single radius σ−1/2−1/σ on a
cofinal set of integer centers. The prime cutoff is 9^k at order k. -/
theorem cofinal_diagonal_iff_RH :
    (∀ N : ℕ, ∃ n ≥ N, boundedDiagonal n) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply zeroAbscissa_eq_half_iff_RH.mp
    apply le_antisymm _ zeroAbscissa_bounds.1
    apply isLUB_leftEndpoint.2
    rintro _ ⟨m, rfl⟩
    by_contra! he
    have hgap : 0 < leftEndpoint m - 1 / 2 := sub_pos.mpr he
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (leftEndpoint m - 1 / 2))
    obtain ⟨n, hn, hbd⟩ := h (max N m)
    have hNm : (N : ℝ) ≤ n := by exact_mod_cast ((le_max_left N m).trans hn)
    have hc : 1 / (leftEndpoint m - 1 / 2) < center n := by
      unfold center
      linarith only [hN, hNm]
    have hp : 0 < center n := by linarith only [center_ge_two n]
    have hrec : 1 / center n < leftEndpoint m - 1 / 2 := by
      apply (div_lt_iff₀ hp).2
      nlinarith only [(div_lt_iff₀ hgap).1 hc]
    have hmn := monotone_leftEndpoint ((le_max_right N m).trans hn)
    linarith only [hmn, endpoint_le_of_boundedDiagonal hbd, hrec]
  · exact fun h N => ⟨N, le_rfl, boundedDiagonal_of_RH h N⟩

/-- Ordinary prime moments normalized by the pole at 1. -/
def normalizedPrimeMoment (n k : ℕ) : ℝ :=
  (center n - 1) ^ (k + 1) *
    ∑ p ∈ (Finset.range (9 ^ k + 1)).filter Nat.Prime,
      (Real.log (p : ℝ) ^ (k + 1) / (k.factorial : ℝ)) / (p : ℝ) ^ (n + 2)

/-- Exact signed error before taking absolute values or optimizing over orders. -/
theorem normalizedPrimeMoment_error (n k : ℕ) :
    1 - normalizedPrimeMoment n k = (center n - 1) ^ (k + 1) *
      PurePrimeFactorialHeads.pureCoefficient (n + 2) k (9 ^ k) := by
  have hpos : 0 < center n - 1 := by linarith only [center_ge_two n]
  have hs : ((n + 2 : ℕ) : ℝ) = center n := by simp [center]
  have he : (center n - 1) ^ (k + 1) * (1 / (center n - 1) ^ (k + 1)) = 1 := by
    field_simp [hpos.ne']
  rw [normalizedPrimeMoment, PurePrimeFactorialHeads.pureCoefficient_eq_prime_logs, hs, mul_sub, he]

/-- Classical unconditional cancellation gives a geometric rate at each center.
The rational q can be chosen anywhere between σ−1 and the logarithmic radius. -/
theorem normalizedPrimeMoment_log_margin (n : ℕ) (q : ℚ) (hq : center n - 1 < (q : ℝ))
    (hr : (q : ℝ) < center n - 1 +
      2 * ClassicalPrimeDiskMargin.marginConstant / Real.log (center n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |1 - normalizedPrimeMoment n k| ≤
      C * ((center n - 1) / (q : ℝ)) ^ k := by
  have hp : 0 < center n - 1 := by linarith only [center_ge_two n]
  have hqp : 0 < (q : ℝ) := hp.trans hq
  obtain ⟨B, hB⟩ := logarithmic_bound_all_centers n q hqp hr
  have hcoeff (k : ℕ) : |PurePrimeFactorialHeads.pureCoefficient (n + 2) k (9 ^ k)| *
      (q : ℝ) ^ k ≤ (B : ℝ) := by
    simpa only [PurePrimeFactorialHeads.pureCoefficient_eq_prime_logs] using hB k
  refine ⟨(center n - 1) * B, mul_nonneg hp.le (Nat.cast_nonneg B), fun k => ?_⟩
  rw [normalizedPrimeMoment_error, abs_mul, abs_of_pos (pow_pos hp _), div_pow, ← mul_div_assoc]
  apply (le_div_iff₀ (pow_pos hqp k)).2
  calc
    _ = (center n - 1) ^ (k + 1) *
        (|PurePrimeFactorialHeads.pureCoefficient (n + 2) k (9 ^ k)| * (q : ℝ) ^ k) := by
      ring
    _ ≤ (center n - 1) ^ (k + 1) * B :=
      mul_le_mul_of_nonneg_left (hcoeff k) (pow_pos hp _).le
    _ = _ := by
      rw [pow_succ]
      ring

theorem geometric_convergence_all_centers (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      |1 - normalizedPrimeMoment n k| ≤ C * r ^ k := by
  have hp : 0 < center n - 1 := by linarith only [center_ge_two n]
  have hlog := Real.log_pos (show 1 < center n by linarith only [center_ge_two n])
  have hgain : 0 < 2 * ClassicalPrimeDiskMargin.marginConstant / Real.log (center n) :=
    div_pos (mul_pos (by norm_num) ClassicalPrimeDiskMargin.margin_pos) hlog
  obtain ⟨q, hq, hqr⟩ := exists_rat_btwn (lt_add_of_pos_right (center n - 1) hgain)
  exact ⟨_, div_pos hp (hp.trans hq), (div_lt_one (hp.trans hq)).2 hq,
    normalizedPrimeMoment_log_margin n q hq hqr⟩

private theorem scaled_error (n k : ℕ) :
    |1 - normalizedPrimeMoment n k| * (diagonalRadius n / (center n - 1)) ^ k =
      (center n - 1) * (|PurePrimeFactorialHeads.pureCoefficient (n + 2) k (9 ^ k)| *
        diagonalRadius n ^ k) := by
  have hpos : 0 < center n - 1 := by linarith only [center_ge_two n]
  rw [normalizedPrimeMoment_error, abs_mul, abs_of_pos (pow_pos hpos _), div_pow, pow_succ]
  field_simp [hpos.ne'] <;> ring

theorem boundedDiagonal_iff_normalized (n : ℕ) :
    boundedDiagonal n ↔ ∃ C : ℝ, ∀ k : ℕ,
      |1 - normalizedPrimeMoment n k| * (diagonalRadius n / (center n - 1)) ^ k ≤ C := by
  have hpos : 0 < center n - 1 := by linarith only [center_ge_two n]
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨(center n - 1) * B, fun k => ?_⟩
    rw [scaled_error]
    exact mul_le_mul_of_nonneg_left (hB k) hpos.le
  · rintro ⟨C, hC⟩
    obtain ⟨B, hB⟩ := exists_nat_ge (C / (center n - 1))
    refine ⟨B, fun k => ?_⟩
    apply le_trans _ hB
    apply (le_div_iff₀ hpos).2
    simpa only [scaled_error, mul_comm (center n - 1)] using hC k

/-- The remaining global assertion as exponential convergence of literal prime sums.
The constant may depend on the center. -/
theorem cofinal_normalized_prime_moments_iff_RH :
    (∀ N : ℕ, ∃ n ≥ N, ∃ C : ℝ, ∀ k : ℕ,
      |1 - normalizedPrimeMoment n k| * (diagonalRadius n / (center n - 1)) ^ k ≤ C) ↔
      RiemannHypothesis := by
  simpa only [boundedDiagonal_iff_normalized] using cofinal_diagonal_iff_RH

/--
info: 'RiemannResearch.Analysis.OrdinaryPrimeZeroAbscissa.tendsto_leftEndpoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_leftEndpoint

/--
info: 'RiemannResearch.Analysis.OrdinaryPrimeZeroAbscissa.cofinal_diagonal_iff_RH' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cofinal_diagonal_iff_RH

/--
info: 'RiemannResearch.Analysis.OrdinaryPrimeZeroAbscissa.leftEndpoint_eq_half_through_406' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms leftEndpoint_eq_half_through_406

/--
info: 'RiemannResearch.Analysis.OrdinaryPrimeZeroAbscissa.cofinal_normalized_prime_moments_iff_RH' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cofinal_normalized_prime_moments_iff_RH

/--
info: 'RiemannResearch.Analysis.OrdinaryPrimeZeroAbscissa.geometric_convergence_all_centers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms geometric_convergence_all_centers

end RiemannResearch.Analysis.OrdinaryPrimeZeroAbscissa
