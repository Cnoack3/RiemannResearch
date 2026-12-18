import RiemannResearch.Analysis.PrimeSpectrumHeight
import RiemannResearch.Analysis.HaarFMZActualEnergy
import RiemannResearch.Analysis.FMZPrimeRHComparison
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous Haar–FMZ energy at polynomial height

Source: RH edition, Haar–FMZ prime energy on the critical line, i and p. 2.
Use the integer Landau estimate from PrimeSpectrumHeight. The weights can
be signed and selected after seeing all the zeros. The proof keeps the
cardinality of the selected primes instead of charging for every integer.
-/
noncomputable section
open Zeta23
open scoped BigOperators ArithmeticFunction
namespace RiemannResearch.Analysis.HaarFMZEnergy
open PrimeWordSampling ActualZeroOrdinate FMZQuantitativeEndpoint

def normalized (T : ℝ) (p : ℕ) : ℂ :=
  ((-(2 * Real.pi) * Real.exp (Real.log p / 2) : ℝ) : ℂ) * ordinateSum T (Real.log p) /
    ((T * Real.log p : ℝ) : ℂ)

def paretoWeight (p : ℕ) : ℝ := (1 - 1 / (p : ℝ)) * Real.log p / p

theorem normalization {p : ℕ} (hp : p.Prime) (T : ℝ) :
    paretoWeight p * ‖normalized T p‖ ^ 2 =
    4 * Real.pi ^ 2 * (1 - 1 / (p : ℝ)) / Real.log p * ‖mode T p‖ ^ 2 := by
  have h : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 := zero_lt_one.trans h
  have hl := Real.log_pos h
  rw [normalized, mode, paretoWeight, norm_div, norm_mul, norm_div, Complex.norm_real,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, div_pow, div_pow,
    mul_pow (|-(2 * Real.pi) * Real.exp (Real.log p / 2)| : ℝ), sq_abs, sq_abs, sq_abs,
    mul_pow (-(2 * Real.pi)), Real.exp_half, Real.exp_log hp0, Real.sq_sqrt hp0.le,
    mul_pow T]
  by_cases ht : T = 0
  · simp [ht]
  field_simp
  ring

/-- Exact signed increment. -/
theorem increment_exact (z : ℂ) :
    ‖z‖ ^ 2 - 1 = 2 * (z - 1).re + ‖z - 1‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
    Complex.sub_im, Complex.one_im]
  ring

theorem increment_bound (z : ℂ) :
    |‖z‖ ^ 2 - 1| ≤ ‖z - 1‖ * (2 + ‖z - 1‖) := by
  rw [increment_exact]
  have h := abs_le.mp (Complex.abs_re_le_norm (z - 1))
  exact abs_le.mpr ⟨by nlinarith [h.1, sq_nonneg ‖z - 1‖], by nlinarith [h.2]⟩

theorem normalized_bound (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 1 < T → ∀ p : ℕ, p.Prime →
    ‖normalized T p - 1‖ * Real.log p ≤
      K * (Real.log 2 + Real.log p + Real.log T) ^ 2 / T * p := by
  obtain ⟨C, hC, h⟩ := integer_landau_bound
  refine ⟨2 * Real.pi * C, by positivity, ?_⟩
  intro T hT p hp
  have ht := zero_lt_one.trans hT
  have hl := Real.log_pos (show (1 : ℝ) < p by exact_mod_cast hp.one_lt)
  specialize h T hT p hp.one_lt
  rw [landau_eq_ordinate_of_cutoff T _ (fun ρ hρ => RH_implies_on_line rh (mem_cutoff.mp hρ).1),
    ArithmeticFunction.vonMangoldt_apply_prime hp] at h
  have id : normalized T p - 1 =
      ((-(2 * Real.pi) : ℝ) : ℂ) *
        ((Real.exp (Real.log p / 2) : ℂ) * ordinateSum T (Real.log p) +
          ((Real.log p / (2 * Real.pi) : ℝ) : ℂ) * T) / ((T * Real.log p : ℝ) : ℂ) := by
    unfold normalized
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div]
    have hl' : ((Real.log p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
    have ht' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    norm_num only [Complex.ofReal_ofNat]
    field_simp
    ring
  rw [id, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_pos (mul_pos ht hl),
    abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  field_simp
  linarith only [h]

/-- The error for a single prime with a common, unnormalised budget B. -/
theorem pareto_increment {p : ℕ} (hp : p.Prime) {B : ℝ} (hb : 0 ≤ B) {z : ℂ}
    (hz : ‖z - 1‖ * Real.log p ≤ B * p) :
    |paretoWeight p * (‖z‖ ^ 2 - 1)| ≤ B * (2 + 2 * B * p) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h0 : 0 < (p : ℝ) := by linarith
  have hl : 1 / 2 ≤ Real.log p := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 2) h2]
  have hc : 0 ≤ 1 - 1 / (p : ℝ) := sub_nonneg.mpr ((div_le_one h0).mpr (by linarith))
  have hw : 0 ≤ paretoWeight p :=
    div_nonneg (mul_nonneg hc (by linarith)) h0.le
  have ha : paretoWeight p * ‖z - 1‖ ≤ B := by
    rw [paretoWeight, div_mul_eq_mul_div, div_le_iff₀ h0]
    have hpos : 0 ≤ Real.log p * ‖z - 1‖ := mul_nonneg (by linarith) (norm_nonneg _)
    linarith only [hz, mul_nonneg (show 0 ≤ 1 / (p : ℝ) by positivity) hpos]
  have hd : ‖z - 1‖ ≤ 2 * B * p := by
    linarith only [hz, mul_le_mul_of_nonneg_left hl (norm_nonneg (z - 1))]
  rw [abs_mul, abs_of_nonneg hw]
  refine (mul_le_mul_of_nonneg_left (increment_bound z) hw).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul ha (by linarith) (by positivity) hb

/-- Uniformity includes every subset and every signed choice of weights.
At T = Y² this gives total error O(log²(Y)/Y) for a full prime window. -/
theorem adaptive_energy (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ T Y : ℝ, 1 < T → 2 ≤ Y →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ Y) →
    ∀ a : ℕ → ℝ, (∀ p ∈ P, |a p| ≤ 1) →
      let B := K * (Real.log 2 + Real.log Y + Real.log T) ^ 2 / T
      |(∑ p ∈ P, a p * (4 * Real.pi ^ 2 * (1 - 1 / (p : ℝ)) / Real.log p * ‖mode T p‖ ^ 2)) -
        ∑ p ∈ P, a p * paretoWeight p| ≤
        P.card * (B * (2 + 2 * B * Y)) := by
  obtain ⟨K, hk, h⟩ := normalized_bound rh
  refine ⟨K, hk, ?_⟩
  intro T Y ht hy P hP a ha B
  have ht0 : 0 < T := by linarith
  have hy0 : 0 < Y := by linarith
  have hb : 0 ≤ B := by unfold B; positivity
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => B * (2 + 2 * B * Y)) ?_).trans (by simp)
  intro p hp
  obtain ⟨hpr, hpy⟩ := hP p hp
  have hp0 := hpr.pos
  have hg := Real.log_pos (show (1 : ℝ) < p by exact_mod_cast hpr.one_lt)
  have hz : ‖normalized T p - 1‖ * Real.log p ≤ B * p := by
    refine (h T ht p hpr).trans ?_
    have hlo := Real.log_pos ht
    have h2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    unfold B
    gcongr
  rw [← normalization hpr, ← mul_sub, ← mul_sub_one, abs_mul]
  refine (mul_le_mul (ha p hp) (pareto_increment hpr hb hz) (abs_nonneg _) zero_le_one).trans ?_
  rw [one_mul]
  gcongr

/-- info: 'RiemannResearch.Analysis.HaarFMZEnergy.adaptive_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms adaptive_energy

end RiemannResearch.Analysis.HaarFMZEnergy
