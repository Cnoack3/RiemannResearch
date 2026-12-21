import RiemannResearch.Analysis.CompanionMainTerm
import RiemannResearch.Analysis.CompanionPoisson
import RiemannResearch.Analysis.ShiftedXiPrimeEvaluation
import RiemannResearch.Analysis.IntegerPrimeDirichletTail
import RiemannResearch.RH.DigammaAsymptotic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Two more terms of the all-occurrence Poisson sum

At q = 2n + 3/2 the exact xi reading uses the harmonic number H_n.
The log Taylor remainder, digamma Bernoulli bounds, pole terms and prime
series are estimated separately. The q⁻¹ term determines the threshold
for one exceptional conjugate pair. The q⁻² term measures its height.
-/

noncomputable section
open Zeta23
open scoped BigOperators ArithmeticFunction
namespace RiemannResearch.Analysis.CompanionPoisson
open ShiftedXiPrimeEvaluation IntegerPrimeDirichletTail
open RiemannResearch.RH.DigammaAsymptotic

private theorem fourth_step {s : ℕ} (hs : 10 ≤ s) (n : ℕ) :
    (↑(s + 1 : ℕ) : ℝ) ^ 4 * coeff (s + 1) n ≤ (s:ℝ) ^ 4 * coeff s n := by
  rcases lt_or_ge n 2 with hn|hn
  · interval_cases n <;> simp [coeff, ArithmeticFunction.vonMangoldt_apply_one]
  have hs' : (10:ℝ) ≤ s := by exact_mod_cast hs
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have hpow : ((s:ℝ) + 1) ^ 4 ≤ (s:ℝ) ^ 4 * n := by
    calc
      _ ≤ ((s:ℝ) * (11 / 10)) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc
    _ ≤ ((s:ℝ) ^ 4 * n) * coeff (s + 1) n :=
      mul_le_mul_of_nonneg_right (by simpa using hpow) (coeff_nonneg _ _)
    _ = _ := by
      unfold coeff
      rw [pow_succ]
      field_simp
      ring

theorem prime_fourth {s : ℕ} (hs : 10 ≤ s) :
    (s:ℝ) ^ 4 * (∑' n : ℕ, coeff s n) ≤ 10 := by
  induction s, hs using Nat.le_induction with
  | base =>
    norm_num only [Nat.cast_ofNat]
    linarith only [primeTen_le_one_thousandth]
  | succ s hs ih =>
    rw [← tsum_mul_left]
    refine le_trans ?_ ih
    rw [← tsum_mul_left]
    exact ((coeff_summable (s := s + 1) (by omega)).mul_left _).tsum_le_tsum
      (fourth_step hs) ((coeff_summable (s := s) (by omega)).mul_left _)

private def poly (t : ℝ) := t - t ^ 2 / 2 + t ^ 3 / 3

private theorem log_cubic {t : ℝ} (ht : 0 < t) (hu : t ≤ 1 / 2) :
    |Real.log (1 + t) - poly t| ≤ 2 * t ^ 4 := by
  have hh : |-t| < 1 := by rw [abs_neg, abs_of_pos ht]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hh 3
  rw [abs_neg, abs_of_pos ht, sub_neg_eq_add] at h
  norm_num [Finset.sum_range_succ] at h
  refine le_trans (le_of_eq ?_) (le_trans h ?_)
  · congr 1
    unfold poly
    ring
  · rw [div_le_iff₀ (by linarith : 0 < 1 - t)]
    linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ t ^ 4 by positivity)]

private theorem pole_cubic {q s : ℝ} (hq : 9 ≤ q) (he : s = q + 1 / 2) :
    |q * (1 / (2 * s) + 1 / (s - 1) - 1 / (6 * s ^ 2) + poly (1 / (2 * q)) / 2) -
      (7 / 4 + 1 / (48 * q) + 9 / (16 * q ^ 2))| ≤ 1 / q ^ 3 := by
  have hp : 0 < q := by linarith
  have hm : 0 < q * 2 - 1 := by linarith
  have hi : q * (1 / (2 * s) + 1 / (s - 1) - 1 / (6 * s ^ 2) + poly (1 / (2 * q)) / 2) -
      (7 / 4 + 1 / (48 * q) + 9 / (16 * q ^ 2)) =
      (13 + 28 * q - 12 * q ^ 2) / (24 * q ^ 2 * (2 * q - 1) * (2 * q + 1) ^ 2) := by
    have hs : 0 < s := by linarith
    have hs' : 0 < s - 1 := by linarith
    unfold poly
    field_simp
    rw [he]
    ring
  have h₂ := mul_le_mul_of_nonneg_right hq hp.le
  have h₃ := mul_le_mul_of_nonneg_right hq (sq_nonneg q)
  rw [hi, abs_le]
  constructor <;> field_simp <;> linarith only [hq, h₂, h₃, hp]

private theorem assemble_error {q s u p : ℝ} (hs : 10 ≤ s) (he : s = q + 1 / 2)
    (hl : Real.log (s / 2) - 1 / s - 1 / (3 * s ^ 2) ≤ u)
    (hu : u ≤ Real.log (s / 2) - 1 / s - 1 / (3 * s ^ 2) + 1 / (120 * (s / 2) ^ 4))
    (hp : 0 ≤ p) (hp' : s ^ 4 * p ≤ 10) :
    |q * (1 / s + 1 / (s - 1) + u / 2 - Real.log Real.pi / 2 - p) -
      (main q + 7 / 4 + 1 / (48 * q) + 9 / (16 * q ^ 2))| ≤ 12 / q ^ 3 := by
  have hq : 9 ≤ q := by linarith
  have hq' : 0 < q := by linarith
  have hs' : 0 < s := by linarith
  have hpow := pow_le_pow_left₀ hq'.le (show q ≤ s by linarith) 4
  have pp : q * p ≤ 10 / q ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hp', mul_le_mul_of_nonneg_right hpow hp]
  have hd : q / 2 * (u - (Real.log (s / 2) - 1 / s - 1 / (3 * s ^ 2))) ≤ 1 / q ^ 3 := by
    refine le_trans (mul_le_mul_of_nonneg_left (show
      u - (Real.log (s / 2) - 1 / s - 1 / (3 * s ^ 2)) ≤ 1 / (120 * (s / 2) ^ 4) by
        linarith only [hu])
      (half_pos hq').le) ?_
    field_simp
    linarith only [hpow, show 0 ≤ s ^ 4 by positivity]
  have hd' := mul_nonneg (half_pos hq').le (sub_nonneg.mpr hl)
  have hlog : Real.log (s / 2) - Real.log Real.pi =
      Real.log (q / (2 * Real.pi)) + Real.log (1 + 1 / (2 * q)) := by
    have ht : 1 + 1 / (2 * q) = s / q := by field_simp; linarith
    rw [ht, Real.log_div (by positivity) (by norm_num), Real.log_div hq'.ne' (by positivity),
      Real.log_mul (by norm_num) Real.pi_ne_zero, Real.log_div hs'.ne' hq'.ne']
    ring
  have hb : |q / 2 * (Real.log (1 + 1 / (2 * q)) - poly (1 / (2 * q)))| ≤ 1 / q ^ 3 := by
    rw [abs_mul, abs_of_pos (half_pos hq')]
    have ht : 1 / (2 * q) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    refine le_trans (mul_le_mul_of_nonneg_left (log_cubic (by positivity) ht)
      (half_pos hq').le) ?_
    field_simp
    norm_num
  have hx : q * (1 / s + 1 / (s - 1) + u / 2 - Real.log Real.pi / 2 - p) -
      (main q + 7 / 4 + 1 / (48 * q) + 9 / (16 * q ^ 2)) =
      (q * (1 / (2 * s) + 1 / (s - 1) - 1 / (6 * s ^ 2) + poly (1 / (2 * q)) / 2) -
      (7 / 4 + 1 / (48 * q) + 9 / (16 * q ^ 2))) +
      q / 2 * (Real.log (1 + 1 / (2 * q)) - poly (1 / (2 * q))) +
      q / 2 * (u - (Real.log (s / 2) - 1 / s - 1 / (3 * s ^ 2))) - q * p := by
    unfold main
    linear_combination (q / 2) * hlog
  rw [hx, abs_le]
  obtain ⟨h₁, h₂⟩ := abs_le.mp (pole_cubic hq he)
  obtain ⟨h₃, h₄⟩ := abs_le.mp hb
  have hf : 10 / q ^ 3 = 10 * (1 / q ^ 3) := by ring
  have hg : 12 / q ^ 3 = 12 * (1 / q ^ 3) := by ring
  constructor <;> linarith only [h₁, h₂, h₃, h₄, hf, hg, hd, hd', pp, mul_nonneg hq'.le hp]

/-- A signed expansion with an explicit absolute remainder for every node
starting with 19/2. No hypothesis about the zeros is used in this estimate. -/
theorem full_cubic (n : ℕ) (hn : 4 ≤ n) :
    |full (node n) - (main (node n) + 7 / 4 + 1 / (48 * node n) + 9 / (16 * node n ^ 2))| ≤
    12 / node n ^ 3 := by
  let s : ℕ := 2 * (n + 1)
  have hs : 10 ≤ s := by unfold s; omega
  have hs' : (10 : ℝ) ≤ s := by exact_mod_cast hs
  have hd := re_digamma_bernoulli_bounds (half_pos (show 0 < (s:ℝ) by linarith))
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    show 12 * ((s:ℝ) / 2) ^ 2 = 3 * (s:ℝ) ^ 2 by ring] at hd
  have ha : (((s:ℝ) / 2:ℝ) : ℂ) = (n:ℂ) + 1 := by
    unfold s
    push_cast
    ring
  rw [ha, re_digamma_nat_add_one] at hd
  have hval : full (node n) = node n * (1 / (s:ℝ) + 1 / ((s:ℝ) - 1) +
      (((harmonic n : ℚ) : ℝ) - Real.eulerMascheroniConstant) / 2 -
      Real.log Real.pi / 2 - ∑' j, coeff s j) := by
    have hh : ((node n + 1 / 2:ℝ) : ℂ) = (s:ℂ) := by
      unfold node s
      push_cast
      ring
    rw [full, hh]
    unfold s
    rw [logDeriv_xi_even_re, sub_div]
    ring
  rw [hval]
  exact assemble_error hs' (by unfold node s; ring) hd.1 hd.2
    (tsum_nonneg (coeff_nonneg s)) (prime_fourth hs)

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.prime_fourth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prime_fourth

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.full_cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms full_cubic

end RiemannResearch.Analysis.CompanionPoisson
