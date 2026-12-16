import RiemannResearch.Analysis.InfiniteDiagonalFMZ
import RiemannResearch.Analysis.EmpiricalPrimeWordFMZ
import RiemannResearch.Analysis.FinitePrimeModeArithmetic
import RiemannResearch.Analysis.ActualRationalFMZLimits
import RiemannResearch.Analysis.RationalLandauMovingBand
import RiemannResearch.Analysis.FMZPrimeRHComparison
import RiemannResearch.Analysis.FMZGeneralFrequencyAssembly
import RiemannResearch.Analysis.FMZSignedRowNorm
import RiemannResearch.Analysis.ActualZeroLoglogRate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-height FMZ decomposition for prime words

Source: user-provided argument, §5. For the arithmetic normalization see
Ford, Meng and Zaharescu, https://arxiv.org/abs/1511.06814, Corollary 1.1
and Lemma 1. The exact identity uses the actual multiplicity-weighted
ordinate sum. RH is used only to replace the Landau sum by the ordinate
sum in the quantitative estimate. The constant in the estimate is uniform
in the word when the numerator and frequency factors are retained.
-/

noncomputable section
open Filter Zeta23
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open ActualZeroOrdinate

/-- Exact finite-height reconstruction at an arbitrary real frequency. -/
theorem ordinateSum_fmz_decomposition (u : ℝ) {T : ℝ} (hT : 0 < T) :
    ordinateSum T u = (Ncount 0 T : ℂ) * (if u = 0 then 1 else 0) +
      (T : ℂ) * mainMode u + (T : ℂ) * signedMode T u := by
  have ht : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  rw [signedMode, ordinateMode_eq, mul_sub, mul_div_cancel₀ _ ht, mul_ite, mul_one, mul_zero]
  ring

end RiemannResearch.Analysis.GeneralFrequencyFMZ

namespace RiemannResearch.Analysis.ActualInfinitePrimeTorus
open ActualZeroOrdinate GeneralFrequencyFMZ Z07EmpiricalFMZ

/-- The signed frequency after collecting all occurrences of each prime. -/
theorem wordFrequency_eq_log_ratio (w : PrimeWord) :
    wordFrequency w = Real.log ((wordNumerator w : ℝ) / (wordDenominator w : ℝ)) := by
  rw [wordNumerator, wordDenominator,
    PrimePhaseTorus.prime_log_ratio_eq_frequency _ _ (wordPrimes_prime w)]
  exact wordFrequency_eq_sum w _ (fun a ha =>
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩))

private theorem ordinateMode_word (T : ℝ) (w : PrimeWord) :
    ordinateMode T (wordFrequency w) =
      centeredRationalOrdinate T (wordNumerator w) (wordDenominator w) / (T : ℂ) := by
  have hs := diagonal_centered_sample w [] T
  simp only [diagonalHaar_pairWord, pairWord_diagonal, List.append_nil,
    character_phasePoint, wordFrequency, add_zero, mul_ite, mul_one, mul_zero] at hs
  rw [ordinateMode_eq, ← hs]
  rfl

/-- The real-frequency bias agrees with the prime-word coefficient.
Both are unconditional limits of the same centered sample. -/
theorem mainMode_wordFrequency (w : PrimeWord) :
    mainMode (wordFrequency w) = fmzCoefficient w := by
  have h := ordinateMode_limit (wordFrequency w)
  simp_rw [ordinateMode_word] at h
  exact tendsto_nhds_unique h
    (tendsto_centeredRationalOrdinate_div (wordNumerator_one_le w) (wordDenominator_one_le w))

/-- The signed error in real frequency coordinates is exactly the word remainder. -/
theorem signedMode_wordFrequency (T : ℝ) (w : PrimeWord) :
    signedMode T (wordFrequency w) = wordRemainder T w := by
  rw [signedMode, ordinateMode_word, mainMode_wordFrequency]
  rfl

/-- Exact decomposition at every positive height, including the constant
word and words that cancel. No hypothesis about the zeros is needed. -/
theorem ordinateSum_word_decomposition (w : PrimeWord) {T : ℝ} (hT : 0 < T) :
    ordinateSum T (wordFrequency w) =
      (Ncount 0 T : ℂ) * (if wordFrequency w = 0 then 1 else 0) +
        (T : ℂ) * fmzCoefficient w + (T : ℂ) * wordRemainder T w := by
  rw [ordinateSum_fmz_decomposition _ hT, mainMode_wordFrequency, signedMode_wordFrequency]

/-- One constant and one height threshold work for *all* words, provided
their arithmetic size and absolute frequency are retained in the bound. -/
theorem eventually_wordRemainder_bound_of_rh (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ w : PrimeWord,
      ‖wordRemainder T w‖ ≤
        C * ((max (wordNumerator w) (wordDenominator w) : ℕ) : ℝ) *
          Real.exp (3 * |wordFrequency w| / 2) * ((Real.log T)^2 / T) := by
  obtain ⟨C, hC, hb⟩ := eventually_rational_landau_height_ratio_bound
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, eventually_gt_atTop (0 : ℝ)] with T hbound hT
  have ht : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hpos (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) :
      ‖ordinateSum T (Real.log ((n : ℝ) / m)) / (T : ℂ) + (rationalLandauMain n m : ℂ)‖ ≤
        C * n * Real.exp (3 * Real.log ((n : ℝ) / m) / 2) * ((Real.log T)^2 / T) := by
    have h := hbound n m hm hmn
    dsimp only at h
    rw [FMZQuantitativeEndpoint.landau_eq_ordinate_of_cutoff T _ (fun ρ hρ =>
      RH_implies_on_line hRH (mem_cutoff.mp hρ).1), Complex.ofReal_mul, add_div,
      mul_div_cancel_left₀ _ ht] at h
    convert h using 1
    ring
  intro w
  rw [wordFrequency_eq_log_ratio, wordRemainder]
  generalize hn : wordNumerator w = n
  generalize hm : wordDenominator w = m
  have hn1 : 1 ≤ n := hn ▸ wordNumerator_one_le w
  have hm1 : 1 ≤ m := hm ▸ wordDenominator_one_le w
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  rcases lt_trichotomy m n with hmn | hmn | hnm
  · have hu := (rational_frequency_bounds hm1 hmn (le_refl (n : ℝ))).1
    simp only [centeredRationalOrdinate, rationalFMZMain, if_pos hmn, if_neg hmn.ne',
      sub_zero, sub_neg_eq_add, max_eq_left hmn.le, abs_of_pos hu]
    exact hpos n m hm1 hmn
  · rw [← hmn]
    have hz : centeredRationalOrdinate T m m / (T : ℂ) - rationalFMZMain m m = 0 := by
      simp [centeredRationalOrdinate, rationalFMZMain, hm0]
    rw [hz, norm_zero]
    positivity
  · have hu := (rational_frequency_bounds hn1 hnm (le_refl (m : ℝ))).1
    have hlog : Real.log ((n : ℝ) / m) = -Real.log ((m : ℝ) / n) := by
      rw [Real.log_div hn0 hm0, Real.log_div hm0 hn0]
      ring
    have heq : centeredRationalOrdinate T n m / (T : ℂ) - rationalFMZMain n m =
        star (ordinateSum T (Real.log ((m : ℝ) / n)) / (T : ℂ) + (rationalLandauMain m n : ℂ)) := by
      simp [centeredRationalOrdinate, rationalFMZMain, hnm.not_gt, hnm, hnm.ne,
        hlog, ordinateSum_neg]
    rw [heq, norm_star, hlog, abs_neg, abs_of_pos hu, max_eq_right hnm.le]
    exact hpos m n hn1 hnm

/-- The height-normalized error for each fixed prime word under RH. -/
theorem wordRemainder_isBigO_log_sq_of_rh (hRH : RiemannHypothesis) (w : PrimeWord) :
    Asymptotics.IsBigO atTop (fun T : ℝ => wordRemainder T w)
      (fun T : ℝ => (Real.log T)^2 / T) := by
  obtain ⟨C, _, hb⟩ := eventually_wordRemainder_bound_of_rh hRH
  refine Asymptotics.IsBigO.of_bound
    (C * ((max (wordNumerator w) (wordDenominator w) : ℕ) : ℝ) *
      Real.exp (3 * |wordFrequency w| / 2)) ?_
  filter_upwards [hb, eventually_gt_atTop (0 : ℝ)] with T h hT
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hT.le)]
  exact h w

end RiemannResearch.Analysis.ActualInfinitePrimeTorus
