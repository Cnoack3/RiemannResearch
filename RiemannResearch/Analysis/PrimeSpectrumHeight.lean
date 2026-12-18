import RiemannResearch.Analysis.FMZRealLandauProof
import RiemannResearch.Analysis.FMZNearestPrimePower
import RiemannResearch.Analysis.FMZPrimeRHComparison
import RiemannResearch.Analysis.PrimeWordSampling
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A simultaneous integer-spectrum detector for prime pairs

Source: Prime Pair Correlation, RH editions of "Marked zeta zeros, prime words
and twin primes" and "The stationary law of a marked zero path", pp. i, 2 and 5.
Analytic input: Ford–Meng–Zaharescu, Lemma 1, https://arxiv.org/pdf/1511.06814,
proved internally as `fmzRealLandauFormula_unconditional`. Work with actual
positive ordinates, including their analytic multiplicities.
-/
noncomputable section
open Filter Zeta23
open scoped ArithmeticFunction BigOperators Topology
namespace RiemannResearch.Analysis.PrimeWordSampling
open ActualZeroOrdinate GeneralFrequencyFMZ ZeroOrdinate FMZQuantitativeEndpoint

/-- Sum normalized by the scale of the integer resonance. -/
def spectralScore (T : ℝ) (n : ℕ) : ℝ :=
  -(2 * Real.pi) * Real.exp (Real.log n / 2) * (ordinateSum T (Real.log n)).re /
    (T * Real.log n)

theorem marked_identity (T : ℝ) (h : ∀ ρ ∈ cutoff T, ρ.re = 1 / 2) (n : ℕ) :
    spectralScore T n =
      -(2 * Real.pi) * Real.exp (Real.log n / 2) * (landauSum T (Real.log n)).re /
        (T * Real.log n) := by
  rw [landau_eq_ordinate_of_cutoff T _ h, spectralScore]

private theorem off_resonance {n m : ℕ} (hn : 1 < n) (hm : 0 < m)
    (hne : n ≠ m) (hle : (m : ℝ) ≤ 2 * n) (T : ℝ) :
    ‖finitePhaseKernel 0 T (Real.log n - Real.log m)‖ ≤ 4 * (n : ℝ) := by
  have hn0 : 0 < (n : ℝ) := by positivity
  have hm0 : 0 < (m : ℝ) := by positivity
  have hg : 1 ≤ |Real.log n - Real.log m| * (2 * (n : ℝ)) := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hs : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
      have hu := sub_le_mul_log_sub hn0 (show (n : ℝ) ≤ m by linarith)
      have hh := mul_le_mul_of_nonneg_right (neg_le_abs (Real.log n - Real.log m)) hm0.le
      have ht := mul_le_mul_of_nonneg_left hle (abs_nonneg (Real.log n - Real.log m))
      linarith
    · have hs : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
      have hu := sub_le_mul_log_sub hm0 (show (m : ℝ) ≤ n by linarith)
      have hh := mul_le_mul_of_nonneg_right (le_abs_self (Real.log n - Real.log m)) hn0.le
      linarith
  have hp : 0 < |Real.log n - Real.log m| := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ 2 * (n : ℝ) by positivity)]
  exact (norm_finitePhaseKernel_le (abs_pos.mp hp) 0 T).trans
    ((div_le_iff₀ hp).2 (by linarith))

private theorem half_le_log {n : ℕ} (h : 1 < n) : 1 / 2 ≤ Real.log n := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
  have h' := sub_le_mul_log_sub (by norm_num : (0 : ℝ) < 1) (show (1 : ℝ) ≤ 2 by norm_num)
  rw [Real.log_one] at h'
  linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) h2]

/-- Isolate the exact integer resonance, even when the nearest prime power
changes within the interval. The same constant works for every base. -/
theorem integer_landau_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 1 < T → ∀ n : ℕ, 1 < n →
      ‖(Real.exp (Real.log n / 2) : ℂ) * landauSum T (Real.log n) +
        (((Λ n : ℝ) / (2 * Real.pi) : ℝ) : ℂ) * (T : ℂ)‖ ≤
        C * (n : ℝ) * (Real.log 2 + Real.log n + Real.log T) ^ 2 := by
  obtain ⟨q, hq, D, hD, h⟩ := fmzRealLandauFormula_unconditional
  refine ⟨2 * D + 4, by positivity, ?_⟩
  intro T hT n hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hl := half_le_log hn
  have h2 := half_le_log (show 1 < (2 : ℕ) by decide)
  norm_num only [Nat.cast_ofNat] at h2
  have hv : 0 < Real.log n := by linarith
  have ht := Real.log_pos hT
  let L := Real.log 2 + Real.log n + Real.log T
  have hl1 : 1 ≤ L := by unfold L; linarith
  have hl0 : 0 ≤ L := by linarith
  have hll : L ≤ L ^ 2 := by nlinarith
  have hcost : (Real.log 2 + Real.log T) / Real.log n ≤ (n : ℝ) * L ^ 2 := by
    calc
      _ ≤ 2 * L := (div_le_iff₀ hv).2 (by
        have : Real.log 2 + Real.log T ≤ L := by unfold L; linarith
        nlinarith [mul_le_mul_of_nonneg_left hl hl0])
      _ ≤ _ := by gcongr
  specialize h T hT _ hv
  rw [Real.exp_log hn0] at h
  let m := q (Real.log n)
  have hf : ‖(Real.exp (Real.log n / 2) : ℂ) * landauSum T (Real.log n) +
      (((Λ m : ℝ) / (2 * Real.pi) : ℝ) : ℂ) * finitePhaseKernel 0 T (Real.log n - Real.log m)‖ ≤
      2 * D * n * L ^ 2 := h.trans (by
        change D * ((n : ℝ) * L ^ 2 + _) ≤ _
        linarith only [mul_le_mul_of_nonneg_left hcost hD])
  have hmass : 0 ≤ (n : ℝ) * L ^ 2 := by positivity
  by_cases he : n = m
  · rw [← he, sub_self] at hf
    simp only [finitePhaseKernel, if_true, sub_zero, Complex.ofReal_zero] at hf
    change _ ≤ (2 * D + 4) * n * L ^ 2
    exact hf.trans (by linarith)
  obtain ⟨hind, hnear⟩ := hq _ hv
  rw [Real.exp_log hn0] at hnear
  have hzero : (Λ n : ℝ) = 0 := by
    by_contra hne
    obtain ⟨p, k, hp, hk, hpow⟩ := (isPrimePow_nat_iff n).mp
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne)
    have hh := hnear n ⟨p, k, hp, hk, hpow.symm⟩
    rw [sub_self, abs_zero] at hh
    exact he (Nat.cast_injective (R := ℝ) (sub_eq_zero.mp (abs_nonpos_iff.mp hh)))
  have hm0 : 0 < m := by
    obtain ⟨p, k, hp, _, hpow⟩ := hind
    change 0 < q (Real.log n)
    rw [hpow]; exact pow_pos hp.pos k
  have hm : (m : ℝ) ≤ 2 * n := by
    have hh := hnear 2 ⟨2, 1, by decide, by decide, by norm_num⟩
    change |(n : ℝ)-m| ≤ |(n : ℝ)-((2 : ℕ) : ℝ)| at hh
    rw [Nat.cast_ofNat, abs_of_nonneg (sub_nonneg.mpr hn2)] at hh
    linarith [(abs_le.mp hh).1]
  have hcoef : ‖(((Λ m : ℝ) / (2 * Real.pi) : ℝ) : ℂ)‖ ≤ L ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))]
    refine (div_le_self ArithmeticFunction.vonMangoldt_nonneg
      (by linarith [Real.pi_gt_three] : 1 ≤ 2 * Real.pi)).trans ?_
    refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
    have hu := Real.log_le_log (show (0 : ℝ) < m by positivity) hm
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn0.ne'] at hu
    exact le_trans (show Real.log m ≤ L by unfold L; linarith) hll
  have herr := mul_le_mul hcoef (off_resonance hn hm0 he hm T) (norm_nonneg _) (sq_nonneg L)
  rw [← norm_mul] at herr
  rw [hzero, zero_div, Complex.ofReal_zero, zero_mul, add_zero]
  change _ ≤ (2 * D + 4) * n * L ^ 2
  have htri (a b : ℂ) : ‖a‖ ≤ ‖a + b‖ + ‖b‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (a + b) b
  exact (htri _ ((((Λ m : ℝ) / (2 * Real.pi) : ℝ) : ℂ) *
    finitePhaseKernel 0 T (Real.log n - Real.log m))).trans (by linarith only [hf, herr])


/-- A rectangular estimate, simultaneous also in the height. Only the
zeros in the particular cutoff have to lie on the critical line. -/
theorem spectral_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ (X T : ℝ), 1 < T → T ≤ X ^ 2 →
      (∀ ρ ∈ cutoff T, ρ.re = 1 / 2) → ∀ n : ℕ, 1 < n → (n : ℝ) ≤ X →
      |spectralScore T n - score n| * T ≤ K * X * Real.log X := by
  obtain ⟨C, hC, h⟩ := integer_landau_bound
  refine ⟨2 * Real.pi * (48 * C), by positivity, ?_⟩
  intro X T hT hsq hline n hn hnX
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hx : 0 < X := by linarith
  have hT0 : 0 < T := by linarith
  have hl := half_le_log hn
  have hv : 0 < Real.log n := by linarith
  have hnx := Real.log_le_log hn0 hnX
  have hlx := hv.trans_le hnx
  have hlT := Real.log_le_log hT0 hsq
  rw [Real.log_pow, Nat.cast_ofNat] at hlT
  have hsum : Real.log 2 + Real.log n + Real.log T ≤ 4 * Real.log X := by
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hn2]
  have hs0 : 0 ≤ Real.log 2 + Real.log n + Real.log T := by
    linarith [Real.log_pos hT, Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
  have hratio : (n : ℝ) * Real.log X ≤ 3 * X * Real.log n := by
    have hq := Real.log_le_sub_one_of_pos (div_pos hx hn0)
    rw [Real.log_div hx.ne' hn0.ne'] at hq
    have hu := (le_div_iff₀ hn0).mp (show Real.log X - Real.log n + 1 ≤ X / n by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hnX hv.le,
      mul_le_mul_of_nonneg_left hl hx.le]
  specialize h T hT n hn
  have hr := (Complex.abs_re_le_norm _).trans h
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hr
  have hub : |Real.exp (Real.log n / 2) * (landauSum T (Real.log n)).re +
        (Λ n : ℝ) / (2 * Real.pi) * T| ≤ 48 * C * X * Real.log X * Real.log n := by
    refine hr.trans ?_
    calc
      _ ≤ C * n * (4 * Real.log X) ^ 2 := by gcongr
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hratio (show 0 ≤ 16 * C * Real.log X by positivity)]
  rw [marked_identity T hline n, score]
  have hpi := Real.pi_pos
  have hh (a b : ℝ) :
      |-(2 * Real.pi) * a / (T * Real.log n) - b / Real.log n| * T =
        2 * Real.pi * |a + b / (2 * Real.pi) * T| / Real.log n := by
    rw [show -(2 * Real.pi) * a / (T * Real.log n) - b / Real.log n =
      -(2 * Real.pi) * (a + b / (2 * Real.pi) * T) / (T * Real.log n) by field_simp; ring,
      abs_div, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi),
      abs_of_pos (mul_pos hT0 hv)]
    field_simp
  rw [mul_assoc (-(2 * Real.pi)), hh, div_le_iff₀ hv]
  linarith only [mul_le_mul_of_nonneg_left hub (by positivity : 0 ≤ 2 * Real.pi)]


/-- Continuous and exact on the two separated score ranges. -/
def plateau (x : ℝ) : ℝ := min 1 (max 0 (4 * x - 5 / 2))

theorem plateau_exact {n : ℕ} (hn : 1 < n) {s : ℝ} (hs : |s - score n| ≤ 1 / 8) :
    plateau s = if n.Prime then 1 else 0 := by
  have hl := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast hn)
  unfold plateau
  split_ifs with hp
  · rw [score, ArithmeticFunction.vonMangoldt_apply_prime hp, div_self hl.ne'] at hs
    exact min_eq_left (le_trans (by linarith [(abs_le.mp hs).1]) (le_max_right _ _))
  · have hu : score n ≤ 1 / 2 := (div_le_iff₀ hl).2 (by linarith [nonprime_half hn hp])
    rw [max_eq_left (by linarith [(abs_le.mp hs).2]), min_eq_right (by norm_num : (0 : ℝ) ≤ 1)]

/-- One real sum recovers any finite constellation count. No rounding.
Allow overlapping copies and arbitrary finite sets of candidate starts. -/
theorem plateau_count (S : ℕ → ℝ) (I offsets : Finset ℕ)
    (h : ∀ n ∈ I, ∀ j ∈ offsets, 1 < n + j ∧ |S (n + j) - score (n + j)| ≤ 1 / 8) :
    (∑ n ∈ I, ∏ j ∈ offsets, plateau (S (n + j))) =
      ((I.filter fun n => ∀ j ∈ offsets, (n + j).Prime).card : ℝ) := by
  classical
  have hi : ((I.filter fun n => ∀ j ∈ offsets, (n + j).Prime).card : ℝ) =
      ∑ n ∈ I, if (∀ j ∈ offsets, (n + j).Prime) then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [hi]
  refine Finset.sum_congr rfl fun n hn => ?_
  split_ifs with hp
  · exact Finset.prod_eq_one fun j hj => by
      rw [plateau_exact (h n hn j hj).1 (h n hn j hj).2, if_pos (hp j hj)]
  · push Not at hp
    obtain ⟨j, hj, hp⟩ := hp
    exact Finset.prod_eq_zero hj (by
      rw [plateau_exact (h n hn j hj).1 (h n hn j hj).2, if_neg hp])

theorem uniform_score (rh : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℝ in atTop, ∀ n : ℕ, 1 < n → (n : ℝ) ≤ X →
      |spectralScore (A * X * Real.log X) n - score n| ≤ 1 / 8 := by
  obtain ⟨K, hK, h⟩ := spectral_bound
  let A := 8 * K
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A, hA, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop ((2 * A) ^ 2),
    eventually_ge_atTop (4 / A)] with X hx hxA hxB n hn hxn
  have hx0 : 0 < X := by linarith
  have hl : 1 / 2 ≤ Real.log X := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx]
  have hbig : 1 < A * X * Real.log X := by
    have hb : 4 ≤ X * A := (div_le_iff₀ hA).mp hxB
    nlinarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ X * A by positivity)]
  have hX : A * X * Real.log X ≤ X ^ 2 := by
    have hr := Real.sqrt_pos_of_pos hx0
    have hsm := Real.log_le_sub_one_of_pos hr
    rw [Real.log_sqrt hx0.le] at hsm
    have ha : 2 * A ≤ Real.sqrt X := (Real.le_sqrt (by positivity) hx0.le).2 hxA
    have hu : A * Real.log X ≤ X := by
      nlinarith [mul_le_mul_of_nonneg_left hsm hA.le, Real.sq_sqrt hx0.le,
        mul_le_mul_of_nonneg_right ha hr.le]
    nlinarith [mul_le_mul_of_nonneg_right hu hx0.le]
  have he := h X _ hbig hX (fun ρ hr => RH_implies_on_line rh (mem_cutoff.mp hr).1) n hn hxn
  have ht0 : 0 < A * X * Real.log X := by positivity
  apply le_of_mul_le_mul_right _ ht0
  exact he.trans (by unfold A; apply le_of_eq; ring)

theorem constellation_height (rh : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℝ in atTop,
      ∀ I offsets : Finset ℕ,
        (∀ n ∈ I, ∀ j ∈ offsets, 1 < n + j ∧ ((n + j : ℕ) : ℝ) ≤ X) →
      (∑ n ∈ I, ∏ j ∈ offsets, plateau (spectralScore (A * X * Real.log X) (n + j))) =
        ((I.filter fun n => ∀ j ∈ offsets, (n + j).Prime).card : ℝ) := by
  obtain ⟨A, ha, he⟩ := uniform_score rh
  refine ⟨A, ha, ?_⟩
  filter_upwards [he] with X h I offsets hI
  apply plateau_count
  intro n hn j hj
  obtain ⟨h₀, h₁⟩ := hI n hn j hj
  exact ⟨h₀, h _ h₀ h₁⟩

/-- One height for any finite collection of gap-two tests. No lower
density or pair-correlation assumption is needed for reconstruction. -/
theorem common_height (rh : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℝ in atTop,
      ∀ I : Finset ℕ, (∀ n ∈ I, 1 < n ∧ ((n + 2 : ℕ) : ℝ) ≤ X) →
      (I.filter fun p => 3 / 4 < min (spectralScore (A * X * Real.log X) p)
          (spectralScore (A * X * Real.log X) (p + 2))).card =
        (I.filter fun p => p.Prime ∧ (p + 2).Prime).card := by
  obtain ⟨A, ha, he⟩ := uniform_score rh
  refine ⟨A, ha, ?_⟩
  filter_upwards [he] with X h I hI
  have hf (n : ℕ) (hn : 1 < n) (hxn : (n : ℝ) ≤ X) :
      |spectralScore (A * X * Real.log X) n - score n| < 1 / 4 :=
    (h n hn hxn).trans_lt (by norm_num)
  apply count_eq
  intro n hn
  obtain ⟨h1, h2⟩ := hI n hn
  exact ⟨h1, hf n h1 ((Nat.cast_le.mpr (Nat.le_add_right n 2)).trans h2), hf _ (by omega) h2⟩
/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.integer_landau_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integer_landau_bound

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.uniform_score' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniform_score

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.constellation_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms constellation_height

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.common_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms common_height

end RiemannResearch.Analysis.PrimeWordSampling
