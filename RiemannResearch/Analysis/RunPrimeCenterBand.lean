import RiemannResearch.Analysis.RunMovingPartner
import RiemannResearch.Analysis.RunExceptionalSlopes
import RiemannResearch.Analysis.RunFiniteDifference
import RiemannResearch.Analysis.RunIncrementBudget
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunPairLog
import RiemannResearch.Analysis.RunPrimeReading
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Testing both incident rises by a single finite prime sum

Both odd neighbors have slope four. The certified low-slope limit
therefore gives a two-sided comparison at every sufficiently late
even center, without any restriction on its own slope.
-/

noncomputable section
open Filter
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray

/-- A condition on a single finite prime sum, with no neighboring readings. -/
def primeCenterBand (δ : ℝ) (n : ℕ) : Prop :=
  let j := runSlope n
  let h := runCenter n
  |runMain j h - runPrimeSum j h - runScale j h / 2| ≤ δ * runScale j h

theorem primeCenterBand_iff (δ : ℝ) (n : ℕ) :
    primeCenterBand δ n ↔ |sampled runReading n - 1 / 2| ≤ δ := by
  let j := runSlope n
  let h := runCenter n
  have hp := runScale_pos j h
  change |runMain j h - runPrimeSum j h - runScale j h / 2| ≤ δ * runScale j h ↔
    |(runMain j h - runPrimeSum j h) / runScale j h - 1 / 2| ≤ δ
  rw [show (runMain j h - runPrimeSum j h) / runScale j h - 1 / 2 =
      (runMain j h - runPrimeSum j h - runScale j h / 2) / runScale j h by
        field_simp
        <;> ring, abs_div, abs_of_pos hp, div_le_iff₀ hp]

theorem primeCenterBand_sandwich {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 2 ∣ n →
      (primeCenterBand (1 - ε) n → jumpLog n ≤ 0) ∧
      (jumpLog n ≤ 0 → primeCenterBand (1 + ε) n) := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp
    (band_of_checked (by norm_num) checkedBelow_sevenLine (J := 4) (by norm_num) hε)
  filter_upwards [eventually_ge_atTop (A + 1)] with n hn
  intro he
  have h4 (i : ℕ) (ho : ¬ 2 ∣ i) : runSlope i ≤ 4 := by
    simp [runSlope, Nat.factorization_eq_zero_of_not_dvd ho]
  obtain ⟨hl, hl'⟩ := abs_lt.mp (hA (n - 1) (by omega) (h4 _ (by omega)))
  obtain ⟨hr, hr'⟩ := abs_lt.mp (hA (n + 1) (by omega) (h4 _ (by omega)))
  constructor
  · intro hb
    obtain ⟨ha, hc⟩ := abs_le.mp ((primeCenterBand_iff _ n).mp hb)
    have hone : jumpSize n = 1 := by
      unfold jumpSize
      exact max_eq_left (max_le (by linarith only [hl, hc]) (by linarith only [hr', ha]))
    change Real.log (jumpSize n) / runCenter n ≤ 0
    rw [hone, Real.log_one, zero_div]
  · intro hb
    have hp : 0 < runCenter n := lt_of_lt_of_le
      (Nat.cast_pos.mpr (show 0 < n by omega)) (le_runCenter n)
    obtain ⟨ha, hc⟩ := incident_le_exp_of_jumpLog_le hp hb
    rw [mul_zero, Real.exp_zero, one_mul] at ha hc
    apply (primeCenterBand_iff _ _).mpr
    exact abs_le.mpr ⟨by linarith only [hr, hc], by linarith only [hl', ha]⟩

theorem primeCenterBand_unit {δ : ℝ} (hδ : δ < 1) :
    ∀ᶠ n : ℕ in atTop, 2 ∣ n → primeCenterBand δ n → jumpLog n ≤ 0 := by
  filter_upwards [primeCenterBand_sandwich (sub_pos.mpr hδ)] with n hn
  intro he
  simpa only [sub_sub_cancel] using (hn he).1

theorem squarePairPass_of_primeCenterBand {j : ℕ} (hj : 4 ≤ j)
    {δ : ℝ} (hδ : δ < 1)
    (h : ∃ᶠ r : ℕ in atTop, primeCenterBand δ (runIndex (testValuation j 0) r) ∧
      primeCenterBand δ (runIndex (testValuation j 0) (r ^ 2))) :
    squarePairPass j := by
  obtain ⟨hv, _⟩ := testValuation_spec hj 0
  obtain ⟨A, hA⟩ := eventually_atTop.mp (primeCenterBand_unit hδ)
  have ht (r : ℕ) (hr : A ≤ r) := hA (runIndex (testValuation j 0) r)
    ((show A ≤ 2 * r + 1 by omega).trans (runIndex_lower _ _))
    (dvd_mul_of_dvd_left (dvd_pow_self 2 hv.ne') _)
  refine ⟨hj, ?_⟩
  apply (h.and_eventually ((eventually_ge_atTop A).and (square_movingPartner 1 one_pos))).mono
  rintro r ⟨⟨ha, hb⟩, hr, he⟩
  exact ⟨ht r hr ha, ht _ (hr.trans he.1.le) hb⟩

theorem squarePairPass_through_217 {j : ℕ} (hj : 4 ≤ j) (hu : j ≤ 217) :
    squarePairPass j := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp
    (prime_band_through_217 (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨_, hs⟩ := testValuation_spec hj 0
  have ht (r : ℕ) (hr : A ≤ r) : primeCenterBand (1 / 2) (runIndex (testValuation j 0) r) := by
    apply (primeCenterBand_iff _ _).mpr
    exact (hA (runIndex (testValuation j 0) r)
      ((show A ≤ 2 * r + 1 by omega).trans (runIndex_lower _ _))
      (((runSlope_on _ r).trans hs).le.trans hu)).le
  apply squarePairPass_of_primeCenterBand hj (show (1 / 2 : ℝ) < 1 by norm_num)
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop A, square_movingPartner 1 one_pos] with r hr he
  exact ⟨ht r hr, ht _ (hr.trans he.1.le)⟩

/-- Inside this open interval the sole possible high slope is at 3D
relative to the block start. The other two multiples of D have slopes
four and five. Keep the period symbolic during kernel reduction. -/
private theorem block_slope {e D : ℕ} (he : 2 ≤ e)
    (hD : D = 2 ^ (2 ^ e - 1)) (r n : ℕ)
    (hl : 8 * D * r + D < n) (hu : n < 8 * D * r + 5 * D)
    (hx : n ≠ 8 * D * r + 3 * D) : runSlope n ≤ 3 + e := by
  by_contra! h
  have hd : D ∣ n := by rw [hD]; exact largeSlope_dvd h
  let b := 8 * D * r
  have hb : D ∣ b := ⟨8 * r, by unfold b; ring⟩
  have gap (k : ℕ) : n = b + k * D ∨ n + D ≤ b + k * D ∨ b + k * D + D ≤ n := by
    have hk : D ∣ b + k * D := dvd_add hb (dvd_mul_left D k)
    rcases lt_trichotomy n (b + k * D) with ht | ht | ht
    · have := Nat.le_of_dvd (show 0 < b + k * D - n by omega) (Nat.dvd_sub hk hd)
      omega
    · exact Or.inl ht
    · have := Nat.le_of_dvd (show 0 < n - (b + k * D) by omega) (Nat.dvd_sub hd hk)
      omega
  have h2 : 2 * D = 2 ^ (2 ^ e) := by
    rw [hD, ← pow_succ', Nat.sub_add_cancel (show 0 < (2 : ℕ) ^ e by positivity)]
  obtain ⟨s, hs⟩ : 4 ∣ (2 : ℕ) ^ e := by
    exact pow_dvd_pow (2 : ℕ) he
  change b + D < n at hl
  change n < b + 5 * D at hu
  change n ≠ b + 3 * D at hx
  have hor : n = b + 2 * D ∨ n = b + 4 * D := by
    have g₂ := gap 2
    have g₃ := gap 3
    have g₄ := gap 4
    omega
  rcases hor with hn | hn
  · have hi : n = runIndex (2 ^ e) (2 * r) := by
      rw [hn, runIndex, ← h2]
      unfold b
      ring
    have ho : ¬ 2 ∣ (2 : ℕ) ^ e + 1 := by omega
    rw [hi, runSlope_on, Nat.factorization_eq_zero_of_not_dvd ho] at h
    omega
  · have hi : n = runIndex (2 ^ e + 1) r := by
      rw [hn, runIndex, pow_succ, ← h2]
      unfold b
      ring
    have ht : (2 : ℕ) ^ e + 1 + 1 = runIndex 1 s := by
      rw [hs, runIndex, pow_one]
      omega
    rw [hi, runSlope_on, ht, runIndex_factorization] at h
    omega

/-- Every sufficiently late aligned block has a run of 2D−1 small
upward increments on one side of its distinguished center. A single
central prime band gives the complete 4D−2 increments. -/
theorem prime_block_rises {e D : ℕ} (he : e = 214)
    (hD : D = 2 ^ (2 ^ e - 1)) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ r : ℕ in atTop,
      let b := 8 * D * r
      let m := b + 3 * D
      let left := ∀ n : ℕ, b + D < n → n < m →
        runDifference 1 (sampled runReading) n < C
      let right := ∀ n : ℕ, m ≤ n → n + 1 < b + 5 * D →
        runDifference 1 (sampled runReading) n < C
      (left ∨ right) ∧ (primeCenterBand (C / 2) m → left ∧ right) := by
  have hj : 2 * ((3 + e : ℕ) : ℝ) + 3 / 4 ≤ (2086 / 100 : ℝ) ^ 2 := by
    rw [he]
    norm_num
  have he' : 2 ≤ e := by omega
  clear he
  have hp : 0 < D := by rw [hD]; positivity
  obtain ⟨A, hA⟩ := eventually_atTop.mp
    (band_of_checked (by norm_num) checkedBelow_sevenLine hj (half_pos hC))
  filter_upwards [eventually_ge_atTop A] with r hr
  let b := 8 * D * r
  let m := b + 3 * D
  have hab : A ≤ b := hr.trans (le_mul_of_one_le_left (Nat.zero_le _) (by omega : 1 ≤ 8 * D))
  have band (n : ℕ) (hl : b + D < n) (hu : n < b + 5 * D) (hx : n ≠ m) :=
    abs_lt.mp (hA n (by omega) (block_slope he' hD r n hl hu hx))
  have L (hm : sampled runReading m - 1 / 2 ≤ C / 2)
      (n : ℕ) (hl : b + D < n) (hu : n < m) :
      runDifference 1 (sampled runReading) n < C := by
    have lo := (band n hl (by omega) (by omega)).1
    have hi : sampled runReading (n + 1) - 1 / 2 ≤ C / 2 := by
      by_cases hx : n + 1 = m
      · rw [hx]; exact hm
      · exact (band _ (by omega) (by omega) hx).2.le
    change sampled runReading (n + 1) - sampled runReading n < C
    linarith only [lo, hi]
  have R (hm : -(C / 2) ≤ sampled runReading m - 1 / 2)
      (n : ℕ) (hl : m ≤ n) (hu : n + 1 < b + 5 * D) :
      runDifference 1 (sampled runReading) n < C := by
    have hi := (band (n + 1) (by omega) hu (by omega)).2
    have lo : -(C / 2) ≤ sampled runReading n - 1 / 2 := by
      by_cases hx : n = m
      · rw [hx]; exact hm
      · exact (band n (by omega) (by omega) hx).1.le
    change sampled runReading (n + 1) - sampled runReading n < C
    linarith only [lo, hi]
  constructor
  · by_cases h : sampled runReading m - 1 / 2 ≤ C / 2
    · exact Or.inl (L h)
    · exact Or.inr (R (by linarith only [h, hC]))
  · intro h
    obtain ⟨lo, hi⟩ := abs_le.mp ((primeCenterBand_iff _ m).mp h)
    exact ⟨L hi, R lo⟩

#print axioms prime_block_rises
#print axioms primeCenterBand_sandwich
#print axioms squarePairPass_of_primeCenterBand
#print axioms squarePairPass_through_217
end RiemannResearch.Analysis.PrimeRuns
