import RiemannResearch.Analysis.MontgomeryMiddleStopLocalization
import RiemannResearch.Analysis.HighDilationBounds
import Lean.Util.CollectAxioms

/-!
# Compact Orbit M40 — localization to dyadic peaks

The exact signed identity is middleDefect_eq. We retain both signed costs.
At the lower end the positive part is bounded by a quartic, at the upper
end by a quadratic. A cubic normalization makes both ends negligible.
The peak reduction itself needs no moment hypothesis. Fujii enters only
in the final implication to positive gaps and the GLSS counts.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open MontgomeryPositiveGap MontgomeryWidthLoss MicroscopicSelbergPrimeTrace
open ActualZeroOrdinate ActualZeroCollisionCertificate

def cubicReading (T r : ℝ) := middleDefect T r / r ^ 3

theorem cubicReading_exact {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    cubicReading T r = (upCost T r + downCost T r) / r ^ 3 := by
  rw [cubicReading, middleDefect_eq ht hr]

theorem cubicReading_envelope {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    cubicReading T r ≤ 7 * Real.pi ^ 2 / 9 * r ∧
    (1 ≤ r → cubicReading T r ≤ 4 / r) := by
  have h : middleDefect T r ≤ 4 * modelIntegral r := by
    unfold middleDefect surplus shortfall
    linarith only [middleIntegral_nonneg ht hr.le, le_max_right (windowError T r) 0,
      le_max_right (-windowError T r) 0]
  unfold cubicReading
  constructor
  · apply (div_le_iff₀ (by positivity)).mpr
    linarith only [h, modelMiddle_quartic hr.le]
  · intro hr1
    apply (div_le_iff₀ (by positivity)).mpr
    rw [show 4 / r * r ^ 3 = 4 * r ^ 2 by field_simp]
    have h2 := (model_bounds (by positivity : 0 ≤ 2 * r)).2
    nlinarith only [h, h2, modelIntegral_eq r, (model_bounds hr.le).1,
      mul_le_mul_of_nonneg_left hr1 hr.le]

/-- Select the first point of a plateau when scanning towards larger widths. -/
def middlePeak (T r : ℝ) : Prop :=
  middleRange T r ∧ 0 < cubicReading T r ∧
    cubicReading T (r / 2) < cubicReading T r ∧
    cubicReading T (2 * r) ≤ cubicReading T r

def PeakTest : Prop :=
  ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    middlePeak T q → cubicReading T q ≤ ε

/-- At a fixed rational width, a rise above the threshold would force
a larger rise at double the width. A finite chain suffices. -/
theorem PeakTest.rise (h : PeakTest) {ε : ℝ} (he : 0 < ε) (n : ℕ)
    (q : ℚ) (hq : 0 < q) (hr : 1 ≤ (2 : ℝ) ^ n * q)
    (hc : 4 ≤ ε * ((2 : ℝ) ^ n * q)) :
    ∀ᶠ T : ℝ in atTop, ε < cubicReading T q →
      cubicReading T ((q : ℝ) / 2) < cubicReading T q → False := by
  have hp : 0 < (q : ℝ) := by exact_mod_cast hq
  induction n generalizing q with
  | zero =>
    simp only [pow_zero, one_mul] at hr hc
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht hl _
    exact (not_lt.mpr (((cubicReading_envelope ht hp).2 hr).trans
      ((div_le_iff₀ hp).mpr hc))) hl
  | succ n ih =>
    have h2 : 0 < 2 * q := by positivity
    have hq2 : ((2 * q : ℚ) : ℝ) = 2 * q := by norm_cast
    have hnext := ih (2 * q) h2 (by rw [hq2, ← mul_assoc, ← pow_succ]; exact hr)
      (by rw [hq2, ← mul_assoc ((2 : ℝ) ^ n), ← pow_succ]; exact hc) (by positivity)
    rw [hq2, show 2 * (q : ℝ) / 2 = q by ring] at hnext
    filter_upwards [eventually_gt_atTop (1 : ℝ), h q hq ε he, hnext] with T ht htest hn hl hu
    have hpos := he.trans hl
    have hm : middleRange T q := by
      by_contra hout
      exact (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg
        (outside_middleRange ht hp hout) (by positivity))) hpos
    rcases le_or_gt (cubicReading T (2 * (q : ℝ))) (cubicReading T q) with hh | hh
    · exact (not_lt.mpr (htest ⟨hm,hpos,hu,hh⟩)) hl
    · exact hn (hl.trans hh) hh

theorem PeakTest.bound (h : PeakTest) {ε : ℝ} (he : 0 < ε)
    (n : ℕ) (q : ℚ) (hq : 0 < q)
    (hc : 7 * Real.pi ^ 2 / 9 * q ≤ ε * 2 ^ n) :
    ∀ᶠ T : ℝ in atTop, cubicReading T q ≤ ε := by
  have hp : 0 < (q : ℝ) := by exact_mod_cast hq
  induction n generalizing q with
  | zero =>
    rw [pow_zero, mul_one] at hc
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
    exact (cubicReading_envelope ht hp).1.trans hc
  | succ n ih =>
    have hq2 : ((q / 2 : ℚ) : ℝ) = (q : ℝ) / 2 := by norm_cast
    have hprev := ih (q / 2) (by positivity)
      (by rw [hq2]; rw [pow_succ (2 : ℝ) n] at hc; linarith) (by positivity)
    rw [hq2] at hprev
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (max (1 / (q : ℝ)) (4 / (ε * q)))
      (show (1 : ℝ) < 2 by norm_num)
    have hu := (div_lt_iff₀ hp).mp ((le_max_left _ _).trans_lt hm)
    have hv := (div_lt_iff₀ (by positivity : 0 < ε * q)).mp ((le_max_right _ _).trans_lt hm)
    filter_upwards [hprev, h.rise he m q hq hu.le (by linarith)] with T hb hr
    exact le_of_not_gt fun ht => hr ht (hb.trans_lt ht)

/-- The arithmetic test needs only normalized local maxima. -/
theorem peak_iff_single : PeakTest ↔ SingleMiddleTest := by
  constructor
  · intro h q hq ε he
    have hp : 0 < (q : ℝ) := by exact_mod_cast hq
    let a := ε / (q : ℝ) ^ 3
    have ha : 0 < a := by unfold a; positivity
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (7 * Real.pi ^ 2 / 9 * q / a)
      (show (1 : ℝ) < 2 by norm_num)
    have hu := (div_lt_iff₀ ha).mp hn
    filter_upwards [h.bound ha n q hq (by linarith)] with T ht _
    exact (div_le_div_iff_of_pos_right (by positivity : 0 < (q : ℝ) ^ 3)).mp ht
  · intro h q hq ε he
    have hp : 0 < (q : ℝ) := by exact_mod_cast hq
    filter_upwards [h q hq (ε * (q : ℝ) ^ 3) (by positivity)] with T ht hm
    exact (div_le_iff₀ (by positivity : 0 < (q : ℝ) ^ 3)).mpr (ht hm.1)

theorem pcc_counts_of_peaks (hf : FujiiArgumentIncrementUpper) (h : PeakTest) :
    PositiveGapPCC ∧ GLSSCountAsymptotics :=
  pcc_counts_of_singleMiddle hf (peak_iff_single.mp h)

open Lean in
run_cmd do
  for decl in [``cubicReading_exact,
               ``cubicReading_envelope,
               ``peak_iff_single,
               ``pcc_counts_of_peaks] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end RiemannResearch.Analysis.MontgomeryPrimeTrace
