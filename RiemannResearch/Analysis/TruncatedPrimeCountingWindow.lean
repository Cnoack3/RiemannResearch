import RiemannResearch.Analysis.LandauPrimeCountingWindow
import RiemannResearch.Analysis.PrimeRectangleTruncation
import RiemannResearch.Analysis.FiniteOscillatoryKernel
import RiemannResearch.Analysis.MidpointMellinKernel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncating the prime series in an inclusive signed contour count

At frequency zero, each omitted kernel with index `n > X ≥ 2` has norm at most
`2 / log n`. This cancels the logarithm in the bound for the von Mangoldt
coefficient. The resulting continuous signed tail has norm at most `1 / (π X)`,
uniformly in the query height. Taking the right limit preserves all jumps.
The left vertical integral and the two horizontal integrals remain exact.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate ZeroOrdinate

private def term (A t : ℝ) (n : ℕ) : ℂ :=
  (mangoldtSquareCoeff n : ℂ) * finitePhaseKernel A t (-Real.log n)

private theorem norm_term (A t : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    ‖term A t n‖ ≤ 2 / (n : ℝ) ^ 2 := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hl := Real.log_pos hn'
  have h := norm_finitePhaseKernel_le (neg_ne_zero.mpr hl.ne') A t
  rw [abs_neg, abs_of_pos hl] at h
  rw [term, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mangoldtSquareCoeff_nonneg _)]
  calc
    _ ≤ (Real.log n / (n : ℝ) ^ 2) * (2 / Real.log n) :=
      mul_le_mul (div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log
        (sq_nonneg _)) h (norm_nonneg _) (by positivity)
    _ = _ := by field_simp [hl.ne']

private theorem term_continuous (A : ℝ) (n : ℕ) : Continuous (fun t => term A t n) := by
  unfold term finitePhaseKernel
  split_ifs <;> fun_prop

private def majorant (X k : ℕ) : ℝ := 2 / (↑(k + (X + 1)) : ℝ) ^ 2

private theorem majorant_sum {X : ℕ} (hX : 1 ≤ X) (m : ℕ) :
    ∑ k ∈ Finset.range m, majorant X k ≤ 2 / (X : ℝ) := by
  let v := fun k : ℕ => 2 / (↑(k + X) : ℝ)
  have hs (k : ℕ) : majorant X k ≤ v k - v (k + 1) := by
    have h0 : 0 < (↑(k + X) : ℝ) := by exact_mod_cast (show 0 < k + X by omega)
    have h1 : 0 < (↑(k + X) : ℝ) + 1 := by positivity
    dsimp only [majorant, v]
    rw [show k + (X + 1) = (k + X) + 1 by omega,
      show k + 1 + X = (k + X) + 1 by omega, Nat.cast_add_one]
    calc
      _ ≤ 2 / ((↑(k + X) : ℝ) * ((↑(k + X) : ℝ) + 1)) :=
        div_le_div_of_nonneg_left (by norm_num) (mul_pos h0 h1) (by nlinarith)
      _ = _ := by field_simp [h0.ne', h1.ne'] <;> ring
  calc
    _ ≤ ∑ k ∈ Finset.range m, (v k - v (k + 1)) := Finset.sum_le_sum (fun k _ => hs k)
    _ = v 0 - v m := Finset.sum_range_sub' v m
    _ ≤ v 0 := sub_le_self _ (by dsimp [v]; positivity)
    _ = _ := by simp [v]

private theorem majorant_nonneg (X k : ℕ) : 0 ≤ majorant X k := by
  unfold majorant
  positivity

private theorem majorant_summable {X : ℕ} (hX : 1 ≤ X) : Summable (majorant X) :=
  summable_of_sum_range_le (majorant_nonneg X) (majorant_sum hX)

/-- Add this signed correction to the complete prefix to obtain the truncated reading. -/
def prefixCorrection (X : ℕ) (A t : ℝ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∑' k : ℕ, term A t (k + (X + 1))

theorem prefixCorrection_continuous {X : ℕ} (hX : 1 ≤ X) (A : ℝ) :
    Continuous (prefixCorrection X A) := by
  unfold prefixCorrection
  apply continuous_const.mul
  exact continuous_tsum (fun k => term_continuous A (k + (X + 1))) (majorant_summable hX)
    (fun k t => norm_term A t (by omega))

theorem norm_prefixCorrection_le {X : ℕ} (hX : 1 ≤ X) (A t : ℝ) :
    ‖prefixCorrection X A t‖ ≤ 1 / (Real.pi * X) := by
  have hbound (k : ℕ) : ‖term A t (k + (X + 1))‖ ≤ majorant X k :=
    norm_term A t (by omega)
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound (majorant_summable hX)
  have hb : ‖∑' k : ℕ, term A t (k + (X + 1))‖ ≤ 2 / (X : ℝ) :=
    ((norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hbound (majorant_summable hX))).trans
      (Real.tsum_le_of_sum_range_le (majorant_nonneg X) (majorant_sum hX))
  rw [prefixCorrection, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
  calc
    _ ≤ (1 / (2 * Real.pi)) * (2 / X) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

theorem truncated_zero_eq {A t : ℝ} (ht : A ≤ t) (X : ℕ) :
    truncatedPrimeRectangle X A t 0 = primeRectangleAmplitude A t 0 + prefixCorrection X A t := by
  have h := primeRectangle_sub_truncated ht 0 X
  simp only [mul_zero, zero_div, Real.exp_zero, zero_sub, neg_mul] at h
  change primeRectangleAmplitude A t 0 - truncatedPrimeRectangle X A t 0 =
    -prefixCorrection X A t at h
  linear_combination -h

/-- Right limit of the signed contour with only the right-edge series truncated at `X`. -/
def truncatedPrefix (X : ℕ) (A t : ℝ) : ℝ :=
  if t < A then 0 else limUnder (𝓝[>] t) (fun s => (truncatedPrimeRectangle X A s 0).re)

theorem truncatedPrefix_eq {X : ℕ} (hX : 1 ≤ X) {A t : ℝ} (hA : 0 < A)
    (hbase : cutoff A = ∅) (ht : A ≤ t) :
    truncatedPrefix X A t = (Ncount 0 t : ℝ) + (prefixCorrection X A t).re := by
  rw [truncatedPrefix, if_neg (not_lt_of_ge ht)]
  have he : (fun s => (Ncount 0 t : ℝ) + (prefixCorrection X A s).re) =ᶠ[𝓝[>] t]
      (fun s => (truncatedPrimeRectangle X A s 0).re) := by
    filter_upwards [eventually_primeRectangle_eq_count_right hA hbase ht,
      self_mem_nhdsWithin] with s hs hts
    rw [truncated_zero_eq (ht.trans (show t < s from hts).le), Complex.add_re, hs]
  have hc : Continuous (fun s => (Ncount 0 t : ℝ) + (prefixCorrection X A s).re) :=
    continuous_const.add (Complex.continuous_re.comp (prefixCorrection_continuous hX A))
  exact (((hc.tendsto t).mono_left nhdsWithin_le_nhds).congr' he).limUnder_eq

theorem abs_truncatedPrefix_sub_count_le {X : ℕ} (hX : 1 ≤ X) {A : ℝ} (hA : 0 < A)
    (hbase : cutoff A = ∅) (t : ℝ) :
    |truncatedPrefix X A t - (Ncount 0 t : ℝ)| ≤ 1 / (Real.pi * X) := by
  by_cases ht : t < A
  · rw [← primePrefix_eq_count hA hbase, truncatedPrefix, primePrefix, if_pos ht, if_pos ht,
      sub_self, abs_zero]
    positivity
  · rw [truncatedPrefix_eq hX hA hbase (le_of_not_gt ht), add_sub_cancel_left]
    exact (Complex.abs_re_le_norm _).trans (norm_prefixCorrection_le hX A t)

/-- The common lower endpoint cancels in the signed prime tail. -/
theorem prefixCorrection_add_adjacent {X : ℕ} (hX : 1 ≤ X) (A a b : ℝ) :
    prefixCorrection X A a + prefixCorrection X a b = prefixCorrection X A b := by
  have hs (u v : ℝ) : Summable (fun k : ℕ => term u v (k + (X + 1))) := by
    apply Summable.of_norm
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => norm_term u v (n := k + (X + 1)) (by omega)) (majorant_summable hX)
  unfold prefixCorrection
  rw [← mul_add, ← (hs A a).tsum_add (hs a b)]
  congr 1
  apply tsum_congr
  intro k
  simp only [term, ← mul_add, finitePhaseKernel_add_adjacent]

/-- The finite right-edge reading of (a,b] preserves the signed tail over
that very interval, including at zero ordinates by the inclusive right limit. -/
theorem truncatedPrefix_sub_eq_window {X : ℕ} (hX : 1 ≤ X) {A a b : ℝ}
    (hA : 0 < A) (hbase : cutoff A = ∅) (ha : A ≤ a) (hab : a ≤ b) :
    truncatedPrefix X A b - truncatedPrefix X A a =
      (Ncount a b : ℝ) + (prefixCorrection X a b).re := by
  have hn := Ncount_add (hA.le.trans ha) hab
  have hr := congrArg Complex.re (prefixCorrection_add_adjacent hX A a b)
  simp only [Complex.add_re] at hr
  rw [truncatedPrefix_eq hX hA hbase (ha.trans hab), truncatedPrefix_eq hX hA hbase ha,
    hn, Nat.cast_add]
  linarith

/-- Bounding the tail after cancellation costs 1/(πX) for the entire increment. -/
theorem truncatedPrefix_window_error {X : ℕ} (hX : 1 ≤ X) {A a b : ℝ}
    (hA : 0 < A) (hbase : cutoff A = ∅) (ha : A ≤ a) (hab : a ≤ b) :
    |(truncatedPrefix X A b - truncatedPrefix X A a) - (Ncount a b : ℝ)| ≤
      1 / (Real.pi * X) := by
  rw [truncatedPrefix_sub_eq_window hX hA hbase ha hab, add_sub_cancel_left]
  exact (Complex.abs_re_le_norm _).trans (norm_prefixCorrection_le hX a b)

/-- info: 'RiemannResearch.Analysis.PrimeCountingWindow.truncatedPrefix_window_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms truncatedPrefix_window_error

end RiemannResearch.Analysis.PrimeCountingWindow
