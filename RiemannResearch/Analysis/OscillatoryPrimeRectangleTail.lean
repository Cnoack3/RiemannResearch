import RiemannResearch.Analysis.PrimeRectangleTruncation
import RiemannResearch.Analysis.ActualRationalLandauRightLine
import RiemannResearch.Analysis.FiniteOscillatoryKernel
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oscillatory right-edge tails at reciprocal height

The signed tail identity is `ActualZeroOrdinate.primeRectangle_sub_truncated`.
The cutoff in that identity includes its endpoint. The elementary estimate
uses the frequency separation in the user-provided argument. The refined
estimate retains the von Mangoldt weight and uses Mathlib's explicit
Chebyshev prefix bound.
-/

noncomputable section
open Filter
open scoped BigOperators ArithmeticFunction Topology

namespace RiemannResearch.Analysis.ZeroOrdinate

/-- The actual signed-kernel summand on the right line, before contour normalization. -/
def reciprocalPrimeTerm (A T : ℝ) (n : ℕ) : ℂ :=
  (mangoldtSquareCoeff n : ℂ) * finitePhaseKernel A T (T⁻¹ - Real.log n)

private theorem inv_height_le_half {T : ℝ} (hT : 2 ≤ T) : T⁻¹ ≤ 1 / 2 := by
  rw [← one_div]
  exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hT

/-- Uniform in both kernel endpoints. The smallest possible omitted integer is three. -/
theorem norm_finitePhaseKernel_reciprocal_le (A : ℝ) {T : ℝ} (hT : 2 ≤ T)
    {n : ℕ} (hn : 3 ≤ n) :
    ‖finitePhaseKernel A T (T⁻¹ - Real.log n)‖ ≤ 4 / Real.log n := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hl : 1 < Real.log n :=
    (Real.lt_log_iff_exp_lt hn0).2 (Real.exp_one_lt_three.trans_le hn')
  have hi := inv_height_le_half hT
  have hw : T⁻¹ - Real.log n < 0 := by linarith
  refine (norm_finitePhaseKernel_le hw.ne A T).trans ?_
  rw [abs_of_neg hw]
  exact (div_le_div_iff₀ (neg_pos.mpr hw) (by linarith : 0 < Real.log n)).2 (by linarith)

theorem norm_reciprocalPrimeTerm_le_log (A : ℝ) {T : ℝ} (hT : 2 ≤ T)
    {n : ℕ} (hn : 3 ≤ n) :
    ‖reciprocalPrimeTerm A T n‖ ≤ mangoldtSquareCoeff n * (4 / Real.log n) := by
  rw [reciprocalPrimeTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mangoldtSquareCoeff_nonneg _)]
  exact mul_le_mul_of_nonneg_left (norm_finitePhaseKernel_reciprocal_le A hT hn)
    (mangoldtSquareCoeff_nonneg _)

theorem norm_reciprocalPrimeTerm_le (A : ℝ) {T : ℝ} (hT : 2 ≤ T) {n : ℕ}
    (hn : 3 ≤ n) : ‖reciprocalPrimeTerm A T n‖ ≤ 4 / (n : ℝ) ^ 2 := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hl := Real.log_pos hn'
  refine (norm_reciprocalPrimeTerm_le_log A hT hn).trans ?_
  calc
    _ ≤ Real.log n / (n : ℝ) ^ 2 * (4 / Real.log n) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log (sq_nonneg _))
        (by positivity)
    _ = _ := by field_simp [hl.ne']

private theorem sum_shift_le_of_telescope {f v : ℕ → ℝ} {X : ℕ}
    (step : ∀ n, X ≤ n → f (n + 1) ≤ v n - v (n + 1)) (m : ℕ) :
    ∑ k ∈ Finset.range m, f (k + (X + 1)) ≤ v X - v (m + X) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, show m + (X + 1) = m + X + 1 by omega,
      show m.succ + X = m + X + 1 by omega]
    linarith only [ih, step (m + X) (by omega)]

/-- Abel summation for the nonnegative right-line coefficients.
The explicit Chebyshev bound gives a uniform 1/X tail. -/
theorem mangoldtSquareCoeff_tail_chebyshev {X : ℕ} (hX : 1 ≤ X) :
    ∑' k : ℕ, mangoldtSquareCoeff (k + (X + 1)) ≤ 2 * (Real.log 4 + 4) / X := by
  let C := Real.log 4 + 4
  let S (n : ℕ) := ∑ i ∈ Finset.range n, Λ i
  let V (n : ℕ) := (2 * C - S (n + 1) / ((n : ℝ) + 1)) / n
  have hc : 0 ≤ C := by dsimp [C]; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hS (n : ℕ) : S n ≤ C * n := by
    calc
      S n ≤ ∑ i ∈ Finset.Icc 0 n, Λ i :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi => Finset.mem_Icc.mpr ⟨Nat.zero_le i, (Finset.mem_range.mp hi).le⟩)
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ = Chebyshev.psi (n : ℝ) := by
        rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le n), Finset.sum_cons]
        simp [Chebyshev.psi]
      _ ≤ C * n := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
  have hS0 (n : ℕ) : 0 ≤ S n := Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hV (n : ℕ) : 0 ≤ V n := by
    have hs : S (n + 1) ≤ C * ((n : ℝ) + 1) := by simpa using hS (n + 1)
    have h := (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2 hs
    exact div_nonneg (by linarith) (Nat.cast_nonneg n)
  have step (n : ℕ) (hn : X ≤ n) : mangoldtSquareCoeff (n + 1) ≤ V n - V (n + 1) := by
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn1 : 0 < (n : ℝ) + 1 := by positivity
    have hn2 : 0 < (n : ℝ) + 2 := by positivity
    have hs : S (n + 2) ≤ C * ((n : ℝ) + 2) := by simpa using hS (n + 2)
    have hs' : S (n + 2) = S (n + 1) + Λ (n + 1) := Finset.sum_range_succ _ _
    have hid : V n - V (n + 1) = Λ (n + 1) / ((n : ℝ) * (n + 1)) +
        2 * (C * ((n : ℝ) + 2) - S (n + 2)) / ((n : ℝ) * (n + 1) * (n + 2)) := by
      change (2 * C - S (n + 1) / ((n : ℝ) + 1)) / n -
        (2 * C - S (n + 2) / ((↑(n + 1) : ℝ) + 1)) / ↑(n + 1) = _
      rw [hs']
      push_cast
      rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
      field_simp [hn0.ne', hn1.ne', hn2.ne'] <;> ring
    rw [hid]
    apply le_add_of_le_of_nonneg _ (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hs))
      (by positivity))
    unfold mangoldtSquareCoeff
    push_cast
    exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg
      (mul_pos hn0 hn1) (by nlinarith)
  apply Real.tsum_le_of_sum_range_le (fun _ => mangoldtSquareCoeff_nonneg _)
  intro m
  refine (sum_shift_le_of_telescope step m).trans ?_
  have hu : V X ≤ 2 * C / X := div_le_div_of_nonneg_right
    (sub_le_self _ (div_nonneg (hS0 _) (by positivity))) (Nat.cast_nonneg X)
  linarith only [hu, hV (m + X)]

/-- Two absolute enclosures for the same complex tail. The second uses the
summatory von Mangoldt bound and gains a logarithm in the cutoff. -/
theorem norm_tsum_reciprocalPrimeTerm_le (A : ℝ) {T : ℝ} (hT : 2 ≤ T) {X : ℕ}
    (hX : 2 ≤ X) :
    ‖∑' k : ℕ, reciprocalPrimeTerm A T (k + (X + 1))‖ ≤
      min (4 / (X : ℝ)) (8 * (Real.log 4 + 4) / ((X : ℝ) * Real.log X)) := by
  let f (n : ℕ) := ‖reciprocalPrimeTerm A T n‖
  have hx : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hl := Real.log_pos hx
  have hmaj (k : ℕ) : f (k + (X + 1)) ≤ mangoldtSquareCoeff (k + (X + 1)) * (4 / Real.log X) := by
    have hlog := Real.log_le_log (zero_lt_one.trans hx)
      (show (X : ℝ) ≤ ↑(k + (X + 1)) by exact_mod_cast (show X ≤ k + (X + 1) by omega))
    exact (norm_reciprocalPrimeTerm_le_log A hT (by omega)).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hl hlog)
        (mangoldtSquareCoeff_nonneg _))
  have hc := ((summable_nat_add_iff (X + 1)).2 summable_mangoldtSquareCoeff).mul_right
    (4 / Real.log X)
  have hf : Summable (fun k : ℕ => f (k + (X + 1))) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hmaj hc
  refine (norm_tsum_le_tsum_norm hf).trans (le_min ?_ ?_)
  · let v (n : ℕ) : ℝ := 4 / n
    have step (n : ℕ) (hn : X ≤ n) : f (n + 1) ≤ v n - v (n + 1) := by
      have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hn1 : 0 < (n : ℝ) + 1 := by positivity
      refine (norm_reciprocalPrimeTerm_le A hT (by omega : 3 ≤ n + 1)).trans ?_
      dsimp only [v]
      push_cast
      calc
        4 / ((n : ℝ) + 1) ^ 2 ≤ 4 / ((n : ℝ) * (n + 1)) :=
          div_le_div_of_nonneg_left (by norm_num) (mul_pos hn0 hn1) (by nlinarith)
        _ = _ := by field_simp [hn0.ne', hn1.ne'] <;> ring
    apply Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _)
    intro m
    exact (sum_shift_le_of_telescope step m).trans
      (sub_le_self _ (div_nonneg (by norm_num) (Nat.cast_nonneg _)))
  · refine (hf.tsum_le_tsum hmaj hc).trans ?_
    rw [tsum_mul_right]
    calc
      _ ≤ (2 * (Real.log 4 + 4) / X) * (4 / Real.log X) :=
        mul_le_mul_of_nonneg_right (mangoldtSquareCoeff_tail_chebyshev (by omega)) (by positivity)
      _ = _ := by field_simp [(zero_lt_one.trans hx).ne', hl.ne'] <;> ring

end RiemannResearch.Analysis.ZeroOrdinate

namespace RiemannResearch.Analysis.ActualZeroOrdinate
open ZeroOrdinate

/-- The normalization of the full complex right-edge error at reciprocal height. -/
theorem norm_primeRectangle_reciprocal_tail_le {A T : ℝ} (hAT : A ≤ T) (hT : 2 ≤ T)
    {X : ℕ} (hX : 2 ≤ X) :
    ‖primeRectangleAmplitude A T T⁻¹ - truncatedPrimeRectangle X A T T⁻¹‖ ≤
      Real.exp (3 / 4) / (2 * Real.pi) *
        min (4 / (X : ℝ)) (8 * (Real.log 4 + 4) / ((X : ℝ) * Real.log X)) := by
  have hi : T⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hT
  have he := Real.exp_le_exp.mpr (show 3 * T⁻¹ / 2 ≤ 3 / 4 by linarith)
  rw [primeRectangle_sub_truncated hAT, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < Real.exp (3 * T⁻¹ / 2) / (2 * Real.pi))]
  exact mul_le_mul (div_le_div_of_nonneg_right he (by positivity))
    (norm_tsum_reciprocalPrimeTerm_le A hT hX) (norm_nonneg _) (by positivity)

end RiemannResearch.Analysis.ActualZeroOrdinate
