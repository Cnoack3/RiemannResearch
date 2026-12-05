import RiemannResearch.Analysis.LandauPrimeCountingWindow
import RiemannResearch.Analysis.OscillatoryPrimeRectangleTail
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.FunProp

/-!
# A finite right edge at every frequency through log Q

The rectangle retains its left edge and both horizontal edges exactly.
Only the prime powers on the upward vertical edge are cut off, inclusively
at X. For X ≥ Q² and u ≤ log Q every omitted index k has log k − u ≥
log Q. This separation bounds the oscillatory kernel uniformly in the
two heights. The signed remainder is continuous in the upper height,
so taking the inclusive right limit preserves the remainder at the
endpoint even when that endpoint is a zero ordinate. The bound uses the
Chebyshev estimate in OscillatoryPrimeRectangleTail. The rectangle
convention follows LandauPrimeCountingWindow and the method of
Ford–Zaharescu, Lemma 1, https://arxiv.org/abs/math/0405459.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate ZeroOrdinate

private def markedTerm (A t u : ℝ) (k : ℕ) : ℂ :=
  (mangoldtSquareCoeff k : ℂ) * finitePhaseKernel A t (u - Real.log k)

/-- The complete rectangle minus its truncation, with the upward edge's sign. -/
def markedPrimeTail (X : ℕ) (A t u : ℝ) : ℂ :=
  -((Real.exp (3*u/2)/(2*Real.pi) : ℝ) : ℂ) *
    ∑' k : ℕ, markedTerm A t u (k+(X+1))

/-- Only the upward vertical integral has a finite prime-power series. -/
def finiteMarkedPrimePrefix (X : ℕ) (A t u : ℝ) : ℂ :=
  if t < A then 0 else limUnder (𝓝[>] t) (fun s => truncatedPrimeRectangle X A s u)

private theorem norm_markedTerm {q k : ℕ} (hq : 2 ≤ q) (hk : q^2 ≤ k)
    {u : ℝ} (hu : u ≤ Real.log q) (A t : ℝ) :
    ‖markedTerm A t u k‖ ≤ mangoldtSquareCoeff k * (2 / Real.log q) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hl := Real.log_pos hq1
  have hlog := Real.log_le_log (by positivity : 0 < (q : ℝ)^2)
    (show (q : ℝ)^2 ≤ k by exact_mod_cast hk)
  rw [Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hw : u - Real.log k < 0 := by linarith
  have hker := norm_finitePhaseKernel_le hw.ne A t
  rw [abs_of_neg hw] at hker
  rw [markedTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mangoldtSquareCoeff_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (mangoldtSquareCoeff_nonneg _)
  exact hker.trans (div_le_div_of_nonneg_left (by norm_num) hl (by linarith))

theorem markedPrimeTail_continuous {q X : ℕ} (hq : 2 ≤ q) (hX : q^2 ≤ X)
    {u : ℝ} (hu : u ≤ Real.log q) (A : ℝ) :
    Continuous (fun t => markedPrimeTail X A t u) := by
  have hs := ((summable_nat_add_iff (X+1)).2 summable_mangoldtSquareCoeff).mul_right
    (2 / Real.log q)
  have hc (k : ℕ) : Continuous (fun t => markedTerm A t u (k+(X+1))) := by
    unfold markedTerm finitePhaseKernel
    split_ifs <;> fun_prop
  unfold markedPrimeTail
  exact continuous_const.mul (continuous_tsum hc hs
    (fun k t => norm_markedTerm hq (by omega) hu A t))

/-- The omitted signed series is evaluated at the actual query height,
including all ties there. -/
theorem markedPrimePrefix_sub_finite {q X : ℕ} (hq : 2 ≤ q) (hX : q^2 ≤ X)
    {u A : ℝ} (hu : u ≤ Real.log q) (hA : 0 < A) (hb : cutoff A = ∅) (t : ℝ) :
    markedPrimePrefix A t u - finiteMarkedPrimePrefix X A t u =
      if t < A then 0 else markedPrimeTail X A t u := by
  by_cases ht : t < A
  · simp [markedPrimePrefix, finiteMarkedPrimePrefix, ht]
  have hAt := le_of_not_gt ht
  have he : (fun s => landauSum t u - markedPrimeTail X A s u) =ᶠ[𝓝[>] t]
      (fun s => truncatedPrimeRectangle X A s u) := by
    filter_upwards [eventually_primeRectangle_eq_marked_right hA hb hAt u,
      self_mem_nhdsWithin] with s hs hts
    have h := primeRectangle_sub_truncated (hAt.trans (show t < s from hts).le) u X
    change primeRectangleAmplitude A s u - truncatedPrimeRectangle X A s u =
      markedPrimeTail X A s u at h
    rw [← hs, ← h]
    abel
  have hc : Continuous (fun s => landauSum t u - markedPrimeTail X A s u) :=
    continuous_const.sub (markedPrimeTail_continuous hq hX hu A)
  have hlim := (((hc.tendsto t).mono_left nhdsWithin_le_nhds).congr' he).limUnder_eq
  rw [markedPrimePrefix_eq_landauSum hA hb, finiteMarkedPrimePrefix, if_neg ht,
    if_neg ht, hlim]
  abel

/-- At a regular height the inclusive value equals the finite rectangle at that
height, with no limiting operation in its evaluation. -/
theorem finiteMarkedPrimePrefix_eq_rectangle {q X : ℕ} (hq : 2 ≤ q) (hX : q^2 ≤ X)
    {u A t : ℝ} (hu : u ≤ Real.log q) (hA : 0 < A) (hb : cutoff A = ∅) (ht : A ≤ t)
    (hreg : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ t) :
    finiteMarkedPrimePrefix X A t u = truncatedPrimeRectangle X A t u := by
  have h₁ := markedPrimePrefix_sub_finite hq hX hu hA hb t
  rw [if_neg (not_lt_of_ge ht), markedPrimePrefix_eq_landauSum hA hb] at h₁
  have h₂ := primeRectangle_sub_truncated ht u X
  change primeRectangleAmplitude A t u - truncatedPrimeRectangle X A t u =
    markedPrimeTail X A t u at h₂
  rw [primeRectangleAmplitude_eq_raw hA ht hb hreg] at h₂
  linear_combination h₂ - h₁

/-- Uniform in both heights. The dependence on frequency is explicit. -/
theorem norm_markedPrimeTail_le {q X : ℕ} (hq : 2 ≤ q) (hX : q^2 ≤ X)
    {u : ℝ} (hu : u ≤ Real.log q) (A t : ℝ) :
    ‖markedPrimeTail X A t u‖ ≤
      Real.exp (3*u/2)/(2*Real.pi) * (2*(Real.log 4+4)/X) * (2/Real.log q) := by
  have hl := Real.log_pos (show (1 : ℝ) < q by exact_mod_cast (show 1 < q by omega))
  have hX1 : 1 ≤ X := (show 1 ≤ q^2 by nlinarith).trans hX
  have hs := ((summable_nat_add_iff (X+1)).2 summable_mangoldtSquareCoeff).mul_right
    (2 / Real.log q)
  have hm (k : ℕ) : ‖markedTerm A t u (k+(X+1))‖ ≤
      mangoldtSquareCoeff (k+(X+1)) * (2/Real.log q) :=
    norm_markedTerm hq (by omega) hu A t
  have hf := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hm hs
  have hbound := (norm_tsum_le_tsum_norm hf).trans (hf.tsum_le_tsum hm hs)
  rw [tsum_mul_right] at hbound
  rw [markedPrimeTail, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < Real.exp (3*u/2)/(2*Real.pi)), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hbound.trans (mul_le_mul_of_nonneg_right (mangoldtSquareCoeff_tail_chebyshev hX1)
      (by positivity))) (by positivity)

/-- At cutoff Q² the right-edge tail costs O(1/(√Q log Q)) uniformly. -/
def markedPrefixRadius (q : ℕ) : ℝ :=
  (2*(Real.log 4+4)/Real.pi) * Real.exp (-Real.log q / 2) / Real.log q

theorem markedPrefixRadius_nonneg {q : ℕ} (hq : 2 ≤ q) : 0 ≤ markedPrefixRadius q := by
  have hl := Real.log_pos (show (1 : ℝ) < q by exact_mod_cast (show 1 < q by omega))
  have h4 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  unfold markedPrefixRadius
  positivity

private theorem norm_tail_square {q : ℕ} (hq : 2 ≤ q) {u : ℝ} (hu : u ≤ Real.log q)
    (A t : ℝ) : ‖markedPrimeTail (q^2) A t u‖ ≤ markedPrefixRadius q := by
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hl := Real.log_pos (show (1 : ℝ) < q by exact_mod_cast (show 1 < q by omega))
  have h4 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  have he : Real.exp (3*u/2) ≤ (q:ℝ)^2 * Real.exp (-Real.log q/2) := by
    calc
      _ ≤ Real.exp (Real.log ((q:ℝ)^2) + (-Real.log q/2)) := by
        apply Real.exp_le_exp.mpr
        rw [Real.log_pow]
        norm_num only [Nat.cast_ofNat]
        linarith
      _ = _ := by rw [Real.exp_add, Real.exp_log (by positivity : 0 < (q:ℝ)^2)]
  calc
    _ ≤ Real.exp (3*u/2)/(2*Real.pi) * (2*(Real.log 4+4)/(q^2 : ℕ)) * (2/Real.log q) :=
      norm_markedPrimeTail_le hq le_rfl hu A t
    _ ≤ ((q:ℝ)^2 * Real.exp (-Real.log q/2))/(2*Real.pi) *
        (2*(Real.log 4+4)/(q^2 : ℕ)) * (2/Real.log q) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact div_le_div_of_nonneg_right he (by positivity)
    _ = _ := by
      unfold markedPrefixRadius
      rw [Nat.cast_pow]
      field_simp [hq0.ne', hl.ne', Real.pi_ne_zero] <;> ring

theorem norm_markedPrimePrefix_sub_finite {q : ℕ} (hq : 2 ≤ q)
    {u A : ℝ} (hu : u ≤ Real.log q) (hA : 0 < A) (hb : cutoff A = ∅) (t : ℝ) :
    ‖markedPrimePrefix A t u - finiteMarkedPrimePrefix (q^2) A t u‖ ≤
      markedPrefixRadius q := by
  rw [markedPrimePrefix_sub_finite hq le_rfl hu hA hb]
  split_ifs
  · rw [norm_zero]
    exact markedPrefixRadius_nonneg hq
  · exact norm_tail_square hq hu A t

#print axioms markedPrimePrefix_sub_finite
#print axioms norm_markedPrimePrefix_sub_finite

end RiemannResearch.Analysis.PrimeCountingWindow
