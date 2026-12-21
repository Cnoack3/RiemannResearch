import RiemannResearch.Analysis.FZMixedSampling
import RiemannResearch.Analysis.FZMixedQuadrature
import RiemannResearch.Analysis.FZMixedWord
import RiemannResearch.Analysis.FZMixedGrid
import RiemannResearch.Analysis.FZMixedDifference
import RiemannResearch.Analysis.FZEdgeHigh
import RiemannResearch.Analysis.FZShiftSecond
import RiemannResearch.Analysis.FZShiftBalance
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.BandGamma
import Mathlib.Tactic

/-!
# Logarithmic order and the uniform mixed-word approximation

M = 2^m is the first dyadic size at least T log T. The three costs are
the triangular grid defect, a high difference, and word rounding. Each
is O_r(1/M), uniformly in the center c ≥ r.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology ComplexConjugate
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPositiveGap DyadicAnchoredSinePairs
open OrdinateCollisionCertificate ActualZeroCollisionCertificate MontgomeryPrimeTrace

def mixedOrder (T : ℝ) := Nat.clog 2 ⌈T*Real.log T⌉₊

def mixedSize (T : ℝ) := (2 : ℝ)^mixedOrder T

def mixedTest (T r c : ℝ) := wordTest T r c (mixedOrder T)

theorem mixedSize_ge (T : ℝ) : T * Real.log T ≤ mixedSize T := by
  refine (Nat.le_ceil _).trans ?_
  unfold mixedSize mixedOrder
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈T*Real.log T⌉₊

theorem mixedSize_lt {T : ℝ} (h : 1 < T * Real.log T) :
    mixedSize T < 2 * (T * Real.log T) := by
  have hj : 1 < ⌈T*Real.log T⌉₊ := by
    exact_mod_cast h.trans_le (Nat.le_ceil _)
  have hl := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hj
  have hp : 0 < mixedOrder T := by
    by_contra! hn
    have hh := mixedSize_ge T
    rw [mixedSize,Nat.eq_zero_of_le_zero hn,pow_zero] at hh
    linarith
  have h₁ : ((2 : ℝ)^((mixedOrder T).pred)) < T*Real.log T := by
    have he : (2 : ℕ)^((mixedOrder T).pred) < ⌈T*Real.log T⌉₊ := hl
    have hb := (Nat.lt_ceil.mp he)
    simpa using hb
  unfold mixedSize
  nth_rw 1 [← Nat.succ_pred_eq_of_pos hp]
  rw [pow_succ',mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)]
  exact h₁

theorem mixedSize_atTop : Tendsto mixedSize atTop atTop :=
  tendsto_atTop_mono mixedSize_ge (tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop)

theorem mixed_budget :
    ∀ᶠ T : ℝ in atTop, 1 < T ∧ 4 ≤ mixedSize T ∧ T ≤ mixedSize T ∧
      labelFactor T ≤ 4 * mixedSize T := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),mixedSize_atTop.eventually
    (eventually_ge_atTop 4),Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    tendsto_count_div_mainTerm.eventually_le_const (by norm_num : (1 : ℝ) < 2)]
      with T ht hm hl hc
  have hd := flatBandMass_pos ht
  have hs := mixedSize_ge T
  have hT := zero_lt_one.trans ht
  have hD : flatBandMass T ≤ mixedSize T :=
    (div_le_self (by positivity : 0 ≤ T * Real.log T) (by linarith [Real.pi_gt_three] :
      1 ≤ 2*Real.pi)).trans hs
  refine ⟨ht,hm,(le_mul_of_one_le_right hT.le hl).trans hs,?_⟩
  have hn : (Ncount 0 T : ℝ) ≤ 2*flatBandMass T := (div_le_iff₀ hd).mp hc
  rw [labelFactor,div_le_iff₀ hd]
  linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2,
    mul_le_mul_of_nonneg_right hD hd.le]

private theorem budgets {P K T U V : ℝ} (hP : 4 ≤ P) (hK : 0 ≤ K) (hk : K ≤ 4 * P)
    (ht : 0 ≤ T) (hs : T ≤ P) (hu : U ≤ V + 1) :
    K*(1/P^2) + (1/P)*(U+K*(1/P^2)) + (P-1)*(K*(2*T/P^4)) ≤ (V+14)/P := by
  have hp : 0 < P := by linarith
  have ha : K*(1/P^2) ≤ 4/P := by field_simp; linarith
  have hb : (1/P)*(U+K*(1/P^2)) ≤ (V+2)/P := by
    have ha' : 4/P ≤ 1 := (div_le_one hp).mpr hP
    rw [one_div,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (by linarith only [hu,ha,ha']) hp.le
  have hc : (P-1)*(K*(2*T/P^4)) ≤ 8/P := by
    calc
      _ ≤ P*(4*P*(2*P/P^4)) := by gcongr; linarith
      _ = _ := by field_simp; norm_num
  linarith only [ha,hb,hc,show (4 : ℝ)/P+(V+2)/P+8/P = (V+14)/P by ring]

theorem mixed_error_of_RH (hRH : RiemannHypothesis) {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) :
    ∀ᶠ T : ℝ in atTop, ∀ c : ℝ, r ≤ c →
      |shiftedPairs T r c - mixedTest T r c| ≤ (1/r+r/3+14)/mixedSize T := by
  filter_upwards [mixed_budget,(shifted_center hRH hr hu).eventually_le_const
    (lt_add_of_pos_right _ zero_lt_one)] with T ht hz c hc
  have h := wordTest_bound ht.1 hr hu hc (m:=mixedOrder T) (mixedSize_ge T)
  rw [div_pow,one_pow] at h
  have hK : 0 ≤ labelFactor T :=
    div_nonneg (sq_nonneg _) (flatBandMass_pos ht.1).le
  exact h.trans (budgets ht.2.1 hK ht.2.2.2 (zero_lt_one.trans ht.1).le ht.2.2.1 hz)

/-- info: 'RiemannResearch.Analysis.AnnularPairs.mixedSize_ge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixedSize_ge

/-- info: 'RiemannResearch.Analysis.AnnularPairs.mixed_budget' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixed_budget

/-- info: 'RiemannResearch.Analysis.AnnularPairs.mixed_error_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixed_error_of_RH

end RiemannResearch.Analysis.AnnularPairs
