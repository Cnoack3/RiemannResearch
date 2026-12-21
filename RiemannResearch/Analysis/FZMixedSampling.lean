import RiemannResearch.Analysis.FZMixedWord
import RiemannResearch.Analysis.FZMixedGrid
import RiemannResearch.Analysis.FZMixedQuadrature
import RiemannResearch.Analysis.FZMixedDifference
import RiemannResearch.Analysis.FZMixedControl
import RiemannResearch.Analysis.FZAnnularPairCuts
import RiemannResearch.Analysis.BandGamma
import Mathlib.Tactic

/-!
# Transferring the signed prediction to actual mixed prime words

The two factors at a positive lag use different dyadic ratios.
The cost of rounding is proved before taking the signed differences.
No pointwise decay estimate for growing prime words is assumed.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology ComplexConjugate
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPositiveGap DyadicAnchoredSinePairs
open OrdinateCollisionCertificate ActualZeroCollisionCertificate MontgomeryPrimeTrace
open ActualInfinitePrimeTorus

def wordCross (T : ℝ) (m : ℕ) (u v : ℝ) :=
  (mixedSample T m u * conj (mixedSample T m v)).re / flatBandMass T

def wordLag (T r c : ℝ) (m k : ℕ) :=
  tapGrid T r c (2^m) (fun u => wordCross T m (u+k/(2*T)) u)

def wordTest (T r c : ℝ) (m : ℕ) := lagEstimate m (wordLag T r c m)

theorem wordCross_exact {T : ℝ} (ht : 0 < T) (m : ℕ) (u v : ℝ) :
    wordCross T m u v = crossAt T (tapLog m u) (tapLog m v) := by
  rw [wordCross,crossAt,mixedSample_exact ht,mixedSample_exact ht]

theorem tapNode_nonneg {T r c : ℝ} (ht : 1 < T) (hr : 0 < r) (hc : r ≤ c)
    {M : ℕ} (i j : Fin M) : 0 ≤ tapNode T r c M i j := by
  have hi : (0 : ℝ) ≤ (i : ℕ) := by positivity
  have hj : ((j : ℕ) : ℝ) < M := by exact_mod_cast j.isLt
  have hm : (0 : ℝ) < M := by exact_mod_cast (Nat.zero_le _).trans_lt j.isLt
  have hl := Real.log_pos ht
  have he : (M : ℝ)*(r*Real.log T/M) = r*Real.log T := mul_div_cancel₀ _ hm.ne'
  unfold tapNode
  linarith only [he,mul_le_mul_of_nonneg_right hc hl.le,
    mul_le_mul_of_nonneg_right (show -(M : ℝ) ≤ ((i : ℕ) : ℝ)-(j : ℕ) by linarith)
      (by positivity : 0 ≤ r*Real.log T/M)]

theorem cross_round_error {T u v : ℝ} (ht : 1 < T) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (m : ℕ) :
    |crossAt T u v - wordCross T m u v| ≤
      labelFactor T * (2*T/((2 : ℝ)^m)^4) := by
  rw [wordCross_exact (zero_lt_one.trans ht),crossAt_eq,crossAt_eq,pair_diff,← pair_constant]
  apply pair_dom ht
  intro x y hx hx' hy hy'
  refine (Real.abs_cos_sub_cos_le _ _).trans ?_
  rw [abs_sub_comm,sub_sub_sub_comm,← sub_mul,← sub_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hx,abs_of_pos hy]
  have hb := tapLog_error m hu
  have hd := tapLog_error m hv
  refine (add_le_add (mul_le_mul hb hx' hx.le (by positivity))
    (mul_le_mul hd hy' hy.le (by positivity))).trans_eq ?_
  ring

theorem wordLag_error {T r c : ℝ} (ht : 1 < T) (hr : 0 < r) (hc : r ≤ c)
    (m k : ℕ) :
    |sampleLag T r c (2^m) k - wordLag T r c m k| ≤
      labelFactor T * (2*T/((2 : ℝ)^m)^4) := by
  let M : ℕ := 2^m
  let B := labelFactor T * (2*T/((2 : ℝ)^m)^4)
  have hp : 0 < (M : ℝ)^2 := by unfold M; positivity
  rw [sampleLag,wordLag,tapGrid,tapGrid,← sub_div,abs_div,abs_of_pos hp,
    div_le_iff₀ hp,← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin M, ∑ _j : Fin M, B := by
      refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun j _ => ?_
      have hu := tapNode_nonneg ht hr hc i j
      exact cross_round_error ht (add_nonneg hu (by positivity)) hu m
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,B,M]
      ring

theorem wordTest_bound {T r c : ℝ} (ht : 1 < T) (hr : 0 < r) (hr' : r ≤ 1)
    (hc : r ≤ c) {m : ℕ} (hm : T * Real.log T ≤ (2 : ℝ) ^ m) :
    |shiftedPairs T r c - wordTest T r c m| ≤
      labelFactor T * (1/((2 : ℝ)^m)^2) +
      (1/2 : ℝ)^m * (shiftedPairs T r 0 + labelFactor T * (1/((2 : ℝ)^m)^2)) +
      ((2 : ℝ)^m-1) * (labelFactor T * (2*T/((2 : ℝ)^m)^4)) := by
  have hs := reconstruction_error ht hr hr' (M:=2^m) (by simpa using hm) c m
  push_cast at hs
  exact (abs_sub_le _ _ _).trans (add_le_add hs
    (lagEstimate_error m _ (wordLag T r c m) (fun k _ _ => wordLag_error ht hr hc m k)))

/-- info: 'RiemannResearch.Analysis.AnnularPairs.wordCross_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wordCross_exact

/-- info: 'RiemannResearch.Analysis.AnnularPairs.wordLag_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wordLag_error

/-- info: 'RiemannResearch.Analysis.AnnularPairs.wordTest_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wordTest_bound

end RiemannResearch.Analysis.AnnularPairs
