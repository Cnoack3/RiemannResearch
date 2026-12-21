import RiemannResearch.Analysis.FZWordLabels
import RiemannResearch.Analysis.FZMixedDifference
import RiemannResearch.Analysis.FZMixedGrid
import RiemannResearch.Analysis.FZMixedWord
import RiemannResearch.Analysis.FZMixedSampling
import RiemannResearch.Analysis.FZMixedQuadrature
import RiemannResearch.Analysis.FZMixedLimit
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.BandGamma
import Mathlib.Tactic

/-!
# The equal-label contribution is one in the limit

The loss for an individual label is at most 2⁻ᵐ plus the accumulated
rounding error. The limit is uniform in all admissible centers. This
argument uses the zero count and does not require RH.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPositiveGap DyadicAnchoredSinePairs
open OrdinateCollisionCertificate ActualZeroCollisionCertificate MontgomeryPrimeTrace


def sameError (T : ℝ) (m : ℕ) :=
  (1/2 : ℝ)^m + ((2 : ℝ)^m - 1)*(2*T/((2 : ℝ)^m)^4)

def countRatio (T : ℝ) := (Ncount 0 T : ℝ) / flatBandMass T

theorem wordEntry_same {T u : ℝ} (ht : 0 < T) (hu : 0 ≤ u) (m : ℕ) (i : Copies T) :
    |wordEntry T m u i i - 1| ≤ sameError T m := by
  obtain ⟨hx,hx'⟩ := ordinate_mem T i
  let x := copyOrdinate T i
  let f : ℕ → ℝ := fun k => Real.cos (0+k*(x/(2*T)))
  have hs : |x/(2*T)| ≤ 1/2 := by
    unfold x
    rw [abs_of_pos (by positivity),div_le_iff₀ (by positivity)]
    linarith
  have hf : |lagEstimate m f-1| ≤ (1/2 : ℝ)^m := by
    rw [abs_sub_comm]
    simpa only [lagDefect,Nat.cast_zero,zero_mul,add_zero,Real.cos_zero,f] using
      lagDefect_cos_le m 0 hs
  have hh (k : ℕ) : |wordPhase T m u i i k - f k| ≤ 2*T/((2 : ℝ)^m)^4 := by
    unfold wordPhase f x
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    rw [show tapLog m (u+k/(2*T))*copyOrdinate T i - tapLog m u*copyOrdinate T i -
        (0+k*(copyOrdinate T i/(2*T))) =
        ((tapLog m (u+k/(2*T))-(u+k/(2*T)))-(tapLog m u-u))*copyOrdinate T i by ring,
      abs_mul,abs_of_pos hx]
    refine (mul_le_mul ((abs_sub _ _).trans (add_le_add
      (tapLog_error m (add_nonneg hu (by positivity))) (tapLog_error m hu)))
      hx' hx.le (by positivity)).trans_eq ?_
    ring
  rw [sameError,add_comm]
  exact (abs_sub_le _ (lagEstimate m f) _).trans
    (add_le_add (lagEstimate_error m _ f (fun k _ _ => hh k)) hf)

theorem sameRow_bound {T u : ℝ} (ht : 1 < T) (hu : 0 ≤ u) (m : ℕ) :
    |sameRow T m u - countRatio T| ≤ countRatio T * sameError T m := by
  have h := (Finset.abs_sum_le_sum_abs (fun i => wordEntry T m u i i - 1)
    (Finset.univ : Finset (Copies T))).trans
      (Finset.sum_le_sum (fun i _ => wordEntry_same (zero_lt_one.trans ht) hu m i))
  rw [sameRow,countRatio,← sub_div,abs_div,abs_of_pos (flatBandMass_pos ht),div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (flatBandMass_pos ht).le
  simpa only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,card_copies,
    nsmul_eq_mul,mul_one] using h

theorem sameWords_bound {T r c : ℝ} (ht : 1 < T) (hr : 0 < r) (hc : r ≤ c) :
    |sameWords T r c - countRatio T| ≤ countRatio T * sameError T (mixedOrder T) := by
  let m := mixedOrder T
  let M : ℕ := 2^m
  have hM : 0 < (M : ℝ) := by unfold M; positivity
  have hp : 0 < (M : ℝ)^2 := by unfold M; positivity
  let f := fun i j : Fin M => sameRow T m (tapNode T r c M i j)
  let b := countRatio T
  have h (i j : Fin M) : |f i j-b| ≤ b * sameError T m :=
    sameRow_bound ht (tapNode_nonneg ht hr hc i j) m
  have h₁ : |∑ i, ∑ j, (f i j-b)| ≤ ∑ _i : Fin M, ∑ _j : Fin M, b * sameError T m := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h i j)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at h₁
  change |(∑ i, ∑ j, f i j) / (M : ℝ)^2 - b| ≤ b * sameError T m
  rw [show (∑ i, ∑ j, f i j) / (M : ℝ)^2 - b =
      ((∑ i, ∑ j, f i j) - M*(M*b)) / (M : ℝ)^2 by field_simp,
    abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact h₁.trans_eq (by ring)

theorem countRatio_limit : Tendsto countRatio atTop (𝓝 1) := tendsto_count_div_mainTerm

theorem sameError_small :
    ∀ᶠ T : ℝ in atTop, sameError T (mixedOrder T) ≤ 3/mixedSize T := by
  filter_upwards [mixed_budget] with T h
  have ht := zero_lt_one.trans h.1
  have hp : 1 ≤ mixedSize T := by linarith [h.2.1]
  have hM := ht.trans_le h.2.2.1
  rw [sameError,div_pow,one_pow]
  let M := mixedSize T
  change 1/M + (M-1)*(2*T/M^4) ≤ 3/M
  have ha : 0 < M := hM
  have hb : T ≤ M := h.2.2.1
  have hc : 1 ≤ M := hp
  calc
    _ ≤ 1/M + M*(2*M/M^4) := by gcongr; linarith
    _ ≤ 3/M := by field_simp; linarith

theorem sameWords_limit {r c : ℝ} (hr : 0 < r) (hc : r ≤ c) :
    Tendsto (fun T => sameWords T r c) atTop (𝓝 1) := by
  have he : Tendsto (fun T => 3/mixedSize T) atTop (𝓝 0) := mixedSize_atTop.const_div_atTop _
  have hb := countRatio_limit.mul he
  simp only [one_mul] at hb
  have hl := countRatio_limit.sub hb
  have hu := countRatio_limit.add hb
  simp only [sub_zero,add_zero] at hl hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  all_goals
    filter_upwards [eventually_gt_atTop (1 : ℝ),sameError_small] with T ht he'
    have h := abs_le.mp ((sameWords_bound ht hr hc).trans
      (mul_le_mul_of_nonneg_left he' (div_nonneg (Nat.cast_nonneg _) (flatBandMass_pos ht).le)))
    linarith only [h.1,h.2]

/-- info: 'RiemannResearch.Analysis.AnnularPairs.wordEntry_same' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wordEntry_same

/-- info: 'RiemannResearch.Analysis.AnnularPairs.sameWords_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sameWords_bound

/-- info: 'RiemannResearch.Analysis.AnnularPairs.sameWords_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sameWords_limit

end RiemannResearch.Analysis.AnnularPairs
