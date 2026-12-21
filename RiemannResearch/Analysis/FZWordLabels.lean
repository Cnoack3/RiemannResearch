import RiemannResearch.Analysis.FZMixedDifference
import RiemannResearch.Analysis.FZMixedWord
import RiemannResearch.Analysis.FZMixedGrid
import RiemannResearch.Analysis.FZMixedSampling
import RiemannResearch.Analysis.FZMixedLimit
import RiemannResearch.Analysis.FZAnnularPairCuts
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.BandGamma
import RiemannResearch.Analysis.OrdinateCollisionCertificate
import Mathlib.Tactic

/-!
# Exact label split of the signed mixed-word test

Carry the difference operator through both footprint sums. Removing one
label leaves all other copies of its ordinate. No collision term is dropped.
The statistic and normalization are those of FZMixedWords.md.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPositiveGap DyadicAnchoredSinePairs
open OrdinateCollisionCertificate ActualZeroCollisionCertificate MontgomeryPrimeTrace


private theorem lag_sum {ι : Type*} (s : Finset ι) (m : ℕ) (f : ℕ → ι → ℝ) :
    lagEstimate m (fun k => ∑ i ∈ s, f k i) =
      ∑ i ∈ s, lagEstimate m (fun k => f k i) := by
  have h := lagDefect_sum s m f
  simp only [lagDefect,Finset.sum_sub_distrib] at h
  linarith only [h]

private theorem lag_div (m : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    lagEstimate m (fun k => f k / a) = lagEstimate m f / a := by
  have h := lagDefect_mul m a⁻¹ f
  simp only [lagDefect,mul_sub] at h
  simp only [div_eq_inv_mul]
  linarith only [h]

def wordPhase (T : ℝ) (m : ℕ) (u : ℝ) (i j : Copies T) (k : ℕ) :=
  Real.cos (tapLog m (u+k/(2*T))*copyOrdinate T i - tapLog m u*copyOrdinate T j)

def wordEntry (T : ℝ) (m : ℕ) (u : ℝ) (i j : Copies T) :=
  lagEstimate m (wordPhase T m u i j)

def sameRow (T : ℝ) (m : ℕ) (u : ℝ) :=
  (∑ i : Copies T, wordEntry T m u i i) / flatBandMass T

open Classical in
def distinctRow (T : ℝ) (m : ℕ) (u : ℝ) :=
  (∑ i : Copies T, ∑ j ∈ Finset.univ.erase i, wordEntry T m u i j) / flatBandMass T

def sameWords (T r c : ℝ) :=
  tapGrid T r c (2^mixedOrder T) (sameRow T (mixedOrder T))

def distinctWords (T r c : ℝ) :=
  tapGrid T r c (2^mixedOrder T) (distinctRow T (mixedOrder T))

theorem wordRow_split {T : ℝ} (ht : 0 < T) (m : ℕ) (u : ℝ) :
    lagEstimate m (fun k => wordCross T m (u+k/(2*T)) u) =
      sameRow T m u + distinctRow T m u := by
  classical
  simp_rw [wordCross_exact ht,crossAt_eq]
  unfold pairMean
  rw [lag_div,lag_sum]
  unfold sameRow distinctRow flatBandMass unfoldingScale
  rw [← add_div,← Finset.sum_add_distrib,← mul_div_assoc]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lag_sum]
  exact (Finset.add_sum_erase Finset.univ (fun j => wordEntry T m u i j)
    (Finset.mem_univ i)).symm

theorem wordTest_split {T : ℝ} (ht : 0 < T) (r c : ℝ) (m : ℕ) :
    wordTest T r c m =
      tapGrid T r c (2^m) (sameRow T m) + tapGrid T r c (2^m) (distinctRow T m) := by
  unfold wordTest wordLag tapGrid
  rw [lag_div,lag_sum,← add_div,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lag_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => wordRow_split ht m _

theorem mixed_labels_exact {T : ℝ} (ht : 0 < T) (r c : ℝ) :
    mixedTest T r c = sameWords T r c + distinctWords T r c :=
  wordTest_split ht r c (mixedOrder T)

/-- info: 'RiemannResearch.Analysis.AnnularPairs.wordRow_split' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wordRow_split

/-- info: 'RiemannResearch.Analysis.AnnularPairs.wordTest_split' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wordTest_split

/-- info: 'RiemannResearch.Analysis.AnnularPairs.mixed_labels_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixed_labels_exact

end RiemannResearch.Analysis.AnnularPairs
