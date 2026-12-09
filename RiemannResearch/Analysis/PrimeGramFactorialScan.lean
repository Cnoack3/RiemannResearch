import RiemannResearch.Analysis.PrimeGramSignedComparison
import Mathlib.Data.Finset.Powerset

/-! # Finite signed scan comparison for ordered spans of occurrence-label subsets -/
noncomputable section
open Finset
open scoped BigOperators Classical
namespace RiemannResearch.Analysis.PrimeGramCurvature

open MontgomeryPositiveGap

variable {α : Type*} [DecidableEq α]

def labelSpan (t : Finset α) (x : α → ℝ) := if ht : t.Nonempty then t.sup' ht x-t.inf' ht x else 0

def inclusiveClusters (s : Finset α) (x : α → ℝ) (k : ℕ) (q : ℝ) : ℝ :=
  ∑ t ∈ s.powersetCard k, if labelSpan t x ≤ q then (1:ℝ) else 0

def clusterScan (s : Finset α) (x : α → ℝ) (k : ℕ) (h : ℝ) : ℝ :=
  ∑ t ∈ s.powersetCard k, max (h-labelSpan t x) 0

theorem inclusiveClusters_secant (s : Finset α) (x : α → ℝ) (k : ℕ) {q h : ℝ}
    (hq : q ≤ h) :
    (h-q)*inclusiveClusters s x k q ≤ clusterScan s x k h-clusterScan s x k q := by
  unfold inclusiveClusters clusterScan
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro t _
  by_cases hs : labelSpan t x ≤ q
  · rw [if_pos hs,max_eq_left (sub_nonneg.mpr (hs.trans hq)),max_eq_left (sub_nonneg.mpr hs),mul_one]
    linarith
  · have hneg : q-labelSpan t x ≤ 0 := by linarith
    rw [if_neg hs,mul_zero,max_eq_right hneg,sub_zero]
    exact le_max_right _ _

/-- The actual dyadic occurrence labels retain separate copies even at a tie. -/
def dyadicLabelScan (T : ℝ) (k : ℕ) (h : ℝ) :=
  clusterScan (Finset.univ : Finset (DyadicAnchoredSinePairs.Label (DyadicAnchoredSinePairs.block T)))
    (fun a ↦ unfoldingScale T*a.1.val.im) k h / DyadicAnchoredSinePairs.mass (DyadicAnchoredSinePairs.block T)

def dyadicInclusiveClusters (T : ℝ) (k : ℕ) (q : ℝ) :=
  inclusiveClusters (Finset.univ : Finset (DyadicAnchoredSinePairs.Label (DyadicAnchoredSinePairs.block T)))
    (fun a ↦ unfoldingScale T*a.1.val.im) k q / DyadicAnchoredSinePairs.mass (DyadicAnchoredSinePairs.block T)

theorem dyadic_cluster_secant (T : ℝ) (k : ℕ) {q h : ℝ} (hq : q ≤ h)
    (hm : 0 < DyadicAnchoredSinePairs.mass (DyadicAnchoredSinePairs.block T)) :
    (h-q)*dyadicInclusiveClusters T k q ≤ dyadicLabelScan T k h-dyadicLabelScan T k q := by
  unfold dyadicInclusiveClusters dyadicLabelScan
  rw [← sub_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (inclusiveClusters_secant _ _ _ hq) hm.le

theorem dyadic_cluster_single_strike (T : ℝ) (k p : ℕ) {q α K e : ℝ} (hq : 0 < q)
    (hα : 1 < α) (hm : 0 < DyadicAnchoredSinePairs.mass (DyadicAnchoredSinePairs.block T))
    (hscan : dyadicLabelScan T k (α*q) ≤ K*(α*q)^(p+1)+e) :
    dyadicInclusiveClusters T k q ≤ (K*(α*q)^(p+1)+e)/((α-1)*q) := by
  have hh : q < α*q := by nlinarith only [mul_pos (sub_pos.mpr hα) hq]
  have hsec := dyadic_cluster_secant T k hh.le hm
  have hn : 0 ≤ dyadicLabelScan T k q := div_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) hm.le
  apply (le_div_iff₀ (mul_pos (sub_pos.mpr hα) hq)).mpr
  nlinarith only [hsec,hscan,hn]

end RiemannResearch.Analysis.PrimeGramCurvature
