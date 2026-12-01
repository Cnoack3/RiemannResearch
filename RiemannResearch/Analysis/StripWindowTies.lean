import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.OrdinateWindowVariance
import RiemannResearch.Analysis.PrimeWindowCollisionStrip
import RiemannResearch.Analysis.MontgomeryDistinctWindowPacking
import Mathlib.Tactic.Ring

/-!
# Factorial window moments for selected zeta occurrences

The exact triangular-overlap identity holds after selecting any finite set of actual
occurrence labels. The factorial moment contains their equal-height ordered ties
with coefficient equal to the window width. Its remaining terms have unequal heights.
This is the finite, multiplicity-preserving form of the split in Goldston, Lee,
Schettler and Suriajaya, *Pair Correlation Conjecture for the Zeros of the Riemann
Zeta-function I*, (5.4)–(5.5), <https://arxiv.org/abs/2503.15449>.
-/

noncomputable section
open MeasureTheory Zeta23
open scoped BigOperators

namespace RiemannResearch.Analysis.PrimeCountingWindow

open ActualZeroOrdinate OrdinateWindowVariance MontgomeryPositiveGap

/-- Exact ordered factorial count with the unequal-ordinate remainder explicit.
Every distinct pair of selected labels tied at one height contributes width `h`. -/
theorem strip_factorial_window_eq {T h : ℝ} (S : Finset (Copies T))
    (hh : 0 ≤ h) (hbelow : ∀ i : Copies T, h ≤ i.1.1.im) :
    (∫ t : ℝ, windowCount S (copyOrdinate T) T h t *
      (windowCount S (copyOrdinate T) T h t - 1)) =
      h * (Ncount 0 T : ℝ) * normalizedTiesOn T S +
        ∑ i ∈ S, ∑ j ∈ S, distinctTriangleKernel h (copyOrdinate T i) (copyOrdinate T j) := by
  classical
  let W := windowCount S (copyOrdinate T) T h
  have hs : ∀ i ∈ S, h ≤ copyOrdinate T i ∧ copyOrdinate T i ≤ T := fun i _ =>
    ⟨hbelow i, (mem_cutoff.mp i.1.2).2.2⟩
  have hn (i : Copies T) : (Ncount 0 T : ℝ) ≠ 0 := by
    have hc : 0 < Fintype.card (Copies T) := Fintype.card_pos_iff.mpr ⟨i⟩
    rw [card_copies] at hc
    exact_mod_cast hc.ne'
  have hpoint (i j : Copies T) :
      max (h - |copyOrdinate T i - copyOrdinate T j|) 0 =
        (if j = i then h else 0) +
        (h * (Ncount 0 T : ℝ) * tieWeight T (i,j) +
          distinctTriangleKernel h (copyOrdinate T i) (copyOrdinate T j)) := by
    by_cases hij : j = i
    · subst j
      simp [tieWeight, distinctTriangleKernel, max_eq_left hh]
    · by_cases he : copyOrdinate T i = copyOrdinate T j
      · simp [hij, Ne.symm hij, he, tieWeight, distinctTriangleKernel,
          max_eq_left hh, hn i]
      · simp [hij, he, tieWeight, distinctTriangleKernel]
  have hdiag : (∑ i ∈ S, ∑ j ∈ S, if j = i then h else 0) = (S.card : ℝ) * h := by
    calc
      _ = ∑ i ∈ S, h := Finset.sum_congr rfl fun i hi => by simp [hi]
      _ = _ := by simp
  change (∫ t : ℝ, W t * (W t - 1)) = _
  simp_rw [show ∀ t : ℝ, W t * (W t - 1) = W t ^ 2 - W t from fun _ => by ring]
  rw [integral_sub (windowCount_sq_integrable S (copyOrdinate T) T h)
    (windowCount_integrable S (copyOrdinate T) T h)]
  rw [integral_windowCount_sq_of_supported S (copyOrdinate T) T h hs,
    integral_windowCount_of_supported S (copyOrdinate T) T h hh hs]
  simp_rw [hpoint]
  simp only [Finset.sum_add_distrib, hdiag, normalizedTiesOn, Finset.sum_product, Finset.mul_sum]
  ring

/-- Selberg-type probability bounds on a selected window can control exactly
the equal-height pairs in that set of actual occurrences. -/
theorem strip_ties_le_factorial_window {T h : ℝ} (S : Finset (Copies T))
    (hh : 0 ≤ h) (hbelow : ∀ i : Copies T, h ≤ i.1.1.im) :
    h * (Ncount 0 T : ℝ) * normalizedTiesOn T S ≤
      ∫ t : ℝ, windowCount S (copyOrdinate T) T h t *
        (windowCount S (copyOrdinate T) T h t - 1) := by
  rw [strip_factorial_window_eq S hh hbelow]
  apply le_add_of_nonneg_right
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    unfold distinctTriangleKernel
    split <;> simp

end RiemannResearch.Analysis.PrimeCountingWindow
