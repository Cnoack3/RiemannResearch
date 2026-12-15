import RiemannResearch.Analysis.MicroscopicExceedanceBlocks
import RiemannResearch.Analysis.ZeroDPPWindowLattice
import Mathlib.Tactic

/-!
# Exact moment tails from adjacent exceedance probabilities

The difference of successive exceedance indicators selects a single
integer count. Keeping that difference gives an exact formula for any
test on the counts, including a power restricted to the upper tail.
-/

noncomputable section
open Filter Set MeasureTheory
namespace RiemannResearch.Analysis.MicroscopicCountTail
open ActualZeroOrdinate ActualZeroWindowVariance ZeroDPPCorrelation

def exceedanceMass (T h : ℝ) (J : ℕ) := volume.real (exceed T h J) / T

theorem hit_difference (T h t : ℝ) (n : ℕ) :
    hit T h n t - hit T h (n+1:ℕ) t =
      if translatedWindowCard T h t = n+1 then (1:ℝ) else 0 := by
  simp only [hit, Set.indicator, exceed, mem_ofPred_eq, actualWindowCount_eq_card, Nat.cast_lt]
  split_ifs <;> norm_num <;> omega

theorem selected_levels (T h t : ℝ) (J : ℕ) (w : ℕ → ℝ) :
    (if (J:ℝ) < actualWindowCount T h t then w (translatedWindowCard T h t) else 0) =
    ∑ j ∈ Finset.range (Fintype.card (Copies T)), w (J+j+1) *
      (hit T h (J+j:ℕ) t - hit T h (J+j+1:ℕ) t) := by
  rw [actualWindowCount_eq_card]
  simp only [hit_difference, Nat.cast_lt, mul_ite, mul_one, mul_zero]
  let n := translatedWindowCard T h t
  have hn : n ≤ Fintype.card (Copies T) :=
    (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  by_cases hj : J < n
  · rw [if_pos hj, Finset.sum_eq_single (n-J-1)]
    · have hx : n = J + (n-J-1) + 1 := by omega
      rw [if_pos hx]
      exact congrArg w hx
    · intro j _ hne
      rw [if_neg (show n ≠ J+j+1 by omega)]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (by omega))).elim
  rw [if_neg hj]
  symm
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [if_neg (show n ≠ J+j+1 by omega)]

theorem hit_integral_all (T h : ℝ) (j : ℕ) :
    (∫ t : ℝ, hit T h j t) = volume.real (exceed T h j) := by
  rw [hit, integral_indicator_const _ (measurable_exceed T h j), smul_eq_mul, mul_one]

theorem tail_layers (T h : ℝ) (J : ℕ) (w : ℕ → ℝ) :
    (∫ t : ℝ, if (J:ℝ) < actualWindowCount T h t then
      w (translatedWindowCard T h t) else 0) / T =
    ∑ j ∈ Finset.range (Fintype.card (Copies T)), w (J+j+1) *
      (exceedanceMass T h (J+j) - exceedanceMass T h (J+j+1)) := by
  have hi (j : ℕ) := hit_integrable T h (Nat.cast_nonneg (α:=ℝ) j)
  simp_rw [selected_levels T h _ J w]
  have hterm (j : ℕ) : Integrable (fun t =>
      w (J+j+1) * (hit T h (J+j:ℕ) t - hit T h (J+j+1:ℕ) t)) volume :=
    ((hi (J+j)).sub (hi (J+j+1))).const_mul _
  rw [integral_finsetSum _ (fun j _ => hterm j), Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_sub (hi _) (hi _), hit_integral_all, hit_integral_all,
    mul_div_assoc, sub_div]
  rfl

def upperMoment (T h : ℝ) (J p : ℕ) :=
  (∫ t : ℝ, if (J:ℝ) < actualWindowCount T h t then (actualWindowCount T h t)^p else 0) / T

theorem upperMoment_eq (T h : ℝ) (J p : ℕ) :
    upperMoment T h J p =
    ∑ j ∈ Finset.range (Fintype.card (Copies T)), ((J+j+1:ℕ):ℝ)^p *
      (exceedanceMass T h (J+j) - exceedanceMass T h (J+j+1)) := by
  have hx := tail_layers T h J (fun n => (n:ℝ)^p)
  simp only [upperMoment, actualWindowCount_eq_card] at hx ⊢
  exact hx

/-- info: 'RiemannResearch.Analysis.MicroscopicCountTail.tail_layers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tail_layers

end RiemannResearch.Analysis.MicroscopicCountTail
