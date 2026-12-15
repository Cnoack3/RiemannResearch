import RiemannResearch.Analysis.FZGaussianGram
import Mathlib.Tactic

/-!
# A signed window with an explicit Gaussian error

The only absolute values used in discarding terms are outside the
window. All signs, phases and ties are preserved inside it.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval


open scoped ComplexConjugate

namespace FrequencyList
variable {ι : Type}

def nearGram (p : FrequencyList ι) (a S : ℝ) : ℝ :=
  (∑ i ∈ p.support, ∑ j ∈ p.support,
    if (p.freq i - p.freq j)^2 / (4*a) ≤ 9 * Real.log S then
      (p.weight i * conj (p.weight j)) *
        ↑(Real.exp (-((p.freq i - p.freq j)^2 / (4*a)))) else 0).re

theorem gram_tail (p : FrequencyList ι) (a : ℝ) {S : ℝ} (hs : 0 < S) :
    |p.gram a - p.nearGram a S| ≤
      (∑ i ∈ p.support, ‖p.weight i‖)^2 / S^9 := by
  unfold gram nearGram
  rw [← Complex.sub_re, ← Finset.sum_sub_distrib, sq, Finset.sum_mul_sum, Finset.sum_div]
  refine (Complex.abs_re_le_norm _).trans ((_root_.norm_sum_le _ _).trans ?_)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine (_root_.norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  split
  · rw [sub_self, norm_zero]; positivity
  · rename_i h
    rw [sub_zero, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _), div_eq_mul_inv (‖_‖ * ‖_‖)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← show Real.exp (9*Real.log S) = S^9 by
      rw [show (9:ℝ) = ((9:ℕ):ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hs], ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (neg_le_neg (le_of_not_ge h))

end FrequencyList

end RiemannResearch.Analysis.FZInterval
