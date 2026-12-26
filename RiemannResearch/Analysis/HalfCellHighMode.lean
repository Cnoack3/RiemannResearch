import RiemannResearch.Analysis.HalfCellSpectrum
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Positivity at arbitrary frequencies in the half-cell lower bound

The arguments use finite sums and the elementary integral of cosine.
They apply with repetition to any real list, including the normalized
zero occurrences in a finite height slab. No estimate on primes is needed.
See THEOREM_CATALOG_SIX_MOMENT_20261226.md for the application.
-/

open MeasureTheory
namespace RiemannResearch.Analysis.HalfCellSpectrum

private theorem sinc_integral (x : ℝ) :
    (∫ u in (0 : ℝ)..1, Real.cos (u * x)) = Real.sinc x := by
  by_cases hx : x = 0
  · simp [hx]
  have hi : IntervalIntegrable (fun u : ℝ => Real.cos (u * x)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _
  have he (u : ℝ) : HasDerivAt (fun t : ℝ => Real.sin (t * x) / x) (Real.cos (u * x)) u := by
    simpa [hx,mul_div_cancel_right₀] using
      ((((hasDerivAt_id' u).mul_const x).sin).div_const x)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => he t) hi,Real.sinc_of_ne_zero hx]
  simp

variable {ι : Type*} (s : Finset ι) (x : ι → ℝ)

theorem cosine_sum (w : ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, Real.cos (w * (x i - x j)) := by
  simp only [mul_sub,Real.cos_sub,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private theorem sinc_step (F : ℝ → ℝ)
    (h : ∀ w : ℝ, 0 ≤ ∑ i ∈ s, ∑ j ∈ s,
      F (x i - x j) * Real.cos (w * (x i - x j))) (k w : ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s,
      F (x i - x j) * Real.sinc (k * (x i - x j)) * Real.cos (w * (x i - x j)) := by
  let g := fun (p : ι × ι) (u : ℝ) =>
    F (x p.1 - x p.2) * Real.cos (u * (k * (x p.1 - x p.2))) *
      Real.cos (w * (x p.1 - x p.2))
  have hg (p : ι × ι) : IntervalIntegrable (g p) volume 0 1 :=
    ((continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))).mul
      continuous_const).intervalIntegrable _ _
  have hn : 0 ≤ ∫ u in (0 : ℝ)..1, ∑ p ∈ s ×ˢ s, g p u := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro u _
    have he : (∑ p ∈ s ×ˢ s, g p u) =
        ((∑ i ∈ s, ∑ j ∈ s, F (x i - x j) * Real.cos ((w + u * k) * (x i - x j))) +
         (∑ i ∈ s, ∑ j ∈ s, F (x i - x j) * Real.cos ((w - u * k) * (x i - x j)))) / 2 := by
      rw [Finset.sum_product, ← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [g]
      rw [add_mul,sub_mul,Real.cos_add,Real.cos_sub,mul_assoc u]
      ring
    rw [he]
    exact div_nonneg (add_nonneg (h _) (h _)) (by norm_num)
  rw [intervalIntegral.integral_finsetSum (s := s ×ˢ s) (f := g) (fun p _ => hg p),
    Finset.sum_product] at hn
  simpa only [g, intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,
    sinc_integral] using hn

theorem high_mode_nonneg (k w : ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s,
      Real.sinc (k * (x i - x j)) ^ 2 * Real.cos (w * (x i - x j)) := by
  have h := sinc_step s x (fun _ => 1) (fun v => by
    simpa only [one_mul] using cosine_sum s x v) k
  simp only [one_mul] at h
  simpa only [sq] using sinc_step s x (fun u => Real.sinc (k * u)) h k w

theorem high_mode_offdiag [DecidableEq ι] (k w : ℝ) :
    -(s.card : ℝ) ≤ ∑ i ∈ s, ∑ j ∈ s.erase i,
      Real.sinc (k * (x i - x j)) ^ 2 * Real.cos (w * (x i - x j)) := by
  let F := fun i j => Real.sinc (k * (x i - x j)) ^ 2 * Real.cos (w * (x i - x j))
  have he : (∑ i ∈ s, ∑ j ∈ s, F i j) = ∑ i ∈ s, (1 + ∑ j ∈ s.erase i, F i j) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.add_sum_erase s (F i) hi]
    simp [F]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at he
  have h := high_mode_nonneg s x k w
  change 0 ≤ ∑ i ∈ s, ∑ j ∈ s, F i j at h
  rw [he] at h
  rw [add_comm] at h
  exact neg_le_iff_add_nonneg.mpr h

end RiemannResearch.Analysis.HalfCellSpectrum

namespace RiemannResearch.Analysis.HalfCellSpectrum

open Filter
open scoped Topology

variable {ι : Type*} [DecidableEq ι]

noncomputable def modeMean (s : Finset ι) (x : ι → ℝ) (d : ℝ) (j : ℕ) : ℝ :=
  (∑ a ∈ s, ∑ b ∈ s.erase a,
    Real.sinc (Real.pi / 88 * (x a - x b)) ^ 2 *
      Real.cos (2 * Real.pi * j / 88 * (x a - x b))) / d

noncomputable def spectralMean (l : List (ℕ × ℤ)) (s : Finset ι) (x : ι → ℝ) (d : ℝ) : ℝ :=
  (l.map fun p => (p.2 : ℝ) * modeMean s x d p.1).sum

private theorem term_lower
    (s : ℝ → Finset ι) (x : ℝ → ι → ℝ) (d : ℝ → ℝ)
    (hd : ∀ᶠ T in atTop, 0 < d T)
    (hn : Tendsto (fun T => ((s T).card : ℝ) / d T) atTop (𝓝 1))
    (hlo : ∀ j : ℕ, j < 88 →
      Tendsto (fun T => modeMean (s T) (x T) (d T) j) atTop (𝓝 ((price j : ℝ) / 264)))
    (j : ℕ) (c : ℤ) (hj : j ≠ 88) (hc : 89 ≤ j → 0 ≤ c) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ T in atTop, (c : ℝ) * ((price j : ℝ) / 264) - ε ≤
      (c : ℝ) * modeMean (s T) (x T) (d T) j := by
  by_cases h : j < 88
  · exact ((hlo j h).const_mul (c : ℝ)).eventually_const_lt
      (sub_lt_self _ he) |>.mono fun _ ht => ht.le
  have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc (by omega)
  have hp : (price j : ℝ) / 264 = -1 := by norm_num [price,h,show j ≠ 0 by omega]
  rw [hp]
  filter_upwards [hd, (hn.neg.const_mul (c : ℝ)).eventually_const_lt (sub_lt_self _ he)]
    with T hT ht
  refine ht.le.trans (mul_le_mul_of_nonneg_left ?_ hc')
  unfold modeMean
  rw [← neg_div]
  exact div_le_div_of_nonneg_right (high_mode_offdiag _ _ _ _) hT.le

theorem spectral_lower
    (s : ℝ → Finset ι) (x : ℝ → ι → ℝ) (d : ℝ → ℝ)
    (hd : ∀ᶠ T in atTop, 0 < d T)
    (hn : Tendsto (fun T => ((s T).card : ℝ) / d T) atTop (𝓝 1))
    (hlo : ∀ j : ℕ, j < 88 →
      Tendsto (fun T => modeMean (s T) (x T) (d T) j) atTop (𝓝 ((price j : ℝ) / 264)))
    (l : List (ℕ × ℤ))
    (hl : l.all (fun p => decide (p.1 ≤ 704 ∧ p.1 ≠ 88 ∧ (89 ≤ p.1 → 0 ≤ p.2))) = true)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ T in atTop, (((l.map fun p => p.2 * price p.1).sum : ℤ) : ℝ) / 264 - ε ≤
      spectralMean l (s T) (x T) (d T) := by
  induction l generalizing ε with
  | nil => exact Eventually.of_forall fun _ => by simp [spectralMean, he.le]
  | cons p l ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hl
    filter_upwards [term_lower s x d hd hn hlo p.1 p.2 hl.1.2.1 hl.1.2.2 _ (half_pos he),
      ih hl.2 _ (half_pos he)] with T ht hr
    unfold spectralMean at hr ⊢
    simp only [List.map_cons,List.sum_cons,Int.cast_add,Int.cast_mul]
    linarith

end RiemannResearch.Analysis.HalfCellSpectrum
