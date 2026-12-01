import RiemannResearch.Analysis.MicroscopicWindowTailVariance
import RiemannResearch.Analysis.ZeroDPPWindowLattice
import RiemannResearch.Analysis.MicroscopicCountTail
import RiemannResearch.Analysis.MicroscopicRankCover
import RiemannResearch.Analysis.SelbergShortWindowFourthMoment
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourth moments in packed microscopic windows

The integral of the fourth power over translated short windows admits a
factor linear in the unfolded width. The analytic input at unit width is
the Selberg fourth-moment hypothesis from `SelbergShortWindowFourthMoment`.
A published local count-moment bound for the related fixed-width estimate
is Arias de Reyna and Rodgers, Corollary 35, https://arxiv.org/abs/2311.13441.
The packing argument uses all zero occurrences, including tied labels.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate ActualZeroWindowVariance MicroscopicCountTail
open MicroscopicRankCover MicroscopicWindowTailVariance MontgomeryPositiveGap

private theorem sum_fourth_le {k : ℕ} {y : ℕ → ℝ} {A : ℝ}
    (hy : ∀ j, 0 ≤ y j) (hs : ∑ j ∈ Finset.range k, y j ≤ A) :
    ∑ j ∈ Finset.range k, (y j)^4 ≤ A^4 := by
  have hA := (Finset.sum_nonneg (fun j _ => hy j)).trans hs
  have hle (j : ℕ) (hj : j ∈ Finset.range k) : y j ≤ A :=
    (Finset.single_le_sum (fun i _ => hy i) hj).trans hs
  calc
    _ ≤ ∑ j ∈ Finset.range k, A^3 * y j := by
      apply Finset.sum_le_sum
      intro j hj
      simpa only [pow_succ (y j) 3] using
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hy j) (hle j hj) 3) (hy j)
    _ = A^3 * (∑ j ∈ Finset.range k, y j) := (Finset.mul_sum ..).symm
    _ ≤ A^3 * A := mul_le_mul_of_nonneg_left hs (pow_nonneg hA 3)
    _ = A^4 := by ring

/-- Integrating translated disjoint cells bounds the sum of their fourth
moments by the moment of a containing window. The support condition handles
the lower clipping of starts at zero. -/
theorem packed_window_fourth_moment {T h H : ℝ} (hh : 0 ≤ h) (k : ℕ)
    (hk : (k : ℝ) * h ≤ H) (hfloor : ∀ c : Copies T, H ≤ c.1.1.im) :
    (k : ℝ) * (∫ t : ℝ, (actualWindowCount T h t)^4) ≤
      ∫ t : ℝ, (actualWindowCount T H t)^4 := by
  let f := fun t : ℝ => (actualWindowCount T h t)^4
  have hfi : Integrable f := actual_fourth_integrable T h
  have hshift (j : ℕ) : Integrable (fun t : ℝ => f (t + (j : ℝ) * h)) :=
    hfi.comp_add_right _
  have hsum := integrable_finsetSum (Finset.range k) (fun j _ => hshift j)
  have hb := integral_mono hsum (actual_fourth_integrable T H) (fun t => by
    change (∑ j ∈ Finset.range k, (actualWindowCount T h (t + (j : ℝ) * h))^4) ≤
      (actualWindowCount T H t)^4
    apply sum_fourth_le (fun j => actual_window_nonneg T h (t + j * h))
    exact (sum_cells_le_window T t hh k (fun c => hk.trans (hfloor c))).trans
      (actualWindowCount_mono_width T t hk))
  rw [integral_finsetSum (Finset.range k) (fun j _ => hshift j)] at hb
  simp_rw [integral_add_right_eq_self f] at hb
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, f] using hb

/-- One Selberg fixed-width fourth moment controls every smaller physical
window simultaneously, with an unfolded-width factor independent of height. -/
theorem eventually_packed_fourth_of_selberg
    (hs : MontgomeryPositiveGap.UnshiftedSelbergFourthMoment) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ s : ℝ, 0 < s → s ≤ 1 →
      (∫ t : ℝ, (actualWindowCount T (s / unfoldingScale T) t)^4) ≤ C * s * T := by
  obtain ⟨C, hC, hb⟩ := boundedRankWindowMoment_of_unshifted_fourth (r := 1) zero_le_one hs
  refine ⟨2 * C, mul_nonneg (by norm_num) hC, ?_⟩
  filter_upwards [hb, ZeroDPPCorrelation.eventually_supported_width 1,
    eventually_gt_atTop (1 : ℝ)] with T hbound hsupported hT
  have hfloor := (hsupported 1 zero_le_one le_rfl).2
  intro s hspos hsone
  let L := unfoldingScale T
  let k := ⌊1 / s⌋₊
  have hL : 0 < L := div_pos (Real.log_pos hT) (by positivity)
  have hr : 0 ≤ 1 / s := by positivity
  have hk₁ : (k : ℝ) * s ≤ 1 := (le_div_iff₀ hspos).mp (Nat.floor_le hr)
  have hunit : (1 : ℝ) ≤ 1 / s := (le_div_iff₀ hspos).mpr (by simpa using hsone)
  have hn : (1 : ℕ) ≤ k := by
    by_contra! hk
    have hz : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
    have hnext : 1 / s < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hz, Nat.cast_zero, zero_add] at hnext
    exact (not_lt_of_ge hunit) hnext
  have hn' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hn
  have hk₂ : 1 ≤ 2 * (k : ℝ) * s := by
    have hnext := (div_lt_iff₀ hspos).mp (Nat.lt_floor_add_one (1 / s))
    change 1 < ((k : ℝ) + 1) * s at hnext
    have hsg := mul_le_mul_of_nonneg_right hn' hspos.le
    nlinarith only [hnext, hsg]
  have hfit : (k : ℝ) * (s / L) ≤ 1 / L := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hk₁ hL.le
  have hpack := packed_window_fourth_moment (T := T) (div_nonneg hspos.le hL.le) k hfit hfloor
  let M := ∫ t : ℝ, (actualWindowCount T (s / L) t)^4
  have hm : 0 ≤ M := integral_nonneg (fun t => pow_nonneg (actual_window_nonneg T _ t) 4)
  have hlong : (∫ t : ℝ, (actualWindowCount T (1 / L) t)^4) ≤ C * T :=
    (div_le_iff₀ (zero_lt_one.trans hT)).mp hbound
  have hshort : (k : ℝ) * M ≤ C * T := hpack.trans hlong
  calc
    M = 1 * M := by ring
    _ ≤ (2 * (k : ℝ) * s) * M := mul_le_mul_of_nonneg_right hk₂ hm
    _ = (2 * s) * ((k : ℝ) * M) := by ring
    _ ≤ (2 * s) * (C * T) := mul_le_mul_of_nonneg_left hshort (by positivity)
    _ = 2 * C * s * T := by ring

end RiemannResearch.Analysis.PrimeCountingWindow
