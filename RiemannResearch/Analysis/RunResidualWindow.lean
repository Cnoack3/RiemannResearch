import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.FirstOrdinateHeightBudget
import RiemannResearch.Analysis.InterlacedXiKernels
import RiemannResearch.Analysis.PrimeXiResolventReadings
import RiemannResearch.Analysis.RealXiPrimeCountBudget
import RiemannResearch.Analysis.RunExceptionalSlopes
import RiemannResearch.Analysis.RunFiniteDifference
import RiemannResearch.Analysis.RunIncrementBudget
import RiemannResearch.Analysis.RunVerifiedHeight
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunTransfer
import RiemannResearch.Analysis.SplitXiPrimeHeightBudget
import RiemannResearch.Analysis.XiEvenGridCertificate
import RiemannResearch.Analysis.XiEvenGridZeroWindow
import RiemannResearch.Analysis.XiFirstOrdinateCertificate
import RiemannResearch.Analysis.XiPrimeDividedCount
import RiemannResearch.Analysis.XiPrimeDividedDifferences
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A residual charge from one additional occurrence

In the thirteen-node ratio retain the two reflected terms from the absolute height
interval (20.86, 21.09]. Their combined contribution forces the first ordinate
below 14.26, at which point the seven-line count suffices.
-/
noncomputable section
open Zeta23 Zeta23.XiPrime Filter
namespace RiemannResearch.Analysis.PrimeRuns
open RealXiPrimeCountBudget
open ActualZeroOrdinate ActualZeroHorizontalEnergy InterlacedXiKernels
open XiFirstOrdinateCertificate XiPrimeDividedDifferences XiSixPrimeBudget
open XiEvenGridCertificate FirstOrdinateHeightBudget SplitXiPrimeHeightBudget

private theorem residual_point {ρ : ActualZero} {C : ℝ} (hc : 0 < C)
    (h : C ≤ 1260 + (ρ : ℂ).im ^ 2) :
    0 ≤ zeroProductWeight (evenGrid 12) 12 ρ - C * zeroProductWeight (evenGrid 12) 13 ρ := by
  have hd : |(ρ : ℂ).re - 1/2| < 1/2 :=
    abs_lt.mpr ⟨by linarith [ρ.property.2.1], by linarith [ρ.property.2.2]⟩
  have hs := evenGrid_separated (s := 12) (by decide) 13
  have hb : ((ρ : ℂ).re - 1/2)^2 < 1/4 := by
    have hh := abs_lt.mp hd
    nlinarith only [mul_pos (sub_pos.mpr hh.2) (sub_pos.mpr hh.1)]
  have hp := product_mass_residual_nonneg (n := 12) hs hd (ρ : ℂ).im hc
    (by norm_num [evenGrid]; linarith only [h, hb])
  have hm := mul_nonneg (Nat.cast_nonneg (α := ℝ) (zeroMult (ρ : ℂ))) hp
  rw [mul_sub, mul_left_comm _ C] at hm
  exact hm

-- Exact normalization of the thirteen-factor rational denominator.
set_option maxHeartbeats 2000000 in
/-- Both signs of an extra height contribute to the signed residual. -/
theorem paired_residual_lower {ρ : ActualZero} (hl : 2086 / 100 < |(ρ : ℂ).im|)
    (hu : |(ρ : ℂ).im| ≤ 2109 / 100)
    (h : ∀ z : ActualZero, 713 / 50 ≤ |(z : ℂ).im|) :
    460 * (1 / denominatorProduct (evenGrid 12) 13 (1/2) (2109 / 100)) ≤
      evenDifference 12 11 - (3658369/2500) * evenDifference 12 12 := by
  classical
  let C : ℝ := 3658369 / 2500
  have hs := evenGrid_separated (s := 12) (by decide) 13
  have hs' := evenGrid_separated (s := 12) (by decide) 12
  have hv (z : ActualZero) : 0 ≤ zeroProductWeight (evenGrid 12) 12 z -
      C * zeroProductWeight (evenGrid 12) 13 z := by
    apply residual_point (by norm_num [C])
    have ht := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 713 / 50) (h z) 2
    rw [sq_abs] at ht
    unfold C
    linarith only [ht]
  have hz := (actual_dividedDifference_hasSum (n := 11) hs').sub
    ((actual_dividedDifference_hasSum (n := 12) hs).mul_left C)
  have lower (w : ActualZero) (hw' : |(w : ℂ).im| = |(ρ : ℂ).im|) :
      230 * (1 / denominatorProduct (evenGrid 12) 13 (1/2) (2109 / 100)) ≤
        zeroProductWeight (evenGrid 12) 12 w - C * zeroProductWeight (evenGrid 12) 13 w := by
    have hlo : 2086 / 100 < |(w : ℂ).im| := hl.trans_eq hw'.symm
    have hup : |(w : ℂ).im| ≤ 2109 / 100 := hw'.trans_le hu
    have hx := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2086 / 100) hlo.le 2
    rw [sq_abs] at hx
    have hpoint := residual_point (ρ := w) (C := C + 230)
      (by norm_num [C]) (by unfold C; linarith only [hx])
    have hm : (1 : ℝ) ≤ (zeroMult (w : ℂ) : ℝ) := by
      exact_mod_cast (show 1 ≤ zeroMult (w : ℂ) from zetaSeam.one_le_mult _ w.property)
    have hw := cutoff_product_lower hs w hup
    have hd : 0 ≤ 1 / denominatorProduct (evenGrid 12) 13 (1/2) (2109 / 100) := by
      norm_num [denominatorProduct, Finset.prod_range_succ, evenGrid]
    have hlower := (mul_le_mul_of_nonneg_right hm hd).trans hw
    rw [add_mul] at hpoint
    rw [one_mul] at hlower
    exact (mul_le_mul_of_nonneg_left hlower (by norm_num : (0 : ℝ) ≤ 230)).trans
      (le_sub_iff_add_le.mpr (by rw [add_comm]; exact sub_nonneg.mp hpoint))
  have he : ((oneSubEquiv ρ : ActualZero) : ℂ).im = -(ρ : ℂ).im := by
    rw [oneSub_coe, Complex.sub_im, Complex.one_im, zero_sub]
  have hn : ρ ≠ oneSubEquiv ρ := by
    intro heq
    have ht := congrArg (fun z : ActualZero => (z : ℂ).im) heq
    change (ρ : ℂ).im = ((oneSubEquiv ρ : ActualZero) : ℂ).im at ht
    rw [he] at ht
    rw [show (ρ : ℂ).im = 0 by linarith only [ht], abs_zero] at hl
    norm_num at hl
  have ht := hz.summable.sum_le_tsum ({ρ, oneSubEquiv ρ} : Finset ActualZero) (fun z _ => hv z)
  rw [Finset.sum_pair hn, hz.tsum_eq] at ht
  change _ ≤ evenDifference 12 11 - C * evenDifference 12 12 at ht
  refine le_trans ?_ ht
  have hpair := add_le_add (lower ρ rfl) (lower (oneSubEquiv ρ) (by rw [he, abs_neg]))
  rw [← add_mul] at hpair
  rw [show (230 : ℝ) + 230 = 460 by norm_num] at hpair
  exact hpair

private theorem tail_ratio_step (n : ℕ) (C : ℝ) (hc : 0 < C)
    (hc' : C ≤ (evenGrid 12 (n + 1)) ^ 2 + (713 / 50) ^ 2 - 1 / 4)
    (h : ∀ z : ActualZero, 713 / 50 ≤ |(z : ℂ).im|) :
    C * evenDifference 12 (n + 1) ≤ evenDifference 12 n := by
  by_contra! hbad
  obtain ⟨z,hz⟩ := exists_zero_below_of_moment_ratio (n := n)
    (evenGrid_separated (s := 12) (by decide) (n + 2))
    (T := 713 / 50) (by norm_num) hc hc' hbad
  exact (h z).not_gt hz

-- Exact normalization of the thirteen-factor rational denominator.
set_option maxHeartbeats 2000000 in
private theorem first_lt_of_extra {ρ : ActualZero} (hl : 2086 / 100 < |(ρ : ℂ).im|)
    (hu : |(ρ : ℂ).im| ≤ 2109 / 100) :
    ∃ z : ActualZero, |(z : ℂ).im| < 713 / 50 := by
  by_contra! h
  have hupp := paired_residual_lower hl hu h
  norm_num [denominatorProduct, Finset.prod_range_succ, evenGrid] at hupp
  have h9 := tail_ratio_step 8 1073 (by norm_num) (by norm_num [evenGrid]) h
  have h10 := tail_ratio_step 9 1195 (by norm_num) (by norm_num [evenGrid]) h
  have h11 := tail_ratio_step 10 1325 (by norm_num) (by norm_num [evenGrid]) h
  have h12 := tail_ratio_step 11 1463 (by norm_num) (by norm_num [evenGrid]) h
  linarith only [hupp, h9, h10, h11, h12, thirteen_node_ratio, even_grid_reading_bounds.1]

private theorem low_first_of_extra {z₀ : ActualZero}
    (hl : 2086 / 100 < |(z₀ : ℂ).im|) (ht : |(z₀ : ℂ).im| ≤ 2109 / 100)
    {ρ : ℂ} (hρ : ρ ∈ cutoff 15) : ρ.im < 713 / 50 := by
  obtain ⟨z, hz⟩ := first_lt_of_extra hl ht
  have hne : (cutoff |(z : ℂ).im|).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he =>
    (lt_irrefl _ (abs_im_gt_of_cutoff_empty he z))
  obtain ⟨w, hw⟩ := hne
  obtain ⟨hzero, hpos, hu⟩ := mem_cutoff.mp hw
  have hw' : w.im < 713 / 50 := hu.trans_lt hz
  have hw15 : w ∈ cutoff 15 := mem_cutoff.mpr ⟨hzero, hpos, by linarith only [hw']⟩
  obtain ⟨r, hr, _⟩ := unique_first_ordinate
  rw [hr, Finset.mem_singleton] at hw15 hρ
  simpa only [hw15.trans hρ.symm] using hw'

-- Exact normalization of both seven-factor count weights.
set_option maxHeartbeats 1000000 in
theorem simple_critical_through_2109_div_100 (ρ : ActualZero)
    (ht : |(ρ : ℂ).im| ≤ 2109 / 100) :
    zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2 := by
  rcases le_or_gt |(ρ : ℂ).im| (2086 / 100) with h | h
  · exact XiEvenGridZeroWindow.simple_critical_through_2086_div_100 ρ h
  have hs := evenGrid_separated (s := 22) (by decide) 7
  have hq := first_ordinate_prime_budget (n := 6) hs (T := 2109 / 100) (G := 713 / 50)
    (by norm_num) (fun _ hw => (low_first_of_extra h ht hw).le)
  rw [← dividedDifference_xi_eq_prime (n := 6) hs] at hq
  have hu := hq.trans_lt seven_node_count_bound
  have hc : Zeta23.Ncount 0 (2109 / 100) ≤ 2 := by
    norm_num [denominatorProduct, Finset.prod_range_succ, evenGrid] at hu
    by_contra! hn
    have hh : (3 : ℝ) ≤ (Zeta23.Ncount 0 (2109 / 100) : ℝ) := by
      exact_mod_cast (by omega : 3 ≤ Zeta23.Ncount 0 (2109 / 100))
    linarith only [hu, hh]
  exact simple_on_line_of_abs_im_le_of_count_le_two (by norm_num)
    (by rw [count_through_fifteen_eq_one]; decide) hc ρ ht

theorem checkedBelow_residual : CheckedBelow (2109 / 100) := by
  intro z hz hi hu
  exact (simple_critical_through_2109_div_100 ⟨z,hz⟩
    (show |z.im| ≤ _ by rw [abs_of_pos hi]; exact hu.le)).2

theorem prime_band_through_222 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ 222 → |sampled runReading n - 1/2| < δ :=
  band_of_checked (by norm_num) checkedBelow_residual (J := 222) (by norm_num) hδ

/-- In the tail, even two rises meeting the threshold exactly must
be at least D−1 positions apart. A single exceptional vertex cannot
account for both ends of an increasing pair. -/
theorem prime_rise_spacing {e D : ℕ} (he : e = 219)
    (hD : D = 2 ^ (2 ^ e - 1)) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n < m →
      C ≤ runDifference 1 (sampled runReading) n →
      C ≤ runDifference 1 (sampled runReading) m → n + D ≤ m + 1 := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp (prime_band_through_222 (half_pos hC))
  let Y := sampled runReading
  have pay (k : ℕ) (hk : A ≤ k) (hr : C ≤ Y (k + 1) - Y k) :
      ∃ i : ℕ, D ∣ i ∧ ((i = k ∧ Y i ≤ 1/2 - C/2) ∨
        (i = k+1 ∧ 1/2 + C/2 ≤ Y i)) := by
    have dvd (i : ℕ) (hi : A ≤ i) (hu : C/2 ≤ |Y i - 1/2|) : D ∣ i := by
      rw [hD]
      apply largeSlope_dvd
      by_contra! hl
      exact hu.not_gt (hA i hi (by omega))
    by_cases hl : Y k ≤ 1/2 - C/2
    · exact ⟨k, dvd k hk (le_trans (by linarith only [hl]) (neg_le_abs (Y k - 1/2))),
        Or.inl ⟨rfl, hl⟩⟩
    have hu : 1/2 + C/2 ≤ Y (k+1) := by linarith only [hr, hl]
    exact ⟨k+1, dvd (k+1) (by omega)
      (le_trans (by linarith only [hu]) (le_abs_self (Y (k+1) - 1/2))),
      Or.inr ⟨rfl, hu⟩⟩
  filter_upwards [eventually_ge_atTop A] with n hn
  intro m hnm h₁ h₂
  obtain ⟨i, hi, hri⟩ := pay n hn h₁
  obtain ⟨j, hj, hrj⟩ := pay m (hn.trans hnm.le) h₂
  have h : n ≤ i ∧ i < j ∧ j ≤ m+1 := by
    rcases hri with ⟨hi', _⟩ | ⟨hi', hu⟩ <;> rcases hrj with ⟨hj', hl⟩ | ⟨hj', _⟩
    · omega
    · omega
    · have hne : n+1 ≠ m := by
        intro heq
        rw [hi', heq, ← hj'] at hu
        linarith only [hu, hl, hC]
      omega
    · omega
  have hd := Nat.le_of_dvd (show 0 < j-i by omega) (Nat.dvd_sub hj hi)
  omega

#print axioms paired_residual_lower
#print axioms prime_rise_spacing
#print axioms simple_critical_through_2109_div_100
#print axioms prime_band_through_222
end RiemannResearch.Analysis.PrimeRuns
