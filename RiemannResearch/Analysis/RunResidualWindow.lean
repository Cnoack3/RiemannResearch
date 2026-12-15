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
below 14.26, at which point the seven-line count suffices. A failure of simplicity
or criticality above 21.09 contributes four occurrences and gives a sharper bound.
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

private theorem tail_ratio_step {G : ℝ} (hG : 0 ≤ G) (n : ℕ) (C : ℝ) (hc : 0 < C)
    (hc' : C ≤ (evenGrid 12 (n + 1)) ^ 2 + G ^ 2 - 1 / 4)
    (h : ∀ z : ActualZero, G ≤ |(z : ℂ).im|) :
    C * evenDifference 12 (n + 1) ≤ evenDifference 12 n := by
  by_contra! hbad
  obtain ⟨z,hz⟩ := exists_zero_below_of_moment_ratio (n := n)
    (evenGrid_separated (s := 12) (by decide) (n + 2))
    (T := G) hG hc hc' hbad
  exact (h z).not_gt hz

-- Exact normalization of the thirteen-factor rational denominator.
set_option maxHeartbeats 2000000 in
private theorem first_lt_of_extra {ρ : ActualZero} (hl : 2086 / 100 < |(ρ : ℂ).im|)
    (hu : |(ρ : ℂ).im| ≤ 2109 / 100) :
    ∃ z : ActualZero, |(z : ℂ).im| < 713 / 50 := by
  by_contra! h
  have hupp := paired_residual_lower hl hu h
  norm_num [denominatorProduct, Finset.prod_range_succ, evenGrid] at hupp
  have hg : (0 : ℝ) ≤ 713 / 50 := by norm_num
  have h9 := tail_ratio_step hg 8 1073 (by norm_num) (by norm_num [evenGrid]) h
  have h10 := tail_ratio_step hg 9 1195 (by norm_num) (by norm_num [evenGrid]) h
  have h11 := tail_ratio_step hg 10 1325 (by norm_num) (by norm_num [evenGrid]) h
  have h12 := tail_ratio_step hg 11 1463 (by norm_num) (by norm_num [evenGrid]) h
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

-- Exact normalization of the thirteen-factor rational denominator.
set_option maxHeartbeats 2000000 in
/-- A failure of simplicity or criticality has at least four occurrences
counting both signs. Keep their full charge in the signed residual. -/
theorem fourfold_residual_lower {ρ : ActualZero} (hl : 2109 / 100 < |(ρ : ℂ).im|)
    (hu : |(ρ : ℂ).im| ≤ 2133 / 100)
    (hp : 0 < (ρ : ℂ).im)
    (hbad : ¬ (zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1/2))
    (h : ∀ z : ActualZero, 709 / 50 ≤ |(z : ℂ).im|) :
    972 * (1 / denominatorProduct (evenGrid 12) 13 (1/2) (2133 / 100)) ≤
      evenDifference 12 11 - 1461 * evenDifference 12 12 := by
  classical
  let C : ℝ := 1461
  have hs := evenGrid_separated (s := 12) (by decide) 13
  have hs' := evenGrid_separated (s := 12) (by decide) 12
  have hv (z : ActualZero) : 0 ≤ zeroProductWeight (evenGrid 12) 12 z -
      C * zeroProductWeight (evenGrid 12) 13 z := by
    apply residual_point (by norm_num [C])
    have ht := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 709 / 50) (h z) 2
    rw [sq_abs] at ht
    unfold C
    linarith only [ht]
  have hz := (actual_dividedDifference_hasSum (n := 11) hs').sub
    ((actual_dividedDifference_hasSum (n := 12) hs).mul_left C)
  let W := fun z : ActualZero => zeroProductWeight (evenGrid 12) 12 z -
    C * zeroProductWeight (evenGrid 12) 13 z
  let B := 1 / denominatorProduct (evenGrid 12) 13 (1/2) (2133 / 100)
  have lower (w : ActualZero) (hw' : |(w : ℂ).im| = |(ρ : ℂ).im|) :
      243 * ((zeroMult (w : ℂ) : ℝ) * B) ≤ W w := by
    have hlo : 2109 / 100 < |(w : ℂ).im| := hl.trans_eq hw'.symm
    have hup : |(w : ℂ).im| ≤ 2133 / 100 := hw'.trans_le hu
    have hx := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2109 / 100) hlo.le 2
    rw [sq_abs] at hx
    have hpoint := residual_point (ρ := w) (C := C + 243)
      (by norm_num [C]) (by unfold C; linarith only [hx])
    rw [add_mul] at hpoint
    exact (mul_le_mul_of_nonneg_left (cutoff_product_lower hs w hup)
      (by norm_num : (0 : ℝ) ≤ 243)).trans
      (le_sub_iff_add_le.mpr (by rw [add_comm]; exact sub_nonneg.mp hpoint))
  have hb : 0 ≤ B := by
    norm_num [B, denominatorProduct, Finset.prod_range_succ, evenGrid]
  have neg (z : ActualZero) : ((oneSubEquiv z : ActualZero) : ℂ).im = -(z : ℂ).im := by
    rw [oneSub_coe, Complex.sub_im, Complex.one_im, zero_sub]
  have sep (v w : ActualZero) (hv' : 0 < (v : ℂ).im) (hw : 0 < (w : ℂ).im) :
      v ≠ oneSubEquiv w := by
    intro eq
    rw [eq, neg] at hv'
    linarith only [hv', hw]
  have pair (z : ActualZero) (he : |(z : ℂ).im| = |(ρ : ℂ).im|) :
      486 * ((zeroMult (z : ℂ) : ℝ) * B) ≤ W z + W (oneSubEquiv z) := by
    have ha := lower (oneSubEquiv z) (by rw [neg, abs_neg, he])
    rw [oneSub_mult] at ha
    linarith only [ha, lower z he]
  have total (S : Finset ActualZero) :
      ∑ z ∈ S, W z ≤ evenDifference 12 11 - C * evenDifference 12 12 := by
    have ht := hz.summable.sum_le_tsum S (fun z _ => hv z)
    rw [hz.tsum_eq] at ht
    exact ht
  have hm : 1 ≤ zeroMult (ρ : ℂ) := zetaSeam.one_le_mult _ ρ.property
  by_cases h₁ : zeroMult (ρ : ℂ) = 1
  · have hoff : (ρ : ℂ).re ≠ 1/2 := fun h => hbad ⟨h₁,h⟩
    have hmem : (ρ : ℂ) ∈ cutoff (2133 / 100) :=
      mem_cutoff.mpr ⟨ρ.property,hp,(le_abs_self _).trans hu⟩
    let w : ActualZero := ⟨reflect (ρ : ℂ), (mem_cutoff.mp (reflect_mem hmem)).1⟩
    have hw : (w : ℂ).im = (ρ : ℂ).im := Zeta23.reflect_im _
    have hwp : 0 < (w : ℂ).im := hp.trans_eq hw.symm
    have hne : ρ ≠ w := by
      intro eq
      have he : (ρ : ℂ).re = (reflect (ρ : ℂ)).re :=
        congrArg (fun z : ActualZero => (z : ℂ).re) eq
      rw [reflect_re] at he
      exact hoff (by linarith only [he])
    have hd : Disjoint ({ρ, oneSubEquiv ρ} : Finset ActualZero) {w, oneSubEquiv w} := by
      apply Finset.disjoint_left.mpr
      intro z h₁' h₂'
      simp only [Finset.mem_insert, Finset.mem_singleton] at h₁' h₂'
      rcases h₁' with rfl | rfl <;> rcases h₂' with he | he
      · exact hne he
      · exact sep _ _ hp hwp he
      · exact sep _ _ hwp hp he.symm
      · exact hne (oneSubEquiv.injective he)
    have ht := total (({ρ, oneSubEquiv ρ} : Finset ActualZero) ∪ {w, oneSubEquiv w})
    rw [Finset.sum_union hd, Finset.sum_pair (sep _ _ hp hp),
      Finset.sum_pair (sep _ _ hwp hwp)] at ht
    have hw₁ : (1 : ℝ) ≤ (zeroMult (w : ℂ) : ℝ) := by
      exact_mod_cast (show 1 ≤ zeroMult (w : ℂ) from zetaSeam.one_le_mult _ w.property)
    have hr := pair ρ rfl
    rw [h₁, Nat.cast_one, one_mul] at hr
    change 972 * B ≤ _
    linarith only [ht, hr, pair w (by rw [hw]), mul_le_mul_of_nonneg_right hw₁ hb]
  · have hm₂ : (2 : ℝ) ≤ (zeroMult (ρ : ℂ) : ℝ) := by
      exact_mod_cast (show 2 ≤ zeroMult (ρ : ℂ) by omega)
    have ht := total {ρ, oneSubEquiv ρ}
    rw [Finset.sum_pair (sep _ _ hp hp)] at ht
    change 972 * B ≤ _
    linarith only [ht, pair ρ rfl, mul_le_mul_of_nonneg_right hm₂ hb]

-- The fourfold lower bound and the measured ratio restrict the first ordinate.
set_option maxHeartbeats 2000000 in
private theorem first_lt_of_failure {ρ : ActualZero} (hl : 2109 / 100 < |(ρ : ℂ).im|)
    (hu : |(ρ : ℂ).im| ≤ 2133 / 100) (hp : 0 < (ρ : ℂ).im)
    (hbad : ¬ (zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1/2)) :
    ∃ z : ActualZero, |(z : ℂ).im| < 709 / 50 := by
  by_contra! h
  have hupp := fourfold_residual_lower hl hu hp hbad h
  norm_num [denominatorProduct, Finset.prod_range_succ, evenGrid] at hupp
  have hg : (0 : ℝ) ≤ 709 / 50 := by norm_num
  have h9 := tail_ratio_step hg 8 1071 (by norm_num) (by norm_num [evenGrid]) h
  have h10 := tail_ratio_step hg 9 1193 (by norm_num) (by norm_num [evenGrid]) h
  have h11 := tail_ratio_step hg 10 1323 (by norm_num) (by norm_num [evenGrid]) h
  have h12 := tail_ratio_step hg 11 1461 (by norm_num) (by norm_num [evenGrid]) h
  linarith only [hupp, h9, h10, h11, h12, thirteen_node_ratio, even_grid_reading_bounds.1]

private theorem low_first_of_failure {w : ActualZero} (hl : 2109 / 100 < |(w : ℂ).im|)
    (ht : |(w : ℂ).im| ≤ 2133 / 100) (hp : 0 < (w : ℂ).im)
    (hbad : ¬ (zeroMult (w : ℂ) = 1 ∧ (w : ℂ).re = 1/2))
    {ρ : ℂ} (hρ : ρ ∈ cutoff 15) : ρ.im < 709 / 50 := by
  obtain ⟨z, hz⟩ := first_lt_of_failure hl ht hp hbad
  have hne : (cutoff |(z : ℂ).im|).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he =>
    (lt_irrefl _ (abs_im_gt_of_cutoff_empty he z))
  obtain ⟨w, hw⟩ := hne
  obtain ⟨hzero, hpos, hu⟩ := mem_cutoff.mp hw
  have hw' : w.im < 709 / 50 := hu.trans_lt hz
  have hw15 : w ∈ cutoff 15 := mem_cutoff.mpr ⟨hzero, hpos, by linarith only [hw']⟩
  obtain ⟨r, hr, _⟩ := unique_first_ordinate
  rw [hr, Finset.mem_singleton] at hw15 hρ
  simpa only [hw15.trans hρ.symm] using hw'

-- Exact normalization of both seven-factor count weights.
set_option maxHeartbeats 1000000 in
private theorem positive_critical_through_2133 (ρ : ActualZero) (hp : 0 < (ρ : ℂ).im)
    (ht : |(ρ : ℂ).im| ≤ 2133 / 100) :
    zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2 := by
  rcases le_or_gt |(ρ : ℂ).im| (2109 / 100) with h | h
  · exact simple_critical_through_2109_div_100 ρ h
  by_contra hbad
  have hs := evenGrid_separated (s := 22) (by decide) 7
  have hq := first_ordinate_prime_budget (n := 6) hs (T := 2133 / 100) (G := 709 / 50)
    (by norm_num) (fun _ hw => (low_first_of_failure h ht hp hbad hw).le)
  rw [← dividedDifference_xi_eq_prime (n := 6) hs] at hq
  have hu := hq.trans_lt seven_node_count_bound
  have hc : Zeta23.Ncount 0 (2133 / 100) ≤ 2 := by
    norm_num [denominatorProduct, Finset.prod_range_succ, evenGrid] at hu
    by_contra! hn
    have hh : (3 : ℝ) ≤ (Zeta23.Ncount 0 (2133 / 100) : ℝ) := by
      exact_mod_cast (by omega : 3 ≤ Zeta23.Ncount 0 (2133 / 100))
    linarith only [hu, hh]
  exact hbad (simple_on_line_of_abs_im_le_of_count_le_two (by norm_num)
    (by rw [count_through_fifteen_eq_one]; decide) hc ρ ht)

theorem simple_critical_through_2133_div_100 (ρ : ActualZero)
    (ht : |(ρ : ℂ).im| ≤ 2133 / 100) :
    zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2 := by
  rcases lt_trichotomy (ρ : ℂ).im 0 with hneg | hz | hp
  · let z := oneSubEquiv ρ
    have e : (z : ℂ) = 1 - (ρ : ℂ) := rfl
    have he : (z : ℂ).im = -(ρ : ℂ).im := by simp [e]
    obtain ⟨hm, hre⟩ := positive_critical_through_2133 z
      (by rw [he]; linarith only [hneg]) (by rw [he, abs_neg]; exact ht)
    refine ⟨?_, ?_⟩
    · simpa only [z, oneSub_mult] using hm
    · rw [e, Complex.sub_re, Complex.one_re] at hre
      linarith only [hre]
  · exact simple_critical_through_2109_div_100 ρ (by rw [hz, abs_zero]; norm_num)
  · exact positive_critical_through_2133 ρ hp ht

theorem checkedBelow_fourfold : CheckedBelow (2133 / 100) := by
  intro z hz hi hu
  exact (simple_critical_through_2133_div_100 ⟨z,hz⟩
    (show |z.im| ≤ _ by rw [abs_of_pos hi]; exact hu.le)).2

theorem prime_band_through_227 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ 227 → |sampled runReading n - 1/2| < δ :=
  band_of_checked (by norm_num) checkedBelow_fourfold (J := 227) (by norm_num) hδ

/-- Transfer a uniform slope band to separation of threshold rises. -/
theorem rise_spacing_of_band {e D : ℕ}
    (hD : D = 2 ^ (2 ^ e - 1)) {C : ℝ} (hC : 0 < C)
    (hb : ∀ᶠ n : ℕ in atTop, runSlope n ≤ 3 + e → |sampled runReading n - 1/2| < C/2) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n < m →
      C ≤ runDifference 1 (sampled runReading) n →
      C ≤ runDifference 1 (sampled runReading) m → n + D ≤ m + 1 := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp hb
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

/-- In the tail, even two rises meeting the threshold exactly must
be at least D−1 positions apart. A single exceptional vertex cannot
account for both ends of an increasing pair. -/
theorem prime_rise_spacing {e D : ℕ} (he : e = 219)
    (hD : D = 2 ^ (2 ^ e - 1)) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n < m →
      C ≤ runDifference 1 (sampled runReading) n →
      C ≤ runDifference 1 (sampled runReading) m → n + D ≤ m + 1 :=
  rise_spacing_of_band hD hC (by rw [he]; exact prime_band_through_222 (half_pos hC))

/-- In the tail, even two rises meeting the threshold exactly must
be at least D−1 positions apart. A single exceptional vertex cannot
account for both ends of an increasing pair. -/
theorem prime_rise_spacing_227 {e D : ℕ} (he : e = 224)
    (hD : D = 2 ^ (2 ^ e - 1)) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n < m →
      C ≤ runDifference 1 (sampled runReading) n →
      C ≤ runDifference 1 (sampled runReading) m → n + D ≤ m + 1 :=
  rise_spacing_of_band hD hC (by rw [he]; exact prime_band_through_227 (half_pos hC))

#print axioms fourfold_residual_lower
#print axioms simple_critical_through_2133_div_100
#print axioms prime_band_through_227
#print axioms prime_rise_spacing_227
#print axioms paired_residual_lower
#print axioms prime_rise_spacing
#print axioms simple_critical_through_2109_div_100
#print axioms prime_band_through_222
end RiemannResearch.Analysis.PrimeRuns
