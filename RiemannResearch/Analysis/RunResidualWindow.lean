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
import RiemannResearch.Analysis.XiEvenGridLayers
import RiemannResearch.Analysis.XiEvenGridZeroWindow
import RiemannResearch.Analysis.XiFirstOrdinateCertificate
import RiemannResearch.Analysis.XiShiftedProduct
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

private theorem residual_point {r m : ℕ} (hr₀ : 1 ≤ r) {X : ℝ}
    (hx : (evenGrid r (m+1))^2 = X + 1 / 4)
    {ρ : ActualZero} {C : ℝ} (hc : 0 < C)
    (h : C ≤ X + (ρ : ℂ).im ^ 2) :
    0 ≤ zeroProductWeight (evenGrid r) (m+1) ρ - C * zeroProductWeight (evenGrid r) (m+2) ρ := by
  have hd : |(ρ : ℂ).re - 1/2| < 1/2 :=
    abs_lt.mpr ⟨by linarith [ρ.property.2.1], by linarith [ρ.property.2.2]⟩
  have hs := evenGrid_separated (s := r) hr₀ (m+2)
  have hb : ((ρ : ℂ).re - 1/2)^2 < 1/4 := by
    have hh := abs_lt.mp hd
    nlinarith only [mul_pos (sub_pos.mpr hh.2) (sub_pos.mpr hh.1)]
  have hp := product_mass_residual_nonneg (n := m+1) hs hd (ρ : ℂ).im hc
    (by linarith only [h, hb, hx])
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
    apply residual_point (r := 12) (m := 11) (X := 1260) (by decide) (by norm_num [evenGrid])
      (by norm_num [C])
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
      (r := 12) (m := 11) (X := 1260) (by decide) (by norm_num [evenGrid])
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
theorem fourfold_residual_of_floor {r m : ℕ} (hr₀ : 1 ≤ r) {ρ : ActualZero} {T C B : ℝ}
    (hu : |(ρ : ℂ).im| ≤ T) (hp : 0 < (ρ : ℂ).im)
    (hbad : ¬ (zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1/2))
    (hb : 0 ≤ B)
    (hv : ∀ z : ActualZero, 0 ≤ zeroProductWeight (evenGrid r) (m+1) z -
      C * zeroProductWeight (evenGrid r) (m+2) z)
    (lower : ∀ w : ActualZero, |(w : ℂ).im| = |(ρ : ℂ).im| →
      (zeroMult (w : ℂ) : ℝ) * B ≤ zeroProductWeight (evenGrid r) (m+1) w -
        C * zeroProductWeight (evenGrid r) (m+2) w) :
    4 * B ≤ evenDifference r m - C * evenDifference r (m+1) := by
  classical
  have hs := evenGrid_separated (s := r) hr₀ (m+2)
  have hs' := evenGrid_separated (s := r) hr₀ (m+1)
  have hz := (actual_dividedDifference_hasSum (n := m) hs').sub
    ((actual_dividedDifference_hasSum (n := m+1) hs).mul_left C)
  let W := fun z : ActualZero => zeroProductWeight (evenGrid r) (m+1) z -
    C * zeroProductWeight (evenGrid r) (m+2) z
  have neg (z : ActualZero) : ((oneSubEquiv z : ActualZero) : ℂ).im = -(z : ℂ).im := by
    rw [oneSub_coe, Complex.sub_im, Complex.one_im, zero_sub]
  have sep (v w : ActualZero) (hv' : 0 < (v : ℂ).im) (hw : 0 < (w : ℂ).im) :
      v ≠ oneSubEquiv w := by
    intro eq
    rw [eq, neg] at hv'
    linarith only [hv', hw]
  have pair (z : ActualZero) (he : |(z : ℂ).im| = |(ρ : ℂ).im|) :
      2 * ((zeroMult (z : ℂ) : ℝ) * B) ≤ W z + W (oneSubEquiv z) := by
    have ha := lower (oneSubEquiv z) (by rw [neg, abs_neg, he])
    rw [oneSub_mult] at ha
    unfold W
    linarith only [ha, lower z he]
  have total (S : Finset ActualZero) :
      ∑ z ∈ S, W z ≤ evenDifference r m - C * evenDifference r (m+1) := by
    have ht := hz.summable.sum_le_tsum S (fun z _ => hv z)
    rw [hz.tsum_eq] at ht
    exact ht
  have hm : 1 ≤ zeroMult (ρ : ℂ) := zetaSeam.one_le_mult _ ρ.property
  by_cases h₁ : zeroMult (ρ : ℂ) = 1
  · have hoff : (ρ : ℂ).re ≠ 1/2 := fun h => hbad ⟨h₁,h⟩
    have hmem : (ρ : ℂ) ∈ cutoff T :=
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
    change 4 * B ≤ _
    linarith only [ht, hr, pair w (by rw [hw]), mul_le_mul_of_nonneg_right hw₁ hb]
  · have hm₂ : (2 : ℝ) ≤ (zeroMult (ρ : ℂ) : ℝ) := by
      exact_mod_cast (show 2 ≤ zeroMult (ρ : ℂ) by omega)
    have ht := total {ρ, oneSubEquiv ρ}
    rw [Finset.sum_pair (sep _ _ hp hp)] at ht
    change 4 * B ≤ _
    linarith only [ht, pair ρ rfl, mul_le_mul_of_nonneg_right hm₂ hb]

theorem fourfold_residual_bound {ρ : ActualZero} {L T C : ℝ}
    (hl : L < |(ρ : ℂ).im|) (hu : |(ρ : ℂ).im| ≤ T)
    (hp : 0 < (ρ : ℂ).im)
    (hbad : ¬ (zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1/2))
    (hl₀ : 0 ≤ L) (hc : 0 < C) (hc' : C + 243 ≤ 1260 + L^2)
    (h : ∀ z : ActualZero, C ≤ 1260 + (z : ℂ).im^2) :
    972 * (1 / denominatorProduct (evenGrid 12) 13 (1/2) T) ≤
      evenDifference 12 11 - C * evenDifference 12 12 := by
  have hs := evenGrid_separated (s := 12) (by decide) 13
  let B := 1 / denominatorProduct (evenGrid 12) 13 (1/2) T
  have hb : 0 ≤ B := by
    apply div_nonneg zero_le_one
    apply Finset.prod_nonneg
    intro i _
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [show (972 : ℝ) = 4 * 243 by norm_num, mul_assoc]
  apply fourfold_residual_of_floor (r := 12) (m := 11) (by decide) hu hp hbad
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 243) hb)
    (fun z => residual_point (r := 12) (m := 11) (X := 1260) (by decide) (by norm_num [evenGrid])
      hc (h z))
  intro w hw'
  rw [mul_left_comm _ (243 : ℝ)]
  have hlo : L < |(w : ℂ).im| := hl.trans_eq hw'.symm
  have hup : |(w : ℂ).im| ≤ T := hw'.trans_le hu
  have hx := pow_le_pow_left₀ hl₀ hlo.le 2
  rw [sq_abs] at hx
  have hpoint := residual_point (ρ := w) (C := C + 243)
    (r := 12) (m := 11) (X := 1260) (by decide) (by norm_num [evenGrid])
    (by linarith only [hc]) (by linarith only [hx,hc'])
  rw [add_mul] at hpoint
  exact (mul_le_mul_of_nonneg_left (cutoff_product_lower hs w hup)
    (by norm_num : (0 : ℝ) ≤ 243)).trans
    (le_sub_iff_add_le.mpr (by rw [add_comm]; exact sub_nonneg.mp hpoint))

theorem fourfold_residual_lower {ρ : ActualZero} (hl : 2109 / 100 < |(ρ : ℂ).im|)
    (hu : |(ρ : ℂ).im| ≤ 2133 / 100)
    (hp : 0 < (ρ : ℂ).im)
    (hbad : ¬ (zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1/2))
    (h : ∀ z : ActualZero, 709 / 50 ≤ |(z : ℂ).im|) :
    972 * (1 / denominatorProduct (evenGrid 12) 13 (1/2) (2133 / 100)) ≤
      evenDifference 12 11 - 1461 * evenDifference 12 12 := by
  apply fourfold_residual_bound hl hu hp hbad (by norm_num) (by norm_num) (by norm_num)
  intro z
  have ht := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 709 / 50) (h z) 2
  rw [sq_abs] at ht
  linarith only [ht]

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

theorem grid_budget_of_floor {s n : ℕ} (hs₀ : 1 ≤ s) {G T B : ℝ} (hT : 15 ≤ T)
    (hB : ∀ d γ : ℝ, |d| < 1/2 → γ^2 ≤ T^2 →
      B ≤ (resolventProduct (evenGrid s) (n+1) d γ).re)
    (hG : ∀ ρ ∈ cutoff 15, ρ.im ≤ G) :
    2 * (((Zeta23.Ncount 0 T : ℝ) - 1) *
        B +
      1 / denominatorProduct (evenGrid s) (n+1) 0 (G)) ≤
      dividedDifference n (evenGrid s) (fun i => primeReading (evenGrid s i)) := by
  classical
  let q := evenGrid s
  have hq : Separated q (n+1) := evenGrid_separated (s := s) hs₀ _
  obtain ⟨ρ, hs, _, _, hline, hm⟩ := unique_first_ordinate
  have hρ : ρ ∈ cutoff 15 := by simp [hs]
  obtain ⟨hz, hp, hu⟩ := mem_cutoff.mp hρ
  let z : ↥(cutoff T) := ⟨ρ, mem_cutoff.mpr ⟨hz, hp, hu.trans hT⟩⟩
  let w := fun i : ↥(cutoff T) => zeroProductWeight q (n+1) (cutoffToZero T i)
  let m := fun i : ↥(cutoff T) => (zeroMult i.1 : ℝ)
  let b := 1 / denominatorProduct q (n+1) 0 (G)
  have hbase (i : ↥(cutoff T)) : m i * B ≤ w i := by
    obtain ⟨hi, hi₀, hit⟩ := mem_cutoff.mp i.2
    have hd : |i.1.re - 1/2| < 1/2 :=
      abs_lt.mpr ⟨by linarith [hi.2.1], by linarith [hi.2.2]⟩
    have ht := pow_le_pow_left₀ hi₀.le hit 2
    change m i * B ≤ m i * (resolventProduct q (n+1) (i.1.re - 1/2) i.1.im).re
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ m i from Nat.cast_nonneg _)
    exact hB _ _ hd ht
  have hb : m z * b ≤ w z := zeroProductWeight_lower_of_bounds hq (cutoffToZero T z)
    (B := 0) (H := G) (by change |ρ.re - 1/2| ≤ 0; simp [hline])
    (by change |ρ.im| ≤ G; rw [abs_of_pos hp]; exact hG ρ hρ)
  have hsel := Finset.single_le_sum (f := fun i : ↥(cutoff T) => w i - m i * B)
    (fun i _ => sub_nonneg.mpr (hbase i)) (Finset.mem_univ z)
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hsel
  have hsum : (∑ i : ↥(cutoff T), m i) = (Zeta23.Ncount 0 T : ℝ) :=
    cutoff_multiplicity_sum_real T
  have hmz : m z = 1 := by simp only [m,z,hm,Nat.cast_one]
  rw [hsum,hmz] at hsel
  rw [hmz] at hb
  have hall := cutoff_positive_weight_sum_le (n := n) hq T
  change 2 * (∑ i : ↥(cutoff T), w i) ≤ _ at hall
  change 2 * (((Zeta23.Ncount 0 T : ℝ) - 1) * B + b) ≤
    dividedDifference n q (fun i => primeReading (q i))
  linarith only [hall,hb,hsel]
/-- The selected first zero pays its critical-line weight. For every
other occurrence retain the ratio evaluated at real argument 24. -/
theorem shifted_seven_budget_at {G T : ℝ} (hT : 15 ≤ T) (ht₂ : T^2 ≤ 481)
    (hG : ∀ ρ ∈ cutoff 15, ρ.im ≤ G) :
    2 * (((Zeta23.Ncount 0 T : ℝ) - 1) *
        shiftedFloor (evenGrid 22) 7 24 T +
      1 / denominatorProduct (evenGrid 22) 7 0 (G)) ≤
      dividedDifference 6 (evenGrid 22) (fun i => primeReading (evenGrid 22 i)) := by
  refine grid_budget_of_floor (s := 22) (n := 6) (by decide) hT ?_ hG
  intro d γ hd ht
  apply shiftedFloor_le (evenGrid_separated (s := 22) (by decide) 7) hd
    (by norm_num : (0 : ℝ) < 24) ht
  all_goals
    intro j _
    dsimp [evenGrid]
    linarith only [ht₂, Nat.cast_nonneg (α := ℝ) j]

theorem shifted_seven_budget (hG : ∀ ρ ∈ cutoff 15, ρ.im ≤ 711/50) :
    2 * (((Zeta23.Ncount 0 (2175/100) : ℝ) - 1) *
        shiftedFloor (evenGrid 22) 7 24 (2175/100) +
      1 / denominatorProduct (evenGrid 22) 7 0 (711/50)) ≤
      dividedDifference 6 (evenGrid 22) (fun i => primeReading (evenGrid 22 i)) :=
  shifted_seven_budget_at (by norm_num) (by norm_num) hG

-- The fourfold lower bound and the measured ratio restrict the first ordinate.
set_option maxHeartbeats 2000000 in
private theorem first_lt_of_shifted_failure {ρ : ActualZero} (hl : 2133 / 100 < |(ρ : ℂ).im|)
    (hu : |(ρ : ℂ).im| ≤ 2175 / 100) (hp : 0 < (ρ : ℂ).im)
    (hbad : ¬ (zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1/2)) :
    ∃ z : ActualZero, |(z : ℂ).im| < 711 / 50 := by
  by_contra! h
  have hC (z : ActualZero) : (1462 : ℝ) ≤ 1260 + (z : ℂ).im^2 := by
    have ht := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 711/50) (h z) 2
    rw [sq_abs] at ht
    linarith only [ht]
  have hupp := fourfold_residual_bound hl hu hp hbad (by norm_num) (by norm_num)
    (by norm_num) hC
  norm_num [denominatorProduct, Finset.prod_range_succ, evenGrid] at hupp
  have hg : (0 : ℝ) ≤ 711 / 50 := by norm_num
  have h9 := tail_ratio_step hg 8 1072 (by norm_num) (by norm_num [evenGrid]) h
  have h10 := tail_ratio_step hg 9 1194 (by norm_num) (by norm_num [evenGrid]) h
  have h11 := tail_ratio_step hg 10 1324 (by norm_num) (by norm_num [evenGrid]) h
  have h12 := tail_ratio_step hg 11 1462 (by norm_num) (by norm_num [evenGrid]) h
  linarith only [hupp, h9, h10, h11, h12, thirteen_node_ratio, even_grid_reading_bounds.1]

private theorem low_first_of_shifted_failure {w : ActualZero} (hl : 2133 / 100 < |(w : ℂ).im|)
    (ht : |(w : ℂ).im| ≤ 2175 / 100) (hp : 0 < (w : ℂ).im)
    (hbad : ¬ (zeroMult (w : ℂ) = 1 ∧ (w : ℂ).re = 1/2))
    {ρ : ℂ} (hρ : ρ ∈ cutoff 15) : ρ.im < 711 / 50 := by
  obtain ⟨z, hz⟩ := first_lt_of_shifted_failure hl ht hp hbad
  have hne : (cutoff |(z : ℂ).im|).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he =>
    (lt_irrefl _ (abs_im_gt_of_cutoff_empty he z))
  obtain ⟨w, hw⟩ := hne
  obtain ⟨hzero, hpos, hu⟩ := mem_cutoff.mp hw
  have hw' : w.im < 711 / 50 := hu.trans_lt hz
  have hw15 : w ∈ cutoff 15 := mem_cutoff.mpr ⟨hzero, hpos, by linarith only [hw']⟩
  obtain ⟨r, hr, _⟩ := unique_first_ordinate
  rw [hr, Finset.mem_singleton] at hw15 hρ
  simpa only [hw15.trans hρ.symm] using hw'

-- Exact normalization of both seven-factor count weights.
set_option maxHeartbeats 1000000 in
private theorem positive_critical_through_2175 (ρ : ActualZero) (hp : 0 < (ρ : ℂ).im)
    (ht : |(ρ : ℂ).im| ≤ 2175 / 100) :
    zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2 := by
  rcases le_or_gt |(ρ : ℂ).im| (2133 / 100) with h | h
  · exact simple_critical_through_2133_div_100 ρ h
  by_contra hbad
  have hs := evenGrid_separated (s := 22) (by decide) 7
  have hq := shifted_seven_budget (fun _ hw => (low_first_of_shifted_failure h ht hp hbad hw).le)
  rw [← dividedDifference_xi_eq_prime (n := 6) hs] at hq
  have hu := hq.trans_lt seven_node_count_bound
  have hc : Zeta23.Ncount 0 (2175 / 100) ≤ 2 := by
    norm_num [denominatorProduct, Finset.prod_range_succ, evenGrid, shiftedFloor] at hu
    by_contra! hn
    have hh : (3 : ℝ) ≤ (Zeta23.Ncount 0 (2175 / 100) : ℝ) := by
      exact_mod_cast (by omega : 3 ≤ Zeta23.Ncount 0 (2175 / 100))
    linarith only [hu, hh]
  exact hbad (simple_on_line_of_abs_im_le_of_count_le_two (by norm_num)
    (by rw [count_through_fifteen_eq_one]; decide) hc ρ ht)

theorem simple_critical_through_2175_div_100 (ρ : ActualZero)
    (ht : |(ρ : ℂ).im| ≤ 2175 / 100) :
    zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2 := by
  rcases lt_trichotomy (ρ : ℂ).im 0 with hneg | hz | hp
  · let z := oneSubEquiv ρ
    have e : (z : ℂ) = 1 - (ρ : ℂ) := rfl
    have he : (z : ℂ).im = -(ρ : ℂ).im := by simp [e]
    obtain ⟨hm, hre⟩ := positive_critical_through_2175 z
      (by rw [he]; linarith only [hneg]) (by rw [he, abs_neg]; exact ht)
    refine ⟨?_, ?_⟩
    · simpa only [z, oneSub_mult] using hm
    · rw [e, Complex.sub_re, Complex.one_re] at hre
      linarith only [hre]
  · exact simple_critical_through_2133_div_100 ρ (by rw [hz, abs_zero]; norm_num)
  · exact positive_critical_through_2175 ρ hp ht

theorem checkedBelow_shifted : CheckedBelow (2175 / 100) := by
  intro z hz hi hu
  exact (simple_critical_through_2175_div_100 ⟨z,hz⟩
    (show |z.im| ≤ _ by rw [abs_of_pos hi]; exact hu.le)).2

theorem prime_band_through_236 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ 236 → |sampled runReading n - 1/2| < δ :=
  band_of_checked (by norm_num) checkedBelow_shifted (J := 236) (by norm_num) hδ

private theorem shifted_nonneg {s : ℕ} (hs : 1 ≤ s) (n : ℕ) {x : ℝ}
    (hx : 0 < x) (T : ℝ) : 0 ≤ shiftedFloor (evenGrid s) n x T := by
  apply Finset.prod_nonneg
  intro i hi
  have h := (evenGrid_separated hs n).1 i (Finset.mem_range.mp hi)
  apply div_nonneg (div_nonneg (by linarith) (by linarith))
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Retain the critical-line quarter in the last denominator at low ordinates.
The previously certified low window suffices for this gain. -/
private theorem residual_quarter {r m : ℕ} (hr₀ : 1 ≤ r) {X : ℝ}
    (hx : (evenGrid r (m+1))^2 = X + 1 / 4)
    {G C : ℝ} (hg : 0 ≤ G) (hc : 0 < C)
    (hC : C ≤ X + 1 / 4 + G ^ 2) (hC' : C ≤ X + 225)
    (h : ∀ z : ActualZero, G ≤ |(z : ℂ).im|) (z : ActualZero) :
    0 ≤ zeroProductWeight (evenGrid r) (m+1) z -
      C * zeroProductWeight (evenGrid r) (m+2) z := by
  rcases le_or_gt |(z : ℂ).im| 15 with hl | hl
  · have he := (simple_critical_through_2175_div_100 z (hl.trans (by norm_num))).2
    have ht := pow_le_pow_left₀ hg (h z) 2
    rw [sq_abs] at ht
    have hd : |(z : ℂ).re - 1 / 2| < 1 / 2 := by rw [he]; norm_num
    have hs := evenGrid_separated (s := r) hr₀ (m+2)
    have hp := product_mass_residual_nonneg (n := m+1) hs hd (z : ℂ).im hc
      (by rw [he, sub_self]; norm_num; linarith only [ht,hC,hx])
    have hm := mul_nonneg (Nat.cast_nonneg (α := ℝ) (zeroMult (z : ℂ))) hp
    rw [mul_sub, mul_left_comm _ C] at hm
    exact hm
  · have ht := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 15) hl.le 2
    rw [sq_abs] at ht
    exact residual_point hr₀ hx hc (by linarith only [ht,hC'])

/-- The four occurrences forced by a failure of simplicity or criticality
pay the residual at any grid start and any order. X is the square of
the last centered node minus 1/4. -/
theorem grid_residual_of_floor {r m : ℕ} (hr₀ : 1 ≤ r) {X : ℝ}
    (hx : (evenGrid r (m+1))^2 = X + 1 / 4)
    {L T G C R A : ℝ} {ρ : ActualZero}
    (hl : L < |(ρ : ℂ).im|) (hu : |(ρ : ℂ).im| ≤ T)
    (hp : 0 < (ρ : ℂ).im)
    (hbad : ¬ (zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2))
    (hl₀ : 0 ≤ L) (hb : 0 ≤ A)
    (hA : ∀ d γ : ℝ, |d| < 1/2 → L^2 ≤ γ^2 → γ^2 ≤ T^2 →
      A ≤ (resolventProduct (evenGrid r) (m+2) d γ).re) (hg : 0 ≤ G) (hc : 0 < C)
    (hC : C ≤ X + 1 / 4 + G ^ 2) (hC' : C ≤ X + 225)
    (hr : 0 ≤ R) (hr' : C + R ≤ X + L ^ 2)
    (h : ∀ z : ActualZero, G ≤ |(z : ℂ).im|) :
    4 * (R * A) ≤
      evenDifference r m - C * evenDifference r (m+1) := by
  apply fourfold_residual_of_floor (m := m) hr₀ hu hp hbad (mul_nonneg hr hb)
    (residual_quarter hr₀ hx hg hc hC hC' h)
  intro w hw
  have hlo := pow_le_pow_left₀ hl₀ (hl.trans_eq hw.symm).le 2
  have hup := pow_le_pow_left₀ (abs_nonneg _) (hw.trans_le hu) 2
  rw [sq_abs] at hlo hup
  have hpoint := residual_point (ρ := w) (C := C + R) hr₀ hx
    (by linarith only [hc,hr]) (by linarith only [hlo,hr'])
  have hd : |(w : ℂ).re - 1 / 2| < 1 / 2 :=
    abs_lt.mpr ⟨by linarith [w.property.2.1], by linarith [w.property.2.2]⟩
  have hweight : (zeroMult (w : ℂ) : ℝ) * A ≤
      zeroProductWeight (evenGrid r) (m+2) w := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact hA _ _ hd hlo hup
  rw [mul_left_comm _ R]
  rw [add_mul] at hpoint
  exact (mul_le_mul_of_nonneg_left hweight hr).trans
    (le_sub_iff_add_le.mpr (by rw [add_comm]; exact sub_nonneg.mp hpoint))

/-- The count rules out a failure in the shell once that failure forces
a low ordinate. This separates the shell estimate from the counting argument. -/
private theorem window_step_of_exclusion {s n : ℕ} (hs₀ : 1 ≤ s) {L T G B U : ℝ}
    (hupper : evenDifference s n < U)
    (hprev : ∀ ρ : ActualZero, |(ρ : ℂ).im| ≤ L →
      zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2)
    (hl₀ : 0 ≤ L) (ht₀ : 15 ≤ T) (hb' : 0 ≤ B)
    (hB : ∀ d γ : ℝ, |d| < 1/2 → γ^2 ≤ T^2 →
      B ≤ (resolventProduct (evenGrid s) (n+1) d γ).re)
    (hg' : G ≤ 15)
    (hcount : U ≤ 2 * (2 * B +
      1 / denominatorProduct (evenGrid s) (n+1) 0 G))
    (hExclude : ∀ w : ActualZero, L < |(w : ℂ).im| → |(w : ℂ).im| ≤ T →
      0 < (w : ℂ).im → ¬ (zeroMult (w : ℂ) = 1 ∧ (w : ℂ).re = 1/2) →
      (∀ z : ActualZero, G ≤ |(z : ℂ).im|) → False)
    (ρ : ActualZero) (htρ : |(ρ : ℂ).im| ≤ T) :
    zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2 := by
  have positive (w : ActualZero) (hp : 0 < (w : ℂ).im) (hu : |(w : ℂ).im| ≤ T) :
      zeroMult (w : ℂ) = 1 ∧ (w : ℂ).re = 1 / 2 := by
    rcases le_or_gt |(w : ℂ).im| L with h | h
    · exact hprev w h
    by_contra hbad
    have hfirst : ∃ z : ActualZero, |(z : ℂ).im| < G := by
      by_contra! hall
      exact hExclude w h hu hp hbad hall
    obtain ⟨z,hz⟩ := hfirst
    have hG (v : ℂ) (hv : v ∈ cutoff 15) : v.im ≤ G := by
      have hne : (cutoff |(z : ℂ).im|).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he =>
        (lt_irrefl _ (abs_im_gt_of_cutoff_empty he z))
      obtain ⟨u, hu'⟩ := hne
      obtain ⟨hzero, hpos, hle⟩ := mem_cutoff.mp hu'
      have hub := hle.trans hz.le
      have hu15 : u ∈ cutoff 15 := mem_cutoff.mpr ⟨hzero, hpos, hub.trans hg'⟩
      obtain ⟨r, hr₀, _⟩ := unique_first_ordinate
      rw [hr₀, Finset.mem_singleton] at hu15 hv
      simpa only [hu15.trans hv.symm] using hub
    have hs := evenGrid_separated (s := s) hs₀ (n+1)
    have hq := grid_budget_of_floor (n := n) hs₀ ht₀ hB hG
    rw [← dividedDifference_xi_eq_prime (n := n) hs] at hq
    have hlt := hq.trans_lt hupper
    have hc₂ : Zeta23.Ncount 0 T ≤ 2 := by
      by_contra! hn
      have hh : (3 : ℝ) ≤ (Zeta23.Ncount 0 T : ℝ) := by
        exact_mod_cast (by omega : 3 ≤ Zeta23.Ncount 0 T)
      linarith only [hlt,hcount,mul_le_mul_of_nonneg_right hh hb']
    exact hbad (simple_on_line_of_abs_im_le_of_count_le_two ht₀
      (by rw [count_through_fifteen_eq_one]; decide) hc₂ w hu)
  rcases lt_trichotomy (ρ : ℂ).im 0 with hneg | hz | hp
  · let z := oneSubEquiv ρ
    have e : (z : ℂ) = 1 - (ρ : ℂ) := rfl
    have he : (z : ℂ).im = -(ρ : ℂ).im := by simp [e]
    obtain ⟨hm, hre⟩ := positive z
      (by rw [he]; linarith only [hneg]) (by rw [he, abs_neg]; exact htρ)
    refine ⟨?_, ?_⟩
    · simpa only [z, oneSub_mult] using hm
    · rw [e, Complex.sub_re, Complex.one_re] at hre
      linarith only [hre]
  · exact hprev ρ (by rw [hz, abs_zero]; exact hl₀)
  · exact positive ρ hp htρ

/-- Combine a signed residual bound with an independent counting grid. -/
theorem window_step_of_signed_bound {r m : ℕ} (hr₀ : 1 ≤ r) {X : ℝ}
    (hx : (evenGrid r (m+1))^2 = X + 1 / 4)
    {s n : ℕ} (hs₀ : 1 ≤ s) {L T G C R A B U : ℝ}
    (hupper : evenDifference s n < U)
    (hprev : ∀ ρ : ActualZero, |(ρ : ℂ).im| ≤ L →
      zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2)
    (hl₀ : 0 ≤ L) (ht₀ : 15 ≤ T) (hb : 0 ≤ A) (hb' : 0 ≤ B)
    (hA : ∀ d γ : ℝ, |d| < 1/2 → L^2 ≤ γ^2 → γ^2 ≤ T^2 →
      A ≤ (resolventProduct (evenGrid r) (m+2) d γ).re)
    (hB : ∀ d γ : ℝ, |d| < 1/2 → γ^2 ≤ T^2 →
      B ≤ (resolventProduct (evenGrid s) (n+1) d γ).re)
    (hg : 0 ≤ G) (hg' : G ≤ 15)
    (hc : 0 < C) (hC : C ≤ X + 1 / 4 + G ^ 2) (hC' : C ≤ X + 225)
    (hr : 0 ≤ R) (hr' : C + R ≤ X + L ^ 2)
    (hnum : (∀ z : ActualZero, G ≤ |(z : ℂ).im|) →
      evenDifference r m - C * evenDifference r (m+1) < 4 * (R * A))
    (hcount : U ≤ 2 * (2 * B +
      1 / denominatorProduct (evenGrid s) (n+1) 0 G))
    (ρ : ActualZero) (htρ : |(ρ : ℂ).im| ≤ T) :
    zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2 := by
  refine window_step_of_exclusion hs₀ hupper hprev hl₀ ht₀ hb' hB hg' hcount ?_ ρ htρ
  intro w h hu hp hbad hall
  exact (hnum hall).not_ge
    (grid_residual_of_floor hr₀ hx h hu hp hbad hl₀ hb hA hg hc hC hC' hr hr' hall)

/-- Extend a verified window using separate shell and counting floors. -/
theorem window_step_of_floors {s n : ℕ} (hs₀ : 1 ≤ s) {L T G C R A B U : ℝ}
    (hupper : evenDifference s n < U)
    (hprev : ∀ ρ : ActualZero, |(ρ : ℂ).im| ≤ L →
      zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2)
    (hl₀ : 0 ≤ L) (ht₀ : 15 ≤ T) (hb : 0 ≤ A) (hb' : 0 ≤ B)
    (hA : ∀ d γ : ℝ, |d| < 1/2 → L^2 ≤ γ^2 → γ^2 ≤ T^2 →
      A ≤ (resolventProduct (evenGrid 12) 13 d γ).re)
    (hB : ∀ d γ : ℝ, |d| < 1/2 → γ^2 ≤ T^2 →
      B ≤ (resolventProduct (evenGrid s) (n+1) d γ).re)
    (hg : 0 ≤ G) (hg' : G ≤ 15) (hg₂ : 200 ≤ G ^ 2)
    (hc : 0 < C) (hC : C ≤ 1260 + 1 / 4 + G ^ 2) (hC' : C ≤ 916381 / 625)
    (hr : 0 ≤ R) (hr' : C + R ≤ 1260 + L ^ 2)
    (hnum : (916381 / 625 - C) * (3152 / 10^28 / (1070 * 1192 * 1322 * 1460)) ≤
      4 * (R * A))
    (hcount : U ≤ 2 * (2 * B +
      1 / denominatorProduct (evenGrid s) (n+1) 0 G))
    (ρ : ActualZero) (htρ : |(ρ : ℂ).im| ≤ T) :
    zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2 := by
  refine window_step_of_signed_bound (r := 12) (m := 11) (X := 1260) (by decide) (by norm_num [evenGrid])
    hs₀ hupper hprev hl₀ ht₀ hb hb' hA hB hg hg'
    hc hC (by linarith only [hC']) hr hr' ?_ hcount ρ htρ
  intro h
  have h9 := tail_ratio_step hg 8 1070 (by norm_num) (by norm_num [evenGrid]; linarith only [hg₂]) h
  have h10 := tail_ratio_step hg 9 1192 (by norm_num) (by norm_num [evenGrid]; linarith only [hg₂]) h
  have h11 := tail_ratio_step hg 10 1322 (by norm_num) (by norm_num [evenGrid]; linarith only [hg₂]) h
  have h12 := tail_ratio_step hg 11 1460 (by norm_num) (by norm_num [evenGrid]; linarith only [hg₂]) h
  have hupp : evenDifference 12 12 ≤ 3152 / 10^28 / (1070 * 1192 * 1322 * 1460) := by
    linarith only [h9,h10,h11,h12,even_grid_reading_bounds.1]
  linarith only [hnum,thirteen_node_ratio,
    mul_le_mul_of_nonneg_left hupp (sub_nonneg.mpr hC')]

private theorem shifted_shell_floor {L T : ℝ} (ht : T^2 ≤ 481)
    (d γ : ℝ) (hd : |d| < 1/2) (_ : L^2 ≤ γ^2) (hu : γ^2 ≤ T^2) :
    shiftedFloor (evenGrid 12) 13 44 T ≤ (resolventProduct (evenGrid 12) 13 d γ).re := by
  apply shiftedFloor_le (evenGrid_separated (s := 12) (by decide) 13) hd
    (by norm_num : (0 : ℝ) < 44) hu
  all_goals
    intro j _
    dsimp [evenGrid]
    linarith only [ht, Nat.cast_nonneg (α := ℝ) j]

/-- A bad positive occurrence pays the shifted thirteen-node weight four times.
R is any nonnegative part of the available residual coefficient. -/
theorem shifted_thirteen_residual {L T G C R : ℝ} {ρ : ActualZero}
    (hl : L < |(ρ : ℂ).im|) (hu : |(ρ : ℂ).im| ≤ T)
    (hp : 0 < (ρ : ℂ).im)
    (hbad : ¬ (zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2))
    (hl₀ : 0 ≤ L) (ht : T ^ 2 ≤ 481) (hg : 0 ≤ G) (hc : 0 < C)
    (hC : C ≤ 1260 + 1 / 4 + G ^ 2) (hC' : C ≤ 1485)
    (hr : 0 ≤ R) (hr' : C + R ≤ 1260 + L ^ 2)
    (h : ∀ z : ActualZero, G ≤ |(z : ℂ).im|) :
    4 * (R * shiftedFloor (evenGrid 12) 13 44 T) ≤
      evenDifference 12 11 - C * evenDifference 12 12 := by
  exact grid_residual_of_floor (r := 12) (m := 11) (X := 1260) (by decide) (by norm_num [evenGrid])
    hl hu hp hbad hl₀
    (shifted_nonneg (s := 12) (by decide) 13 (by norm_num : (0 : ℝ) < 44) T)
    (shifted_shell_floor (L := L) ht) hg hc hC (by linarith only [hC']) hr hr' h

/-- Extend a simple critical window from L through T using two numerical
inequalities on the shifted products. G is a comparison height, not an
assumed bound on the first ordinate. -/
theorem shifted_window_step {L T G C R : ℝ}
    (hprev : ∀ ρ : ActualZero, |(ρ : ℂ).im| ≤ L →
      zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2)
    (hl₀ : 0 ≤ L) (ht₀ : 15 ≤ T) (ht : T ^ 2 ≤ 481)
    (hg : 0 ≤ G) (hg' : G ≤ 15) (hg₂ : 200 ≤ G ^ 2)
    (hc : 0 < C) (hC : C ≤ 1260 + 1 / 4 + G ^ 2) (hC' : C ≤ 916381 / 625)
    (hr : 0 ≤ R) (hr' : C + R ≤ 1260 + L ^ 2)
    (hnum : (916381 / 625 - C) * (3152 / 10^28 / (1070 * 1192 * 1322 * 1460)) ≤
      4 * (R * shiftedFloor (evenGrid 12) 13 44 T))
    (hcount : 3815 / 10^24 ≤ 2 * (2 * shiftedFloor (evenGrid 22) 7 24 T +
      1 / denominatorProduct (evenGrid 22) 7 0 G))
    (ρ : ActualZero) (htρ : |(ρ : ℂ).im| ≤ T) :
    zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2 := by
  refine window_step_of_floors (s := 22) (by decide) seven_node_count_bound hprev hl₀ ht₀
    (shifted_nonneg (s := 12) (by decide) 13 (by norm_num : (0 : ℝ) < 44) T)
    (shifted_nonneg (s := 22) (by decide) 7 (by norm_num : (0 : ℝ) < 24) T)
    (shifted_shell_floor (L := L) ht) ?_ hg hg' hg₂ hc hC hC' hr hr' hnum hcount ρ htρ
  intro d γ hd hu
  apply shiftedFloor_le (evenGrid_separated (s := 22) (by decide) 7) hd
    (by norm_num : (0 : ℝ) < 24) hu
  all_goals
    intro j _
    dsimp [evenGrid]
    linarith only [ht, Nat.cast_nonneg (α := ℝ) j]

-- Exact rational evaluations of the thirteen-node and seven-node products.
set_option maxHeartbeats 4000000 in
theorem simple_critical_through_2189_div_100 (ρ : ActualZero)
    (ht : |(ρ : ℂ).im| ≤ 2189 / 100) :
    zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2 := by
  refine shifted_window_step (T := 2189 / 100) (G := 709 / 50) (C := 1461) (R := 272)
    simple_critical_through_2175_div_100 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ρ ht
  · norm_num [shiftedFloor, Finset.prod_range_succ, evenGrid]
  · norm_num [shiftedFloor, denominatorProduct, Finset.prod_range_succ, evenGrid]

-- Exact rational evaluations of the thirteen-node and seven-node products.
set_option maxHeartbeats 4000000 in
theorem simple_critical_through_21927_div_1000 (ρ : ActualZero)
    (ht : |(ρ : ℂ).im| ≤ 21927 / 1000) :
    zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2 := by
  refine shifted_window_step (T := 21927 / 1000) (G := 7083 / 500) (C := 36523 / 25) (R := 278)
    simple_critical_through_2189_div_100 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ρ ht
  · norm_num [shiftedFloor, Finset.prod_range_succ, evenGrid]
  · norm_num [shiftedFloor, denominatorProduct, Finset.prod_range_succ, evenGrid]

theorem checkedBelow_double_shift : CheckedBelow (21927 / 1000) := by
  intro z hz hi hu
  exact (simple_critical_through_21927_div_1000 ⟨z,hz⟩
    (show |z.im| ≤ _ by rw [abs_of_pos hi]; exact hu.le)).2

theorem prime_band_through_240 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ 240 → |sampled runReading n - 1 / 2| < δ :=
  band_of_checked (by norm_num) checkedBelow_double_shift (J := 240) (by norm_num) hδ

private theorem phase_displacement {d γ T : ℝ} (hd : |d| < 1 / 2)
    (ht : γ^2 ≤ T^2) (hp : 0 ≤ T) :
    d^2 ≤ 1 / 4 ∧ |2*d*γ| ≤ |γ| ∧ |γ| ≤ T := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) hd.le 2
  rw [sq_abs] at hs
  refine ⟨by linarith only [hs], ?_, ?_⟩
  · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hd])
  · nlinarith only [ht, sq_abs γ, hp, abs_nonneg γ]

-- At nodes with u² ≥ T² + 1/4 the worst ratio occurs at the endpoint.
private theorem phase_ratio_endpoint {u γ d T : ℝ} (ht' : 0 < T)
    (hs : d^2 ≤ 1 / 4) (hu : |γ| ≤ T) (hq : T^2 ≤ u^2 - 1 / 4) :
    |γ| ≤ T / (u^2 + T^2 - 1 / 4) * (u^2 + γ^2 - d^2) := by
  have hp : 0 < u^2 + T^2 - 1 / 4 := by linarith only [hq, sq_pos_of_pos ht']
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  have hgap : 0 ≤ T - |γ| := sub_nonneg.mpr hu
  have hlow : 0 ≤ u^2 - 1 / 4 - T * |γ| := by
    apply sub_nonneg.mpr
    exact (mul_le_mul_of_nonneg_left (show |γ| ≤ T from hu) ht'.le).trans
      ((sq T).symm.le.trans hq)
  apply sub_nonneg.mp
  rw [← sq_abs γ]
  calc
    0 ≤ (T - |γ|) * (u^2 - 1 / 4 - T * |γ|) +
        T * (1 / 4 - d^2) :=
      add_nonneg (mul_nonneg hgap hlow) (mul_nonneg ht'.le (sub_nonneg.mpr hs))
    _ = _ := by ring

private theorem phase_count_grid_bound {k : ℕ} {d γ T K : ℝ} (hd : |d| < 1 / 2)
    (ht : γ^2 ≤ T^2) (ht' : 0 < T) (huT : T^2 ≤ 960) (hk : 0 ≤ K)
    (hb : K ≤ 1 - phaseLoss (fun i => T / ((evenGrid 32 i)^2 + T^2 - 1 / 4)) k) :
    K / denominatorProduct (evenGrid 32) k 0 T ≤
      (resolventProduct (evenGrid 32) k d γ).re := by
  obtain ⟨hs,hm,hu⟩ := phase_displacement hd ht ht'.le
  let b := fun i => T / ((evenGrid 32 i)^2 + T^2 - 1 / 4)
  apply phase_floor (b := b) ht hk hb
  · intro i _
    have he : 21 ≤ evenGrid 32 i := by
      dsimp [evenGrid]
      linarith only [Nat.cast_nonneg (α := ℝ) i]
    nlinarith only [hs,he,sq_nonneg γ]
  · intro i _
    apply hm.trans
    have he : 31 ≤ evenGrid 32 i := by
      dsimp [evenGrid]
      linarith only [Nat.cast_nonneg (α := ℝ) i]
    have hq : T^2 ≤ (evenGrid 32 i)^2 - 1 / 4 := by
      nlinarith only [he,huT]
    exact phase_ratio_endpoint ht' hs hu hq

private theorem phase_shell_bound {r k : ℕ} {d γ L T K : ℝ} (hd : |d| < 1 / 2)
    (hl : L^2 ≤ γ^2) (ht : γ^2 ≤ T^2) (hpT : 0 ≤ T) (hk : 0 ≤ K)
    (hL : 1 / 4 < L^2)
    (hb : K ≤ 1 - phaseLoss (fun i => T / ((evenGrid r i)^2 + L^2 - 1 / 4)) k) :
    K / denominatorProduct (evenGrid r) k 0 T ≤
      (resolventProduct (evenGrid r) k d γ).re := by
  obtain ⟨hs,hm,hu⟩ := phase_displacement hd ht hpT
  let b := fun i => T / ((evenGrid r i)^2 + L^2 - 1 / 4)
  apply phase_floor (b := b) ht hk hb
  · intro i _
    linarith only [hl, hs, hL, sq_nonneg (evenGrid r i)]
  · intro i _
    have hp : 0 < (evenGrid r i)^2 + L^2 - 1 / 4 :=
      by linarith only [hL, sq_nonneg (evenGrid r i)]
    have he : b i * ((evenGrid r i)^2 + L^2 - 1 / 4) = T :=
      div_mul_cancel₀ _ hp.ne'
    refine (hm.trans hu).trans ?_
    exact he.ge.trans (mul_le_mul_of_nonneg_left (by linarith only [hl, hs])
      (div_nonneg hpT hp.le))

-- Evaluate all rational factors and sums for this window in the kernel.
set_option maxHeartbeats 6000000 in
theorem phase_thirteen_floor (d γ : ℝ) (hd : |d| < 1 / 2)
    (hl : (21927 / 1000 : ℝ)^2 ≤ γ^2) (ht : γ^2 ≤ (22018 / 1000 : ℝ)^2) :
    (9534 / 10000) / denominatorProduct (evenGrid 12) 13 0 (22018 / 1000) ≤
      (resolventProduct (evenGrid 12) 13 d γ).re := by
  apply phase_shell_bound (r := 12) (k := 13) (K := 9534 / 10000) hd hl ht
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [phaseLoss, Finset.sum_range_succ, evenGrid]

-- Evaluate all rational factors and sums for this window in the kernel.
set_option maxHeartbeats 4000000 in
theorem phase_eight_floor (d γ : ℝ) (hd : |d| < 1 / 2)
    (ht : γ^2 ≤ (22018 / 1000 : ℝ)^2) :
    (9889 / 10000) / denominatorProduct (evenGrid 22) 8 0 (22018 / 1000) ≤
      (resolventProduct (evenGrid 22) 8 d γ).re := by
  obtain ⟨hs,hm,hu⟩ := phase_displacement hd ht (by norm_num)
  let T : ℝ := 22018 / 1000
  let b := fun i => if i = 0 then (1 / 42 : ℝ) else T / ((evenGrid 22 i)^2 + T^2 - 1 / 4)
  apply phase_floor (b := b) ht (by norm_num)
  · norm_num [phaseLoss, b, T, Finset.sum_range_succ, evenGrid]
  · intro i _
    have he : 21 ≤ evenGrid 22 i := by
      dsimp [evenGrid]
      linarith only [Nat.cast_nonneg (α := ℝ) i]
    nlinarith only [hs,he,sq_nonneg γ]
  · intro i _
    apply hm.trans
    by_cases hi : i = 0
    · subst i
      norm_num [b, evenGrid]
      nlinarith only [hs, sq_abs γ, sq_nonneg (|γ| - 21)]
    simp only [b, if_neg hi]
    have he : 23 ≤ evenGrid 22 i := by
      have h : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : 1 ≤ i)
      dsimp [evenGrid]
      linarith only [h]
    have ht' : 0 < T := by norm_num [T]
    have hq : T^2 ≤ (evenGrid 22 i)^2 - 1 / 4 := by
      unfold T
      nlinarith only [he]
    exact phase_ratio_endpoint ht' hs hu hq

-- Evaluate all rational factors and sums for this window in the kernel.
set_option maxHeartbeats 6000000 in
theorem simple_critical_through_22018_div_1000 (ρ : ActualZero)
    (ht : |(ρ : ℂ).im| ≤ 22018 / 1000) :
    zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2 := by
  refine window_step_of_floors (T := 22018 / 1000) (G := 14168 / 1000)
    (C := 91311389 / 62500) (R := 55962221 / 200000)
    (s := 22) (by decide) eight_node_count_bound simple_critical_through_21927_div_1000
    (by norm_num) (by norm_num) ?_ ?_ phase_thirteen_floor phase_eight_floor
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ρ ht
  all_goals norm_num [denominatorProduct, Finset.prod_range_succ, evenGrid]

theorem checkedBelow_phase : CheckedBelow (22018 / 1000) := by
  intro z hz hi hu
  exact (simple_critical_through_22018_div_1000 ⟨z,hz⟩
    (show |z.im| ≤ _ by rw [abs_of_pos hi]; exact hu.le)).2

theorem prime_band_through_242 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ 242 → |sampled runReading n - 1 / 2| < δ :=
  band_of_checked (by norm_num) checkedBelow_phase (J := 242) (by norm_num) hδ

#print axioms simple_critical_through_22018_div_1000
#print axioms prime_band_through_242

-- Evaluate all rational factors and sums for this window in the kernel.
set_option maxHeartbeats 6000000 in
theorem phase_thirteen_floor_243 (d γ : ℝ) (hd : |d| < 1 / 2)
    (hl : (21927 / 1000 : ℝ)^2 ≤ γ^2) (ht : γ^2 ≤ (22063 / 1000 : ℝ)^2) :
    (9532 / 10000) / denominatorProduct (evenGrid 12) 13 0 (22063 / 1000) ≤
      (resolventProduct (evenGrid 12) 13 d γ).re := by
  apply phase_shell_bound (r := 12) (k := 13) (K := 9532 / 10000) hd hl ht
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [phaseLoss, Finset.sum_range_succ, evenGrid]

-- Evaluate all rational factors and sums for this window in the kernel.
set_option maxHeartbeats 4000000 in
theorem phase_eleven_floor (d γ : ℝ) (hd : |d| < 1 / 2)
    (ht : γ^2 ≤ (22063 / 1000 : ℝ)^2) :
    (9884 / 10000) / denominatorProduct (evenGrid 26) 11 0 (22063 / 1000) ≤
      (resolventProduct (evenGrid 26) 11 d γ).re := by
  obtain ⟨hs,hm,hu⟩ := phase_displacement hd ht (by norm_num)
  let T : ℝ := 22063 / 1000
  let b := fun i => T / ((evenGrid 26 i)^2 + T^2 - 1 / 4)
  apply phase_floor (b := b) ht (by norm_num)
  · norm_num [phaseLoss, b, T, Finset.sum_range_succ, evenGrid]
  · intro i _
    have he : 21 ≤ evenGrid 26 i := by
      dsimp [evenGrid]
      linarith only [Nat.cast_nonneg (α := ℝ) i]
    nlinarith only [hs,he,sq_nonneg γ]
  · intro i _
    apply hm.trans
    have he : 25 ≤ evenGrid 26 i := by
      dsimp [evenGrid]
      linarith only [Nat.cast_nonneg (α := ℝ) i]
    have ht' : 0 < T := by norm_num [T]
    have hq : T^2 ≤ (evenGrid 26 i)^2 - 1 / 4 := by
      unfold T
      nlinarith only [he]
    exact phase_ratio_endpoint ht' hs hu hq

-- Evaluate all rational factors and sums for this window in the kernel.
set_option maxHeartbeats 6000000 in
theorem simple_critical_through_22063_div_1000 (ρ : ActualZero)
    (ht : |(ρ : ℂ).im| ≤ 22063 / 1000) :
    zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2 := by
  refine window_step_of_floors (T := 22063 / 1000) (G := 14173 / 1000)
    (C := 1461123929 / 1000000) (R := 1398347 / 5000)
    (s := 26) (by decide) eleven_node_count_bound simple_critical_through_21927_div_1000
    (by norm_num) (by norm_num) ?_ ?_ phase_thirteen_floor_243 phase_eleven_floor
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ρ ht
  all_goals norm_num [denominatorProduct, Finset.prod_range_succ, evenGrid]

theorem checkedBelow_eleven : CheckedBelow (22063 / 1000) := by
  intro z hz hi hu
  exact (simple_critical_through_22063_div_1000 ⟨z,hz⟩
    (show |z.im| ≤ _ by rw [abs_of_pos hi]; exact hu.le)).2

theorem prime_band_through_243 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ 243 → |sampled runReading n - 1 / 2| < δ :=
  band_of_checked (by norm_num) checkedBelow_eleven (J := 243) (by norm_num) hδ

#print axioms simple_critical_through_22063_div_1000
#print axioms prime_band_through_243

-- Evaluate all rational factors and sums for this window in the kernel.
set_option maxHeartbeats 6000000 in
theorem phase_thirteen_floor_244 (d γ : ℝ) (hd : |d| < 1 / 2)
    (hl : (21927 / 1000 : ℝ)^2 ≤ γ^2) (ht : γ^2 ≤ (22108 / 1000 : ℝ)^2) :
    (9530 / 10000) / denominatorProduct (evenGrid 12) 13 0 (22108 / 1000) ≤
      (resolventProduct (evenGrid 12) 13 d γ).re := by
  apply phase_shell_bound (r := 12) (k := 13) (K := 9530 / 10000) hd hl ht
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [phaseLoss, Finset.sum_range_succ, evenGrid]

-- Evaluate all rational factors and sums for this window in the kernel.
set_option maxHeartbeats 8000000 in
theorem phase_fifteen_floor (d γ : ℝ) (hd : |d| < 1 / 2)
    (ht : γ^2 ≤ (22108 / 1000 : ℝ)^2) :
    (9897 / 10000) / denominatorProduct (evenGrid 32) 15 0 (22108 / 1000) ≤
      (resolventProduct (evenGrid 32) 15 d γ).re := by
  apply phase_count_grid_bound (k := 15) (K := 9897 / 10000) hd ht (by norm_num) (by norm_num)
    (by norm_num)
  norm_num [phaseLoss, Finset.sum_range_succ, evenGrid]

-- Evaluate all rational factors and sums for this window in the kernel.
set_option maxHeartbeats 6000000 in
theorem simple_critical_through_22108_div_1000 (ρ : ActualZero)
    (ht : |(ρ : ℂ).im| ≤ 22108 / 1000) :
    zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2 := by
  refine window_step_of_floors (T := 22108 / 1000) (G := 14177 / 1000)
    (C := 1461237329 / 1000000) (R := 69889 / 250)
    (s := 32) (by decide) fifteen_node_count_bound simple_critical_through_21927_div_1000
    (by norm_num) (by norm_num) ?_ ?_ phase_thirteen_floor_244 phase_fifteen_floor
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ρ ht
  all_goals norm_num [denominatorProduct, Finset.prod_range_succ, evenGrid]

theorem checkedBelow_fifteen : CheckedBelow (22108 / 1000) := by
  intro z hz hi hu
  exact (simple_critical_through_22108_div_1000 ⟨z,hz⟩
    (show |z.im| ≤ _ by rw [abs_of_pos hi]; exact hu.le)).2

theorem prime_band_through_244 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ 244 → |sampled runReading n - 1 / 2| < δ :=
  band_of_checked (by norm_num) checkedBelow_fifteen (J := 244) (by norm_num) hδ

#print axioms simple_critical_through_22108_div_1000
#print axioms prime_band_through_244

-- Evaluate all rational factors and sums for this window in the kernel.
set_option maxHeartbeats 6000000 in
theorem phase_thirteen_floor_245 (d γ : ℝ) (hd : |d| < 1 / 2)
    (hl : (22108 / 1000 : ℝ)^2 ≤ γ^2) (ht : γ^2 ≤ (22153 / 1000 : ℝ)^2) :
    (9537 / 10000) / denominatorProduct (evenGrid 12) 13 0 (22153 / 1000) ≤
      (resolventProduct (evenGrid 12) 13 d γ).re := by
  apply phase_shell_bound (r := 12) (k := 13) (K := 9537 / 10000) hd hl ht
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [phaseLoss, Finset.sum_range_succ, evenGrid]

-- Evaluate all rational factors and sums for this window in the kernel.
set_option maxHeartbeats 8000000 in
theorem phase_fifteen_floor_245 (d γ : ℝ) (hd : |d| < 1 / 2)
    (ht : γ^2 ≤ (22153 / 1000 : ℝ)^2) :
    (98969 / 100000) / denominatorProduct (evenGrid 32) 15 0 (22153 / 1000) ≤
      (resolventProduct (evenGrid 32) 15 d γ).re := by
  apply phase_count_grid_bound (k := 15) (K := 98969 / 100000) hd ht (by norm_num) (by norm_num)
    (by norm_num)
  norm_num [phaseLoss, Finset.sum_range_succ, evenGrid]

-- Evaluate all rational factors and sums for this window in the kernel.
set_option maxHeartbeats 6000000 in
theorem simple_critical_through_22153_div_1000 (ρ : ActualZero)
    (ht : |(ρ : ℂ).im| ≤ 22153 / 1000) :
    zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2 := by
  refine window_step_of_signed_bound (r := 12) (m := 11) (X := 1260) (by decide)
    (by norm_num [evenGrid]) (T := 22153 / 1000) (G := 141614 / 10000)
    (C := 36519881249 / 25000000) (R := 7199210351 / 25000000)
    (s := 32) (by decide) fifteen_node_count_bound simple_critical_through_22108_div_1000
    (by norm_num) (by norm_num) ?_ ?_ phase_thirteen_floor_245 phase_fifteen_floor_245
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ => thirteen_signed_residual.trans_le ?_) ?_ ρ ht
  all_goals norm_num [denominatorProduct, Finset.prod_range_succ, evenGrid]

theorem checkedBelow_signed_residual : CheckedBelow (22153 / 1000) := by
  intro z hz hi hu
  exact (simple_critical_through_22153_div_1000 ⟨z,hz⟩
    (show |z.im| ≤ _ by rw [abs_of_pos hi]; exact hu.le)).2

theorem prime_band_through_245 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ 245 → |sampled runReading n - 1 / 2| < δ :=
  band_of_checked (by norm_num) checkedBelow_signed_residual (J := 245) (by norm_num) hδ

#print axioms simple_critical_through_22153_div_1000
#print axioms prime_band_through_245

-- Evaluate all rational factors and sums for this window in the kernel.
set_option maxHeartbeats 6000000 in
theorem phase_thirteen_floor_246 (d γ : ℝ) (hd : |d| < 1 / 2)
    (hl : (22153 / 1000 : ℝ)^2 ≤ γ^2) (ht : γ^2 ≤ (22198 / 1000 : ℝ)^2) :
    (9724 / 10000) / denominatorProduct (evenGrid 18) 13 0 (22198 / 1000) ≤
      (resolventProduct (evenGrid 18) 13 d γ).re := by
  apply phase_shell_bound (r := 18) (k := 13) (K := 9724 / 10000) hd hl ht
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [phaseLoss, Finset.sum_range_succ, evenGrid]

-- Evaluate all rational factors and sums for this window in the kernel.
set_option maxHeartbeats 8000000 in
theorem phase_fifteen_floor_246 (d γ : ℝ) (hd : |d| < 1 / 2)
    (ht : γ^2 ≤ (22198 / 1000 : ℝ)^2) :
    (98967 / 100000) / denominatorProduct (evenGrid 32) 15 0 (22198 / 1000) ≤
      (resolventProduct (evenGrid 32) 15 d γ).re := by
  apply phase_count_grid_bound (k := 15) (K := 98967 / 100000) hd ht (by norm_num) (by norm_num)
    (by norm_num)
  norm_num [phaseLoss, Finset.sum_range_succ, evenGrid]

-- Evaluate all rational factors and sums for this window in the kernel.
set_option maxHeartbeats 6000000 in
theorem simple_critical_through_22198_div_1000 (ρ : ActualZero)
    (ht : |(ρ : ℂ).im| ≤ 22198 / 1000) :
    zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2 := by
  refine window_step_of_signed_bound (r := 18) (m := 11) (X := 1722) (by decide)
    (by norm_num [evenGrid]) (T := 22198 / 1000) (G := 14144 / 1000)
    (C := 120143921 / 62500) (R := 290452673 / 1000000)
    (s := 32) (by decide) fifteen_node_count_bound simple_critical_through_22153_div_1000
    (by norm_num) (by norm_num) ?_ ?_ phase_thirteen_floor_246 phase_fifteen_floor_246
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ => shifted_signed_residual.trans_le ?_) ?_ ρ ht
  all_goals norm_num [denominatorProduct, Finset.prod_range_succ, evenGrid]

theorem checkedBelow_shifted_residual : CheckedBelow (22198 / 1000) := by
  intro z hz hi hu
  exact (simple_critical_through_22198_div_1000 ⟨z,hz⟩
    (show |z.im| ≤ _ by rw [abs_of_pos hi]; exact hu.le)).2

theorem prime_band_through_246 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ 246 → |sampled runReading n - 1 / 2| < δ :=
  band_of_checked (by norm_num) checkedBelow_shifted_residual (J := 246) (by norm_num) hδ

#print axioms simple_critical_through_22198_div_1000
#print axioms prime_band_through_246

set_option maxHeartbeats 9000000 in
theorem phase_fifteen_shell_247 (d γ : ℝ) (hd : |d| < 1 / 2)
    (hl : (22198 / 1000 : ℝ)^2 ≤ γ^2) (ht : γ^2 ≤ (22243 / 1000 : ℝ)^2) :
    (97721 / 100000) / denominatorProduct (evenGrid 22) 15 0 (22243 / 1000) ≤
      (resolventProduct (evenGrid 22) 15 d γ).re := by
  apply phase_shell_bound (r := 22) (k := 15) (K := 97721 / 100000) hd hl ht
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [phaseLoss, Finset.sum_range_succ, evenGrid]

set_option maxHeartbeats 8000000 in
theorem phase_fifteen_floor_247 (d γ : ℝ) (hd : |d| < 1 / 2)
    (ht : γ^2 ≤ (22243 / 1000 : ℝ)^2) :
    (98965 / 100000) / denominatorProduct (evenGrid 32) 15 0 (22243 / 1000) ≤
      (resolventProduct (evenGrid 32) 15 d γ).re := by
  apply phase_count_grid_bound (k := 15) (K := 98965 / 100000) hd ht (by norm_num) (by norm_num)
    (by norm_num)
  norm_num [phaseLoss, Finset.sum_range_succ, evenGrid]

set_option maxHeartbeats 9000000 in
theorem simple_critical_through_22243_div_1000 (ρ : ActualZero)
    (ht : |(ρ : ℂ).im| ≤ 22243 / 1000) :
    zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2 := by
  refine window_step_of_signed_bound (r := 22) (m := 13) (X := 2450) (by decide)
    (by norm_num [evenGrid]) (T := 22243 / 1000) (G := 14127 / 1000)
    (C := 2649822129 / 1000000) (R := 11717163 / 40000)
    (s := 32) (by decide) fifteen_node_count_bound simple_critical_through_22198_div_1000
    (by norm_num) (by norm_num) ?_ ?_ phase_fifteen_shell_247 phase_fifteen_floor_247
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ => fifteen_signed_residual.trans_le ?_) ?_ ρ ht
  all_goals norm_num [denominatorProduct, Finset.prod_range_succ, evenGrid]

theorem checkedBelow_fifteen_residual : CheckedBelow (22243 / 1000) := by
  intro z hz hi hu
  exact (simple_critical_through_22243_div_1000 ⟨z,hz⟩
    (show |z.im| ≤ _ by rw [abs_of_pos hi]; exact hu.le)).2

theorem prime_band_through_247 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ 247 → |sampled runReading n - 1 / 2| < δ :=
  band_of_checked (by norm_num) checkedBelow_fifteen_residual (J := 247) (by norm_num) hδ

#print axioms simple_critical_through_22243_div_1000
#print axioms prime_band_through_247

set_option maxHeartbeats 15000000 in
theorem phase_eighteen_shell_248 (d γ : ℝ) (hd : |d| < 1 / 2)
    (hl : (22243 / 1000 : ℝ)^2 ≤ γ^2) (ht : γ^2 ≤ (22288 / 1000 : ℝ)^2) :
    (19537 / 20000) / denominatorProduct (evenGrid 24) 18 0 (22288 / 1000) ≤
      (resolventProduct (evenGrid 24) 18 d γ).re := by
  apply phase_shell_bound (r := 24) (k := 18) (K := 19537 / 20000) hd hl ht
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [phaseLoss, Finset.sum_range_succ, evenGrid]

set_option maxHeartbeats 15000000 in
theorem phase_nineteen_floor_248 (d γ : ℝ) (hd : |d| < 1 / 2)
    (ht : γ^2 ≤ (22288 / 1000 : ℝ)^2) :
    (98673 / 100000) / denominatorProduct (evenGrid 32) 19 0 (22288 / 1000) ≤
      (resolventProduct (evenGrid 32) 19 d γ).re := by
  apply phase_count_grid_bound (k := 19) (K := 98673 / 100000) hd ht (by norm_num) (by norm_num)
    (by norm_num)
  norm_num [phaseLoss, Finset.sum_range_succ, evenGrid]

set_option maxHeartbeats 15000000 in
theorem simple_critical_through_22288_div_1000 (ρ : ActualZero)
    (ht : |(ρ : ℂ).im| ≤ 22288 / 1000) :
    zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2 := by
  refine window_step_of_signed_bound (r := 24) (m := 16) (X := 3306) (by decide)
    (by norm_num [evenGrid]) (T := 22288 / 1000) (G := 141287 / 10000)
    (C := 350587016369 / 100000000) (R := 29488088531 / 100000000)
    (s := 32) (by decide) nineteen_node_count_bound simple_critical_through_22243_div_1000
    (by norm_num) (by norm_num) ?_ ?_ phase_eighteen_shell_248 phase_nineteen_floor_248
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ => eighteen_signed_residual.trans_le ?_) ?_ ρ ht
  all_goals norm_num [denominatorProduct, Finset.prod_range_succ, evenGrid]

theorem checkedBelow_eighteen_residual : CheckedBelow (22288 / 1000) := by
  intro z hz hi hu
  exact (simple_critical_through_22288_div_1000 ⟨z,hz⟩
    (show |z.im| ≤ _ by rw [abs_of_pos hi]; exact hu.le)).2

theorem prime_band_through_248 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ 248 → |sampled runReading n - 1 / 2| < δ :=
  band_of_checked (by norm_num) checkedBelow_eighteen_residual (J := 248) (by norm_num) hδ

#print axioms simple_critical_through_22288_div_1000
#print axioms prime_band_through_248

set_option maxHeartbeats 24000000 in
/-- At the outer shell the imaginary part recovers enough to take 295.39
as the coefficient of the reciprocal denominator. -/
theorem signed_shell_249 (d γ : ℝ) (hd : |d| < 1/2)
    (hl : (22288 / 1000 : ℝ)^2 ≤ γ^2) (ht : γ^2 ≤ (22333 / 1000 : ℝ)^2) :
    (29539 / 100) / denominatorProduct (evenGrid 28) 22 0 (22333 / 1000) ≤
      (resolventProduct (evenGrid 28) 21 d γ).re -
      (502955945329 / 100000000) * (resolventProduct (evenGrid 28) 22 d γ).re := by
  rw [show (502955945329 / 100000000 : ℝ) =
    (evenGrid 28 21)^2 + (141177 / 10000)^2 by norm_num [evenGrid]]
  apply phase_residual_gain (n := 21) (S := 8807 / 1000000) (K := 19591 / 20000)
    (evenGrid_separated (s := 28) (by decide) 22) hd hl ht
  all_goals norm_num [phaseLoss, Finset.sum_range_succ, evenGrid]

set_option maxHeartbeats 20000000 in
theorem phase_twentyone_floor_249 (d γ : ℝ) (hd : |d| < 1 / 2)
    (ht : γ^2 ≤ (22333 / 1000 : ℝ)^2) :
    (19707 / 20000) / denominatorProduct (evenGrid 32) 21 0 (22333 / 1000) ≤
      (resolventProduct (evenGrid 32) 21 d γ).re := by
  apply phase_count_grid_bound (k := 21) (K := 19707 / 20000) hd ht (by norm_num)
    (by norm_num) (by norm_num)
  norm_num [phaseLoss, Finset.sum_range_succ, evenGrid]

set_option maxHeartbeats 24000000 in
theorem simple_critical_through_22333_div_1000 (ρ : ActualZero)
    (ht : |(ρ : ℂ).im| ≤ 22333 / 1000) :
    zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2 := by
  refine window_step_of_exclusion (s := 32) (n := 20) (G := 141177 / 10000)
    (T := 22333 / 1000) (by decide) twentyone_node_count_bound
    simple_critical_through_22288_div_1000 (by norm_num) (by norm_num) ?_
    phase_twentyone_floor_249 (by norm_num) ?_ ?_ ρ ht
  · norm_num [denominatorProduct, Finset.prod_range_succ, evenGrid]
  · norm_num [denominatorProduct, Finset.prod_range_succ, evenGrid]
  intro w h hu hp hbad hall
  have hsmall : evenDifference 28 20 - (502955945329 / 100000000) * evenDifference 28 21 <
      4 * ((29539 / 100) / denominatorProduct (evenGrid 28) 22 0 (22333 / 1000)) := by
    apply twentytwo_signed_residual.trans_le
    norm_num [denominatorProduct, Finset.prod_range_succ, evenGrid]
  apply hsmall.not_ge
  refine fourfold_residual_of_floor (r := 28) (m := 20) (by decide) hu hp hbad ?_
    (residual_quarter (r := 28) (m := 20) (X := 4830) (G := 141177/10000)
      (C := 502955945329/100000000) (by decide)
      (by norm_num [evenGrid]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hall) ?_
  · norm_num [denominatorProduct, Finset.prod_range_succ, evenGrid]
  intro z hz
  have hlo := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 22288/1000) (h.trans_eq hz.symm).le 2
  have hup := pow_le_pow_left₀ (abs_nonneg _) (hz.trans_le hu) 2
  rw [sq_abs] at hlo hup
  have hd : |(z : ℂ).re - 1/2| < 1/2 :=
    abs_lt.mpr ⟨by linarith [z.property.2.1], by linarith [z.property.2.2]⟩
  have hz' := mul_le_mul_of_nonneg_left (signed_shell_249 _ _ hd hlo hup)
    (Nat.cast_nonneg (α := ℝ) (zeroMult (z : ℂ)))
  rw [mul_sub, mul_left_comm _ (502955945329 / 100000000 : ℝ)] at hz'
  exact hz'

theorem checkedBelow_imaginary_gain : CheckedBelow (22333 / 1000) := by
  intro z hz hi hu
  exact (simple_critical_through_22333_div_1000 ⟨z,hz⟩
    (show |z.im| ≤ _ by rw [abs_of_pos hi]; exact hu.le)).2

theorem prime_band_through_249 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ 249 → |sampled runReading n - 1 / 2| < δ :=
  band_of_checked (by norm_num) checkedBelow_imaginary_gain (J := 249) (by norm_num) hδ

#print axioms simple_critical_through_22333_div_1000
#print axioms prime_band_through_249

set_option maxHeartbeats 24000000 in
/-- Compensate the change in the signed numerator by the denominator gain. -/
theorem signed_shell_250 (d γ : ℝ) (hd : |d| < 1/2)
    (hl : (22333 / 1000 : ℝ)^2 ≤ γ^2) (ht : γ^2 ≤ (22378 / 1000 : ℝ)^2) :
    (2989 / 10) / denominatorProduct (evenGrid 28) 24 0 (22378 / 1000) ≤
      (resolventProduct (evenGrid 28) 23 d γ).re -
      (560163287209 / 100000000) * (resolventProduct (evenGrid 28) 24 d γ).re := by
  rw [show (560163287209 / 100000000 : ℝ) =
    (evenGrid 28 23)^2 + (141203 / 10000)^2 by norm_num [evenGrid]]
  apply phase_residual_endpoint (n := 23) (S := 9146 / 1000000) (K := 97793 / 100000)
    (evenGrid_separated (s := 28) (by decide) 24) hd hl ht
  all_goals norm_num [phaseLoss, Finset.sum_range_succ, evenGrid]

set_option maxHeartbeats 20000000 in
theorem phase_seventeen_floor_250 (d γ : ℝ) (hd : |d| < 1 / 2)
    (ht : γ^2 ≤ (22378 / 1000 : ℝ)^2) :
    (93982 / 100000) / denominatorProduct (evenGrid 14) 17 0 (22378 / 1000) ≤
      (resolventProduct (evenGrid 14) 17 d γ).re := by
  refine phase_floor_all_heights (q := evenGrid 14) (n := 17) (K := 93982 / 100000)
    ?_ hd ht (by norm_num) ?_
  · intro i _
    unfold evenGrid
    linarith only [Nat.cast_nonneg (α := ℝ) i]
  norm_num [phaseLoss, Finset.sum_range_succ, evenGrid]

set_option maxHeartbeats 24000000 in
theorem simple_critical_through_22378_div_1000 (ρ : ActualZero)
    (ht : |(ρ : ℂ).im| ≤ 22378 / 1000) :
    zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2 := by
  refine window_step_of_exclusion (s := 14) (n := 16) (G := 141203 / 10000)
    (T := 22378 / 1000) (by decide) seventeen_node_count_bound
    simple_critical_through_22333_div_1000 (by norm_num) (by norm_num) ?_
    phase_seventeen_floor_250 (by norm_num) ?_ ?_ ρ ht
  · norm_num [denominatorProduct, Finset.prod_range_succ, evenGrid]
  · norm_num [denominatorProduct, Finset.prod_range_succ, evenGrid]
  intro w h hu hp hbad hall
  have hsmall : evenDifference 28 22 - (560163287209 / 100000000) * evenDifference 28 23 <
      4 * ((2989 / 10) / denominatorProduct (evenGrid 28) 24 0 (22378 / 1000)) := by
    apply twentyfour_signed_residual.trans_le
    norm_num [denominatorProduct, Finset.prod_range_succ, evenGrid]
  apply hsmall.not_ge
  refine fourfold_residual_of_floor (r := 28) (m := 22) (by decide) hu hp hbad ?_
    (residual_quarter (r := 28) (m := 22) (X := 5402) (G := 141203/10000)
      (C := 560163287209/100000000) (by decide)
      (by norm_num [evenGrid]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hall) ?_
  · norm_num [denominatorProduct, Finset.prod_range_succ, evenGrid]
  intro z hz
  have hlo := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 22333/1000) (h.trans_eq hz.symm).le 2
  have hup := pow_le_pow_left₀ (abs_nonneg _) (hz.trans_le hu) 2
  rw [sq_abs] at hlo hup
  have hd : |(z : ℂ).re - 1/2| < 1/2 :=
    abs_lt.mpr ⟨by linarith [z.property.2.1], by linarith [z.property.2.2]⟩
  have hz' := mul_le_mul_of_nonneg_left (signed_shell_250 _ _ hd hlo hup)
    (Nat.cast_nonneg (α := ℝ) (zeroMult (z : ℂ)))
  rw [mul_sub, mul_left_comm _ (560163287209 / 100000000 : ℝ)] at hz'
  exact hz'

theorem checkedBelow_endpoint_gain : CheckedBelow (22378 / 1000) := by
  intro z hz hi hu
  exact (simple_critical_through_22378_div_1000 ⟨z,hz⟩
    (show |z.im| ≤ _ by rw [abs_of_pos hi]; exact hu.le)).2

theorem prime_band_through_250 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ 250 → |sampled runReading n - 1 / 2| < δ :=
  band_of_checked (by norm_num) checkedBelow_endpoint_gain (J := 250) (by norm_num) hδ

#print axioms simple_critical_through_22378_div_1000
#print axioms prime_band_through_250

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
/-- Endpoint comparison on the 38-node grid in the next shell. -/
theorem signed_shell_251 (d γ : ℝ) (hd : |d| < 1/2)
    (hl : (22378 / 1000 : ℝ)^2 ≤ γ^2) (ht : γ^2 ≤ (22423 / 1000 : ℝ)^2) :
    (15061 / 50) / denominatorProduct (evenGrid 34) 38 0 (22423 / 1000) ≤
      (resolventProduct (evenGrid 34) 37 d γ).re -
      (9184099213 / 781250) * (resolventProduct (evenGrid 34) 38 d γ).re := by
  rw [show (9184099213 / 781250 : ℝ) =
    (evenGrid 34 37)^2 + (141208 / 10000)^2 by norm_num [evenGrid]]
  apply phase_residual_endpoint (n := 37) (S := 17841 / 2000000) (K := 489617 / 500000)
    (evenGrid_separated (s := 34) (by decide) 38) hd hl ht
  all_goals norm_num [phaseLoss, Finset.sum_range_succ, evenGrid]

set_option maxHeartbeats 20000000 in
theorem phase_twentyone_floor_251 (d γ : ℝ) (hd : |d| < 1 / 2)
    (ht : γ^2 ≤ (22423 / 1000 : ℝ)^2) :
    (115671 / 125000) / denominatorProduct (evenGrid 14) 21 0 (22423 / 1000) ≤
      (resolventProduct (evenGrid 14) 21 d γ).re := by
  refine phase_floor_all_heights (q := evenGrid 14) (n := 21) (K := 115671 / 125000)
    ?_ hd ht (by norm_num) ?_
  · intro i _
    unfold evenGrid
    linarith only [Nat.cast_nonneg (α := ℝ) i]
  norm_num [phaseLoss, Finset.sum_range_succ, evenGrid]

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 8192 in
theorem simple_critical_through_22423_div_1000 (ρ : ActualZero)
    (ht : |(ρ : ℂ).im| ≤ 22423 / 1000) :
    zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2 := by
  refine window_step_of_exclusion (s := 14) (n := 20) (G := 141208 / 10000)
    (T := 22423 / 1000) (by decide) twentyone_low_count_bound
    simple_critical_through_22378_div_1000 (by norm_num) (by norm_num) ?_
    phase_twentyone_floor_251 (by norm_num) ?_ ?_ ρ ht
  · norm_num [denominatorProduct, Finset.prod_range_succ, evenGrid]
  · norm_num [denominatorProduct, Finset.prod_range_succ, evenGrid]
  intro w h hu hp hbad hall
  have hsmall : evenDifference 34 36 - (9184099213 / 781250) * evenDifference 34 37 <
      4 * ((15061 / 50) / denominatorProduct (evenGrid 34) 38 0 (22423 / 1000)) := by
    apply thirtyeight_signed_residual.trans_le
    norm_num [denominatorProduct, Finset.prod_range_succ, evenGrid]
  apply hsmall.not_ge
  refine fourfold_residual_of_floor (r := 34) (m := 36) (by decide) hu hp hbad ?_
    (residual_quarter (r := 34) (m := 36) (X := 11556) (G := 141208/10000)
      (C := 9184099213 / 781250) (by decide)
      (by norm_num [evenGrid]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hall) ?_
  · norm_num [denominatorProduct, Finset.prod_range_succ, evenGrid]
  intro z hz
  have hlo := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 22378/1000) (h.trans_eq hz.symm).le 2
  have hup := pow_le_pow_left₀ (abs_nonneg _) (hz.trans_le hu) 2
  rw [sq_abs] at hlo hup
  have hd : |(z : ℂ).re - 1/2| < 1/2 :=
    abs_lt.mpr ⟨by linarith [z.property.2.1], by linarith [z.property.2.2]⟩
  have hz' := mul_le_mul_of_nonneg_left (signed_shell_251 _ _ hd hlo hup)
    (Nat.cast_nonneg (α := ℝ) (zeroMult (z : ℂ)))
  rw [mul_sub, mul_left_comm _ (9184099213 / 781250 : ℝ)] at hz'
  exact hz'

theorem checkedBelow_thirtyeight : CheckedBelow (22423 / 1000) := by
  intro z hz hi hu
  exact (simple_critical_through_22423_div_1000 ⟨z,hz⟩
    (show |z.im| ≤ _ by rw [abs_of_pos hi]; exact hu.le)).2

theorem prime_band_through_251 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ 251 → |sampled runReading n - 1 / 2| < δ :=
  band_of_checked (by norm_num) checkedBelow_thirtyeight (J := 251) (by norm_num) hδ

#print axioms simple_critical_through_22423_div_1000
#print axioms prime_band_through_251

#print axioms shifted_thirteen_residual
#print axioms shifted_window_step
#print axioms simple_critical_through_21927_div_1000
#print axioms prime_band_through_240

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

#print axioms shifted_seven_budget
#print axioms simple_critical_through_2175_div_100
#print axioms prime_band_through_236
#print axioms fourfold_residual_lower
#print axioms simple_critical_through_2133_div_100
#print axioms prime_band_through_227
#print axioms prime_rise_spacing_227
#print axioms paired_residual_lower
#print axioms prime_rise_spacing
#print axioms simple_critical_through_2109_div_100
#print axioms prime_band_through_222
end RiemannResearch.Analysis.PrimeRuns
