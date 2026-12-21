import RiemannResearch.RH.ParetoGramDoubling
import RiemannResearch.Analysis.RunEdgeHeight
import RiemannResearch.Analysis.RunResidualWindow
import RiemannResearch.Analysis.XiEdgeCount
import RiemannResearch.Analysis.XiEdgeResidual
import RiemannResearch.Analysis.XiEvenGridLayers
import RiemannResearch.Analysis.InterlacedXiKernels
import RiemannResearch.Analysis.PrimeXiResolventReadings
import RiemannResearch.Analysis.XiPrimeDividedCount
import RiemannResearch.Analysis.XiFirstOrdinateCertificate
import RiemannResearch.Analysis.FirstOrdinateHeightBudget
import RiemannResearch.Analysis.SplitXiPrimeHeightBudget
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Tactic.FieldSimp

/-!
# A prime-reading certificate for the factor-three inequality

Source: the question about the volume of the Pareto doubling exception.
This reuses the exact signed residual and count estimates from XiEdgeResidual
and XiEdgeCount. On the line the residual has numerator γ² − G². A product
estimate retains its increase across the shell while charging the increasing
denominator. Only the first 22.467 units of height use RunEdgeHeight.
-/

noncomputable section
open Filter MeasureTheory Zeta23 Zeta23.XiPrime
open scoped Topology
namespace RiemannResearch.RH.Pareto.GramTransport
open RiemannResearch.Analysis PrimeRuns RealXiPrimeCountBudget
open ActualZeroOrdinate ActualZeroHorizontalEnergy InterlacedXiKernels
open XiFirstOrdinateCertificate XiPrimeDividedDifferences XiSixPrimeBudget
open XiEvenGridCertificate FirstOrdinateHeightBudget SplitXiPrimeHeightBudget

private theorem one_add_sum_le {f : ℕ → ℝ} (s : Finset ℕ)
    (hf : ∀ i, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (add_nonneg zero_le_one (hf i)))
    linarith only [mul_nonneg (hf i) (Finset.sum_nonneg (s := s) (fun j _ => hf j))]

/-- The lower endpoint controls positivity and the upper endpoint supplies
the sharp lower weight. No partition into small subintervals is required. -/
theorem residual_endpoint {q : ℕ → ℝ} {n : ℕ} {G L T y : ℝ}
    (hq : Separated q n) (hG : G ^ 2 ≤ L ^ 2) (hl : L ^ 2 ≤ y ^ 2) (hu : y ^ 2 ≤ T ^ 2)
    (hs : 1 ≤ (L ^ 2 - G ^ 2) * ∑ i ∈ Finset.range n, 1 / (q i ^ 2 + T ^ 2)) :
    (T ^ 2 - G ^ 2) / denominatorProduct q n 0 T ≤
      (y ^ 2 - G ^ 2) / denominatorProduct q n 0 y := by
  let f := fun i => (T ^ 2 - y ^ 2) * (1 / (q i ^ 2 + T ^ 2))
  have hf (i : ℕ) : 0 ≤ f i :=
    mul_nonneg (sub_nonneg.mpr hu) (by positivity)
  have hq' (i : ℕ) (hi : i ∈ Finset.range n) : 0 < q i :=
    lt_of_lt_of_le (by norm_num) (hq.1 i (Finset.mem_range.mp hi))
  have hb : (1 + ∑ i ∈ Finset.range n, f i) * denominatorProduct q n 0 y ≤
      denominatorProduct q n 0 T := by
    apply le_trans (mul_le_mul_of_nonneg_right (one_add_sum_le _ hf)
      (denominator_pos hq (d := 0) (by norm_num) y).le)
    unfold denominatorProduct
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    · intro i _
      exact mul_nonneg (add_nonneg zero_le_one (hf i)) (by positivity)
    intro i hi
    rw [add_zero]
    have hden : 0 < q i ^ 2 + T ^ 2 := add_pos_of_pos_of_nonneg
      (sq_pos_of_pos (hq' i hi)) (sq_nonneg _)
    have hv : f i * (q i ^ 2 + T ^ 2) = T ^ 2 - y ^ 2 := by
      unfold f
      rw [mul_assoc, one_div, inv_mul_cancel₀ hden.ne', mul_one]
    have hle := mul_le_mul_of_nonneg_left (show q i ^ 2 + y ^ 2 ≤ q i ^ 2 + T ^ 2 by linarith)
      (hf i)
    linarith only [hle,hv]
  have hc : T ^ 2 - G ^ 2 ≤ (y ^ 2 - G ^ 2) * (1 + ∑ i ∈ Finset.range n, f i) := by
    have hsum : 0 ≤ ∑ i ∈ Finset.range n, 1 / (q i ^ 2 + T ^ 2) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have he := hs.trans (mul_le_mul_of_nonneg_right
      (show L ^ 2 - G ^ 2 ≤ y ^ 2 - G ^ 2 by linarith) hsum)
    unfold f
    rw [← Finset.mul_sum]
    linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hu)]
  have hy := denominator_pos hq (d := 0) (by norm_num) y
  rw [div_le_div_iff₀ (denominator_pos hq (d := 0) (by norm_num) T) hy]
  exact (mul_le_mul_of_nonneg_right hc hy.le).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (hG.trans hl)))

/-- Charge an occurrence on the critical line its full signed residual. -/
theorem residual_charge (rh : RiemannHypothesis)
    {q : ℕ → ℝ} {n : ℕ} (hq : Separated q (n + 1)) {G L T : ℝ}
    (hG : G ^ 2 ≤ L ^ 2)
    (hs : 1 ≤ (L ^ 2 - G ^ 2) * ∑ i ∈ Finset.range (n + 1), 1 / (q i ^ 2 + T ^ 2))
    (z : ActualZero) (hl : L ^ 2 ≤ (z : ℂ).im ^ 2) (hu : (z : ℂ).im ^ 2 ≤ T ^ 2) :
    (zeroMult (z : ℂ) : ℝ) * ((T ^ 2 - G ^ 2) / denominatorProduct q (n + 1) 0 T) ≤
      zeroProductWeight q n z - ((q n) ^ 2 + G ^ 2) * zeroProductWeight q (n + 1) z := by
  let y := (z : ℂ).im
  have hline := RH_implies_on_line rh z.property
  have he := residual_endpoint hq hG hl hu hs
  have hd : |(0 : ℝ)| < 1 / 2 := by norm_num
  have hlow := (product_sector hq hd y).1
  rw [abs_zero] at hlow
  have hq₀ : 0 < q n :=
    lt_of_lt_of_le (by norm_num) (hq.1 n (Nat.lt_succ_self _))
  have hhi := product_re_upper_step hq hd y
  rw [zero_pow (by decide : 2 ≠ 0), sub_zero, le_div_iff₀ (by positivity)] at hhi
  unfold zeroProductWeight
  rw [hline,sub_self]
  rw [mul_left_comm ((q n) ^ 2 + G ^ 2) (zeroMult (z : ℂ) : ℝ), ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply he.trans
  have hy : 0 ≤ y ^ 2 - G ^ 2 := sub_nonneg.mpr (hG.trans hl)
  have hw := mul_le_mul_of_nonneg_left hlow hy
  rw [mul_one_div] at hw
  change (y ^ 2 - G ^ 2) / _ ≤ (resolventProduct q n 0 y).re -
    ((q n) ^ 2 + G ^ 2) * (resolventProduct q (n + 1) 0 y).re
  linarith only [hw,hhi]

private theorem count_with_small_zero (rh : RiemannHypothesis)
    {T G : ℝ} (ht : 15 ≤ T) (hg : G ≤ 15)
    (he : ∃ z : ActualZero, |(z : ℂ).im| < G)
    (hc : (18090000 : ℝ) / 10 ^ 97 ≤
      2 * (2 * (1 / denominatorProduct (evenGrid 14) 28 0 T) +
         1 / denominatorProduct (evenGrid 14) 28 0 G)) :
    Zeta23.Ncount 0 T ≤ 2 := by
  obtain ⟨z,hz⟩ := he
  have hne : (cutoff |(z : ℂ).im|).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun e =>
    (lt_irrefl _ (abs_im_gt_of_cutoff_empty e z))
  obtain ⟨w, hw⟩ := hne
  obtain ⟨hzero, hpos, hle⟩ := mem_cutoff.mp hw
  have hub := hle.trans hz.le
  let v : ↥(cutoff T) := ⟨w,mem_cutoff.mpr ⟨hzero,hpos,hub.trans (hg.trans ht)⟩⟩
  have hmv : zeroMult v.1 = 1 := (simple_critical_through_22467_div_1000 ⟨w,hzero⟩
    (show |w.im| ≤ _ by rw [abs_of_pos hpos]; linarith)).1
  have hline (i : ↥(cutoff T)) : |i.1.re - 1 / 2| ≤ 0 := by
    rw [RH_implies_on_line rh (mem_cutoff.mp i.property).1,sub_self,abs_zero]
  have hs := evenGrid_separated (s := 14) (by decide) 28
  have hb := prime_count_bound_one_refined (n := 27) hs le_rfl hline v (hline v)
    (show |v.1.im| ≤ G by change |w.im| ≤ G; rw [abs_of_pos hpos]; exact hub)
  rw [← dividedDifference_xi_eq_prime (n := 27) hs,hmv,Nat.cast_one,one_mul] at hb
  have hlt := hb.trans_lt edge_count_twenty_eight
  change 2 * (((Zeta23.Ncount 0 T : ℝ) - 1) *
      (1 / denominatorProduct (evenGrid 14) 28 0 T) +
      1 / denominatorProduct (evenGrid 14) 28 0 G) < 18090000 / 10 ^ 97 at hlt
  by_contra! hn
  have hx : (3 : ℝ) ≤ Zeta23.Ncount 0 T := by exact_mod_cast (show 3 ≤ Zeta23.Ncount 0 T by omega)
  have hp := one_div_pos.mpr (denominator_pos hs (d := 0) (by norm_num) T)
  linarith only [hlt,hc,mul_le_mul_of_nonneg_right hx hp.le]

/- All occurrences through 22.4961 are simple under RH. The two alternatives
use the 28-reading count and the 56-reading signed residual respectively. -/
set_option maxHeartbeats 95000000 in
-- Reducing the exact products and rational sums on the 56-node grid.
set_option maxRecDepth 32768 in
-- The same products have nested rational denominators.
theorem simple_through_224961 (rh : RiemannHypothesis) :
    ∀ ρ ∈ cutoff (224961 / 10000), zeroMult ρ = 1 := by
  intro ρ hρ
  obtain ⟨hz,hp,hT⟩ := mem_cutoff.mp hρ
  let w : ActualZero := ⟨ρ,hz⟩
  have hu : |(w : ℂ).im| ≤ 224961 / 10000 := by
    change |ρ.im| ≤ _
    rwa [abs_of_pos hp]
  by_cases h : |(w : ℂ).im| ≤ 22467 / 1000
  · exact (simple_critical_through_22467_div_1000 w h).1
  by_cases he : ∃ z : ActualZero, |(z : ℂ).im| < 14128 / 1000
  · have hn := count_with_small_zero rh (T := 224961 / 10000) (by norm_num)
      (by norm_num : (14128 : ℝ)/1000 ≤ 15) he
      (by norm_num [denominatorProduct,Finset.prod_range_succ,evenGrid])
    exact (simple_on_line_of_abs_im_le_of_count_le_two (by norm_num)
      (by rw [count_through_fifteen_eq_one]; decide) hn w hu).1
  push Not at he
  by_contra hm
  have hbad : ¬ (zeroMult (w : ℂ) = 1 ∧ (w : ℂ).re = 1/2) := fun h' => hm h'.1
  let T : ℝ := 224961 / 10000
  let G : ℝ := 14128/1000
  let L : ℝ := 22467/1000
  let B := (T ^ 2 - G ^ 2) / denominatorProduct (evenGrid 38) 56 0 T
  have hsmall : evenDifference 38 54 - (1372240649 / 62500) * evenDifference 38 55 <
      4 * B := by
    apply edge_residual_fifty_six.trans_le
    norm_num [B,G,T,denominatorProduct,Finset.prod_range_succ,evenGrid]
  apply hsmall.not_ge
  have hs := evenGrid_separated (s := 38) (by decide) 56
  have hb : 0 ≤ B := div_nonneg (by norm_num [T,G])
    (denominator_pos hs (d := 0) (by norm_num) T).le
  refine fourfold_residual_of_floor (r := 38) (m := 54) (by decide) hu hp hbad hb
    (residual_quarter (r := 38) (m := 54) (X := 21756) (G := 14128/1000)
      (C := 1372240649 / 62500) (by decide)
      (by norm_num [evenGrid]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) he) ?_
  intro z hz'
  have hlo := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 22467/1000)
    ((lt_of_not_ge h).trans_eq hz'.symm).le 2
  have hup := pow_le_pow_left₀ (abs_nonneg _) (hz'.trans_le hu) 2
  rw [sq_abs] at hlo hup
  have hsum : 1 ≤ (L ^ 2 - G ^ 2) * ∑ i ∈ Finset.range 56, 1 / (evenGrid 38 i ^ 2 + T ^ 2) := by
    norm_num [Finset.sum_range_succ,evenGrid,L,T,G]
  rw [show (1372240649 / 62500 : ℝ) = (evenGrid 38 55) ^ 2 + G ^ 2 by norm_num [evenGrid,G]]
  exact residual_charge (n := 55) rh hs (by norm_num [G,L] : G ^ 2 ≤ L ^ 2) hsum z hlo hup

/-- One positive radius works simultaneously for all cutoffs in this range. -/
theorem no_bad_through_224961 (rh : RiemannHypothesis) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ U : ℝ, U ≤ 224961 / 10000 → bad U h = ∅ := by
  have hu := (unique_iff rh _).mpr (simple_through_224961 rh)
  filter_upwards [unique_doubling rh (by norm_num : (2 : ℝ) < 3) hu] with h he
  intro U hU
  apply Set.eq_empty_of_forall_notMem
  exact fun t ht => (he t ⟨ht.1.1,ht.1.2.trans hU⟩).not_gt ht.2

theorem volume_lt_through_214961 (rh : RiemannHypothesis) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ T : ℝ, T ≤ 214961 / 10000 →
      volume (bad (T + 1) h) < ENNReal.ofReal h := by
  filter_upwards [self_mem_nhdsWithin,no_bad_through_224961 rh] with h hp he
  intro T hT
  rw [he _ (by linarith),measure_empty]
  exact ENNReal.ofReal_pos.mpr hp

/-- info: 'RiemannResearch.RH.Pareto.GramTransport.volume_lt_through_214961' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms volume_lt_through_214961

end RiemannResearch.RH.Pareto.GramTransport
