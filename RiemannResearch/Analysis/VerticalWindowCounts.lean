import RiemannResearch.Analysis.VerticalWindowMoments
import RiemannResearch.Analysis.XiCubicSecondReading
import RiemannResearch.Analysis.XiThirdUpperReading
import RiemannResearch.Analysis.XiEdgeCount
import RiemannResearch.Analysis.XiEdgeResidual
import RiemannResearch.Analysis.XiEvenGridZeroWindow
import RiemannResearch.Analysis.XiFirstOrdinateCertificate
import RiemannResearch.Analysis.MontgomeryFixedAnchorFejer
import Mathlib.Tactic.NormNum

/-!
# Three counts from rational xi readings

The 28 - node bound excludes ordinates below 14.12 under RH. The new cubic
44 - node reading forces a second ordinate below 22.1. A 56 - node residual
with a 28 - node alternative excludes any third copy through 22.4961.
The second copy then contributes to a 32 - node bound through 25.83.
No numerical zero tables or analytic location assumptions beyond RH enter.
-/

noncomputable section
open Zeta23
open Zeta23.XiPrime hiding Ncount
namespace RiemannResearch.Analysis.VerticalWindows
open ActualZeroOrdinate ActualZeroHorizontalEnergy RealXiPrimeCountBudget
open InterlacedXiKernels XiEvenGridCertificate XiPrimeDividedDifferences
open XiSixPrimeBudget XiEvenGridZeroWindow XiFirstOrdinateCertificate MontgomeryFixedAnchorFejer

private theorem above_of_count_zero {G : ℝ} (h : Ncount 0 G = 0)
    (z : ActualZero) : G < |z.val.im| :=
  abs_im_gt_of_cutoff_empty (cutoff_empty_of_count_zero h) z

private theorem inv_lo {s n : ℕ} (hs : 1 ≤ s) {y T : ℝ} (hp : 0 < y) (hy : y ≤ T) :
    1 / den s n T ≤ 1 / den s n y :=
  one_div_le_one_div_of_le (den_pos hs n y) (den_mono s n (pow_le_pow_left₀ hp.le hy 2))

private theorem den_even (s n : ℕ) (y : ℝ) : den s n (-y) = den s n y := by
  simp only [den, denominatorProduct, neg_sq]

private theorem inv_row_nonneg {s : ℕ} (hs : 1 ≤ s) (n : ℕ) (z : ActualZero) :
    0 ≤ row (fun y => 1 / den s n y) z :=
  mul_nonneg (Nat.cast_nonneg _) (one_div_pos.mpr (den_pos hs _ _)).le

set_option maxHeartbeats 8000000 in
-- Evaluate the endpoint products over the rational grid exactly.
set_option maxRecDepth 16384 in
-- The product contains nested rational denominators.
theorem zero_through_1412 (rh : RiemannHypothesis) : Ncount 0 (353 / 25) = 0 := by
  let G : ℝ := 353 / 25
  let a := 1 / den 14 28 G
  have hb := band_count (T := G) (a := a) (b := 0) (c := 0)
    (inv_hasSum rh (s := 14) (by decide) 27) (inv_row_nonneg (by decide) _)
    (fun y => by rw [den_even]) le_rfl le_rfl (by
      intro z hz
      simp only [ite_self, add_zero]
      exact inv_lo (by decide) (mem_cutoff.mp hz).2.1 (mem_cutoff.mp hz).2.2)
  have he := hb.trans_lt edge_count_twenty_eight
  have hc : 18090000 / 10 ^ 97 ≤ 2 * a := by
    norm_num [a,G,den,denominatorProduct,Finset.prod_range_succ,evenGrid]
  by_contra hn
  have hN : (1 : ℝ) ≤ Ncount 0 G := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hp : 0 < a := one_div_pos.mpr (den_pos (by decide) _ _)
  linarith only [he,hc,mul_le_mul_of_nonneg_right hN hp.le]

private theorem pos_ordinate (z : ActualZero) :
    ∃ w : ActualZero, w.val.im = |z.val.im| := by
  rcases le_total 0 z.val.im with h|h
  · exact ⟨z,(abs_of_nonneg h).symm⟩
  · refine ⟨oneSubEquiv z, ?_⟩
    rw [oneSub_coe,Complex.sub_im,Complex.one_im,zero_sub,abs_of_nonpos h]

/-- The positive ordinate forced by the signed cubic lies outside
the entire certified first bracket. -/
theorem second_ordinate (rh : RiemannHypothesis) :
    ∃ w : ActualZero, 359 / 25 < w.val.im ∧ w.val.im < 221 / 10 := by
  let A : ℝ := (353 / 25) ^ 2
  let B : ℝ := (359 / 25) ^ 2
  let C : ℝ := (221 / 10) ^ 2
  have hsum := cubic_hasSum rh (s := 20) (by decide) 40
    (A := A) (B := B) (C := C) (r := 4129843 / 125)
    (p := 2360194086432589 / 6250000) (t := 466336084282000941037 / 312500000)
    (by intro x; norm_num [A,B,C,evenGrid]; ring)
  by_contra hn
  apply cubic_negative.not_ge
  rw [← hsum.tsum_eq]
  apply tsum_nonneg
  intro z
  obtain ⟨w,hw⟩ := pos_ordinate z
  have hp := above_of_count_zero (zero_through_1412 rh) z
  have he : z.val.im ^ 2 = w.val.im ^ 2 := by rw [hw,sq_abs]
  have hA : 0 ≤ z.val.im ^ 2 - A := by
    unfold A
    rw [he,hw]
    exact sub_nonneg.mpr (pow_le_pow_left₀ (by norm_num) hp.le 2)
  unfold row cubic
  apply mul_nonneg (Nat.cast_nonneg _)
  apply div_nonneg _ (den_pos (by decide) _ _).le
  rcases le_or_gt w.val.im (359 / 25) with hl|hl
  · have hB : z.val.im ^ 2 - B ≤ 0 := by
      rw [he]; unfold B; nlinarith [show 0 ≤ w.val.im by rw [hw]; exact abs_nonneg _]
    have hC : z.val.im ^ 2 - C ≤ 0 := by unfold C; unfold B at hB; linarith
    exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hA hB) hC
  · have hu : 221 / 10 ≤ w.val.im := le_of_not_gt fun hu => hn ⟨w,hl,hu⟩
    have hB : 0 ≤ z.val.im ^ 2 - B := by rw [he]; unfold B; nlinarith
    have hC : 0 ≤ z.val.im ^ 2 - C := by rw [he]; unfold C; nlinarith
    exact mul_nonneg (mul_nonneg hA hB) hC

theorem two_le_count (rh : RiemannHypothesis) : 2 ≤ Ncount 0 (221 / 10) := by
  classical
  obtain ⟨w,hl,hu⟩ := second_ordinate rh
  obtain ⟨z,hz,_⟩ := unique_first_ordinate
  have hz₀ : z ∈ cutoff 15 := by simp [hz]
  have hz' := cutoff_mono (by norm_num : (15 : ℝ) ≤ 221 / 10) hz₀
  have hw' : w.val ∈ cutoff (221 / 10) :=
    mem_cutoff.mpr ⟨w.property,by linarith,hu.le⟩
  have hne : z ≠ w.val := by
    intro he
    exact (first_lt_359_div_25 hz₀).not_ge (by rw [he]; exact hl.le)
  have hm := Finset.one_lt_card.mpr ⟨z,hz',w.val,hw',hne⟩
  exact le_trans hm (by
    rw [count_eq_sum,Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun _ h => multiplicity_pos h)

/- A lower first ordinate leaves less room in the original 28 readings. -/
set_option maxHeartbeats 18000000 in
-- Evaluate the endpoint products over the rational grid exactly.
set_option maxRecDepth 32768 in
-- The product contains nested rational denominators.
private theorem low_case (rh : RiemannHypothesis)
    (h : 0 < Ncount 0 (14128 / 1000)) :
    Ncount 0 (224961 / 10000) ≤ 2 := by
  let G : ℝ := 14128 / 1000
  let T : ℝ := 224961 / 10000
  let a : ℝ := 1 / den 14 28 T
  let d : ℝ := 1 / den 14 28 G
  have hd : a ≤ d := inv_lo (by decide) (by norm_num [G]) (by norm_num [G,T])
  have hb := band_count (L := G) (U := G) (T := T) (a := a) (b := d - a) (c := 0)
    (inv_hasSum rh (s := 14) (by decide) 27) (inv_row_nonneg (by decide) _)
    (fun y => by rw [den_even]) (by norm_num [G,T]) (by norm_num [G,T]) (by
      intro z hz
      obtain ⟨_,hp,hu⟩ := mem_cutoff.mp hz
      simp only [ite_self, add_zero]
      split_ifs with hg
      · rw [show a + (d - a) = d by ring]
        exact inv_lo (by decide) hp hg
      · rw [add_zero]
        exact inv_lo (by decide) hp hu)
  have he := hb.trans_lt edge_count_twenty_eight
  have hc : 18090000 / 10 ^ 97 ≤ 2 * (2 * a + d) := by
    norm_num [a,d,G,T,den,denominatorProduct,Finset.prod_range_succ,evenGrid]
  by_contra! hn
  have hN : (3 : ℝ) ≤ Ncount 0 T := by
    exact_mod_cast (show 3 ≤ Ncount 0 (224961 / 10000) by omega)
  have hG : (1 : ℝ) ≤ Ncount 0 G := by exact_mod_cast (show 1 ≤ Ncount 0 (14128 / 1000) from h)
  have hp : 0 < a := one_div_pos.mpr (den_pos (by decide) _ _)
  apply he.not_ge
  apply hc.trans
  rw [mul_zero,add_zero]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [show 2 * a + d = 3 * a + 1 * (d - a) by ring]
  exact add_le_add (mul_le_mul_of_nonneg_right hN hp.le)
    (mul_le_mul_of_nonneg_right hG (sub_nonneg.mpr hd))

private theorem lin_nn {s n : ℕ} (hs : 1 ≤ s) {G : ℝ} (hg : 0 ≤ G)
    (h : Ncount 0 G = 0) (z : ActualZero) :
    0 ≤ row (lin s n (G ^ 2)) z := by
  have hy := pow_le_pow_left₀ hg (above_of_count_zero h z).le 2
  rw [sq_abs] at hy
  exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sub_nonneg.mpr hy) (den_pos hs _ _).le)

private theorem lin_even (s n : ℕ) (A y : ℝ) : lin s n A (-y) = lin s n A y := by
  rw [lin,lin,neg_sq,den_even]

private theorem lin_positive {s n : ℕ} (hs : 1 ≤ s) {G T : ℝ} (hg : 0 ≤ G)
    (h : Ncount 0 G = 0) {z : ℂ} (hz : z ∈ cutoff T) : 0 ≤ lin s n (G ^ 2) z.im := by
  have hy := pow_le_pow_left₀ hg (above_of_count_zero h ⟨z,(mem_cutoff.mp hz).1⟩).le 2
  change G ^ 2 ≤ |z.im|^2 at hy
  rw [sq_abs] at hy
  exact div_nonneg (sub_nonneg.mpr hy) (den_pos hs _ _).le

/-- Two nested lower bounds on a positive reading. The second term
retains the extra charge of every earlier occurrence in (L,U]. -/
theorem nested {s n : ℕ} (rh : RiemannHypothesis) (hs : 1 ≤ s)
    {G L U T a b : ℝ} (hg : 0 ≤ G) (hz : Ncount 0 G = 0)
    (hlu : L ≤ U) (hut : U ≤ T)
    (low : ∀ y : ℝ, L < y → y ≤ U → b ≤ lin s (n + 2) (G ^ 2) y)
    (high : ∀ y : ℝ, U < y → y ≤ T → a ≤ lin s (n + 2) (G ^ 2) y) :
    2 * ((Ncount 0 T : ℝ) * a + Ncount 0 U * (b - a) + Ncount 0 L * (-b)) ≤
      evenDifference s n - (evenGrid s (n + 1) ^ 2 + G ^ 2) * evenDifference s (n + 1) := by
  refine band_count (lin_hasSum rh hs n (G ^ 2)) (lin_nn hs hg hz) (lin_even _ _ _)
    (hlu.trans hut) hut ?_
  intro z h
  have ht := (mem_cutoff.mp h).2.2
  by_cases hx : z.im ≤ L
  · rw [if_pos (hx.trans hlu),if_pos hx,show a + (b - a)+ -b = 0 by ring]
    exact lin_positive hs hg hz h
  · rw [if_neg hx, add_zero]
    split_ifs with hu
    · rw [show a + (b - a)=b by ring]
      exact low _ (lt_of_not_ge hx) hu
    · rw [add_zero]
      exact high _ (lt_of_not_ge hu) ht

set_option maxHeartbeats 50000000 in
-- Evaluate the endpoint products over the rational grid exactly.
set_option maxRecDepth 32768 in
-- The product contains nested rational denominators.
private theorem high_case (rh : RiemannHypothesis)
    (h : Ncount 0 (14128 / 1000) = 0) :
    Ncount 0 (224961 / 10000) ≤ 2 := by
  let a : ℝ := (13921000 / 10 ^ 223) / 4
  have hh : ∀ y : ℝ, 83 / 5 < y → y ≤ 224961 / 10000 →
      a ≤ lin 38 56 ((14128 / 1000) ^ 2) y := by
    intro y hl hu
    exact lin_band (L := 83 / 5) (T := 224961 / 10000) (by decide)
      (by norm_num [a]) (pow_le_pow_left₀ (by norm_num) hl.le 2)
      (pow_le_pow_left₀ (by linarith) hu 2) (by norm_num)
      (by norm_num [a,lin,den,denominatorProduct,Finset.prod_range_succ,evenGrid])
      (by norm_num [a,lin,den,denominatorProduct,Finset.prod_range_succ,evenGrid])
  have hb := nested (s := 38) (n := 54) (L := 83 / 5) (U := 83 / 5) (b := a) rh
    (by decide) (by norm_num) h le_rfl (by norm_num)
    (by intro y hy hu; exact False.elim (hy.not_ge hu)) hh
  rw [show evenGrid 38 (54 + 1) ^ 2 + (14128 / 1000) ^ 2 = 1372240649 / 62500 by
    norm_num [evenGrid]] at hb
  have he := hb.trans_lt edge_residual_fifty_six
  by_contra! hn
  have hx : (3 : ℝ) ≤ Ncount 0 (224961 / 10000) := by
    exact_mod_cast (show 3 ≤ Ncount 0 (224961 / 10000) by omega)
  have hl : (Ncount 0 (83 / 5):ℝ) ≤ 1 := by exact_mod_cast count_le_one_through_83_div_5
  unfold a at he
  linarith only [he,hx,hl]

theorem at_most_two (rh : RiemannHypothesis) :
    Ncount 0 (224961 / 10000) ≤ 2 := by
  rcases Nat.eq_zero_or_pos (Ncount 0 (14128 / 1000)) with h|h
  · exact high_case rh h
  · exact low_case rh h

theorem count_second (rh : RiemannHypothesis) :
    Ncount 0 (221 / 10) = 2 ∧ Ncount 0 (224961 / 10000) = 2 := by
  have h1 := two_le_count rh
  have h2 := at_most_two rh
  have h3 := count_mono (by norm_num : (221 : ℝ) / 10 ≤ 224961 / 10000)
  omega

set_option maxHeartbeats 42000000 in
-- Evaluate the endpoint products over the rational grid exactly.
set_option maxRecDepth 32768 in
-- The product contains nested rational denominators.
theorem at_most_three (rh : RiemannHypothesis) :
    Ncount 0 (2583 / 100) ≤ 3 := by
  let M : ℝ := (58197 / 10 ^ 122) / 2
  let a := M * (2609 / 10000)
  let b := M * (4788 / 10000)
  have low : ∀ y : ℝ, 83 / 5 < y → y ≤ 221 / 10 → b ≤ lin 44 32 ((353 / 25) ^ 2) y := by
    intro y hl hu
    exact lin_band (L := 83 / 5) (T := 221 / 10) (by decide)
      (by norm_num [b,M]) (pow_le_pow_left₀ (by norm_num) hl.le 2)
      (pow_le_pow_left₀ (by linarith) hu 2) (by norm_num)
      (by norm_num [b,M,lin,den,denominatorProduct,Finset.prod_range_succ,evenGrid])
      (by norm_num [b,M,lin,den,denominatorProduct,Finset.prod_range_succ,evenGrid])
  have high : ∀ y : ℝ, 221 / 10 < y → y ≤ 2583 / 100 → a ≤ lin 44 32 ((353 / 25) ^ 2) y := by
    intro y hl hu
    exact lin_band (L := 221 / 10) (T := 2583 / 100) (by decide)
      (by norm_num [a,M]) (pow_le_pow_left₀ (by norm_num) hl.le 2)
      (pow_le_pow_left₀ (by linarith) hu 2) (by norm_num)
      (by norm_num [a,M,lin,den,denominatorProduct,Finset.prod_range_succ,evenGrid])
      (by norm_num [a,M,lin,den,denominatorProduct,Finset.prod_range_succ,evenGrid])
  have hb := nested (s := 44) (n := 30) rh (by decide) (by norm_num)
    (zero_through_1412 rh) (by norm_num) (by norm_num) low high
  rw [show evenGrid 44 (30 + 1) ^ 2 + (353 / 25) ^ 2 = 28324061 / 2500 by
    norm_num [evenGrid]] at hb
  have he := hb.trans_lt linear_upper
  by_contra! hn
  have hx : (4 : ℝ) ≤ Ncount 0 (2583 / 100) := by
    exact_mod_cast (show 4 ≤ Ncount 0 (2583 / 100) by omega)
  have hl : (Ncount 0 (83 / 5):ℝ) ≤ 1 := by exact_mod_cast count_le_one_through_83_div_5
  have hu : (2 : ℝ) ≤ Ncount 0 (221 / 10) := by exact_mod_cast two_le_count rh
  unfold a b M at he
  linarith only [he,hx,hl,hu]

/-- info: 'RiemannResearch.Analysis.VerticalWindows.count_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms count_second

/-- info: 'RiemannResearch.Analysis.VerticalWindows.at_most_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms at_most_three

end RiemannResearch.Analysis.VerticalWindows
