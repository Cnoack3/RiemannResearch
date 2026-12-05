/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.DemodulatedPrimeRightEdge
import RiemannResearch.Analysis.PrimeRectangleRightEnergy
import Mathlib.Analysis.PSeries

/-! # The Euler series of the folded contour above frequency one

In the projection onto ordinates the factor exp(3u/2) on the right vertical
line cancels. Write v = |u|. At v ≥ log T, a mode within distance one of v
has n comparable to exp v ≥ T. Its finite integral is bounded both by its
length and by the reciprocal frequency separation. Multiplying by
1 + |n − floor(exp v)| turns these two bounds into a single bound O(n),
including exact resonance. Young's inequality then reduces summation to
a cubic logarithmic Mangoldt moment and a translated inverse-square sum.
All constants are independent of T and of the upper frequency radius.
-/

noncomputable section
open MeasureTheory
open scoped ArithmeticFunction BigOperators
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open ActualZeroOrdinate ZeroOrdinate MontgomeryPrimeCrossIntegral

private def cubicMoment (n : ℕ) := mangoldtSquareCoeff n * (1 + Real.log n) ^ 3

private theorem cubicMoment_nonneg (n : ℕ) : 0 ≤ cubicMoment n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [cubicMoment, mangoldtSquareCoeff]
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
  exact mul_nonneg (mangoldtSquareCoeff_nonneg n) (by positivity)

private theorem summable_cubicMoment : Summable cubicMoment := by
  apply Summable.of_nonneg_of_le cubicMoment_nonneg _ (summable_mangoldtThreeHalves.mul_left 216)
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [cubicMoment, mangoldtSquareCoeff, mangoldtThreeHalves]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
  have hc : (1 + Real.log n) ^ 3 ≤ 216 * Real.exp (Real.log n / 2) := calc
    _ ≤ (6 * Real.exp (Real.log n / 6)) ^ 3 := pow_le_pow_left₀ (by linarith)
      (by linarith [Real.add_one_le_exp (Real.log n / 6)]) _
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul]
      norm_num only [Nat.cast_ofNat]
      rw [show (3 : ℝ) * (Real.log n / 6) = Real.log n / 2 by ring]
  have he : Real.exp (Real.log n / 2) * (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ 2 := by
    rw [Real.rpow_def_of_pos hn', ← Real.exp_add,
      show Real.log n / 2 + Real.log n * (3 / 2) = Real.log n + Real.log n by ring,
      Real.exp_add, Real.exp_log hn', pow_two]
  change mangoldtSquareCoeff n * _ ≤ _
  calc
    _ ≤ mangoldtSquareCoeff n * (216 * Real.exp (Real.log n / 2)) :=
      mul_le_mul_of_nonneg_left hc (mangoldtSquareCoeff_nonneg n)
    _ = _ := by
      have he' : Real.exp (Real.log n / 2) / (n : ℝ) ^ 2 = 1 / (n : ℝ) ^ (3 / 2 : ℝ) := by
        apply (div_eq_div_iff (by positivity) (by positivity)).2
        simpa only [one_mul] using he
      rw [mangoldtSquareCoeff, mangoldtThreeHalves]
      calc
        _ = 216 * Λ n * (Real.exp (Real.log n / 2) / (n : ℝ) ^ 2) := by ring
        _ = _ := by rw [he']; ring

private def lattice (j : ℤ) : ℝ := 1 / (1 + |(j : ℝ)|) ^ 2

private theorem lattice_nonneg (j : ℤ) : 0 ≤ lattice j := by unfold lattice; positivity

private theorem summable_lattice : Summable lattice := by
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have h : Summable (fun n : ℕ => 1 / (1 + (n : ℝ)) ^ 2) := by
    apply ((summable_nat_add_iff 1).mpr hs).congr
    intro n
    rw [Nat.cast_add, Nat.cast_one, add_comm]
  apply Summable.of_nat_of_neg
  · simpa [lattice] using h
  · simpa [lattice] using h

private def shift (v : ℝ) (n : ℕ) : ℤ := (n : ℤ) - ⌊Real.exp v⌋

private theorem shift_injective (v : ℝ) : Function.Injective (shift v) := by
  intro n m h
  change (n : ℤ) - ⌊Real.exp v⌋ = (m : ℤ) - ⌊Real.exp v⌋ at h
  omega

private theorem kernel_budget (T ω : ℝ) : |ω| * ‖finitePhaseKernel 1 T ω‖ ≤ 2 := by
  by_cases hω : ω = 0
  · simp [hω]
  rw [mul_comm]
  exact (le_div_iff₀ (abs_pos.mpr hω)).mp (norm_finitePhaseKernel_le hω _ _)

private theorem exp_distance (x y : ℝ) :
    |Real.exp x - Real.exp y| ≤ (Real.exp x + Real.exp y) * |x - y| := by
  have aux (a b : ℝ) : Real.exp a - Real.exp b ≤ Real.exp a * |a - b| := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b - a)) (Real.exp_pos a).le
    rw [← Real.exp_add, show a + (b - a) = b by ring] at h
    have ha := mul_le_mul_of_nonneg_left (le_abs_self (a - b)) (Real.exp_pos a).le
    linarith only [h, ha]
  have h := aux x y
  have h' := aux y x
  rw [abs_sub_comm y x] at h'
  have h₁ := mul_nonneg (Real.exp_pos x).le (abs_nonneg (x - y))
  have h₂ := mul_nonneg (Real.exp_pos y).le (abs_nonneg (x - y))
  rw [abs_le]
  constructor <;> linarith only [h, h', h₁, h₂]

private theorem near_kernel (v T : ℝ) (n : ℕ) (hn : 0 < (n : ℝ))
    (hT : T ≤ Real.exp v) (hnear : |v - Real.log n| ≤ 1) {K : ℝ}
    (hK : 0 ≤ K) (hKT : K ≤ T) (hsep : |v - Real.log n| * K ≤ 2) :
    K ≤ 16 * (n : ℝ) / (1 + |(shift v n : ℝ)|) := by
  have he : Real.exp v ≤ 3 * (n : ℝ) := calc
    _ ≤ Real.exp (1 + Real.log n) := Real.exp_le_exp.mpr (by linarith [(abs_le.mp hnear).2])
    _ = Real.exp 1 * (n : ℝ) := by rw [Real.exp_add, Real.exp_log hn]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) hn.le
  have hgap : |(n : ℝ) - Real.exp v| ≤ 4 * (n : ℝ) * |v - Real.log n| := by
    have h := exp_distance v (Real.log n)
    rw [Real.exp_log hn, abs_sub_comm (Real.exp v)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  have hd : |(shift v n : ℝ)| ≤ |(n : ℝ) - Real.exp v| + 1 := by
    rw [shift, Int.cast_sub, Int.cast_natCast]
    calc
      _ ≤ |(n : ℝ) - Real.exp v| + |Real.exp v - (⌊Real.exp v⌋ : ℤ)| := abs_sub_le _ _ _
      _ ≤ _ := by
        rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le (Real.exp v)))]
        linarith [Int.lt_floor_add_one (Real.exp v)]
  apply (le_div_iff₀ (by positivity)).2
  have hprod := mul_le_mul_of_nonneg_right (hd.trans (add_le_add hgap le_rfl)) hK
  have hprod' := mul_le_mul_of_nonneg_left hsep hn.le
  linarith only [he, hT, hKT, hprod, hprod', hn]

private theorem near_weight {v l a n z K : ℝ}
    (hv : 0 ≤ v) (hl : 0 ≤ l) (ha : 0 ≤ a) (hn : 0 < n) (hz : 0 < z)
    (hv' : v ≤ 1 + l) (ha' : a ≤ l) (hK : K ≤ 16 * n / z) :
    v * (a / n ^ 2 * K) ≤ 16 * (a / n ^ 2 * (1 + l) ^ 3 + 1 / z ^ 2) := by
  let X := (1 + l) * a / n
  let Y := 1 / z
  have hXX : X ^ 2 ≤ a / n ^ 2 * (1 + l) ^ 3 := calc
    _ = (a / n ^ 2 * (1 + l) ^ 2) * a := by unfold X; ring
    _ ≤ (a / n ^ 2 * (1 + l) ^ 2) * (1 + l) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring
  have hYY : Y ^ 2 = 1 / z ^ 2 := by unfold Y; rw [one_div_pow]
  calc
    _ ≤ v * (a / n ^ 2 * (16 * n / z)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hK (by positivity)) hv
    _ ≤ (1 + l) * (a / n ^ 2 * (16 * n / z)) := mul_le_mul_of_nonneg_right hv' (by positivity)
    _ = 16 * (X * Y) := by unfold X Y; field_simp
    _ ≤ 16 * (X ^ 2 + Y ^ 2) := by nlinarith only [sq_nonneg (X - Y), sq_nonneg X, sq_nonneg Y]
    _ ≤ _ := by rw [hYY]; linarith only [hXX]

private def eulerTerm (T u : ℝ) (n : ℕ) : ℂ :=
  (mangoldtSquareCoeff n : ℂ) * finitePhaseKernel 1 T (u - Real.log n)

private theorem eulerTerm_bound {T u : ℝ} (hT : 1 ≤ T) (hu : T ≤ Real.exp |u|) (n : ℕ) :
    |u| * ‖eulerTerm T u n‖ ≤ 16 * (cubicMoment n + lattice (shift |u| n)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [eulerTerm, cubicMoment, mangoldtSquareCoeff, Nat.cast_zero,
      zero_pow (by decide : 2 ≠ 0),
      div_zero, Complex.ofReal_zero, zero_mul, norm_zero, mul_zero, zero_add]
    exact mul_nonneg (by norm_num) (lattice_nonneg _)
  let v := |u|
  let l := Real.log n
  let K := ‖finitePhaseKernel 1 T (u - Real.log n)‖
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hv : 0 ≤ v := abs_nonneg _
  have hl : 0 ≤ l := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hK : 0 ≤ K := norm_nonneg _
  have hKT : K ≤ T := by
    have h := norm_finitePhaseKernel_le_abs_length 1 T (u - Real.log n)
    rw [abs_of_nonneg (sub_nonneg.mpr hT)] at h
    exact h.trans (by linarith)
  have hsep : |v - l| * K ≤ 2 := by
    have h : |v - l| ≤ |u - l| := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hl] using abs_norm_sub_norm_le u l
    exact (mul_le_mul_of_nonneg_right h hK).trans (kernel_budget T (u - l))
  have hcoef := mangoldtSquareCoeff_nonneg n
  rw [eulerTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcoef]
  change v * (mangoldtSquareCoeff n * K) ≤ _
  by_cases hnear : |v - l| ≤ 1
  · exact near_weight hv hl ArithmeticFunction.vonMangoldt_nonneg hn' (by positivity)
      (by linarith [(abs_le.mp hnear).2]) ArithmeticFunction.vonMangoldt_le_log
      (near_kernel v T n hn' hu hnear hK hKT hsep)
  · have hlen : K ≤ 2 := (le_mul_of_one_le_left hK (le_of_not_ge hnear)).trans hsep
    have hb : v * K ≤ 2 * (1 + l) := by
      have hh := mul_le_mul_of_nonneg_right (le_abs_self (v - l)) hK
      have hh' := mul_le_mul_of_nonneg_left hlen hl
      linarith only [hh, hh', hsep]
    have hh : 1 + l ≤ (1 + l) ^ 3 := by
      exact le_self_pow₀ (by linarith) (by decide)
    have hx : v * K ≤ 16 * (1 + l) ^ 3 := by linarith only [hb, hh, hl]
    have hh' := mul_le_mul_of_nonneg_left hx hcoef
    change v * (mangoldtSquareCoeff n * K) ≤ 16 * (mangoldtSquareCoeff n * (1 + l) ^ 3 + _)
    linarith only [hh', lattice_nonneg (shift |u| n)]

/-- The whole Dirichlet series is small in absolute sum, including resonance.
The range of v has no upper cutoff. -/
theorem bandEuler_absolute_series_bound :
    ∃ C > (0 : ℝ), ∀ {T u : ℝ}, 1 < T → Real.log T ≤ |u| →
      (∑' n : ℕ, ‖(mangoldtSquareCoeff n : ℂ) *
        finitePhaseKernel 1 T (u - Real.log n)‖) ≤ C / |u| := by
  let M := ∑' n, cubicMoment n
  let L := ∑' j, lattice j
  have hM : 0 ≤ M := tsum_nonneg cubicMoment_nonneg
  have hL : 0 ≤ L := tsum_nonneg lattice_nonneg
  refine ⟨16 * (M + L) + 1, by positivity, fun {T u} hT hu => ?_⟩
  have hv := (Real.log_pos hT).trans_le hu
  have hTe := (Real.log_le_iff_le_exp (zero_lt_one.trans hT)).mp hu
  let g := shift |u|
  have hi := shift_injective |u|
  have hs : Summable (fun n => lattice (g n)) := summable_lattice.comp_injective hi
  have hw : (∑' n, lattice (g n)) ≤ L :=
    hs.tsum_le_tsum_of_inj g hi (fun j _ => lattice_nonneg j) (fun _ => le_rfl) summable_lattice
  have ht : Summable (fun n => ‖eulerTerm T u n‖) :=
    summable_norm_iff.mpr (summable_mangoldtKernel 1 T _)
  apply (le_div_iff₀ hv).2
  change (∑' n, ‖eulerTerm T u n‖) * |u| ≤ _
  rw [mul_comm, ← tsum_mul_left]
  calc
    _ ≤ ∑' n, 16 * (cubicMoment n + lattice (g n)) :=
      (ht.mul_left _).tsum_le_tsum (eulerTerm_bound hT.le hTe)
        ((summable_cubicMoment.add hs).mul_left _)
    _ = 16 * (M + ∑' n, lattice (g n)) := by rw [tsum_mul_left, summable_cubicMoment.tsum_add hs]
    _ ≤ _ := by linarith only [hw]

end RiemannResearch.Analysis.MontgomeryPrimeTrace
