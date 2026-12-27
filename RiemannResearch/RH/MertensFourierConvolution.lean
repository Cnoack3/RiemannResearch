/-
Copyright (c) 2026 Christian Noack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Noack
-/
import RiemannResearch.RH.MertensEnergyEndpoint
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The finite causal Mertens convolution

Source: the paper Fourier calculation accompanying MertensSparseEnergy.
Before applying the common exponential weight, reflect the triangle and shift
each clipped summand separately. The repository's exact finite Möbius floor
identity then leaves just one interval, also for arbitrary natural dilations.
-/

noncomputable section
open Filter MeasureTheory Set
namespace RiemannResearch.RH.MertensWeightedEnergy
open RiemannResearch.NumberTheory.PrimeNumberTheorem

/-- Positive floor kernel with a natural dilation parameter. -/
private def floorExp (c : ℕ) (u : ℝ) : ℝ := (⌊Real.exp u / c⌋₊ : ℝ)

private theorem floorExp_int (c : ℕ) (a b : ℝ) :
    IntervalIntegrable (floorExp c) volume a b := by
  have hm : Monotone (floorExp c) := by
    intro x y hxy
    unfold floorExp
    exact Nat.cast_le.mpr (Nat.floor_mono
      (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hxy) (Nat.cast_nonneg _)))
  exact hm.intervalIntegrable

private def clipTerm (y : ℝ) (c d : ℕ) : ℝ → ℝ :=
  fun u => (ArithmeticFunction.moebius d : ℝ) *
    indicator {w | w ≤ y - Real.log d} (floorExp c) u

private def clipSum (y : ℝ) (c : ℕ) (u : ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 ⌊Real.exp y⌋₊, clipTerm y c d u

private theorem clipSum_eval (y u : ℝ) (hu : 0 ≤ u) (c : ℕ) :
    clipSum y c u = M (Real.exp (y-u)) * floorExp c u := by
  let A := Finset.Icc 1 ⌊Real.exp (y-u)⌋₊
  let B := Finset.Icc 1 ⌊Real.exp y⌋₊
  have hAB : A ⊆ B := by
    intro d hd
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1, (Finset.mem_Icc.mp hd).2.trans
      (Nat.floor_mono (Real.exp_le_exp.mpr (sub_le_self y hu)))⟩
  have hc (d : ℕ) (hd : 1 ≤ d) :
      u ≤ y - Real.log d ↔ d ≤ ⌊Real.exp (y-u)⌋₊ := by
    rw [Nat.le_floor_iff (Real.exp_pos _).le,
      ← Real.log_le_iff_le_exp (by exact_mod_cast (show 0 < d from hd))]
    constructor <;> intro h <;> linarith
  have hm : M (Real.exp (y-u)) = ∑ d ∈ A, (ArithmeticFunction.moebius d : ℝ) := by
    symm
    unfold M
    apply Finset.sum_subset
    · intro i hi
      exact Finset.mem_Iic.mpr (Finset.mem_Icc.mp hi).2
    · intro i hi hn
      have hi0 : i = 0 := by
        simp only [A, Finset.mem_Icc, Finset.mem_Iic] at hi hn
        omega
      simp [hi0]
  rw [hm, Finset.sum_mul]
  unfold clipSum
  rw [← Finset.sum_subset hAB (f := fun d => clipTerm y c d u) (by
    intro d hd hnot
    have hu' : ¬ u ≤ y - Real.log d := by
      intro h
      have hd1 := (Finset.mem_Icc.mp hd).1
      exact hnot (Finset.mem_Icc.mpr ⟨hd1, (hc d hd1).mp h⟩)
    simp [clipTerm, Set.indicator, hu'])]
  apply Finset.sum_congr rfl
  intro d hd
  have hu' := (hc d (Finset.mem_Icc.mp hd).1).mpr (Finset.mem_Icc.mp hd).2
  simp [clipTerm, Set.indicator, hu']

private theorem clipTerm_int (y : ℝ) (c d : ℕ) :
    IntervalIntegrable (clipTerm y c d) volume 0 y := by
  apply IntervalIntegrable.const_mul
  rw [intervalIntegrable_iff]
  exact ((intervalIntegrable_iff.mp (floorExp_int c 0 y)).indicator measurableSet_Iic)

private theorem clipSum_int (y : ℝ) (c : ℕ) :
    IntervalIntegrable (clipSum y c) volume 0 y := by
  have he : clipSum y c = ∑ d ∈ Finset.Icc 1 ⌊Real.exp y⌋₊, clipTerm y c d := by
    funext u
    simp only [clipSum, Finset.sum_apply]
  rw [he]
  exact
    (IntervalIntegrable.sum (Finset.Icc 1 ⌊Real.exp y⌋₊) (f := clipTerm y c)
      (fun d _ => clipTerm_int y c d))

private theorem clipTerm_integral {y : ℝ} {c d : ℕ} (hc : 1 ≤ c)
    (hd : d ∈ Finset.Icc 1 ⌊Real.exp y⌋₊) :
    (∫ u in (0 : ℝ)..y, clipTerm y c d u) =
      ∫ v in (0 : ℝ)..y, (ArithmeticFunction.moebius d : ℝ) * floorExp c (v - Real.log d) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
  have hd0 : (0 : ℝ) < d := by linarith
  have hl := Real.log_nonneg hd1
  have hu : Real.log d ≤ y := (Real.log_le_iff_le_exp hd0).mpr
    ((Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hd).2)
  have hi : y - Real.log d ∈ Icc (0 : ℝ) y := ⟨by linarith, by linarith⟩
  unfold clipTerm
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_indicator hi,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right,
    ← intervalIntegral.integral_add_adjacent_intervals
      (floorExp_int c (0 - Real.log d) 0) (floorExp_int c 0 (y - Real.log d))]
  have hz : (∫ u in (0 - Real.log d)..0, floorExp c u) = 0 := by
    have h : (∫ u in (0 - Real.log d)..0, floorExp c u) = ∫ _ in (0 - Real.log d)..0, (0 : ℝ) := by
      apply intervalIntegral.integral_congr_ae
      have hae : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by
        rw [ae_iff]
        simp
      filter_upwards [hae] with u hu0
      intro hmem
      rw [uIoc_of_le (by linarith : 0 - Real.log d ≤ 0)] at hmem
      have hun : u < 0 := lt_of_le_of_ne hmem.2 hu0
      have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
      have hz' : Real.exp u / c < 1 := by
        rw [div_lt_iff₀ (by linarith : (0 : ℝ) < c), one_mul]
        exact (Real.exp_lt_one_iff.mpr hun).trans_le hc1
      simp [floorExp, Nat.floor_eq_zero.mpr hz']
    rw [h]
    simp
  rw [hz, zero_add]

private theorem translated_sum {y v : ℝ} (hv : v ≤ y) {c : ℕ} (hc : 1 ≤ c) :
    (∑ d ∈ Finset.Icc 1 ⌊Real.exp y⌋₊,
      (ArithmeticFunction.moebius d : ℝ) * floorExp c (v - Real.log d)) =
      if Real.log c ≤ v then 1 else 0 := by
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < c := by linarith
  let n := ⌊Real.exp v / c⌋₊
  have hn : n ≤ ⌊Real.exp y⌋₊ := Nat.floor_mono
    ((div_le_self (Real.exp_pos v).le hc1).trans (Real.exp_le_exp.mpr hv))
  have he : (∑ d ∈ Finset.Icc 1 ⌊Real.exp y⌋₊,
      (ArithmeticFunction.moebius d : ℝ) * floorExp c (v - Real.log d)) =
      ∑ d ∈ Finset.Icc 1 ⌊Real.exp y⌋₊,
      (ArithmeticFunction.moebius d : ℝ) * ((n / d : ℕ) : ℝ) := by
    apply Finset.sum_congr rfl
    intro d hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d from (Finset.mem_Icc.mp hd).1)
    rw [floorExp, Real.exp_sub, Real.exp_log hd0, div_right_comm, Nat.floor_div_natCast _ d]
  rw [he]
  have hp : Real.log c ≤ v ↔ 0 < n := by
    rw [Real.log_le_iff_le_exp hc0, Nat.floor_pos, le_div_iff₀ hc0, one_mul]
  split_ifs with h
  · exact Pareto.finite_mobius_floor_sum _ n (hp.mp h) hn
  · have hz : n = 0 := Nat.eq_zero_of_not_pos (mt hp.mpr h)
    simp [hz]

private theorem clipSum_integral {y : ℝ} (hy : 0 ≤ y) {c : ℕ} (hc : 1 ≤ c) :
    (∫ u in (0 : ℝ)..y, clipSum y c u) = max (y - Real.log c) 0 := by
  let S := Finset.Icc 1 ⌊Real.exp y⌋₊
  let J := fun d : ℕ => fun v : ℝ => (ArithmeticFunction.moebius d : ℝ) * floorExp c (v - Real.log d)
  have hJ (d : ℕ) (_ : d ∈ S) : IntervalIntegrable (J d) volume 0 y := by
    have hm : Monotone (fun v : ℝ => floorExp c (v - Real.log d)) := by
      intro x z hxz
      exact Nat.cast_le.mpr (Nat.floor_mono (div_le_div_of_nonneg_right
        (Real.exp_le_exp.mpr (show x - Real.log d ≤ z - Real.log d by linarith)) (Nat.cast_nonneg _)))
    exact hm.intervalIntegrable.const_mul _
  have he : (∫ u in (0 : ℝ)..y, clipSum y c u) =
      ∫ v in (0 : ℝ)..y, if Real.log c ≤ v then (1 : ℝ) else 0 := by
    unfold clipSum
    rw [intervalIntegral.integral_finsetSum (f := clipTerm y c) (fun i _ => clipTerm_int y c i)]
    trans ∑ d ∈ S, ∫ v in (0 : ℝ)..y, J d v
    · exact Finset.sum_congr rfl (fun _ hd => clipTerm_integral hc hd)
    rw [← intervalIntegral.integral_finsetSum hJ]
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hy] at hv
    exact translated_sum hv.2 hc
  rw [he]
  let f := fun v : ℝ => if Real.log c ≤ v then (1 : ℝ) else 0
  have hr := intervalIntegral.integral_comp_sub_left (a := 0) (b := y) f y
  rw [sub_self, sub_zero] at hr
  rw [← hr]
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  by_cases h : 0 ≤ y - Real.log c
  · have hmem : y - Real.log c ∈ Icc (0 : ℝ) y := ⟨h, sub_le_self _ (Real.log_nonneg hc1)⟩
    rw [max_eq_left h]
    trans ∫ u in (0 : ℝ)..y, indicator {w | w ≤ y - Real.log c} (fun _ => (1 : ℝ)) u
    · apply intervalIntegral.integral_congr
      intro u _
      have he' : Real.log c ≤ y - u ↔ u ≤ y - Real.log c := by constructor <;> intro <;> linarith
      simp [f, Set.indicator, he']
    rw [intervalIntegral.integral_indicator hmem, intervalIntegral.integral_const]
    simp
  · rw [max_eq_right (le_of_not_ge h)]
    trans ∫ _ in (0 : ℝ)..y, (0 : ℝ)
    · apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hy] at hu
      have hn : ¬ Real.log c ≤ y - u := by linarith [hu.1]
      simp [f, hn]
    simp

/-- Arbitrary integer dilation of the floor kernel before exponential weighting. -/
theorem mertens_floor_convolution {y : ℝ} (hy : 0 ≤ y) {c : ℕ} (hc : 1 ≤ c) :
    (∫ u in (0 : ℝ)..y, M (Real.exp u) * (⌊Real.exp (y-u) / c⌋₊ : ℝ)) =
      max (y - Real.log c) 0 := by
  let f := fun u : ℝ => M (Real.exp u) * (⌊Real.exp (y-u) / c⌋₊ : ℝ)
  have hr := intervalIntegral.integral_comp_sub_left (a := 0) (b := y) f y
  rw [sub_self, sub_zero] at hr
  rw [← hr, ← clipSum_integral hy hc]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hy] at hu
  simpa only [f, floorExp, sub_sub_cancel] using (clipSum_eval y u hu.1 c).symm

/-- Exact finite parity convolution of the actual Mertens function. -/
theorem mertens_parity_convolution {y : ℝ} (hy : 0 ≤ y) :
    (∫ u in (0 : ℝ)..y, M (Real.exp u) * (↑(⌊Real.exp (y-u)⌋₊ % 2 : ℕ) : ℝ)) =
      y - 2 * max (y - Real.log 2) 0 := by
  let f := fun u : ℝ => M (Real.exp u) * (↑(⌊Real.exp (y-u)⌋₊ % 2 : ℕ) : ℝ)
  have hr := intervalIntegral.integral_comp_sub_left (a := 0) (b := y) f y
  rw [sub_self, sub_zero] at hr
  rw [← hr]
  trans ∫ u in (0 : ℝ)..y, clipSum y 1 u - 2 * clipSum y 2 u
  · apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hy] at hu
    dsimp only [f]
    rw [sub_sub_cancel, clipSum_eval y u hu.1, clipSum_eval y u hu.1]
    have ha : (↑(⌊Real.exp u⌋₊ % 2 : ℕ) : ℝ) + 2 * (↑(⌊Real.exp u⌋₊ / 2 : ℕ) : ℝ) =
        (⌊Real.exp u⌋₊ : ℝ) := by exact_mod_cast Nat.mod_add_div ⌊Real.exp u⌋₊ 2
    simp only [floorExp, Nat.floor_div_natCast, Nat.div_one]
    rw [eq_sub_of_add_eq ha]
    ring
  rw [intervalIntegral.integral_sub (clipSum_int y 1) ((clipSum_int y 2).const_mul 2),
    intervalIntegral.integral_const_mul, clipSum_integral hy (le_refl 1),
    clipSum_integral hy (by decide : 1 ≤ (2 : ℕ))]
  simp [max_eq_left hy]

end RiemannResearch.RH.MertensWeightedEnergy
