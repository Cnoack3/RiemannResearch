/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotLambertMain
import RiemannResearch.Analysis.ConreyBaluyotGcdMass
import RiemannResearch.Analysis.PowerSumCutoff
import Mathlib.Analysis.PSeries
import RiemannResearch.NumberTheory.DivisorIncidence

/-!
# Discrete power tails at two different divisibility scales

Above the same product endpoint X the multiples of g have mean
density 1/g. Reweight this by g/l with l the least common multiple.
The resulting tail differs from the tail along multiples of l by
at most 2 X^(-s). Both leading integrals cancel exactly.
-/

noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ConreyBaluyot

open RiemannResearch.NumberTheory.DivisorIncidence

def rowPowerHead (s : ℝ) (X : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 X, (m : ℝ) ^ (-s)

def rowPowerTail (s : ℝ) (X : ℕ) : ℝ :=
  ∑' j : ℕ, ((X : ℝ) + (j : ℝ) + 1) ^ (-s)

theorem rowPowerTail_nonneg (s : ℝ) (X : ℕ) : 0 ≤ rowPowerTail s X :=
  tsum_nonneg (fun _ => by positivity)

theorem rowPower_total {s : ℝ} (hs : 1 < s) (X : ℕ) :
    rowPowerHead s X + rowPowerTail s X = poleZeta (s / 2) := by
  have h := (weight_lambert_mass_hasSum (by linarith : 1 / 2 < s / 2)
    (by norm_num : (0 : ℝ) < 1)).1
  rw [show 2 * (s / 2) = s by ring] at h
  have hi := h.summable.sum_add_tsum_nat_add X
  rw [h.tsum_eq] at hi
  unfold rowPowerHead rowPowerTail
  rw [sum_Icc_one]
  simp only [Nat.cast_add, Nat.cast_one]
  simpa only [Nat.cast_add, add_comm (X : ℝ), poleZeta, show 2 * (s / 2) = s by ring] using hi

theorem rowPower_segment {s : ℝ} (hs : 1 < s) {X Y : ℕ} (hxy : X ≤ Y) :
    (∑ m ∈ Finset.Ioc X Y, (m : ℝ) ^ (-s)) ≤ rowPowerTail s X := by
  have he := Finset.sum_Ioc_consecutive (fun m : ℕ => (m : ℝ) ^ (-s)) (Nat.zero_le X) hxy
  have he' (A : ℕ) : Finset.Ioc 0 A = Finset.Icc 1 A := by
    ext i
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [he', he'] at he
  change rowPowerHead s X + _ = rowPowerHead s Y at he
  linarith only [he, rowPower_total hs X, rowPower_total hs Y, rowPowerTail_nonneg s Y]

theorem rowPowerTail_approx {s : ℝ} (hs : 1 < s) {X q : ℕ} (hq : 0 < q) (hx : q ≤ X) :
    |rowPowerTail s (X / q) - ((X : ℝ) / q) ^ (1 - s) / (s - 1)| ≤
      ((X : ℝ) / q) ^ (-s) := by
  have h := PowerSumCutoff.tail_bounds
    ((one_le_div (Nat.cast_pos.mpr hq : (0 : ℝ) < q)).mpr (Nat.cast_le.mpr hx))
    (sub_pos.mpr hs)
  rw [floor_nat_ratio X hq, show -1 - (s - 1) = -s by ring,
    show -(s - 1) = 1 - s by ring] at h
  exact h

def multiplesPowerTail (s : ℝ) (X q : ℕ) : ℝ :=
  (q : ℝ) ^ (-s) * rowPowerTail s (X / q)

theorem multiplesPowerTail_approx {s : ℝ} (hs : 1 < s) {X q : ℕ} (hq : 0 < q) (hx : q ≤ X) :
    |multiplesPowerTail s X q - (X : ℝ) ^ (1 - s) / (s - 1) / q| ≤ (X : ℝ) ^ (-s) := by
  have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hx0 : 0 < (X : ℝ) := Nat.cast_pos.mpr (hq.trans_le hx)
  have ha := mul_le_mul_of_nonneg_left (rowPowerTail_approx hs hq hx)
    (show 0 ≤ (q : ℝ) ^ (-s) by positivity)
  have he : (q : ℝ) ^ (-s) * (((X : ℝ) / q) ^ (1 - s) / (s - 1)) =
      (X : ℝ) ^ (1 - s) / (s - 1) / q := by
    rw [Real.div_rpow hx0.le hq0.le, show (q : ℝ) ^ (1 - s) =
      (q : ℝ) * (q : ℝ) ^ (-s) by rw [sub_eq_add_neg, Real.rpow_add hq0, Real.rpow_one]]
    have hp : 0 < (q : ℝ) ^ (-s) := by positivity
    field_simp
  rw [multiplesPowerTail, ← he, ← mul_sub, abs_mul, abs_of_pos (by positivity :
    0 < (q : ℝ) ^ (-s))]
  apply ha.trans_eq
  rw [← Real.mul_rpow hq0.le (by positivity), mul_div_cancel₀ _ hq0.ne']

theorem multiplesPowerTail_compare {s : ℝ} (hs : 1 < s)
    {X g l : ℕ} (hg : 0 < g) (hgl : g ≤ l) (hl : l ≤ X) :
    |(g : ℝ) / l * multiplesPowerTail s X g - multiplesPowerTail s X l| ≤
      2 * (X : ℝ) ^ (-s) := by
  have hg0 : 0 < (g : ℝ) := Nat.cast_pos.mpr hg
  have hl0 : 0 < (l : ℝ) := Nat.cast_pos.mpr (hg.trans_le hgl)
  have hle := (div_le_one hl0).mpr (Nat.cast_le.mpr hgl)
  let A := (X : ℝ) ^ (1 - s) / (s - 1)
  have he : (g : ℝ) / l * (A / g) = A / l := by field_simp
  have hu := mul_le_mul_of_nonneg_left (multiplesPowerTail_approx hs hg (hgl.trans hl))
    (show 0 ≤ (g : ℝ) / l by positivity)
  have hm := hu.trans (mul_le_of_le_one_left (by positivity) hle)
  rw [← abs_of_nonneg (show 0 ≤ (g : ℝ) / l by positivity), ← abs_mul, mul_sub] at hm
  change |(g : ℝ) / l * multiplesPowerTail s X g - (g : ℝ) / l * (A / g)| ≤ _ at hm
  rw [he] at hm
  have hv := multiplesPowerTail_approx hs (hg.trans_le hgl) hl
  unfold A at hm
  rw [abs_le] at hm hv ⊢
  constructor <;> linarith only [hm.1, hm.2, hv.1, hv.2]

theorem multiplesPowerTail_successor {s : ℝ} (hs : 1 < s)
    {X g : ℕ} (hg : 0 < g) (hx : g ≤ X) :
    (g : ℝ) ^ (-s) * rowPowerTail (s + 1) (X / g) ≤ 2 * (X : ℝ) ^ (-s) := by
  have hg0 : 0 < (g : ℝ) := Nat.cast_pos.mpr hg
  have hx0 : 0 < (X : ℝ) := Nat.cast_pos.mpr (hg.trans_le hx)
  have h1 : (1 : ℝ) ≤ (X : ℝ) / g := (one_le_div hg0).mpr (Nat.cast_le.mpr hx)
  have h := (abs_le.mp (rowPowerTail_approx (by linarith : 1 < s + 1) hg hx)).2
  rw [show 1 - (s + 1) = -s by ring, add_sub_cancel_right] at h
  have hle := Real.rpow_le_rpow_of_exponent_le h1 (show -(s + 1) ≤ -s by linarith)
  have hh := div_le_self (show 0 ≤ ((X : ℝ) / g) ^ (-s) by positivity) hs.le
  have hb : rowPowerTail (s + 1) (X / g) ≤ 2 * ((X : ℝ) / g) ^ (-s) := by
    linarith only [h, hle, hh]
  apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (g : ℝ) ^ (-s))).trans_eq
  rw [mul_left_comm, ← Real.mul_rpow hg0.le (by positivity), mul_div_cancel₀ _ hg0.ne']

end RiemannResearch.Analysis.ConreyBaluyot
