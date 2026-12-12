/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotPairedDefect
import RiemannResearch.Analysis.ConreyBaluyotPowerTail
import RiemannResearch.Analysis.ConreyBaluyotGcdMass
import RiemannResearch.Analysis.SelbergWeightedRadical

/-!
# Completing the common-divisor rows of the paired-shift sum

For each (d,e), write g = gcd(d,e), l = lcm(d,e). The congruences
force both m and h to be multiples of g. After scaling out g, the
density in the new m variable is g/l. The upper row is X/g.
Completing all rows at X isolates a nonpositive multiple of the
Selberg form at exponent 2-s. The right endpoint has one diagonal
tail term and two explicitly bounded errors.
-/

noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ConreyBaluyot

open SelbergMollifier

def completePower (T s : ℝ) (J X : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 X, (r : ℝ) ^ (-s) * pairedMass T J r

def completeBase (T s : ℝ) (J X : ℕ) : ℝ :=
  completePower T s J X - rowPowerTail s X

def halfStepTail (T s : ℝ) (J X g : ℕ) : ℝ :=
  ∑ r ∈ Finset.Ioc (X / g) X, (r : ℝ) ^ (-s) * (pairedMass T J r + 1)

def completeEntry (T s : ℝ) (J X d e : ℕ) : ℝ :=
  let g := Nat.gcd d e
  (g : ℝ) / Nat.lcm d e * ((g : ℝ) ^ (-s) * completePower T s J (X / g))

theorem completeBase_nonpos {T : ℝ} (ht : 0 < T) (s : ℝ) {J X : ℕ}
    (hx : (X : ℝ) ≤ T * J) : completeBase T s J X ≤ 0 := by
  apply sub_nonpos.mpr
  apply le_trans _ (rowPowerTail_nonneg s X)
  apply Finset.sum_nonpos
  intro r hr
  have h0 := (Finset.mem_Icc.mp hr).1
  have h := (Nat.cast_le.mpr (Finset.mem_Icc.mp hr).2).trans hx
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (shiftWeight_sum ht h0 h).2

theorem completePower_split (T : ℝ) {s : ℝ} (hs : 1 < s) (J X g : ℕ) :
    completePower T s J (X / g) =
      completeBase T s J X + rowPowerTail s (X / g) - halfStepTail T s J X g := by
  have he (Y : ℕ) : Finset.Ioc 0 Y = Finset.Icc 1 Y := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hp := Finset.sum_Ioc_consecutive (fun r : ℕ => (r : ℝ) ^ (-s) * pairedMass T J r)
    (Nat.zero_le (X / g)) (Nat.div_le_self X g)
  have hq := Finset.sum_Ioc_consecutive (fun r : ℕ => (r : ℝ) ^ (-s))
    (Nat.zero_le (X / g)) (Nat.div_le_self X g)
  rw [he, he] at hp hq
  change rowPowerHead s (X / g) + _ = rowPowerHead s X at hq
  unfold completeBase completePower halfStepTail
  simp only [mul_add, mul_one, Finset.sum_add_distrib]
  linarith only [hp, hq, rowPower_total hs (X / g), rowPower_total hs X]

theorem halfStepTail_bound {T s : ℝ} (ht : 0 < T) (hs : 1 < s) {J X g : ℕ}
    (hg : 0 < g) (hx : g ≤ X) (hX : (X : ℝ) ≤ T * J) :
    |(g : ℝ) ^ (-s) * halfStepTail T s J X g| ≤ T * (X : ℝ) ^ (-s) := by
  have hu (r : ℕ) (hr : r ∈ Finset.Ioc (X / g) X) :
      0 ≤ pairedMass T J r + 1 ∧ pairedMass T J r + 1 ≤ T / (2 * r) :=
    pairedMass_defect ht (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hr).1)
      ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hr).2).trans hX)
  have hn : 0 ≤ halfStepTail T s J X g :=
    Finset.sum_nonneg fun r hr => mul_nonneg (by positivity) (hu r hr).1
  have hh : halfStepTail T s J X g ≤ T / 2 * rowPowerTail (s + 1) (X / g) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (rowPower_segment
      (by linarith : 1 < s + 1) (Nat.div_le_self X g)) (by positivity : 0 ≤ T / 2))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r hr
    have hr0 : 0 < (r : ℝ) :=
      Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hr).1)
    apply (mul_le_mul_of_nonneg_left (hu r hr).2 (by positivity : 0 ≤ (r : ℝ) ^ (-s))).trans_eq
    rw [show -(s + 1) = -s - 1 by ring, Real.rpow_sub_one hr0.ne']
    ring
  rw [abs_of_nonneg (mul_nonneg (by positivity) hn)]
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (g : ℝ) ^ (-s))).trans
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left (multiplesPowerTail_successor hs hg hx)
    (by positivity : 0 ≤ T / 2)).trans_eq
  ring

theorem commonDivisor_density {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    (Nat.gcd d e : ℝ) / Nat.lcm d e = (Nat.gcd d e : ℝ) ^ 2 / ((d : ℝ) * e) := by
  have hg : (0 : ℝ) < Nat.gcd d e := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left e hd)
  have hl : (0 : ℝ) < Nat.lcm d e := Nat.cast_pos.mpr (Nat.lcm_pos hd he)
  rw [show (d : ℝ) * e = (Nat.gcd d e : ℝ) * Nat.lcm d e by
    exact_mod_cast (Nat.gcd_mul_lcm d e).symm]
  field_simp

theorem completeEntry_bound {T s : ℝ} (ht : 0 < T) (hs : 1 < s) {J X d e : ℕ}
    (hd : 0 < d) (he : 0 < e) (hx : Nat.lcm d e ≤ X) (hX : (X : ℝ) ≤ T * J) :
    |completeEntry T s J X d e -
      ((Nat.gcd d e : ℝ) ^ (2 - s) / ((d : ℝ) * e) * completeBase T s J X +
        multiplesPowerTail s X (Nat.lcm d e))| ≤
      (2 + T * ((Nat.gcd d e : ℝ) ^ 2 / ((d : ℝ) * e))) * (X : ℝ) ^ (-s) := by
  let g := Nat.gcd d e
  let l := Nat.lcm d e
  have hg : 0 < g := Nat.gcd_pos_of_pos_left e hd
  have hg0 : 0 < (g : ℝ) := Nat.cast_pos.mpr hg
  have hgl : g ≤ l := (Nat.gcd_le_left e hd).trans
    (Nat.le_of_dvd (Nat.lcm_pos hd he) (Nat.dvd_lcm_left d e))
  have ha := multiplesPowerTail_compare hs hg hgl hx
  have hb := halfStepTail_bound ht hs hg (hgl.trans hx) hX
  have hp : (g : ℝ) ^ (2 - s) / ((d : ℝ) * e) = (g : ℝ) / l * (g : ℝ) ^ (-s) := by
    rw [sub_eq_add_neg, Real.rpow_add hg0, Real.rpow_two,
      show (g : ℝ) / l = (g : ℝ) ^ 2 / ((d : ℝ) * e) from commonDivisor_density hd he]
    ring
  rw [← commonDivisor_density hd he, hp]
  unfold completeEntry
  dsimp only
  rw [completePower_split T hs]
  unfold multiplesPowerTail at ha ⊢
  have hb' := mul_le_mul_of_nonneg_left (abs_le.mp hb).1 (by positivity : 0 ≤ (g : ℝ) / l)
  have hb'' := mul_le_mul_of_nonneg_left (abs_le.mp hb).2 (by positivity : 0 ≤ (g : ℝ) / l)
  dsimp only [g, l] at ha hb' hb'' ⊢
  rw [abs_le] at ha ⊢
  constructor <;> linarith only [ha.1, ha.2, hb', hb'']

end RiemannResearch.Analysis.ConreyBaluyot
