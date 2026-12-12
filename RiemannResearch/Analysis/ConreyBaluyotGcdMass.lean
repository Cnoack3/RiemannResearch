/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PowerSumCutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import RiemannResearch.NumberTheory.DivisorIncidence

/-!
# A linear bound for the square of the common-divisor factor

The endpoint correction in the complete row has weight gcd(d,e)²/(de).
Dominate it by summing over all common divisors, then use the power-sum
bounds at exponents 3/4 and 1/2. The resulting constant is absolute.
-/

noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ConreyBaluyot

open RiemannResearch.NumberTheory.DivisorIncidence

theorem sum_on_multiples {M q : ℕ} (hq : 0 < q) (f : ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 M, if q ∣ n then f n else 0) =
      ∑ j ∈ Finset.Icc 1 (M / q), f (j * q) := by
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun j _ => j * q)
  · intro j hj
    obtain ⟨hj1,hjM⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.mul_pos hj1 hq, (Nat.le_div_iff_mul_le hq).mp hjM⟩, dvd_mul_left q j⟩
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_right hq h
  · intro n hn
    obtain ⟨h,hdiv⟩ := Finset.mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp h
    exact ⟨n / q, Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₁ hdiv) hq,
      Nat.div_le_div_right h₂⟩, Nat.div_mul_cancel hdiv⟩
  · intro j _
    rfl

theorem floor_nat_ratio (X : ℕ) {q : ℕ} (hq : 0 < q) :
    ⌊(X : ℝ) / q⌋₊ = X / q := by
  apply eq_of_forall_le_iff
  intro i
  rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by positivity : 0 < (q : ℝ)),
    Nat.le_div_iff_mul_le hq]
  norm_cast

private theorem common_harmonic_bound {N q : ℕ} (hq : 0 < q) (hqN : q ≤ N) :
    (∑ d ∈ Finset.Icc 1 N, if q ∣ d then (q : ℝ) / d else 0) ^ 2 ≤
      16 * (N : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hN0 : 0 < (N : ℝ) := Nat.cast_pos.mpr (hq.trans_le hqN)
  have he := PowerSumCutoff.head_le
    ((one_le_div hq0).mpr (Nat.cast_le.mpr hqN)) (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)
  rw [floor_nat_ratio N hq, show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num] at he
  rw [sum_on_multiples hq (fun n => (q : ℝ) / n), sum_Icc_one]
  have h : (∑ i ∈ Finset.range (N / q), (q : ℝ) / ((↑((i + 1) * q) : ℝ))) ≤
      ((N : ℝ) / q) ^ (1 / 4 : ℝ) / (1 / 4) := by
    apply le_trans _ he
    apply Finset.sum_le_sum
    intro i _
    push_cast
    rw [show (q : ℝ) / (((i : ℝ) + 1) * q) = ((i : ℝ) + 1) ^ (-(1 : ℝ)) by
      rw [Real.rpow_neg (by positivity), Real.rpow_one]; field_simp]
    exact Real.rpow_le_rpow_of_exponent_le (by simp) (by norm_num)
  apply (pow_le_pow_left₀ (by positivity) h 2).trans
  rw [div_pow, ← Real.rpow_two, ← Real.rpow_mul (by positivity),
    show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num,
    Real.div_rpow hN0.le hq0.le, Real.rpow_neg hq0.le]
  exact le_of_eq (by ring)

theorem gcd_square_mass_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
      (Nat.gcd d e : ℝ) ^ 2 / ((d : ℝ) * e)) ≤ 32 * (N : ℝ) := by
  let S := Finset.Icc 1 N
  let f := fun q d : ℕ => if q ∣ d then (q : ℝ) / d else 0
  have hf (q d : ℕ) : 0 ≤ f q d := by unfold f; split <;> positivity
  trans ∑ d ∈ S, ∑ e ∈ S, ∑ q ∈ S, f q d * f q e
  · apply Finset.sum_le_sum
    intro d hd
    apply Finset.sum_le_sum
    intro e _
    have hg : Nat.gcd d e ∈ S := Finset.mem_Icc.mpr
      ⟨Nat.gcd_pos_of_pos_left e (Finset.mem_Icc.mp hd).1,
        (Nat.gcd_le_left e (Finset.mem_Icc.mp hd).1).trans (Finset.mem_Icc.mp hd).2⟩
    apply le_trans _ (Finset.single_le_sum (f := fun q => f q d * f q e)
      (fun q _ => mul_nonneg (hf q d) (hf q e)) hg)
    simp only [f, if_pos (Nat.gcd_dvd_left d e), if_pos (Nat.gcd_dvd_right d e)]
    exact le_of_eq (by ring)
  have hswap (d : ℕ) : (∑ e ∈ S, ∑ q ∈ S, f q d * f q e) =
      ∑ q ∈ S, ∑ e ∈ S, f q d * f q e := Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  trans ∑ q ∈ S, 16 * (N : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ))
  · apply Finset.sum_le_sum
    intro q hq
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← sq]
    exact common_harmonic_bound (Finset.mem_Icc.mp hq).1 (Finset.mem_Icc.mp hq).2
  have ha := PowerSumCutoff.head_le (Nat.one_le_cast.mpr hN : (1 : ℝ) ≤ N)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [Nat.floor_natCast, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at ha
  unfold S
  rw [← Finset.mul_sum, sum_Icc_one]
  push_cast
  apply (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 16 * (N : ℝ) ^ (1 / 2 : ℝ))).trans
  rw [← Real.sqrt_eq_rpow]
  nlinarith only [Real.sq_sqrt (Nat.cast_nonneg N)]

end RiemannResearch.Analysis.ConreyBaluyot
