import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import RiemannResearch.Analysis.GaussianRayRotation
import Mathlib.Tactic.Ring
import RiemannResearch.Analysis.ConreyBaluyotGaussianEstermann
import RiemannResearch.Analysis.ConreyBaluyotCorrectedLambertProfile

/-! # Möbius cancellation across twists at a common ray frequency -/

noncomputable section
open Complex MeasureTheory Set
open scoped BigOperators
namespace RiemannResearch.Analysis.ConreyBaluyot

/-- The divisor weight obtained by collecting products of the two Lambert indices. -/
def divisorPowerSum (s : ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ n.divisors, (m : ℝ) ^ s

private theorem moebius_divisorPowerSum (s : ℝ) {t : ℕ} (ht : 0 < t) :
    (∑ h ∈ t.divisors, (ArithmeticFunction.moebius h : ℝ) * divisorPowerSum s (t / h)) =
      (t : ℝ) ^ s := by
  let F := fun h : ℕ => (h : ℝ) ^ s
  let G := divisorPowerSum s
  have hi := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := F) (g := G)).mp
    (fun _ _ => rfl) t ht
  simpa only [Nat.sum_divisorsAntidiagonal (fun a b => (ArithmeticFunction.moebius a : ℝ) * G b),
    F, G] using hi

private theorem divisorPowerSum_reflected (s : ℝ) {n : ℕ} (hn : 0 < n) :
    divisorPowerSum (-s) n = (n : ℝ) ^ (-s) * divisorPowerSum s n := by
  have hnR := Nat.cast_pos (α := ℝ).mpr hn
  let f := fun (h k : ℕ) => (k : ℝ) ^ (-s)
  have hleft := Nat.sum_divisorsAntidiagonal (n := n) f
  have hright := Nat.sum_divisorsAntidiagonal' (n := n) f
  have hflip : divisorPowerSum (-s) n = ∑ m ∈ n.divisors, ((n / m : ℕ) : ℝ) ^ (-s) := by
    simpa only [divisorPowerSum, f] using hright.symm.trans hleft
  rw [hflip, divisorPowerSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hm0 := Nat.cast_pos (α := ℝ).mpr (Nat.pos_of_mem_divisors hm)
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hm) hm0.ne', Real.div_rpow hnR.le hm0.le,
    Real.rpow_neg hm0.le, div_inv_eq_mul]

private theorem weighted_moebius_divisorPowerSum (s : ℝ) {t : ℕ} (ht : 0 < t) :
    (∑ h ∈ t.divisors, (ArithmeticFunction.moebius h : ℝ) * (h : ℝ) ^ (-s) *
      divisorPowerSum (-s) (t / h)) = 1 := by
  have htR := Nat.cast_pos (α := ℝ).mpr ht
  calc
    _ = (t : ℝ) ^ (-s) * ∑ h ∈ t.divisors, (ArithmeticFunction.moebius h : ℝ) *
        divisorPowerSum s (t / h) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      have hd := Nat.dvd_of_mem_divisors hh
      have he := Nat.mul_div_cancel' hd
      have hk : 0 < t / h := Nat.div_pos (Nat.le_of_dvd ht hd) (Nat.pos_of_mem_divisors hh)
      have hp : (h : ℝ) ^ (-s) * ((t / h : ℕ) : ℝ) ^ (-s) = (t : ℝ) ^ (-s) := by
        rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul, he]
      rw [divisorPowerSum_reflected s hk, ← hp]
      ring
    _ = 1 := by rw [moebius_divisorPowerSum s ht, ← Real.rpow_add htR, neg_add_cancel, Real.rpow_zero]

/-- Complete divisor cancellation in a ray with fixed product frequency.
The scalar parameter c is A*y^(-δ) for the amplitude-corrected compact profile. -/
theorem powerProfile_complete_divisor_sum (δ c : ℝ) {t : ℕ} (ht : 0 < t) :
    (∑ h ∈ t.divisors, (ArithmeticFunction.moebius h : ℝ) *
      ((1 - c * (h : ℝ) ^ δ) / (1 - c)) * (h : ℝ) ^ (-δ) * divisorPowerSum (-δ) (t / h)) =
      (1 - c * (t : ℝ) ^ (-δ)) / (1 - c) := by
  calc
    _ = ((∑ h ∈ t.divisors, (ArithmeticFunction.moebius h : ℝ) * (h : ℝ) ^ (-δ) *
          divisorPowerSum (-δ) (t / h)) -
        c * ∑ h ∈ t.divisors, (ArithmeticFunction.moebius h : ℝ) *
          divisorPowerSum (-δ) (t / h)) / (1 - c) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro h hh
      have hp := Real.rpow_pos_of_pos (Nat.cast_pos (α := ℝ).mpr (Nat.pos_of_mem_divisors hh)) δ
      have he : (h : ℝ) ^ δ * (h : ℝ) ^ (-δ) = 1 := by
        rw [Real.rpow_neg (Nat.cast_nonneg h), mul_inv_cancel₀ hp.ne']
      calc
        _ = ((ArithmeticFunction.moebius h : ℝ) * (h : ℝ) ^ (-δ) *
             divisorPowerSum (-δ) (t / h) - c * (ArithmeticFunction.moebius h : ℝ) *
             ((h : ℝ) ^ δ * (h : ℝ) ^ (-δ)) * divisorPowerSum (-δ) (t / h)) / (1 - c) := by ring
        _ = _ := by rw [he]; ring
    _ = _ := by rw [weighted_moebius_divisorPowerSum δ ht, moebius_divisorPowerSum (-δ) ht]

/-- The signed divisor row at the common frequency index t. -/
def primitiveRayDivisorRow (a : ℕ → ℂ) (δ : ℝ) (t : ℕ) : ℂ :=
  ∑ h ∈ t.divisors, a h * (((h : ℝ) ^ (-δ) * divisorPowerSum (-δ) (t / h) : ℝ) : ℂ)

/-- Complete frequency rows use all head divisors when t lies in the head. -/
theorem primitiveRayDivisorRow_eq_of_power_profile {a : ℕ → ℂ} {δ c : ℝ} {t : ℕ}
    (ht : 0 < t) (ha : ∀ h ∈ t.divisors, a h = ((ArithmeticFunction.moebius h : ℤ) : ℂ) *
      (((1 - c * (h : ℝ) ^ δ) / (1 - c) : ℝ) : ℂ)) :
    primitiveRayDivisorRow a δ t = (((1 - c * (t : ℝ) ^ (-δ)) / (1 - c) : ℝ) : ℂ) := by
  rw [← powerProfile_complete_divisor_sum δ c ht, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro h hh
  rw [ha h hh]
  push_cast
  ring

/-- A coefficient error linear in h/y gives an explicit residual on each
signed frequency row, before summation over frequencies and common multipliers. -/
theorem primitiveRayDivisorRow_error {a b : ℕ → ℂ} (δ E : ℝ) (t : ℕ)
    (hab : ∀ h ∈ t.divisors, ‖a h - b h‖ ≤ E * (h : ℝ)) :
    ‖primitiveRayDivisorRow a δ t - primitiveRayDivisorRow b δ t‖ ≤
      E * ∑ h ∈ t.divisors, (h : ℝ) ^ (1 - δ) * divisorPowerSum (-δ) (t / h) := by
  rw [primitiveRayDivisorRow, primitiveRayDivisorRow, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro h hh
  have hp := Nat.cast_pos (α := ℝ).mpr (Nat.pos_of_mem_divisors hh)
  have hs : 0 ≤ divisorPowerSum (-δ) (t / h) := Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hn := mul_nonneg (Real.rpow_nonneg hp.le (-δ)) hs
  rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
  have he : (h : ℝ) * (h : ℝ) ^ (-δ) = (h : ℝ) ^ (1 - δ) := by
    rw [sub_eq_add_neg, Real.rpow_add hp, Real.rpow_one]
  calc
    _ ≤ E * (h : ℝ) * ((h : ℝ) ^ (-δ) * divisorPowerSum (-δ) (t / h)) :=
      mul_le_mul_of_nonneg_right (hab h hh) hn
    _ = _ := by rw [← he]; ring

/-- Every representation m n h=t has the same frequency t/k. The whole
inner divisor row therefore multiplies one kernel, pointwise in the center. -/
theorem complete_frequency_divisor_sum (a : ℕ → ℂ) (δ : ℝ) (t : ℕ) (F : ℕ → ℂ) :
    (∑ h ∈ t.divisors, a h * (((h : ℝ) ^ (-δ) : ℝ) : ℂ) *
      ∑ m ∈ (t / h).divisors, (((m : ℝ) ^ (-δ) : ℝ) : ℂ) * F (m * ((t / h) / m) * h)) =
      primitiveRayDivisorRow a δ t * F t := by
  rw [primitiveRayDivisorRow, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro h hh
  have hinner : (∑ m ∈ (t / h).divisors, (((m : ℝ) ^ (-δ) : ℝ) : ℂ) * F (m * ((t / h) / m) * h)) =
        (divisorPowerSum (-δ) (t / h) : ℂ) * F t := by
    rw [divisorPowerSum, Complex.ofReal_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm),
      Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hh)]
  rw [hinner, Complex.ofReal_mul]
  ring

/-- The arithmetic frequency in the signed Gaussian ray is constant on
the complete divisor row, including at a moving center u. -/
theorem gaussianRayIntegrand_complete_divisor_row (a : ℕ → ℂ) (δ : ℝ) (t k : ℕ)
    (l Δ u φ τ r : ℝ) :
    (∑ h ∈ t.divisors, a h * (((h : ℝ) ^ (-δ) : ℝ) : ℂ) *
      ∑ m ∈ (t / h).divisors, (((m : ℝ) ^ (-δ) : ℝ) : ℂ) *
        Complex.gaussianRayIntegrand l Δ u
          (τ * (2 * Real.pi * (((m * ((t / h) / m) * h : ℕ) : ℝ) / (k : ℝ)))) (τ * φ) r) =
      primitiveRayDivisorRow a δ t *
        Complex.gaussianRayIntegrand l Δ u (τ * (2 * Real.pi * ((t : ℝ) / (k : ℝ)))) (τ * φ) r :=
  complete_frequency_divisor_sum a δ t
    (fun v => Complex.gaussianRayIntegrand l Δ u (τ * (2 * Real.pi * ((v : ℝ) / (k : ℝ)))) (τ * φ) r)

/-- Complete divisor rows of the amplitude-corrected compact coefficients. -/
theorem correctedCompactMollifier_divisor_row {t : ℕ} (ht : 0 < t)
    {y : ℝ} (hy : (t : ℝ) ≤ y) (A δ : ℝ) :
    primitiveRayDivisorRow (correctedCompactMollifierCoefficient A δ y) δ t =
      (((1 - (A * y ^ (-δ)) * (t : ℝ) ^ (-δ)) / (1 - A * y ^ (-δ)) : ℝ) : ℂ) := by
  have hy0 := (Nat.cast_pos.mpr ht).trans_le hy
  apply primitiveRayDivisorRow_eq_of_power_profile ht
  intro h hh
  have hhY := (Nat.cast_le.mpr (Nat.le_of_dvd ht (Nat.dvd_of_mem_divisors hh))).trans hy
  rw [correctedCompactMollifierCoefficient, if_pos hhY, Real.div_rpow (Nat.cast_nonneg _) hy0.le,
    Real.rpow_neg hy0.le]
  congr 2 <;> ring

/-- Error of the actual signed ray coefficient at a complete product index. -/
theorem actual_corrected_divisor_row_error {σ y : ℝ} {t : ℕ}
    (hσ : 1 / 2 < σ) (hd : 2 * σ - 1 ≤ 1 / 2) (hy : 6 ≤ y)
    (hw : 1 / 3 ≤ (weight σ y).re) (ht : 0 < t) (hty : (t : ℝ) ≤ y) :
    let δ := 2 * σ - 1
    let c := lambertCorrectionAmplitude σ * y ^ (-δ)
    ‖primitiveRayDivisorRow (mollifierCoefficient σ y) δ t -
        (((1 - c * (t : ℝ) ^ (-δ)) / (1 - c) : ℝ) : ℂ)‖ ≤
      (4 * δ / y) * ∑ h ∈ t.divisors,
        (h : ℝ) ^ (1 - δ) * divisorPowerSum (-δ) (t / h) := by
  dsimp only
  rw [← correctedCompactMollifier_divisor_row ht hty]
  apply primitiveRayDivisorRow_error
  intro h hh
  exact (mollifierCoefficient_corrected_error hσ hd hy hw (Nat.pos_of_mem_divisors hh)
    ((Nat.cast_le.mpr (Nat.le_of_dvd ht (Nat.dvd_of_mem_divisors hh))).trans hty)).trans_eq (by ring)

/-- At an arbitrary positive product index the signed boundary term is
exactly the contribution of the divisors removed by the compact cutoff. -/
theorem correctedCompactMollifier_divisor_row_with_boundary {t : ℕ} (ht : 0 < t)
    {y : ℝ} (hy : 0 < y) (A δ : ℝ) :
    let c := A * y ^ (-δ)
    primitiveRayDivisorRow (correctedCompactMollifierCoefficient A δ y) δ t +
      ∑ h ∈ t.divisors.filter (fun h : ℕ => ¬ (h : ℝ) ≤ y),
        (ArithmeticFunction.moebius h : ℂ) * (((1 - c * (h : ℝ) ^ δ) / (1 - c) : ℝ) : ℂ) *
        (((h : ℝ) ^ (-δ) * divisorPowerSum (-δ) (t / h) : ℝ) : ℂ) =
      (((1 - c * (t : ℝ) ^ (-δ)) / (1 - c) : ℝ) : ℂ) := by
  classical
  let c := A * y ^ (-δ)
  let full := fun h : ℕ => (ArithmeticFunction.moebius h : ℂ) *
    (((1 - c * (h : ℝ) ^ δ) / (1 - c) : ℝ) : ℂ)
  let W := fun h : ℕ => (((h : ℝ) ^ (-δ) * divisorPowerSum (-δ) (t / h) : ℝ) : ℂ)
  let P := fun h : ℕ => (h : ℝ) ≤ y
  have hfull := primitiveRayDivisorRow_eq_of_power_profile (a := full) (δ := δ) (c := c)
    ht (fun _ _ => rfl)
  change primitiveRayDivisorRow _ δ t + ∑ h ∈ t.divisors.filter (fun h => ¬ P h),
    full h * W h = _
  rw [← hfull, primitiveRayDivisorRow, primitiveRayDivisorRow]
  change (∑ h ∈ t.divisors, correctedCompactMollifierCoefficient A δ y h * W h) +
    (∑ h ∈ t.divisors.filter (fun h => ¬ P h), full h * W h) =
    ∑ h ∈ t.divisors, full h * W h
  have hc : ∀ h, correctedCompactMollifierCoefficient A δ y h =
      if P h then full h else 0 := by
    intro h
    by_cases hp : P h
    · rw [correctedCompactMollifierCoefficient, if_pos hp, if_pos hp]
      dsimp only [full, c]
      rw [Real.div_rpow (Nat.cast_nonneg _) hy.le, Real.rpow_neg hy.le]
      congr 2 <;> ring
    · rw [correctedCompactMollifierCoefficient, if_neg hp, if_neg hp]
  have hcut : (∑ h ∈ t.divisors, correctedCompactMollifierCoefficient A δ y h * W h) =
      ∑ h ∈ t.divisors.filter P, full h * W h := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro h hh
    rw [hc h]
    split_ifs <;> simp
  rw [hcut]
  exact Finset.sum_filter_add_sum_filter_not _ P _

/-- The signed cancellation remains exact after averaging over any finite
center interval. Taking F to be the paired integrated Gaussian ray allows a
common angle and arbitrary moving centers. -/
theorem center_integral_corrected_complete_row {t : ℕ} (ht : 0 < t)
    {y : ℝ} (hy : (t : ℝ) ≤ y) (A δ L R : ℝ) (F : ℝ → ℕ → ℂ) :
    let c := A * y ^ (-δ)
    (∫ u in L..R, ∑ h ∈ t.divisors, correctedCompactMollifierCoefficient A δ y h *
      (((h : ℝ) ^ (-δ) : ℝ) : ℂ) *
      ∑ m ∈ (t / h).divisors, (((m : ℝ) ^ (-δ) : ℝ) : ℂ) *
        F u (m * ((t / h) / m) * h)) =
      (((1 - c * (t : ℝ) ^ (-δ)) / (1 - c) : ℝ) : ℂ) *
      (∫ u in L..R, F u t) := by
  dsimp only
  simp_rw [complete_frequency_divisor_sum, correctedCompactMollifier_divisor_row ht hy]
  exact intervalIntegral.integral_const_mul _ _

#print axioms actual_corrected_divisor_row_error

end RiemannResearch.Analysis.ConreyBaluyot
