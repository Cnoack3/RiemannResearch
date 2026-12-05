import RiemannResearch.Analysis.ReciprocalMellinFixedEndpoint
import RiemannResearch.RH.ReciprocalSquareTailBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Positive sign of the fixed reciprocal right-edge constant
The primes 2 and 3 pay more than a rigorous bound for the entire absolute
tail above 16. Every intermediate Euler term has nonnegative sign. The
result gives an unconditional negative threshold for the remaining three
signed sides of the dyadic Mellin rectangle.
-/
noncomputable section
open Filter Set
open scoped BigOperators ArithmeticFunction Topology
namespace RiemannResearch.Analysis.ReciprocalMellinSides
open ZeroOrdinate RiemannResearch.RH.ReciprocalSquareTailBounds
open RiemannResearch.RH.CRTBlock RiemannResearch.RH.ZetaTwoProbability

private theorem fixedCoefficient_ge_sine {x : ℝ} (hx : 0 < x) (hp : x ≤ Real.pi) :
    (9 / 8) * (Real.sin x / x) ≤ fixedCoefficient x := by
  let g := fun t : ℝ => Real.sin t - t * Real.cos t
  have hd (t : ℝ) : HasDerivAt g (t * Real.sin t) t := by
    convert (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t)) using 1
    <;> first | rfl | (dsimp [g]; ring)
  have hm : MonotoneOn g (Icc 0 Real.pi) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by unfold g;fun_prop)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    intro t ht
    have hmem := interior_subset ht
    rw [(hd t).deriv]
    exact mul_nonneg hmem.1 (Real.sin_nonneg_of_mem_Icc hmem)
  have h := hm (show (0 : ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩) ⟨hx.le, hp⟩ hx.le
  simp [g] at h
  have ht : Real.cos x / x - Real.sin x / x ^ 2 = (x * Real.cos x - Real.sin x) / x ^ 2 := by field_simp <;> ring
  unfold fixedCoefficient
  rw [ht]
  have hh := div_nonpos_of_nonpos_of_nonneg (show x * Real.cos x - Real.sin x ≤ 0 by linarith only [h]) (sq_nonneg x)
  linarith

private theorem fixedCoefficient_head {x : ℝ} (hx : 0 < x) (hp : x ≤ Real.pi) :
    (9 / 8) * (1 - x ^ 2 / 6) ≤ fixedCoefficient x := by
  apply le_trans _ (fixedCoefficient_ge_sine hx hp)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [le_div_iff₀ hx]
  linarith only [(by nlinarith [Real.sin_gt_sub_cube hx] : (1 - x ^ 2 / 6) * x ≤ Real.sin x)]

private theorem fixed_abs_large {x : ℝ} (hx : 2 ≤ x) :
    |fixedCoefficient x| ≤ (27 / 8) / x := by
  have hp : 0 < x := by linarith
  have he : x * fixedCoefficient x =
      (9 / 8 + 3 / (2 * x)) * Real.sin x - (3 / 2) * Real.cos x := by
    unfold fixedCoefficient
    field_simp
    ring
  have hh : 3 / (2 * x) ≤ 3 / 4 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have hnum : |x * fixedCoefficient x| ≤ 27 / 8 := by
    rw [he]
    have hab (v z : ℝ) : |v - z| ≤ |v| + |z| := by simpa [sub_eq_add_neg] using abs_add_le v (-z)
    apply (hab _ _).trans
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 9 / 8 + 3 / (2 * x)), abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    have h1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one x) (by positivity : 0 ≤ 9 / 8 + 3 / (2 * x))
    have h2 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one x) (by norm_num : (0 : ℝ) ≤ 3 / 2)
    linarith
  rw [le_div_iff₀ hp, mul_comm]
  simpa [abs_mul, abs_of_pos hp] using hnum

private def entry (j : ℕ) := mangoldtSquareCoeff (j + 2) * fixedCoefficient (Real.log (j + 2 : ℕ))

private theorem log16 : Real.log 16 = 4 * Real.log 2 := by
  rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
  norm_num

private theorem head_lower : 15 / 64 ≤ ∑ j ∈ Finset.range 15, entry j := by
  have h2l : (2 / 3 : ℝ)≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2u : Real.log 2 ≤ 3 / 4 := by linarith [Real.log_two_lt_d9]
  have h3l : 1 ≤ Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).2 Real.exp_one_lt_three |>.le
  have h3u : Real.log 3 ≤ 3 / 2 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≤ 2 ^ 2)
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  have h2f : 15 / 16 ≤ fixedCoefficient (Real.log 2) := by
    have h := fixedCoefficient_head (x := Real.log 2) (by linarith) (by linarith [Real.pi_gt_three])
    have hsq := mul_self_le_mul_self (by linarith : 0 ≤ Real.log 2) (by linarith : Real.log 2 ≤ 1)
    nlinarith
  have h3f : 45 / 64 ≤ fixedCoefficient (Real.log 3) := by
    have h := fixedCoefficient_head (x := Real.log 3) (by linarith) (by linarith [Real.pi_gt_three])
    have hsq := mul_self_le_mul_self (by linarith : 0 ≤ Real.log 3) h3u
    nlinarith
  have e0 : 5 / 32 ≤ entry 0 := by
    have h := mul_le_mul h2l h2f (by norm_num : (0 : ℝ) ≤ 15 / 16) (by linarith)
    norm_num [entry, mangoldtSquareCoeff, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    <;> nlinarith
  have e1 : 5 / 64 ≤ entry 1 := by
    have h := mul_le_mul h3l h3f (by norm_num : (0 : ℝ) ≤ 45 / 64) (by linarith)
    norm_num [entry, mangoldtSquareCoeff, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three]
    <;> nlinarith
  have hsub : Finset.range 2 ⊆ Finset.range 15 := Finset.range_mono (by norm_num)
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := entry) hsub (by
    intro j hj _
    have hn : j + 2 ≤ 16 := by have := Finset.mem_range.mp hj; omega
    have hl := Real.log_le_log (by positivity : (0 : ℝ) < (j + 2 : ℕ)) (show ((j + 2 : ℕ) : ℝ) ≤ 16 by exact_mod_cast hn)
    have hp : 0 < Real.log (j + 2 : ℕ) := Real.log_pos (by exact_mod_cast (show 1 < j + 2 by omega))
    have hpi : Real.log (j + 2 : ℕ) ≤ Real.pi := by rw [log16] at hl;linarith [Real.pi_gt_three]
    apply mul_nonneg (mangoldtSquareCoeff_nonneg _)
    exact (mul_nonneg (by norm_num) (div_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hp.le, hpi⟩) hp.le)).trans
      (fixedCoefficient_ge_sine hp hpi))
  calc
    (15 / 64 : ℝ) ≤ entry 0 + entry 1 := by linarith only [e0, e1]
    _ = ∑ j ∈ Finset.range 2, entry j := by simp [Finset.sum_range_succ]
    _ ≤ _ := hh

private theorem tail_bound : |∑' j : ℕ, entry (j + 15)| ≤ 27 / 128 := by
  have h17 : Summable (fun j : ℕ => 1 / ((j : ℝ) + 17) ^ 2) := reciprocalSquareSeries_summable_pos (by norm_num : (0 : ℝ) < 17)
  have hs := (summable_nat_add_iff 15).2 (show Summable entry from fixedCoefficient_summable)
  have hbd (j : ℕ) : |entry (j + 15)| ≤ (27 / 8) * (1 / ((j : ℝ) + 17) ^ 2) := by
    let n := j + 15 + 2
    have hn : (16 : ℝ) ≤ (n : ℝ) := by dsimp [n]; exact_mod_cast (show 16 ≤ j + 15 + 2 by omega)
    have hx : 2 ≤ Real.log n := by
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hn
      rw [log16] at h
      linarith [Real.log_two_gt_d9]
    have hp : 0 < Real.log n := by linarith
    unfold entry
    change |mangoldtSquareCoeff n * fixedCoefficient (Real.log n)| ≤ _
    rw [abs_mul, abs_of_nonneg (mangoldtSquareCoeff_nonneg _)]
    apply (mul_le_mul (div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log (sq_nonneg _))
      (fixed_abs_large hx) (abs_nonneg _) (by positivity : 0 ≤ Real.log n / (n : ℝ) ^ 2)).trans
    have hcast : (n : ℝ) = (j : ℝ) + 17 := by dsimp [n]; push_cast; ring
    have hcancel (p q : ℝ) (h : p ≠ 0) :
        p / q ^ 2 * ((27 / 8) / p) = (27 / 8) * (1 / q ^ 2) := by
      calc
        _ = (p * p⁻¹) * ((27 / 8) * (1 / q ^ 2)) := by ring
        _ = _ := by rw [mul_inv_cancel₀ h, one_mul]
    rw [hcancel _ _ hp.ne', hcast]
  have ht := (h17.mul_left (27 / 8 : ℝ)).of_nonneg_of_le (fun j => abs_nonneg _) hbd
  have htri := norm_tsum_le_tsum_norm hs.norm
  have hle := ht.tsum_le_tsum hbd (h17.mul_left (27 / 8 : ℝ))
  have h17b : ∑' j : ℕ, 1 / ((j : ℝ) + 17) ^ 2 ≤ 1 / 16 := by
    rw [← trigamma_eq_series (by norm_num : (0 : ℝ) < 17)]
    exact (trigamma_sandwich 17 (by norm_num)).2.trans (by norm_num [upper])
  rw [tsum_mul_left] at hle
  simp only [Real.norm_eq_abs] at htri
  linarith

/-- A certified strictly positive signed compensation threshold. -/
theorem rightConstant_lower : 3 / (256 * Real.pi) ≤ rightConstant := by
  have h := (show Summable entry from fixedCoefficient_summable).sum_add_tsum_nat_add 15
  have ht := (abs_le.mp tail_bound).1
  have hh := head_lower
  change 3 / (256 * Real.pi) ≤ (∑' j, entry j) / (2 * Real.pi)
  rw [le_div_iff₀ (by positivity)]
  have hr : 3 / (256 * Real.pi) * (2 * Real.pi) = 3 / 128 := by field_simp <;> ring
  rw [hr]
  linarith

#print axioms rightConstant_lower
end RiemannResearch.Analysis.ReciprocalMellinSides
