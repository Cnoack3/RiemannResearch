import RiemannResearch.Analysis.MicroscopicCrowding
import RiemannResearch.Analysis.DyadicOrdinateFourthMoment
import Mathlib.Tactic

/-! # From exponential crowding costs to arbitrary fixed moments

A final term at the last available level pays for the entire remaining
tail, using only the classical local zero bound. No density estimate at
levels larger than a fixed multiple of log log T is needed.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
namespace RiemannResearch.Analysis.VerticalDisk
open ActualZeroOrdinate ActualZeroWindowVariance MicroscopicCountTail

def weight (n k : ℕ) : ℝ := (64000*(k:ℝ))^n

theorem weight_nonneg (n k : ℕ) : 0 ≤ weight n k := by unfold weight; positivity

theorem summable_weight (n : ℕ) :
    Summable (fun k : ℕ => weight n k * Real.exp (-(k:ℝ)/2)) := by
  have hs := (Real.summable_pow_mul_exp_neg_nat_mul n (show (0:ℝ)<1/2 by norm_num)).mul_left
    ((64000:ℝ)^n)
  refine hs.congr fun k => ?_
  simp only [weight,mul_pow, mul_assoc, show -(1/2:ℝ)*k = -(k:ℝ)/2 by ring]

theorem moment_envelope (n m K : ℕ) (hm : 2 ≤ m) (hmK : m ≤ K) (y M : ℝ)
    (hy : 0 ≤ y) (hM : y ≤ M) (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k)
    (h : ∀ k ∈ Finset.Icc m K, 31000*(k:ℝ) < y → 1 ≤ f k) :
    y^n ≤ weight n m + (∑ k ∈ Finset.Icc m K, weight n k * f k) + M^n * f K := by
  have hW := weight_nonneg n m
  have hM0 := hy.trans hM
  have h0 (k : ℕ) (_ : k ∈ Finset.Icc m K) := mul_nonneg (weight_nonneg n k) (hf k)
  have hS := Finset.sum_nonneg h0
  have hL := mul_nonneg (pow_nonneg hM0 n) (hf K)
  by_cases hl : 31000*(K:ℝ) < y
  · have hK := h K (Finset.mem_Icc.mpr ⟨hmK,le_rfl⟩) hl
    exact (pow_le_pow_left₀ hy hM n).trans ((le_mul_of_one_le_right (pow_nonneg hM0 _) hK).trans
      (le_add_of_nonneg_left (add_nonneg hW hS)))
  refine le_add_of_le_of_nonneg ?_ hL
  by_cases hs : y ≤ 32000*(m:ℝ)
  · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ hy
      (by linarith [Nat.cast_nonneg (α:=ℝ) m] : y ≤ 64000*(m:ℝ)) _) hS
  let j := ⌊y/32000⌋₊
  have hj : (j:ℝ) ≤ y/32000 := Nat.floor_le (by positivity)
  have hj' : y/32000 < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hmj : m ≤ j := Nat.le_floor (by linarith)
  have hj2 : (2:ℝ) ≤ j := by exact_mod_cast hm.trans hmj
  have hjK : (j:ℝ) ≤ K := by linarith [Nat.cast_nonneg (α:=ℝ) K]
  have hjm : j ∈ Finset.Icc m K := Finset.mem_Icc.mpr ⟨hmj,by exact_mod_cast hjK⟩
  apply le_add_of_nonneg_of_le hW
  apply le_trans _ (Finset.single_le_sum h0 hjm)
  have hjc := h j hjm (by linarith)
  exact (pow_le_pow_left₀ hy (by linarith : y ≤ 64000*(j:ℝ)) n).trans
    (le_mul_of_one_le_right (weight_nonneg n j) hjc)

def weightTotal (n : ℕ) := ∑' k : ℕ, weight n k * Real.exp (-(k:ℝ)/2)

theorem weightTotal_nonneg (n : ℕ) : 0 ≤ weightTotal n :=
  tsum_nonneg fun k => mul_nonneg (weight_nonneg n k) (Real.exp_pos _).le

theorem integrated_envelope {n m K : ℕ} {a b T M D L : ℝ}
    (hm : 2 ≤ m) (hmK : m ≤ K) (hab : a ≤ b) (hlen : b-a ≤ T)
    (hD : 0 ≤ D) (hL : M^n * Real.exp (-(K:ℝ)/2) ≤ L)
    (y : ℝ → ℝ) (f : ℕ → ℝ → ℝ)
    (hi : IntervalIntegrable (fun t => y t ^ n) volume a b)
    (hy : ∀ t ∈ Icc a b, 0 ≤ y t ∧ y t ≤ M)
    (hf : ∀ k t, 0 ≤ f k t)
    (hc : ∀ k ∈ Finset.Icc m K, IntervalIntegrable (f k) volume a b ∧
      (∫ t in a..b, f k t) ≤ D*T*Real.exp (-(k:ℝ)/2) ∧
      ∀ t ∈ Icc a b, 31000*(k:ℝ) < y t → 1 ≤ f k t) :
    (∫ t in a..b, y t ^ n) ≤ (weight n m + weightTotal n * D + L * D) * T := by
  let S := Finset.Icc m K
  have ht : 0 ≤ T := by linarith
  have hm0 := (hy a ⟨le_rfl,hab⟩).1.trans (hy a ⟨le_rfl,hab⟩).2
  have hk : K ∈ S := Finset.mem_Icc.mpr ⟨hmK,le_rfl⟩
  have hs (k : ℕ) (h : k ∈ S) :
      IntervalIntegrable (fun t => weight n k * f k t) volume a b :=
    (hc k h).1.const_mul _
  have hsi : IntervalIntegrable (fun t => ∑ k ∈ S, weight n k * f k t) volume a b := by
    have hfun : (fun t => ∑ k ∈ S, weight n k * f k t) =
        ∑ k ∈ S, (fun t => weight n k * f k t) := by
      funext t
      rw [Finset.sum_apply]
    rw [hfun]
    exact IntervalIntegrable.sum S hs
  have hki := (hc K hk).1.const_mul (M^n)
  have hmi : IntervalIntegrable (fun _ => weight n m) volume a b := intervalIntegrable_const
  refine (intervalIntegral.integral_mono_on hab hi ((hmi.add hsi).add hki)
    (fun t h => moment_envelope n m K hm hmK (y t) M (hy t h).1 (hy t h).2
      (fun k => f k t) (fun k => hf k t) (fun k h' => (hc k h').2.2 t h))).trans ?_
  rw [intervalIntegral.integral_add (hmi.add hsi) hki, intervalIntegral.integral_add hmi hsi,
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_finsetSum hs,
    intervalIntegral.integral_const_mul]
  have hsum : (∑ k ∈ S, ∫ t in a..b, weight n k * f k t) ≤ weightTotal n * (D*T) := by
    have hle := (summable_weight n).sum_le_tsum S (fun k _ =>
      mul_nonneg (weight_nonneg n k) (Real.exp_pos _).le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hle (show 0 ≤ D*T by positivity))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k h => ?_
    rw [intervalIntegral.integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (hc k h).2.1 (weight_nonneg n k)).trans
    exact le_of_eq (by ring)
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hlen (weight_nonneg n m))
    hsum) (mul_le_mul_of_nonneg_left (hc K hk).2.1 (pow_nonneg hm0 n))).trans
  linarith only [mul_le_mul_of_nonneg_right hL (show 0 ≤ D*T by positivity)]

end RiemannResearch.Analysis.VerticalDisk
