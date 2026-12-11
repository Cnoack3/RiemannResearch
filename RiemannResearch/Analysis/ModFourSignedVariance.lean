import RiemannResearch.Analysis.ModFourSignedMain
import RiemannResearch.Analysis.ModFourVarianceGRH
import RiemannResearch.Analysis.ModFourPrimeVariance
import RiemannResearch.Analysis.FiniteWindowCovariance
import RiemannResearch.NumberTheory.ChiFourCorrelation
import RiemannResearch.NumberTheory.ChiFourPrimeTwo
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# A one-sided prime-pair criterion for the Dirichlet beta function

Source: user-provided signed variance argument. We keep the full overlap,
the prime two term and every endpoint in the exact equality. The singular
series is a centering function only. No pointwise pair conjecture is used.
-/

noncomputable section
open Finset Filter
open scoped ArithmeticFunction Topology
open RiemannResearch.NumberTheory.ChiFourCorrelation
open RiemannResearch.Analysis.FiniteWindowEnergy
open RiemannResearch.ImprimitiveEuler.ModFourTrial

namespace RiemannResearch.Analysis.ModFourPrimeVariance

def diagonal (N : ℕ) := ∑ i : Fin N, (coefficients N i)^2

def overlap (N d : ℕ) := Ioc 0 (N - d)

def primeTwo (N H : ℕ) : ℝ :=
  ∑ i ∈ range H, ((H : ℝ) - ↑(i+1)) * (value (i+1+1) *
    evenCorrection (overlap N (i+1)) (i+1))

def remainder (N H : ℕ) : ℝ :=
  ∑ i ∈ range H, ((H : ℝ) - ↑(i+1)) * value (i+1+1) *
    (correlation (overlap N (i+1)) (i+1) - ((N : ℝ) - ↑(i+1)) * positiveSeries (i+1))

private theorem overlap_eq (N d : ℕ) :
    (∑ i : Fin N, zeroExtend (coefficients N) ((i.val : ℤ) + d) * coefficients N i) =
      twistedCorrelation (overlap N d) d := by
  let f (k : ℕ) := (Λ (k+1) * value (k+1)) * (Λ (k+1+d) * value (k+1+d))
  have he (K : ℕ) : (∑ k ∈ range K, f k) = twistedCorrelation (Ioc 0 K) d := by
    induction K with
    | zero => simp [twistedCorrelation]
    | succ K ih =>
      unfold twistedCorrelation at ih ⊢
      rw [sum_range_succ, sum_Ioc_succ_top (by omega), ih]
  rw [overlap, ← he]
  calc
    _ = ∑ i : Fin N, (if i.val < N - d then f i.val else 0) := by
      apply sum_congr rfl
      intro i _
      split_ifs with hi
      · have hm : i.val + d < N := by omega
        have hv : (i.val : ℤ) + d = ((⟨i.val + d, hm⟩ : Fin N).val : ℤ) := by simp
        rw [hv, zeroExtend_at_fin, mul_comm]
        simp only [f, coefficients, show i.val + d + 1 = i.val + 1 + d by omega]
      · rw [zeroExtend_outside _ _ (Or.inr (by omega)), zero_mul]
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun k => if k < N-d then f k else 0), ← sum_filter]
      have hset : (range N).filter (fun k => k < N-d) = range (N-d) := by
        ext k
        simp only [mem_filter, mem_range]
        omega
      rw [hset]

/-- Unconditional equality for every N,H. Differences with weight zero are retained. -/
theorem variance_exact (N H : ℕ) :
    variance N H = (H : ℝ) * diagonal N +
      2 * (signedModel N H + remainder N H - primeTwo N H) := by
  unfold variance diagonal signedModel remainder primeTwo
  rw [windowEnergy_triangle, ← sum_add_distrib, ← sum_sub_distrib]
  congr 2
  apply sum_congr rfl
  intro i hi
  have hiH : i+1 ≤ H := mem_range.mp hi
  have he (j : Fin N) : (j.val : ℤ) + i + 1 = (j.val : ℤ) + ↑(i+1 : ℕ) := by
    push_cast
    ring
  simp_rw [he]
  rw [overlap_eq, twistedCorrelation_exact, Nat.cast_sub hiH]
  ring

theorem primeTwo_bound (N H : ℕ) :
    |primeTwo N H| ≤ (H : ℝ) ^ 2 * (Real.log 2) ^ 2 := by
  unfold primeTwo
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ range H, (H : ℝ) * (Real.log 2)^2 := by
      apply sum_le_sum
      intro i hi
      have hle : ((i+1 : ℕ) : ℝ) ≤ H := by exact_mod_cast (mem_range.mp hi : i+1 ≤ H)
      have hv : |value (i+1+1) * evenCorrection (overlap N (i+1)) (i+1)| ≤
          (Real.log 2)^2 := by
        by_cases hi2 : (i+1) % 2 = 0
        · have hc := evenCorrection_bounds (overlap N (i+1)) (Nat.succ_pos i) hi2
          rw [abs_mul, abs_of_nonneg hc.1, value_eq]
          rw [if_neg (show ¬ (i+1+1) % 2 = 0 by omega)]
          split_ifs <;> simpa only [abs_neg, abs_one, one_mul] using hc.2
        · have ho : (i+1+1) % 2 = 0 := by omega
          simpa [value_eq, ho] using sq_nonneg (Real.log 2)
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact mul_le_mul (sub_le_self _ (by positivity)) hv (abs_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by simp [sq, mul_assoc]

theorem diagonal_bound (N : ℕ) :
    diagonal N ≤ (N : ℝ) * (Real.log N)^2 := by
  calc
    _ ≤ ∑ _i : Fin N, (Real.log N)^2 := by
      apply sum_le_sum
      intro i _
      have hm : Λ (i.val+1) ≤ Real.log N :=
        ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by positivity) (by exact_mod_cast (show i.val + 1 ≤ N from i.isLt)))
      have hn : 0 ≤ Λ (i.val+1) := ArithmeticFunction.vonMangoldt_nonneg
      rw [coefficients, mul_pow, value_square]
      split_ifs
      · rw [mul_zero]; exact sq_nonneg _
      · rw [mul_one]; exact pow_le_pow_left₀ hn hm 2
    _ = _ := by simp

/-- This threshold is algebraically equivalent to the unrelaxed Cauchy budget. -/
theorem exact_remainder_iff {N H : ℕ} (hN : 0 < N) (hH : 0 < H) (B : ℝ) :
    ((N + H - 1 : ℕ) : ℝ) * variance N H ≤ B ↔
    2 * remainder N H ≤ B / ((N + H - 1 : ℕ) : ℝ) -
      (H : ℝ) * diagonal N - 2 * signedModel N H + 2 * primeTwo N H := by
  have hp : (0 : ℝ) < ((N + H - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N+H-1 by omega)
  rw [mul_comm, ← le_div_iff₀ hp, variance_exact]
  constructor <;> intro h <;> linarith

theorem variance_upper {N H : ℕ} (h : H ≤ N) :
    variance N H ≤ (N : ℝ) * H * ((Real.log N)^2 + 2 * (Real.log 2)^2) +
      2 * remainder N H := by
  have hT := (neg_le_abs _).trans (primeTwo_bound N H)
  have hH : (H : ℝ) ≤ N := by exact_mod_cast h
  have hT' : -primeTwo N H ≤ (N : ℝ) * H * (Real.log 2)^2 := by
    apply hT.trans
    rw [sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hH (Nat.cast_nonneg H)) (sq_nonneg _)
  rw [variance_exact]
  linarith only [mul_le_mul_of_nonneg_left (diagonal_bound N) (Nat.cast_nonneg (α := ℝ) H),
    signedModel_nonpos h, hT']

/-- Only an upper bound on the signed sum is required. The length may depend
on both the exponent loss and the cutoff. -/
def SignedRemainderBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∃ H : ℕ, 0 < H ∧ H ≤ N ∧ (N : ℝ) ≤ H * (N : ℝ) ^ δ ∧
      remainder N H ≤ (N : ℝ) * H * (C * (N : ℝ) ^ δ)

private theorem variance_power {N H : ℕ} {δ C : ℝ} (hn : 0 < N) (h : H ≤ N)
    (hd : 0 < δ) (hc : 0 < C)
    (hr : remainder N H ≤ (N : ℝ) * H * (C * (N : ℝ) ^ δ)) :
    variance N H ≤ (N : ℝ) * H *
      ((1 / δ^2 + 2 * (Real.log 2)^2 + 2 * C) * ((N : ℝ) ^ δ)^2) := by
  have hl : (Real.log N)^2 ≤ (1 / δ^2) * ((N : ℝ)^δ)^2 := by
    have ht := pow_le_pow_left₀ (Real.log_natCast_nonneg N)
      (Real.log_natCast_le_rpow_div N hd) 2
    rw [div_pow] at ht
    simpa only [one_div, div_eq_inv_mul, mul_one] using ht
  have h1 : 1 ≤ (N : ℝ) ^ δ := Real.one_le_rpow (by exact_mod_cast hn) hd.le
  have hh : 1 ≤ ((N : ℝ) ^ δ)^2 := by nlinarith only [h1]
  have h2 : C * (N : ℝ) ^ δ ≤ C * ((N : ℝ) ^ δ)^2 :=
    mul_le_mul_of_nonneg_left (by nlinarith only [h1]) hc.le
  have h3 := mul_le_mul_of_nonneg_left hh (sq_nonneg (Real.log 2))
  apply (variance_upper h).trans
  calc
    _ ≤ (N : ℝ) * H * ((Real.log N)^2 + 2 * (Real.log 2)^2 + 2 * (C * (N : ℝ)^δ)) := by
      linarith only [hr]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hl, h2, h3]) (by positivity)

theorem psiGrowth_of_signed (h : SignedRemainderBound) : PsiGrowth := by
  intro a ha
  let δ := (2 * a - 1) / 3
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨C, hc, hr⟩ := h δ hd
  let K := 1 / δ^2 + 2 * (Real.log 2)^2 + 2 * C
  have hk : 0 < K := by unfold K; positivity
  refine ⟨Real.sqrt (2 * K), by positivity, ?_⟩
  filter_upwards [hr, eventually_ge_atTop 1] with N hN hn
  obtain ⟨H, hH, hHN, hlow, hR⟩ := hN
  have hp : 0 < (N : ℝ) := by positivity
  have he : ((N : ℝ) ^ a)^2 = (N : ℝ) * (N : ℝ) ^ δ * ((N : ℝ) ^ δ)^2 := by
    rw [sq, ← Real.rpow_add hp, show a+a = 1 + δ + (δ+δ) by unfold δ; ring,
      Real.rpow_add hp, Real.rpow_add hp, Real.rpow_add hp, Real.rpow_one, sq]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity), he]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (H : ℝ))
  calc
    _ ≤ 2 * (N : ℝ)^2 * (K * ((N : ℝ) ^ δ)^2) :=
      psi_sq_le_of_variance_le _ hH hHN (variance_power hn hHN hd hc hR)
    _ = (N : ℝ) * (2 * N * K * ((N : ℝ) ^ δ)^2) := by ring
    _ ≤ (H * (N : ℝ) ^ δ) * (2 * N * K * ((N : ℝ) ^ δ)^2) :=
      mul_le_mul_of_nonneg_right hlow (by positivity)
    _ = _ := by ring

/-- Conditional GRH for beta from the signed pair remainder alone. -/
theorem beta_grh_of_signed (h : SignedRemainderBound) {s : ℂ}
    (hz : chiFour.LFunction s = 0) (h0 : 0 < s.re) (h1 : s.re < 1) :
    s.re = 1 / 2 :=
  beta_grh_of_psiGrowth (psiGrowth_of_signed h) hz h0 h1

#print axioms variance_exact
#print axioms beta_grh_of_signed

end RiemannResearch.Analysis.ModFourPrimeVariance
