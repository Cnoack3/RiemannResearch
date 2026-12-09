import RiemannResearch.RH.MertensPrimeDiscrepancy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Log

/-!
# Elementary upper bound for the prime reciprocal logarithmic sum
Six fixed higher prime powers pay for the Chebyshev remainder in the factorial
identity. The small dyadic blocks use exact rational certificates.
-/
noncomputable section
open Finset
open scoped BigOperators
namespace RiemannResearch.RH

private def binCap (N : ℕ) : ℚ :=
  ∑ p ∈ range N, if p.Prime then (Nat.clog 2 (p^8):ℚ)/(8*p) else 0

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
-- The kernel reduces all six exact rational sums up to 256.
private theorem binCap_cert :
    binCap 8 ≤ 193/100 ∧ binCap 16 ≤ 254/100 ∧ binCap 32 ≤ 354/100 ∧
      binCap 64 ≤ 436/100 ∧ binCap 128 ≤ 530/100 ∧ binCap 256 ≤ 625/100 := by
  decide +kernel

theorem primeReciprocalLogSum_nat_eq_range (N : ℕ) : primeReciprocalLogSum N =
    ∑ p ∈ range (N+1), primeSquareWeight p := by
  unfold primeReciprocalLogSum
  rw [Nat.floor_natCast]
  apply Finset.sum_congr _ (fun _ _ ↦ rfl)
  ext p; simp

private theorem prime_cap_small {p : ℕ} (hp : p.Prime) :
    Real.log p ≤ (Nat.clog 2 (p^8):ℝ)/8 * Real.log 2 := by
  have hx : (p:ℝ)^8 ≤ (2:ℝ) ^ (Nat.clog 2 (p^8)) := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (p^8)
  have h := Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) _) hx
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

private theorem prefix_le_binCap {N K : ℕ} (hN : N < K) :
    primeReciprocalLogSum N ≤ (binCap K : ℝ)*Real.log 2 := by
  rw [primeReciprocalLogSum_nat_eq_range]
  unfold binCap
  push_cast
  rw [Finset.sum_mul]
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_iff.mpr hN)) ?_)
  · apply Finset.sum_le_sum
    intro p hp
    by_cases h : p.Prime
    · simp [h,primeSquareWeight]
      have hv := div_le_div_of_nonneg_right (prime_cap_small h) (Nat.cast_nonneg p : (0:ℝ) ≤ p)
      convert hv using 1 <;> field_simp <;> ring
    · simp [h,primeSquareWeight]
  · intro p _ _
    by_cases hp : p.Prime
    · simp [primeSquareWeight,hp]; positivity
    · simp [primeSquareWeight,hp]

private theorem small_block {N k : ℕ} (lo : 2^k ≤ N) (hi : N < 2^(k+1))
    (h : binCap (2^(k+1)) ≤ (k:ℚ)) : primeReciprocalLogSum N ≤ Real.log N := by
  have hw := prefix_le_binCap hi
  have hq : (binCap (2^(k+1)) : ℝ) ≤ (k:ℝ) := by exact_mod_cast h
  have hr := mul_le_mul_of_nonneg_right hq (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  apply hw.trans (hr.trans _)
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast lo)

theorem primeReciprocalLogSum_le_log_small {N : ℕ} (hn : N < 256) :
    primeReciprocalLogSum N ≤ Real.log N := by
  obtain ⟨b₂,b₃,b₄,b₅,b₆,b₇⟩ := binCap_cert
  by_cases h4 : N < 4
  · have htwo := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    have hthree := Real.log_le_log (by norm_num : 0 < (2:ℝ)) (by norm_num : (2:ℝ) ≤ 3)
    rw [primeReciprocalLogSum_nat_eq_range]
    interval_cases N <;> norm_num [primeReciprocalLogSum_nat_eq_range,Finset.sum_range_succ,primeSquareWeight,
      show Nat.Prime 2 by decide, show Nat.Prime 3 by decide] <;> linarith
  by_cases h8 : N < 8
  · exact small_block (k:=2) (by omega) (by omega) (b₂.trans (by norm_num))
  by_cases h16 : N < 16
  · exact small_block (k:=3) (by omega) (by omega) (b₃.trans (by norm_num))
  by_cases h32 : N < 32
  · exact small_block (k:=4) (by omega) (by omega) (b₄.trans (by norm_num))
  by_cases h64 : N < 64
  · exact small_block (k:=5) (by omega) (by omega) (b₅.trans (by norm_num))
  by_cases h128 : N < 128
  · exact small_block (k:=6) (by omega) (by omega) (b₆.trans (by norm_num))
  exact small_block (k:=7) (by omega) (by omega) (b₇.trans (by norm_num))

private theorem factorial_log_upper_precise (n : ℕ) :
    Real.log ((n+1).factorial:ℝ) ≤ ((n+1:ℕ):ℝ)*Real.log (n+1:ℕ) -
      (n+1:ℕ)+1+Real.log (n+1:ℕ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    let a : ℝ := n+1
    have ha : 0 < a := by dsimp [a]; positivity
    have hb : 0 < a+1 := by positivity
    have hh := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at hh
    have hstep := (le_div_iff₀ hb).mp (show Real.log a - Real.log (a+1) + 1 ≤ a/(a+1) by linarith)
    rw [Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
    push_cast at ih ⊢
    dsimp [a] at hstep
    nlinarith only [ih,hstep]

private def six : Finset ℕ := {4,8,9,16,25,27}
private def unitLog (n : ℕ) := ArithmeticFunction.vonMangoldt n

private theorem six_nonprime (m : ℕ) (hm : m ∈ six) : ¬ m.Prime := by
  simp only [six,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem six_subset {N : ℕ} (hN : 256 ≤ N) : six ⊆ range (N+1) := by
  intro m hm
  simp only [six,mem_insert,mem_singleton] at hm
  rw [mem_range]
  omega

private theorem floor_error (N d : ℕ) (hd : d ≠ 0) :
    (N:ℝ)/(d:ℝ) ≤ ((N/d:ℕ):ℝ)+1 := by
  have hd₀ : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have h := Nat.mod_add_div N d
  have hr := Nat.mod_lt N (Nat.pos_of_ne_zero hd)
  apply (div_le_iff₀ hd₀).mpr
  have hz : N ≤ (N/d+1)*d := by nlinarith [h,hr]
  exact_mod_cast hz

private theorem retained_floor {N : ℕ} (hN : 256 ≤ N) :
    (N:ℝ)*primeReciprocalLogSum N ≤ Real.log (N.factorial:ℝ)+Chebyshev.theta N -
      N * (∑ d ∈ six, unitLog d/d) + ∑ d ∈ six, unitLog d := by
  let P := (range (N+1)).filter Nat.Prime
  let L := fun n : ℕ ↦ unitLog n * ((N/n:ℕ):ℝ)
  have hL : ∀ n, 0 ≤ L n := fun n ↦ mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
  have hdis : Disjoint P six := Finset.disjoint_left.mpr fun _ hp hs ↦ six_nonprime _ hs (mem_filter.mp hp).2
  have hret : (∑ n ∈ P, L n) + ∑ n ∈ six, L n ≤ Real.log (N.factorial:ℝ) := by
    rw [log_factorial_eq_sum_vonMangoldt_div, ← Finset.sum_union hdis]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset (Finset.filter_subset _ _) (six_subset hN))
      (fun n _ _ ↦ hL n)
  have hθ : Chebyshev.theta N = ∑ n ∈ P, Real.log n := by
    rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast]
    unfold P
    congr 2
    ext; simp
  have hp : (N:ℝ)*primeReciprocalLogSum N - Chebyshev.theta N ≤ ∑ n ∈ P, L n := by
    have he : primeReciprocalLogSum N = ∑ n ∈ P, Real.log n/n := by
      simp [primeReciprocalLogSum_nat_eq_range,P,Finset.sum_filter,primeSquareWeight]
    rw [he,hθ,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro n hn
    have hnp := (mem_filter.mp hn).2
    have h := mul_le_mul_of_nonneg_left (floor_error N n hnp.ne_zero) (Real.log_nonneg (by exact_mod_cast hnp.one_le : (1:ℝ) ≤ n))
    dsimp only [L,unitLog]
    rw [ArithmeticFunction.vonMangoldt_apply_prime hnp]
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h]
  have hs : (N:ℝ)*(∑ n ∈ six, unitLog n/n) - ∑ n ∈ six, unitLog n ≤ ∑ n ∈ six, L n := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro n hn
    have hne : n ≠ 0 := by
      have hz : 0 ∉ six := by decide
      exact fun he ↦ hz (he ▸ hn)
    have hh := mul_le_mul_of_nonneg_left (floor_error N n hne) (ArithmeticFunction.vonMangoldt_nonneg (n:=n))
    dsimp [L,unitLog]
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh]
  linarith only [hret,hp,hs]

private theorem six_bounds :
    (13/20:ℝ)*Real.log 2 ≤ ∑ d ∈ six, unitLog d/d ∧
      ∑ d ∈ six, unitLog d ≤ 10*Real.log 2 := by
  have h₂ (n : ℕ) (hn : n ≠ 0) : unitLog (2^n) = Real.log 2 := by
    rw [unitLog,ArithmeticFunction.vonMangoldt_apply_pow hn,ArithmeticFunction.vonMangoldt_apply_prime (by decide)] <;> norm_num
  have h₃ (n : ℕ) (hn : n ≠ 0) : unitLog (3^n) = Real.log 3 := by
    rw [unitLog,ArithmeticFunction.vonMangoldt_apply_pow hn,ArithmeticFunction.vonMangoldt_apply_prime (by decide)] <;> norm_num
  have h₅ (n : ℕ) (hn : n ≠ 0) : unitLog (5^n) = Real.log 5 := by
    rw [unitLog,ArithmeticFunction.vonMangoldt_apply_pow hn,ArithmeticFunction.vonMangoldt_apply_prime (by decide)] <;> norm_num
  have hlo := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 3)
  have h4 : Real.log 4 = 2*Real.log 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  have h8 : Real.log 8 = 3*Real.log 2 := by rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]; norm_num
  have h34 := Real.log_le_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) ≤ 4)
  have h45 := Real.log_le_log (by norm_num : (0:ℝ) < 4) (by norm_num : (4:ℝ) ≤ 5)
  have h58 := Real.log_le_log (by norm_num : (0:ℝ) < 5) (by norm_num : (5:ℝ) ≤ 8)
  have v4 : unitLog 4 = _ := h₂ 2 (by decide)
  have v8 : unitLog 8 = _ := h₂ 3 (by decide)
  have v16 : unitLog 16 = _ := h₂ 4 (by decide)
  have v9 : unitLog 9 = _ := h₃ 2 (by decide)
  have v27 : unitLog 27 = _ := h₃ 3 (by decide)
  have v25 : unitLog 25 = _ := h₅ 2 (by decide)
  norm_num [six,v4,v8,v9,v16,v25,v27]
  constructor <;> linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

theorem primeReciprocalLogSum_le_log_nat (N : ℕ) :
    primeReciprocalLogSum N ≤ Real.log N := by
  by_cases hn : N < 256
  · exact primeReciprocalLogSum_le_log_small hn
  have hN : 256 ≤ N := by omega
  have hR : (256:ℝ) ≤ N := by exact_mod_cast hN
  have hn₀ : 0 < (N:ℝ) := by linarith
  have hl := retained_floor hN
  have hf : Real.log (N.factorial:ℝ) ≤ (N:ℝ)*Real.log N-N+1+Real.log N := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    exact factorial_log_upper_precise n
  have hθ := Chebyshev.theta_le_log4_mul_x hn₀.le
  have h4 : Real.log 4 = 2*Real.log 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  have h256 : Real.log 256 = 8*Real.log 2 := by rw [show (256:ℝ)=2^8 by norm_num,Real.log_pow]; norm_num
  have hlog := Real.log_le_sub_one_of_pos (div_pos hn₀ (by norm_num : (0:ℝ)<256))
  rw [Real.log_div hn₀.ne' (by norm_num),h256] at hlog
  have hm := mul_le_mul_of_nonneg_left six_bounds.1 hn₀.le
  have h2 : Real.log 2 ≤ 7/10 := by linarith [Real.log_two_lt_d9]
  have hscale := mul_le_mul_of_nonneg_left h2 hn₀.le
  apply (mul_le_mul_iff_right₀ hn₀).mp
  rw [h4] at hθ
  nlinarith only [hl,hf,hθ,hlog,hm,six_bounds.2,h2,hscale,hR]

theorem primeReciprocalLogSum_le_log {x : ℝ} (hx : 1 ≤ x) :
    primeReciprocalLogSum x ≤ Real.log x := by
  have hn : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx
  have hn0 : 0 < (⌊x⌋₊:ℝ) := by exact_mod_cast (by omega : 0 < ⌊x⌋₊)
  have hp : primeReciprocalLogSum x = primeReciprocalLogSum ⌊x⌋₊ := by simp [primeReciprocalLogSum]
  exact hp.le.trans ((primeReciprocalLogSum_le_log_nat _).trans (Real.log_le_log hn0 (Nat.floor_le (by linarith))))

end RiemannResearch.RH
