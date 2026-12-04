/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certified tails for the factorial von Mangoldt moments

The real normalized kth Euler coefficient uses the terms
Λ(n)(log n)^k/(k! n^σ). At integer σ≥3 the exponential series gives an
inverse-square majorant independent of k except for a factor k+1. The exact
signed discrepancy of a finite head is the positive tail, bounded by
(k+1)/(X (X+1)^(σ−3)). One exponential cutoff independent of σ suffices
at every σ≥4 for the critical-line radius test.
-/

noncomputable section
open scoped ArithmeticFunction BigOperators
namespace RiemannResearch.Analysis.FactorialPrimeMomentTail

def term (s k n : ℕ) : ℝ :=
  ((Λ n : ℝ) * Real.log (n:ℝ)^k / (k.factorial:ℝ)) / (n:ℝ)^s

/-- The complete coefficient with the zeta pole subtracted in the Euler expansion. -/
def fullCoefficient (s k : ℕ) : ℝ :=
  1/((s:ℝ)-1)^(k+1) - ∑' n : ℕ, term s k n

/-- The finite coefficient uses precisely the prime powers n ≤ X. -/
def headCoefficient (s k X : ℕ) : ℝ :=
  1/((s:ℝ)-1)^(k+1) - ∑ n ∈ Finset.range (X+1), term s k n

/-- The finite head restricts exactly to prime powers. Each term only uses
the logarithm of its prime base, given by the least prime factor. -/
theorem headCoefficient_eq_primePowers (s k X : ℕ) :
    headCoefficient s k X = 1/((s:ℝ)-1)^(k+1) -
      ∑ n ∈ (Finset.range (X+1)).filter IsPrimePow,
        (Real.log (n.minFac:ℝ)*Real.log (n:ℝ)^k/(k.factorial:ℝ))/(n:ℝ)^s := by
  classical
  unfold headCoefficient
  congr 1
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : IsPrimePow n <;> simp [term,ArithmeticFunction.vonMangoldt_apply,hn]

theorem term_prime_power {p e : ℕ} (hp : p.Prime) (he : 0 < e) (s k : ℕ) :
    term s k (p^e) = (Real.log (p:ℝ)*((e:ℝ)*Real.log (p:ℝ))^k/(k.factorial:ℝ)) /
      (p:ℝ)^(e*s) := by
  rw [term,ArithmeticFunction.vonMangoldt_apply_pow he.ne',ArithmeticFunction.vonMangoldt_apply_prime hp,
    Nat.cast_pow,Real.log_pow,pow_mul]

theorem term_nonneg (s k n : ℕ) : 0 ≤ term s k n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [term]
  · have hl := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
    unfold term
    exact div_nonneg (div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (pow_nonneg hl _)) (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _)


/-- The exponential series controls the coefficient at every nonnegative
real radius before restricting its Euler support. -/
theorem term_mul_pow_le_rpow (s k n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    term s k n*r^k ≤ (Λ n:ℝ)*(n:ℝ)^(r-(s:ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [term]
  · have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    have hl := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
    have h := Real.pow_div_factorial_le_exp (r*Real.log (n:ℝ)) (mul_nonneg hr hl) k
    rw [mul_pow,mul_comm r (Real.log (n:ℝ)),←Real.rpow_def_of_pos hp] at h
    have h' := mul_le_mul_of_nonneg_left h (ArithmeticFunction.vonMangoldt_nonneg (n:=n))
    have h'' := div_le_div_of_nonneg_right h' (pow_nonneg hp.le s)
    calc
      _ = (Λ n:ℝ)*(r^k*Real.log (n:ℝ)^k/(k.factorial:ℝ))/(n:ℝ)^s := by unfold term; ring
      _ ≤ _ := h''
      _ = _ := by rw [Real.rpow_sub hp,Real.rpow_natCast]; ring

private theorem numerator_le (k : ℕ) {n : ℕ} (hn : 0 < n) :
    (Λ n : ℝ) * Real.log (n:ℝ)^k / (k.factorial:ℝ) ≤ ((k:ℝ)+1)*n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hl := Real.log_nonneg h₁
  have he := Real.pow_div_factorial_le_exp (Real.log (n:ℝ)) hl (k+1)
  rw [Real.exp_log hp] at he
  have he' := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (k+1)))).mp he
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at he'
  have hΛ := mul_le_mul_of_nonneg_right (ArithmeticFunction.vonMangoldt_le_log (n:=n))
    (pow_nonneg hl k)
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mpr
  calc
    _ ≤ Real.log (n:ℝ) ^ (k+1) := by simpa only [pow_succ'] using hΛ
    _ ≤ _ := he'.trans_eq (by ring)

/-- Uniform pointwise factorial-moment bound by a square-summable sequence. -/
theorem term_le_inv_sq {s : ℕ} (hs : 3 ≤ s) (k n : ℕ) :
    term s k n ≤ ((k:ℝ)+1)/(n:ℝ)^2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [term]
  · have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hpow : (n:ℝ)^3 ≤ (n:ℝ)^s := pow_le_pow_right₀ h₁ hs
    exact (div_le_div_of_nonneg_right (numerator_le k hn) (pow_nonneg hp.le s)).trans <|
      (div_le_div_of_nonneg_left (by positivity) (pow_pos hp 3) hpow).trans_eq (by
        field_simp [hp.ne'])

theorem term_summable {s : ℕ} (hs : 3 ≤ s) (k : ℕ) : Summable (term s k) := by
  have h := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2:ℕ))).mul_left ((k:ℝ)+1)
  apply Summable.of_nonneg_of_le (term_nonneg s k) (term_le_inv_sq hs k)
  simpa only [mul_one_div] using h

/-- The inclusive head overestimates the signed coefficient by exactly the
remaining positive factorial prime-power mass. -/
theorem head_sub_full_eq_tail {s : ℕ} (hs : 3 ≤ s) (k X : ℕ) :
    headCoefficient s k X - fullCoefficient s k = ∑' j : ℕ, term s k (j+(X+1)) := by
  unfold headCoefficient fullCoefficient
  rw [← (term_summable hs k).sum_add_tsum_nat_add (X+1)]
  ring

/-- Telescoping an inverse-square majorant controls its infinite tail with the exact constant. -/
theorem tail_le_of_inv_sq {f : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, 0 ≤ f n) (hbound : ∀ n : ℕ, f n ≤ C/(n:ℝ)^2)
    {X : ℕ} (hX : 1 ≤ X) :
    ∑' j : ℕ, f (j+(X+1)) ≤ C/X := by
  let v : ℕ → ℝ := fun j => -(C/((j+X:ℕ):ℝ))
  have step (j : ℕ) : f (j+(X+1)) ≤ v (j+1) - v j := by
    let a : ℝ := ((j+X:ℕ):ℝ)
    have ha : 0 < a := by dsimp [a]; exact_mod_cast (show 0 < j+X by omega)
    have hb : 0 < a+1 := by linarith
    have h₀ : ((j+(X+1):ℕ):ℝ) = a+1 := by dsimp [a]; push_cast; ring
    have h₁ : ((j+1+X:ℕ):ℝ) = a+1 := by dsimp [a]; push_cast; ring
    refine (hbound (j+(X+1))).trans ?_
    simp only [v,h₀,h₁]
    change C/(a+1)^2 ≤ -(C/(a+1)) - -(C/a)
    calc
      _ ≤ C/(a*(a+1)) :=
        div_le_div_of_nonneg_left hC (mul_pos ha hb) (by nlinarith)
      _ = _ := by field_simp [ha.ne',hb.ne']; ring
  apply Real.tsum_le_of_sum_range_le (fun _ => hf _)
  intro m
  have h := Finset.sum_le_sum (s:=Finset.range m) fun j _ => step j
  rw [Finset.sum_range_sub] at h
  refine h.trans ?_
  have hv : v m ≤ 0 := neg_nonpos.mpr (div_nonneg hC (Nat.cast_nonneg _))
  change v m - -(C/((0+X:ℕ):ℝ)) ≤ _
  rw [Nat.zero_add]
  linarith only [hv]

/-- Telescoping the inverse-square majorant after X gives the uniform (k+1)/X tail. -/
theorem tail_le {s X : ℕ} (hs : 3 ≤ s) (hX : 1 ≤ X) (k : ℕ) :
    ∑' j : ℕ, term s k (j+(X+1)) ≤ ((k:ℝ)+1)/X :=
  tail_le_of_inv_sq (by positivity) (term_nonneg s k) (term_le_inv_sq hs k) hX


theorem split_abscissa {s : ℕ} (hs : 3 ≤ s) (k n : ℕ) :
    term s k n = term 3 k n / (n:ℝ)^(s-3) := by
  unfold term
  rw [show (n:ℝ)^s = (n:ℝ)^3*(n:ℝ)^(s-3) by rw [←pow_add,show 3+(s-3)=s by omega]]
  rw [←div_div]

/-- The integer real line supplies an additional (X+1)^(3−s) after the cutoff. -/
theorem sharp_tail_le {s X : ℕ} (hs : 3 ≤ s) (hX : 1 ≤ X) (k : ℕ) :
    ∑' j : ℕ, term s k (j+(X+1)) ≤ (((k:ℝ)+1)/X)/((X:ℝ)+1)^(s-3) := by
  let D := ((X:ℝ)+1)^(s-3)
  have hpos : 0 < D := by dsimp [D]; positivity
  have hscale (j : ℕ) : term s k (j+(X+1)) ≤ term 3 k (j+(X+1))/D := by
    rw [split_abscissa hs]
    apply div_le_div_of_nonneg_left (term_nonneg _ _ _) hpos
    exact pow_le_pow_left₀ (by positivity : 0 ≤ (X:ℝ)+1)
      (by push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) j]) _
  have h₀ := (summable_nat_add_iff (X+1)).2 (term_summable hs k)
  have h₁ := ((summable_nat_add_iff (X+1)).2 (term_summable (s:=3) (by norm_num) k)).div_const D
  have hb := h₀.tsum_le_tsum hscale h₁
  rw [tsum_div_const] at hb
  exact hb.trans (div_le_div_of_nonneg_right (tail_le (s:=3) (by norm_num) hX k) hpos.le)

theorem abs_head_sub_full_le {s X : ℕ} (hs : 3 ≤ s) (hX : 1 ≤ X) (k : ℕ) :
    |headCoefficient s k X - fullCoefficient s k| ≤ ((k:ℝ)+1)/(X:ℝ)^(s-2) := by
  have hX' : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  rw [head_sub_full_eq_tail hs,abs_of_nonneg (tsum_nonneg (fun _ => term_nonneg _ _ _))]
  refine (sharp_tail_le hs hX k).trans ?_
  calc
    _ ≤ (((k:ℝ)+1)/X)/(X:ℝ)^(s-3) :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hX' _)
        (pow_le_pow_left₀ hX'.le (by linarith : (X:ℝ) ≤ (X:ℝ)+1) _)
    _ = _ := by
      rw [div_div,←pow_succ',show s-3+1=s-2 by omega]

def centerCutoff (s k : ℕ) : ℕ := (k+1)*(2*s)^k

def dyadicCutoff (k : ℕ) : ℕ := (k+1)*2^k

theorem centerCutoff_error {s : ℕ} (hs : 3 ≤ s) (k : ℕ) :
    |headCoefficient s k (centerCutoff s k) - fullCoefficient s k| ≤ 1/(2*(s:ℝ))^k := by
  have he : 1 ≤ centerCutoff s k := by
    unfold centerCutoff
    have hsp : 0 < 2*s := by omega
    exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hsp))
  rw [head_sub_full_eq_tail hs,abs_of_nonneg (tsum_nonneg (fun _ => term_nonneg _ _ _))]
  refine (tail_le hs he k).trans_eq ?_
  unfold centerCutoff
  push_cast
  have hsp : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  have h₀ : (k:ℝ)+1 ≠ 0 := by positivity
  have h₁ : 2*(s:ℝ) ≠ 0 := by positivity
  field_simp [h₀,h₁]
  <;> ring

/-- Every center s≥3 shares the same finite prime-power cutoff. The kth-root
cost is at most 2^(2−s), strictly below the tangent-disk threshold for s≥4. -/
theorem dyadicCutoff_error {s : ℕ} (hs : 3 ≤ s) (k : ℕ) :
    |headCoefficient s k (dyadicCutoff k) - fullCoefficient s k| ≤
      1/((2:ℝ)^(s-2))^k := by
  have hx : 0 < dyadicCutoff k := by unfold dyadicCutoff; positivity
  refine (abs_head_sub_full_le hs (Nat.succ_le_of_lt hx) k).trans ?_
  have hp : 1 ≤ ((k:ℝ)+1) := by linarith only [Nat.cast_nonneg (α:=ℝ) k]
  have hq : (k:ℝ)+1 ≤ ((k:ℝ)+1)^(s-2) := by
    simpa only [pow_one] using pow_le_pow_right₀ hp (by omega : 1 ≤ s-2)
  have hpow : ((2:ℝ)^k)^(s-2) = ((2:ℝ)^(s-2))^k := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  have hden : ((dyadicCutoff k:ℕ):ℝ)^(s-2) =
      ((k:ℝ)+1)^(s-2) * ((2:ℝ)^(s-2))^k := by
    simp only [dyadicCutoff,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
      Nat.cast_ofNat,mul_pow,hpow]
  rw [hden]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ ((2:ℝ)^(s-2))^k)

/--
info: 'RiemannResearch.Analysis.FactorialPrimeMomentTail.dyadicCutoff_error' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dyadicCutoff_error

end RiemannResearch.Analysis.FactorialPrimeMomentTail
