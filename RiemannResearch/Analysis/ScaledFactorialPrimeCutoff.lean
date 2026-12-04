/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.FactorialPrimeMomentTail
import Mathlib.Analysis.Complex.Exponential

/-!
# Factorial prime cutoffs adapted to the integer real center

Apply the exponential-series bound at (s−2) log n. After division by n^s
this leaves an inverse-square majorant with a gain (s−2)^(k+1). A finite
integer cutoff of order (k+1)(s/(s−2))^k therefore preserves the whole
coefficient convergence radius clipped at s. Its exponential base approaches
one as the integer center increases.
-/

noncomputable section
open scoped ArithmeticFunction BigOperators
namespace RiemannResearch.Analysis.ScaledFactorialPrimeCutoff

open FactorialPrimeMomentTail

private theorem scaled_numerator_le (a k : ℕ) {n : ℕ} (hn : 0 < n) :
    (a:ℝ)^(k+1) * ((Λ n : ℝ)*Real.log (n:ℝ)^k /(k.factorial:ℝ)) ≤
      ((k:ℝ)+1)*(n:ℝ)^a := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
  have hlog : 0 ≤ (a:ℝ)*Real.log (n:ℝ) := mul_nonneg (Nat.cast_nonneg a) hl
  have he := Real.pow_div_factorial_le_exp ((a:ℝ)*Real.log (n:ℝ)) hlog (k+1)
  rw [Real.exp_nat_mul,Real.exp_log hp,mul_pow] at he
  have he' := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (k+1)))).mp he
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at he'
  have hΛ : (Λ n:ℝ)*Real.log (n:ℝ)^k ≤ Real.log (n:ℝ)^(k+1) := by
    simpa only [pow_succ'] using mul_le_mul_of_nonneg_right
      (ArithmeticFunction.vonMangoldt_le_log (n:=n)) (pow_nonneg hl k)
  rw [←mul_div_assoc]
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mpr
  refine (mul_le_mul_of_nonneg_left hΛ (pow_nonneg (Nat.cast_nonneg a) _)).trans ?_
  exact he'.trans_eq (by ring)

theorem scaled_term_le {s : ℕ} (hs : 3 ≤ s) (k n : ℕ) :
    ((s-2:ℕ):ℝ)^(k+1)*term s k n ≤ ((k:ℝ)+1)/(n:ℝ)^2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [term]
  · have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    have hpow : (n:ℝ)^s = (n:ℝ)^(s-2)*(n:ℝ)^2 := by
      rw [←pow_add,show s-2+2=s by omega]
    calc
      _ = (((s-2:ℕ):ℝ)^(k+1)*((Λ n:ℝ)*Real.log (n:ℝ)^k/(k.factorial:ℝ))) /
        (n:ℝ)^s := by unfold term; ring
      _ ≤ (((k:ℝ)+1)*(n:ℝ)^(s-2))/(n:ℝ)^s :=
        div_le_div_of_nonneg_right (scaled_numerator_le (s-2) k hn) (pow_nonneg hp.le s)
      _ = _ := by rw [hpow]; field_simp [hp.ne']

theorem scaled_tail_error {s X : ℕ} (hs : 3 ≤ s) (hX : 1 ≤ X) (k : ℕ) :
    |headCoefficient s k X-fullCoefficient s k| ≤
      (((k:ℝ)+1)/X)/((s-2:ℕ):ℝ)^(k+1) := by
  let A : ℝ := ((s-2:ℕ):ℝ)^(k+1)
  have hp : 0 < ((s-2:ℕ):ℝ) := by exact_mod_cast (show 0 < s-2 by omega)
  have hA : 0 < A := pow_pos hp _
  have h := tail_le_of_inv_sq (f:=fun n => A*term s k n) (by positivity : 0 ≤ (k:ℝ)+1)
    (fun n => mul_nonneg hA.le (term_nonneg _ _ n)) (scaled_term_le hs k) hX
  rw [tsum_mul_left] at h
  rw [head_sub_full_eq_tail hs,abs_of_nonneg (tsum_nonneg (fun _ => term_nonneg _ _ _))]
  apply (le_div_iff₀ hA).mpr
  simpa only [mul_comm] using h

/-- A free integer tilt a retains both its factorial denominator and the extra
power decay past the cutoff, provided a+2≤s. -/
theorem tilted_tail_error {a s X : ℕ} (ha : 0 < a) (hs : a+2 ≤ s) (hX : 1 ≤ X) (k : ℕ) :
    |headCoefficient s k X-fullCoefficient s k| ≤
      ((((k:ℝ)+1)/X)/(a:ℝ)^(k+1))/((X:ℝ)+1)^(s-(a+2)) := by
  let D := ((X:ℝ)+1)^(s-(a+2))
  have hp : 0 < D := by dsimp [D]; positivity
  have ht : 3 ≤ a+2 := by omega
  have hs' : 3 ≤ s := by omega
  have hscale (j : ℕ) :
      term s k (j+(X+1)) ≤ term (a+2) k (j+(X+1))/D := by
    let n := j+(X+1)
    have hc : term s k n = term (a+2) k n / (n:ℝ)^(s-(a+2)) := by
      unfold term
      rw [show (n:ℝ)^s = (n:ℝ)^(a+2)*(n:ℝ)^(s-(a+2)) by
        rw [←pow_add,show a+2+(s-(a+2))=s by omega],←div_div]
    change term s k n ≤ term (a+2) k n/D
    rw [hc]
    apply div_le_div_of_nonneg_left (term_nonneg _ _ _) hp
    have hx : (X:ℝ)+1 ≤ (n:ℝ) := by dsimp [n]; push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) j]
    exact pow_le_pow_left₀ (by positivity : 0 ≤ (X:ℝ)+1) hx _
  have h₀ := (summable_nat_add_iff (X+1)).2 (term_summable hs' k)
  have h₁ := ((summable_nat_add_iff (X+1)).2 (term_summable ht k)).div_const D
  have h := h₀.tsum_le_tsum hscale h₁
  rw [tsum_div_const] at h
  have hb := scaled_tail_error ht hX k
  rw [head_sub_full_eq_tail ht,abs_of_nonneg (tsum_nonneg (fun _ => term_nonneg _ _ _)),
    show a+2-2=a by omega] at hb
  rw [head_sub_full_eq_tail hs',abs_of_nonneg (tsum_nonneg (fun _ => term_nonneg _ _ _))]
  exact h.trans (div_le_div_of_nonneg_right hb hp.le)

/-- An exact inequality in natural numbers certifies a desired coefficient
radius. The integer tilt and the inclusive prime cutoff may be chosen anew
for every coefficient order. -/
theorem integer_cutoff_certificate {a s X R : ℕ} (ha : 0 < a) (hs : a+2 ≤ s) (hX : 1 ≤ X)
    (k : ℕ) (h : (k+1)*R^k ≤ X*a^(k+1)*(X+1)^(s-(a+2))) :
    |headCoefficient s k X-fullCoefficient s k| * (R:ℝ)^k ≤ 1 := by
  have hp : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  have ha' : 0 < (a:ℝ) := Nat.cast_pos.mpr ha
  refine (mul_le_mul_of_nonneg_right (tilted_tail_error ha hs hX k)
    (pow_nonneg (Nat.cast_nonneg R) k)).trans ?_
  rw [div_div,div_div,div_mul_eq_mul_div]
  apply (div_le_one (by positivity)).mpr
  have h' : ((k:ℝ)+1)*(R:ℝ)^k ≤ (X:ℝ)*(a:ℝ)^(k+1)*((X:ℝ)+1)^(s-(a+2)) := by
    exact_mod_cast h
  simpa only [mul_assoc] using h'

/-- An integer upper rounding of (k+1)(R/(s−2))^k. The radius R
can be prescribed independently of the integer center s. -/
def radiusCutoff (s R k : ℕ) : ℕ := (k+1)*(R^k/(s-2)^k+1)

private theorem radiusCutoff_scale {s : ℕ} (hs : 3 ≤ s) (R k : ℕ) :
    (k+1)*R^k ≤ radiusCutoff s R k * (s-2)^k := by
  let D := (s-2)^k
  have hD : 0 < D := Nat.pow_pos (by omega : 0 < s-2)
  have h₀ : R^k ≤ D*(R^k/D+1) := calc
    _ = R^k%D + D*(R^k/D) := (Nat.mod_add_div _ _).symm
    _ ≤ D + D*(R^k/D) := Nat.add_le_add_right (Nat.mod_lt _ hD).le _
    _ = _ := by ring
  refine (Nat.mul_le_mul_left (k+1) h₀).trans_eq ?_
  dsimp [radiusCutoff,D]
  ring

/-- The prescribed integer radius R is retained by a finite prime-power head
whose exponential cutoff base is R/(s−2). -/
theorem radiusCutoff_error {s R : ℕ} (hs : 3 ≤ s) (hR : 0 < R) (k : ℕ) :
    |headCoefficient s k (radiusCutoff s R k)-fullCoefficient s k| ≤
      1/(((s-2:ℕ):ℝ)*(R:ℝ)^k) := by
  have hx : 0 < radiusCutoff s R k := by unfold radiusCutoff; positivity
  have hxr : 0 < ((radiusCutoff s R k):ℝ) := Nat.cast_pos.mpr hx
  have ha : 0 < ((s-2:ℕ):ℝ) := by exact_mod_cast (show 0 < s-2 by omega)
  have hr : 0 < (R:ℝ) := Nat.cast_pos.mpr hR
  have hC : ((k:ℝ)+1)*(R:ℝ)^k ≤ (radiusCutoff s R k:ℝ)*((s-2:ℕ):ℝ)^k := by
    exact_mod_cast radiusCutoff_scale hs R k
  refine (scaled_tail_error hs (Nat.succ_le_of_lt hx) k).trans ?_
  rw [div_div,pow_succ]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hm := mul_le_mul_of_nonneg_left hC ha.le
  linarith only [hm]

/-- The whole center-capped radius uses R=s. -/
def ratioCutoff (s k : ℕ) : ℕ := radiusCutoff s s k

theorem ratioCutoff_error {s : ℕ} (hs : 3 ≤ s) (k : ℕ) :
    |headCoefficient s k (ratioCutoff s k)-fullCoefficient s k| ≤
      1/(((s-2:ℕ):ℝ)*(s:ℝ)^k) :=
  radiusCutoff_error hs (by omega) k


/-- The adapted inclusive cutoff for the published arithmetic example. -/
theorem ratioCutoff_225_100 : ratioCutoff 225 100 = 303 := by
  norm_num [ratioCutoff,radiusCutoff]

/-- At this order and center, retaining only the prime 2 gives a certified
absolute error below 2·10^(−22) in the normalized coefficient. -/
theorem single_prime_normalized_tail :
    (224:ℝ)^101 * |headCoefficient 225 100 2-fullCoefficient 225 100| < 2/(10:ℝ)^22 := by
  have h := tilted_tail_error (a:=92) (s:=225) (X:=2) (by norm_num) (by norm_num) (by norm_num) 100
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by positivity)) (by norm_num)

/-- The prime-power head to 303 controls the same normalized coefficient to
better than 10^(−300). -/
theorem adapted_225_normalized_tail :
    (224:ℝ)^101 * |headCoefficient 225 100 303-fullCoefficient 225 100| < 1/(10:ℝ)^300 := by
  have h := sharp_tail_le (s:=225) (X:=303) (by norm_num) (by norm_num) 100
  rw [head_sub_full_eq_tail (by norm_num),abs_of_nonneg (tsum_nonneg (fun _ => term_nonneg _ _ _))]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by positivity)) ?_
  apply (lt_div_iff₀ (by positivity : 0 < (10:ℝ)^300)).mpr
  rw [show (10:ℝ)^300 = (10:ℝ)^150 * (10:ℝ)^150 by rw [←pow_add]]
  norm_num

/--
info: 'RiemannResearch.Analysis.ScaledFactorialPrimeCutoff.ratioCutoff_error' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ratioCutoff_error

end RiemannResearch.Analysis.ScaledFactorialPrimeCutoff
