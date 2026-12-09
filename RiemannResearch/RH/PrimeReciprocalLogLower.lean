import RiemannResearch.RH.PrimeReciprocalLogUpper
import Mathlib.Data.Nat.Choose.Factorization

/-!
# An elementary absolute lower estimate for the prime logarithmic sum
Legendre's factorial bound reduces the contribution of all higher powers to
the reciprocal prime sum log(p)/(p(p−1)). A telescoping tail proves it is < 1.
-/
noncomputable section
open Finset
open scoped BigOperators
namespace RiemannResearch.RH

private def powerCost (p : ℕ) : ℝ :=
  if p.Prime then Real.log p / ((p:ℝ)*((p:ℝ)-1)) else 0

private def costPrefix (N : ℕ) : ℝ := ∑ p ∈ range (N+1), powerCost p

private theorem powerCost_nonneg (p : ℕ) : 0 ≤ powerCost p := by
  by_cases hp : p.Prime
  · have h1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
    simp only [powerCost,if_pos hp]
    exact div_nonneg (Real.log_nonneg h1) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h1))
  · simp [powerCost,hp]

private def costCap (N : ℕ) : ℚ :=
  ∑ p ∈ range (N+1), if p.Prime then (Nat.clog 2 p:ℚ)/((p:ℚ)*(p-1)) else 0

private theorem costCap_cert : costCap 32 ≤ 47/40 := by decide +kernel

private theorem costPrefix_small : costPrefix 32 ≤ (47/40:ℝ)*Real.log 2 := by
  have H : (costCap 32 : ℝ) ≤ 47/40 := calc
    _ ≤ ((47/40:ℚ):ℝ) := by exact_mod_cast (costCap_cert : costCap 32 ≤ (47/40:ℚ))
    _ = _ := by norm_num
  apply le_trans _ (mul_le_mul_of_nonneg_right H (Real.log_nonneg (by norm_num)))
  unfold costPrefix costCap
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p hp
  by_cases he : p.Prime
  · have hp₀ : (0:ℝ) < p := by exact_mod_cast he.pos
    have hs : (1:ℝ) ≤ p := by exact_mod_cast he.one_le
    have hb := Real.log_le_log hp₀ (by exact_mod_cast Nat.le_pow_clog (by decide : 1<2) p :
      (p:ℝ) ≤ (2:ℝ)^(Nat.clog 2 p))
    rw [Real.log_pow] at hb
    simp [powerCost,he]
    exact (div_le_div_of_nonneg_right hb (mul_nonneg hp₀.le (sub_nonneg.mpr hs))).trans_eq (by ring)
  · simp [powerCost,he]

private def costTail (n : ℕ) : ℝ := (Real.log n+2)/n

private theorem costTail_step {n : ℕ} (hn : 1 ≤ n) :
    powerCost (n+1) + costTail (n+1) ≤ costTail n := by
  have ha : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have hn₁ : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hh := Real.log_le_sub_one_of_pos (div_pos hn₁ hn₀)
  rw [Real.log_div hn₁.ne' hn₀.ne'] at hh
  have hsmall : ((n:ℝ)+1)/n ≤ 2 := (div_le_iff₀ hn₀).mpr (by linarith)
  have hgap : ((n:ℝ)+1)*(Real.log ((n:ℝ)+1)-Real.log n) ≤ 2 := by
    have hj := mul_le_mul_of_nonneg_left hh hn₁.le
    have he : ((n:ℝ)+1)*(((n:ℝ)+1)/n-1) = ((n:ℝ)+1)/n := by field_simp; ring
    exact hj.trans (he.le.trans hsmall)
  have hd : powerCost (n+1) ≤ Real.log ((n:ℝ)+1)/(((n:ℝ)+1)*n) := by
    unfold powerCost
    by_cases hp : (n+1).Prime
    · simp [hp]
    · simp only [if_neg hp]
      exact div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  unfold costTail
  push_cast
  apply (add_le_add_left hd _).trans
  field_simp
  <;> nlinarith only [hgap]

private theorem costPrefix_le_one (N : ℕ) : costPrefix N ≤ 1 := by
  have hsmall := costPrefix_small
  have hlog : Real.log 2 ≤ 7/10 := by linarith [Real.log_two_lt_d9]
  by_cases hn : N ≤ 32
  · have hmono : costPrefix N ≤ costPrefix 32 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun p _ _ ↦ powerCost_nonneg p)
    linarith
  have hstart : costPrefix 32+costTail 32 ≤ 1 := by
    have hP : Real.log 32 = 5*Real.log 2 := by rw [show (32:ℝ)=2^5 by norm_num,Real.log_pow]; norm_num
    unfold costTail
    change costPrefix 32 + (Real.log (32:ℝ)+2)/32 ≤ 1
    rw [hP]
    linarith
  have hl : ∀ n ≥ 32, costPrefix n+costTail n ≤ 1 := by
    intro n h
    induction n, h using Nat.le_induction with
    | base => exact hstart
    | succ n h ih =>
      have he : costPrefix (n+1) = costPrefix n+powerCost (n+1) := Finset.sum_range_succ _ _
      rw [he]
      linarith [costTail_step (n:=n) (by omega)]
  have hn₂ : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hnon : 0 ≤ costTail N := div_nonneg (by linarith [Real.log_nonneg hn₂]) (Nat.cast_nonneg _)
  linarith [hl N (by omega)]

private theorem factorial_floor_log_lower (n : ℕ) :
    ((n+1:ℕ):ℝ)*Real.log (n+1:ℕ) - (n+1:ℕ) + 1 ≤ Real.log ((n+1).factorial:ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    let a : ℝ := n+1
    have ha : 0 < a := by dsimp [a]; positivity
    have hb : 0 < a+1 := by positivity
    have hh := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at hh
    have hstep := (le_div_iff₀ ha).mp (show Real.log (a+1)-Real.log a+1 ≤ (a+1)/a by linarith)
    rw [Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
    push_cast at ih ⊢
    dsimp [a] at hstep
    nlinarith only [ih,hstep]

private theorem factorial_prime_cost (N : ℕ) :
    Real.log (N.factorial:ℝ) ≤ (N:ℝ)*(primeReciprocalLogSum N+costPrefix N) := by
  classical
  let P := (range (N+1)).filter Nat.Prime
  have hs : N.factorial.factorization.support ⊆ P := by
    intro p hp
    have he := Finsupp.mem_support_iff.mp hp
    apply mem_filter.mpr
    exact ⟨mem_range.mpr (by
      by_contra! h
      exact he (Nat.factorization_factorial_eq_zero_of_lt (by omega))),
      by by_contra h; exact he (Nat.factorization_eq_zero_of_not_prime _ h)⟩
  have hprod : (∏ p ∈ N.factorial.factorization.support, p^N.factorial.factorization p) = N.factorial :=
    Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero N)
  have hfac : Real.log (N.factorial:ℝ) =
      ∑ p ∈ N.factorial.factorization.support, (N.factorial.factorization p:ℝ)*Real.log p := by
    conv_lhs => rw [← hprod,Nat.cast_prod,Real.log_prod (by
      intro p hp
      have hprime := (mem_filter.mp (hs hp)).2
      exact_mod_cast pow_ne_zero _ hprime.ne_zero)]
    simp [Real.log_pow]
  have hcost : primeReciprocalLogSum N + costPrefix N =
      ∑ p ∈ P, (Real.log p/p + Real.log p/((p:ℝ)*(p-1))) := by
    unfold P costPrefix
    rw [primeReciprocalLogSum_nat_eq_range,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p.Prime <;> simp [powerCost,primeSquareWeight,hp]
  rw [hfac,hcost,Finset.mul_sum]
  apply (Finset.sum_le_sum_of_subset_of_nonneg hs ?_).trans
  · apply Finset.sum_le_sum
    intro p hp
    have hprime := (mem_filter.mp hp).2
    have hp' : 1 < (p:ℝ) := by exact_mod_cast hprime.one_lt
    have hd : (N.factorial.factorization p:ℝ) ≤ (N:ℝ)/((p:ℝ)-1) := by
      have h₁ : (N.factorial.factorization p:ℝ) ≤ ((N/(p-1):ℕ):ℝ) := by exact_mod_cast Nat.factorization_factorial_le_div_pred hprime N
      have h₂ := Nat.cast_div_le (α:=ℝ) (m:=N) (n:=p-1)
      rw [Nat.cast_sub hprime.one_le,Nat.cast_one] at h₂
      exact h₁.trans h₂
    apply (mul_le_mul_of_nonneg_right hd (Real.log_nonneg hp'.le)).trans_eq
    field_simp [ne_of_gt hp',show (p:ℝ) ≠ 0 by positivity,sub_ne_zero.mpr hp'.ne']
    <;> ring
  · intro p hp _
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le))

theorem log_sub_two_le_primeReciprocalLogSum {x : ℝ} (hx : 1 ≤ x) :
    Real.log x - 2 ≤ primeReciprocalLogSum x := by
  let N := ⌊x⌋₊
  have hN : 1 ≤ N := (Nat.one_le_floor_iff x).mpr hx
  have ha : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hx₀ : 0 < x := by linarith
  have hl : (N:ℝ)*Real.log N - N + 1 ≤ Real.log (N.factorial:ℝ) := by
    obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    rw [he]; exact factorial_floor_log_lower n
  have hfloor : x < (N:ℝ)+1 := Nat.lt_floor_add_one x
  have hj := Real.log_le_sub_one_of_pos (div_pos hx₀ ha)
  rw [Real.log_div hx₀.ne' ha.ne'] at hj
  have htop := (le_div_iff₀ ha).mp (show Real.log x-Real.log N+1 ≤ x/N by linarith)
  have hcost := mul_le_mul_of_nonneg_left (costPrefix_le_one N) ha.le
  have hp : primeReciprocalLogSum x = primeReciprocalLogSum N := by simp [N,primeReciprocalLogSum]
  rw [hp]
  apply (mul_le_mul_iff_right₀ ha).mp
  nlinarith only [hl,hfloor.le,htop,hcost,factorial_prime_cost N]

end RiemannResearch.RH
