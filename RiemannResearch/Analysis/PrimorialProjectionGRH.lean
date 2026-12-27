/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Uniform progression estimates for the empirical primorial projection

Apply the GRH progression theorem to the two translated endpoints. In a nonunit
class, a single prime divides every member, so a translated dyadic block can
contribute at most one nonzero von Mangoldt weight. All shifts up to X share
the same constant. The smooth detector estimate then needs only Dirichlet GRH.
-/

noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction
namespace RiemannResearch.Analysis.PrimorialProjection
open TwinPowerTransfer RiemannResearch.NumberTheory.GRHProgressions

variable {q : ℕ} [NeZero q]

/-- Closed upper endpoint, matching the convention of the GRH theorem. -/
def psiClass (a : ZMod q) (N : ℕ) : ℝ :=
  ∑ n ∈ (range (N + 1)).filter (fun n : ℕ => (n : ZMod q) = a), Λ n

/-- Translation is exact even when the last period in the block is incomplete. -/
theorem fiber_shift_exact (X h : ℕ) (a : ZMod q) :
    (∑ n ∈ fiber X q a, Λ (n+h)) =
      psiClass (a+(h : ZMod q)) (2*X+h) - psiClass (a+(h : ZMod q)) (X+h) := by
  let S (N : ℕ) := (range (N+1)).filter fun n : ℕ => (n : ZMod q) = a+(h : ZMod q)
  have hsub : S (X+h) ⊆ S (2*X+h) := by
    intro n hn
    simp only [S, mem_filter, mem_range] at hn ⊢
    exact ⟨by omega, hn.2⟩
  change _ = (∑ n ∈ S (2*X+h), Λ n) - ∑ n ∈ S (X+h), Λ n
  rw [← sum_sdiff_eq_sub hsub]
  refine sum_bij (fun n _ => n+h) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn, he⟩ := mem_filter.mp hn
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hn
    simp only [S, mem_sdiff, mem_filter, mem_range, Nat.cast_add, he]
    exact ⟨⟨by omega, True.intro⟩, fun h' => by omega⟩
  · intro n _ m _ he
    omega
  · intro m hm
    simp only [S, mem_sdiff, mem_filter, mem_range] at hm
    have hl : X+h < m := by
      by_contra! hh
      exact hm.2 ⟨by omega, hm.1.2⟩
    have he : m-h+h = m := by omega
    refine ⟨m-h, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩, he⟩
    exact add_right_cancel (show ((m-h : ℕ) : ZMod q) + h = a+h by
      rw [← Nat.cast_add, he, hm.1.2])
  · intro n _
    rfl

private theorem prime_power_in_class {p n : ℕ} (hp : p.Prime)
    (hd : p ∣ n) (hn : Λ n ≠ 0) : ∃ k : ℕ, n = p ^ k := by
  obtain ⟨r,k,hr,_,rfl⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp hn)
  have he := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hd)
  exact ⟨k, by rw [he]⟩

private theorem power_separation {p k l : ℕ} (hp : p.Prime) (h : k < l) :
    2 * p^k ≤ p^l := by
  calc
    _ ≤ p * p^k := Nat.mul_le_mul_right _ hp.two_le
    _ = p^(k+1) := by rw [pow_succ, mul_comm]
    _ ≤ _ := pow_le_pow_right₀ hp.one_le h

/-- At most one power of the fixed prime divisor lies in the translated block. -/
theorem nonunit_shift_bound (X h : ℕ) (a : ZMod q) (ha : ¬IsUnit (a+h)) :
    |∑ n ∈ fiber X q a, Λ (n+h)| ≤ Real.log (2*(X:ℝ)+h) := by
  have hd : (a+h).val.gcd q ≠ 1 := by
    intro hg
    apply ha
    simpa only [ZMod.natCast_zmod_val] using
      (ZMod.isUnit_iff_coprime (a+h).val q).mpr hg
  obtain ⟨p,hp,hdp⟩ := Nat.exists_prime_and_dvd hd
  have only (n : ℕ) (hn : n ∈ fiber X q a) (hnz : Λ (n+h) ≠ 0) :
      ∃ k : ℕ, n+h = p^k := by
    have hm : n+h ≡ (a+h).val [MOD q] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      rw [Nat.cast_add, (mem_filter.mp hn).2, ZMod.natCast_zmod_val]
    refine prime_power_in_class hp ?_ hnz
    rw [← hm.gcd_eq] at hdp
    exact hdp.trans (Nat.gcd_dvd_left _ _)
  by_cases hex : ∃ n ∈ fiber X q a, Λ (n+h) ≠ 0
  · obtain ⟨n,hn,hne⟩ := hex
    obtain ⟨k,hk⟩ := only n hn hne
    obtain ⟨hnl,hnu⟩ := mem_Ioc.mp (mem_filter.mp hn).1
    have unique (m : ℕ) (hm : m ∈ fiber X q a) (hmn : m ≠ n) : Λ (m+h) = 0 := by
      by_contra hme
      obtain ⟨l,hl⟩ := only m hm hme
      obtain ⟨hml,hmu⟩ := mem_Ioc.mp (mem_filter.mp hm).1
      rcases lt_trichotomy k l with hlt | he | hgt
      · have := power_separation hp hlt
        omega
      · rw [he] at hk
        omega
      · have := power_separation hp hgt
        omega
    rw [sum_eq_single_of_mem n hn unique, abs_of_nonneg vonMangoldt_nonneg]
    have hn0 : 0 < n+h := by omega
    refine vonMangoldt_le_log.trans (Real.log_le_log (by positivity) ?_)
    exact_mod_cast (show n+h ≤ 2*X+h by omega)
  · push Not at hex
    rw [sum_eq_zero hex, abs_zero]
    rcases Nat.eq_zero_or_pos (2*X+h) with he | hp'
    · have hz : 2*(X:ℝ)+h = 0 := by exact_mod_cast he
      simp [hz]
    · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*X+h from hp'))

/-- One error budget for all shifts from 0 through X. -/
def progressionBudget (C : ℝ) (X q : ℕ) : ℝ :=
  4 * C * Real.sqrt X * Real.log (6 * (q:ℝ) * X) ^ 2 + Real.log (3 * (X:ℝ))

/-- Only zero locations are prescribed. The constant precedes all moduli and shifts. -/
theorem shifted_AP_of_GRH (grh : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X q : ℕ) [NeZero q], 2 ≤ X → ∀ h : ℕ, h ≤ X →
      AP X q (fun n => Λ (n+h)) (h : ZMod q) (progressionBudget C X q) := by
  obtain ⟨C,hC,estimate⟩ := progression_error grh
  refine ⟨C,hC,?_⟩
  intro X q inst hx h hh a
  have hx0 : 0 < X := by omega
  have hq := NeZero.pos q
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hx' : 2 ≤ (X:ℝ) := by exact_mod_cast hx
  have hlog : 0 ≤ Real.log (3 * (X:ℝ)) := Real.log_nonneg (by linarith)
  let b : ZMod q := a + h
  by_cases hb : IsUnit b
  · have hc : b.val.Coprime q := (ZMod.isUnit_iff_coprime _ _).mp
      (by simpa only [ZMod.natCast_zmod_val] using hb)
    have bound (N : ℕ) (hN : 2 ≤ N) (hu : N ≤ 3*X) :
        |psiClass b N - (N:ℝ) / q.totient| ≤
          C * (2 * Real.sqrt X) * Real.log (6 * (q:ℝ) * X) ^ 2 := by
      have hN0 : 0 < N := by omega
      have he := estimate q b.val N hq hc hN
      have hf : ((range (N+1)).filter fun n : ℕ => n % q = b.val % q) =
          ((range (N+1)).filter fun n : ℕ => (n : ZMod q) = b) := by
        ext n
        simp only [mem_filter, ← ZMod.natCast_eq_natCast_iff', ZMod.natCast_zmod_val]
      rw [hf] at he
      have hu' : (N:ℝ) ≤ 3*(X:ℝ) := by exact_mod_cast hu
      have hrt : Real.sqrt N ≤ 2 * Real.sqrt X := by
        apply (Real.sqrt_le_iff).mpr
        exact ⟨by positivity, by nlinarith [Real.sq_sqrt (show 0 ≤ (X:ℝ) by positivity)]⟩
      have hlo : 0 ≤ Real.log (2*(q:ℝ)*N) := by
        apply Real.log_nonneg
        exact_mod_cast (show 1 ≤ 2*q*N from Nat.one_le_iff_ne_zero.mpr (by positivity))
      have hle : Real.log (2*(q:ℝ)*N) ≤ Real.log (6*(q:ℝ)*X) := by
        apply Real.log_le_log (by positivity)
        nlinarith [mul_le_mul_of_nonneg_left hu' hq'.le]
      exact he.trans (mul_le_mul (mul_le_mul_of_nonneg_left hrt hC.le)
        (pow_le_pow_left₀ hlo hle 2) (sq_nonneg _) (by positivity))
    have ht := bound (2*X+h) (by omega) (by omega)
    have hl := bound (X+h) (by omega) (by omega)
    rw [fiber_shift_exact, profile, if_pos hb]
    have eq :
        psiClass b (2*X+h) - psiClass b (X+h) - (X:ℝ)/q * ((q:ℝ)/q.totient) =
        (psiClass b (2*X+h) - ((2*X+h:ℕ):ℝ)/q.totient) -
        (psiClass b (X+h) - ((X+h:ℕ):ℝ)/q.totient) := by
      push_cast
      rw [← mul_div_assoc, div_mul_cancel₀ _ hq'.ne']
      ring
    change |psiClass b (2*X+h) - psiClass b (X+h) - (X:ℝ)/q * ((q:ℝ)/q.totient)| ≤ _
    rw [eq]
    exact (abs_sub _ _).trans ((add_le_add ht hl).trans (by
      unfold progressionBudget
      linarith only [hlog]))
  · rw [profile, if_neg hb, mul_zero, sub_zero]
    refine (nonunit_shift_bound X h a hb).trans ?_
    refine le_trans (Real.log_le_log (by positivity)
      (show 2*(X:ℝ)+h ≤ 3*(X:ℝ) by exact_mod_cast (show 2*X+h ≤ 3*X by omega))) ?_
    unfold progressionBudget
    exact le_add_of_nonneg_left (by positivity)

/-- The two inputs of analytic_approximation with the same uniform constant. -/
theorem both_AP_of_GRH (grh : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X q : ℕ) [NeZero q], 2 ≤ X →
      AP X q left 0 (progressionBudget C X q) ∧
      AP X q right 2 (progressionBudget C X q) := by
  obtain ⟨C,hC,h⟩ := shifted_AP_of_GRH grh
  refine ⟨C,hC,?_⟩
  intro X q inst hx
  constructor
  · change AP X q (fun n => Λ n) 0 _
    simpa only [Nat.add_zero, Nat.cast_zero] using h X q hx 0 (Nat.zero_le _)
  · change AP X q (fun n => Λ (n+2)) 2 _
    simpa only [Nat.cast_ofNat] using h X q hx 2 hx

/-- GRH supplies both empirical projection estimates for the smooth spectral detector. -/
theorem band_residual_of_GRH (grh : Goldbach.GRH) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 < C ∧ ∀ (X q : ℕ) [NeZero q], 16 ≤ X → 2*q ≤ X →
      A / X + meanError X q (progressionBudget C X q) ≤ 1 →
      |residual X q (band X) (fun n => band X (n+2)) - (W X - period q)| ≤
        12 * (A / X) + 5 * meanError X q (progressionBudget C X q) +
          q * period q / X + |leakage X / X| := by
  obtain ⟨A,hA,hb⟩ := band_residual
  obtain ⟨C,hC,hap⟩ := both_AP_of_GRH grh
  refine ⟨A,C,hA,hC,?_⟩
  intro X q inst hx hq hs
  obtain ⟨h0,h2⟩ := hap X q (by omega)
  have hlog : 0 ≤ Real.log (3 * (X:ℝ)) := Real.log_nonneg (by
    exact_mod_cast (show 1 ≤ 3*X by omega))
  exact hb X hx q hq _ (by unfold progressionBudget; positivity) hs h0 h2

#print axioms RiemannResearch.NumberTheory.GRHProgressions.progression_error
#print axioms fiber_shift_exact
#print axioms nonunit_shift_bound
#print axioms shifted_AP_of_GRH
#print axioms both_AP_of_GRH
#print axioms band_residual_of_GRH

end RiemannResearch.Analysis.PrimorialProjection
